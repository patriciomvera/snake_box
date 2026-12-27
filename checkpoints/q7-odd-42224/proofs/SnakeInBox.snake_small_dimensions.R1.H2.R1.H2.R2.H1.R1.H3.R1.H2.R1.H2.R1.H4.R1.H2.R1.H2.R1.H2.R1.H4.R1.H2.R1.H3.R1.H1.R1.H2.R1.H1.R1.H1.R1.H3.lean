import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 1384489) (lf 876623) (lf 15906726059)) (node (node (lf 647185) (lf 125354526933016) (lf 647185) (lf 647185)) (lf 16040583343) (lf 12544308438262711230532) (lf 811091)) (node (node (lf 6715326495144419672198) (lf 139650191573046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 140204511707326)) (node (node (lf 106113677893777) (lf 16912449615) (lf 106113677893777) (lf 106113677893777)) (lf 96716463925156082222497824) (lf 15772459235) (lf 3522871))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 15906513101) (lf 15906676909)) (node (node (lf 5435957257) (lf 15033663584) (lf 5435957257) (lf 5435957257)) (lf 11879686289) (lf 999917878962176150) (lf 7852564565)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 139101174472891) (lf 139103322218653) (lf 3252619)) (node (node (lf 15235063971) (lf 138553498501216) (lf 15235063971) (lf 15235063971)) (lf 1728707) (lf 1062977070778040516) (lf 3408201))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 1958095) (lf 17114718383)) (node (node (lf 1728659) (lf 123156577386536) (lf 1728659) (lf 1728659)) (lf 12282388627) (lf 5973385241) (lf 8255266875)) (node (node (lf 121508719730829) (lf 14228676692) (lf 121508719730829) (lf 121508719730829)) (lf 139100905906333) (lf 123710025195679) (lf 3211535)) (node (lf 11342749859) (lf 125908377182341) (lf 1071984270166769830) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 17046683655) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 6107619411) (lf 130857723297968)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 1794139) (lf 139105067180221)) (node (node (lf 14966579351) (lf 117661166649416) (lf 14966579351) (lf 14966579351)) (lf 140200686117039) (lf 123709890961617) (lf 3211559)) (node (lf 56628540137507) (lf 40136939708425) (lf 15638257865) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 57728185999399) (lf 1794253) (lf 68726792478821)) (node (node (lf 1187975) (lf 11275567144) (lf 1187975) (lf 1187975)) (lf 26941055115281) (lf 14832804037) (lf 2056419)) (node (node (lf 31337759301641) (lf 109963645616186) (lf 31337759301641) (lf 31337759301641)) (lf 9224227824150620029098) (lf 12839492374438441861196) (lf 8523849825)) (node (node (lf 123705863905425) (lf 117661971955796) (lf 123705863905425) (lf 123705863905425)) (lf 869299194305052832) (lf 15772442787) (lf 3522875))) (node (node (node (lf 13221568645) (lf 1278087) (lf 13221568645) (lf 13221568645)) (lf 1044928033423917192) (lf 13758931085) (lf 139104127590605)) (node (node (lf 14026940557) (lf 17046929534) (lf 14026940557) (lf 14026940557)) (lf 12953460881) (lf 1777753) (lf 974903)) (node (node (lf 120409073885339) (lf 117660629778496) (lf 120409073885339) (lf 120409073885339)) (lf 103916399599773) (lf 139103053652125) (lf 3350935)) (node (node (lf 15235113123) (lf 139653278580836) (lf 15235113123) (lf 15235113123)) (lf 55531042054213) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 14227767303) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 14027432137) (lf 9372022478413690945710)) (node (node (lf 14295441555) (lf 139649252048936) (lf 14295441555) (lf 14295441555)) (lf 1548453) (lf 5973286937) (lf 16980599003)) (node (node (lf 2080595991) (lf 15033983072) (lf 2080595991) (lf 2080595991)) (lf 34638576148527) (lf 140202699612375) (lf 3326223)) (node (lf 11342749829) (lf 8412670170696942895236) (lf 57731273498697) (lf 3539287))) (node (node (node (lf 7379454313395251101828) (lf 94568200896536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 14698586323) (lf 974965)) (node (node (lf 47832447000599) (lf 102266795671606) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 6376087579) (lf 139104999932092)) (node (node (lf 35736342700049) (lf 138551887888456) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866527) (lf 8302034753247350751392) (lf 3375401)) (node (lf 100616656707747) (lf 99135754527527676485877768) (lf 15638241449) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 31339370061833) (lf 1794243) (lf 59930162339885)) (node (node (lf 1302663) (lf 12886179904) (lf 1302663) (lf 1302663)) (lf 11879702701) (lf 103367511432038939215151174) (lf 1859763)) (node (node (lf 84628054252200188107210760) (lf 117660227125306) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1548349) (lf 139103053766869) (lf 1024097)) (node (node (lf 8264866511433774596240) (lf 138552693194836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115624206496) (lf 107598678076773038304280612) (lf 3522881))) (node (node (node (lf 1351813) (lf 12214255623) (lf 1351813) (lf 1351813)) (lf 32438747504683) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 11879587985) (lf 105564391079976) (lf 11879587985) (lf 11879587985)) (lf 3691405347) (lf 6510288983) (lf 7986798647)) (node (node (lf 981886983952621714) (lf 138551351017536) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953559197) (lf 9298154428528259072156) (lf 3547567)) (node (lf 55528088969251) (lf 55531042021381) (lf 108203214782563847118798918) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 15033171975) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307651620) (lf 123709085524113) (lf 16040927441)) (node (node (lf 14295474329) (lf 11543273516) (lf 14295474329) (lf 14295474329)) (lf 34638307680279) (lf 123709622509769) (lf 17114816699)) (node (node (lf 6375858207) (lf 15436636262) (lf 6375858207) (lf 6375858207)) (lf 96114251527134608856825886) (lf 9371950412022486253726) (lf 3490073)) (node (lf 15369347237) (lf 98530627489893313900199942) (lf 57731273269289) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 10201096216) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 14698569875) (lf 958515)) (node (node (lf 100615582834835) (lf 12214460470) (lf 100615582834835) (lf 100615582834835)) (lf 3825655849) (lf 14832853147) (lf 8523735103)) (node (node (lf 10625756967207516225552) (lf 14362001487) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 9371806279240076607646) (lf 1013430876934635680) (lf 3522857)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 7449976939) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 89464347826477860678565896) (lf 6241755205) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 1278031) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766697) (lf 103367511432038389123694614) (lf 958565)) (node (node (lf 88520954929289) (lf 138550948364346) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311917) (lf 139103322218709) (lf 3187075)) (node (node (lf 87650737709102135901454371) (lf 138552827412566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 680003) (lf 128108474425541) (lf 3211591))) (node (node (node (lf 188423) (lf 12885426183) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 909391) (lf 17114718443)) (node (node (lf 1812127763) (lf 11274936360) (lf 1812127763) (lf 1812127763)) (lf 1466531) (lf 6510288981) (lf 2056315)) (node (node (lf 10805813389) (lf 1695811) (lf 10805813389) (lf 10805813389)) (lf 139101174472861) (lf 69825364451415) (lf 3293449)) (node (lf 55528088969221) (lf 125908377215173) (lf 131407143297191) (lf 3391829))) (node (node (node (lf 92919001325701) (lf 15435874311) (lf 92919001325701) (lf 92919001325701)) (lf 103915728511141) (lf 1728595) (lf 15906709681)) (node (node (lf 1286277) (lf 13892943916) (lf 1286277) (lf 1286277)) (lf 93696104730989123407855654) (lf 123709622493337) (lf 2072701)) (node (node (lf 10671579287) (lf 17047249022) (lf 10671579287) (lf 10671579287)) (lf 140200686117051) (lf 123710025212065) (lf 3178785)) (node (lf 30239321546787) (lf 7896134315035445444742) (lf 7047028777) (lf 3457381))) (node (node (node (lf 774704907479523460) (lf 13892780056) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819226795) (lf 102762974726248130400632900) (lf 974899)) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (lf 4362543129) (lf 14698569883) (lf 140204578824383)) (node (node (lf 123705863954585) (lf 15301640271) (lf 123705863954585) (lf 123705863954585)) (lf 4362592289) (lf 6778806307) (lf 3408183)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 109412288176133265261609002) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 647199) (lf 126454038577176) (lf 647199) (lf 647199)) (lf 1450033) (lf 121510330785989) (lf 811059)) (node (node (lf 7895918115861830975622) (lf 105565599039546) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105016045559979) (lf 53332555767885) (lf 140204511576254)) (node (node (lf 123705863938193) (lf 16913129596) (lf 123705863938193) (lf 123705863938193)) (lf 106115691421873) (lf 15369789603) (lf 3359035))) (node (node (node (lf 4630814725) (lf 10200743943) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 14027432077) (lf 16980484301)) (node (node (lf 3288604689) (lf 15302099044) (lf 3288604689) (lf 3288604689)) (lf 106114751733905) (lf 972895731106496662) (lf 1040503)) (node (node (lf 1270064574955216914) (lf 12885549120) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12685107373) (lf 139103053717709) (lf 3285391)) (node (node (lf 11476983971) (lf 139653010145376) (lf 11476983971) (lf 11476983971)) (lf 1859779) (lf 1062977070778040484) (lf 3457353))) (node (node (node (lf 1368199) (lf 1695751) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 1712209) (lf 140203773485287)) (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 6510288969) (lf 8255135803)) (node (node (lf 8117414157133615939724) (lf 14362001475) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1564735) (lf 140202833862871) (lf 3244303)) (node (lf 11611185315) (lf 8412670172896167502018) (lf 1071983720075411622) (lf 3408215))) (node (node (node (lf 110512261243017) (lf 17046757502) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 5839151123) (lf 130857723101360)) (node (node (lf 30238247673875) (lf 126455380754476) (lf 30238247673875) (lf 30238247673875)) (lf 104465887019174) (lf 6376104027) (lf 139104127525053)) (node (node (lf 14966841503) (lf 123158724870216) (lf 14966841503) (lf 14966841503)) (lf 140200686117023) (lf 123709890961569) (lf 3227943)) (node (lf 56628540203047) (lf 48933166948361) (lf 15638257833) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (lf 57727112241161) (lf 1925325) (lf 59930565189677)) (node (node (lf 1302673) (lf 11544002604) (lf 1302673) (lf 1302673)) (lf 35737416572945) (lf 990910679573217476) (lf 2056403)) (node (node (lf 48929945346057) (lf 12482895930) (lf 48929945346057) (lf 48929945346057)) (lf 9224227824150620029082) (lf 123709890978005) (lf 1040481)) (node (node (lf 123708011454617) (lf 123159530176596) (lf 123708011454617) (lf 123708011454617)) (lf 106115624304816) (lf 8634112179769926238370) (lf 3211583))) (node (node (node (lf 1155205) (lf 11275395112) (lf 1155205) (lf 1155205)) (lf 1044931881915957384) (lf 15906611405) (lf 139104127590573)) (node (node (lf 10805715081) (lf 94569274638376) (lf 10805715081) (lf 10805715081)) (lf 7084346957107568115856) (lf 48934106603593) (lf 8523800679)) (node (node (lf 120409073868947) (lf 123158187999296) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021037) (lf 9298167940976811344076) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 138553901154406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734143692805) (lf 1892455) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 14228185172) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416811) (lf 15101206733) (lf 16040960233)) (node (node (lf 1286291) (lf 100067101294636) (lf 1286291) (lf 1286291)) (lf 12617924772) (lf 123709622509781) (lf 16980598971)) (node (node (lf 6375596059) (lf 15301640259) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 140202699612319) (lf 3211543)) (node (lf 15369314469) (lf 8412670172895966150788) (lf 57731273498665) (lf 3277149))) (node (node (node (lf 7379454317793297612932) (lf 100065759117336) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449468967) (lf 14295916691) (lf 1007733)) (node (node (lf 47832446984211) (lf 105565330604086) (lf 47832446984211) (lf 47832446984211)) (lf 855784546461073558) (lf 14967087323) (lf 1139548160517701820)) (node (node (lf 53328528744465) (lf 139651399532616) (lf 53328528744465) (lf 53328528744465)) (lf 140200551833775) (lf 1013431976714764448) (lf 3408169)) (node (lf 127004935774371) (lf 99135754527527676485861384) (lf 128108474212521) (lf 3441003)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 89464347826477860678582308) (lf 1925315) (lf 15906726117)) (node (node (lf 1433735) (lf 1278019) (lf 1433735) (lf 1433735)) (lf 106114751783081) (lf 103367511432038939215151126) (lf 1728691)) (node (node (lf 10330573028833030774792) (lf 123157785346106) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 35738222026797) (lf 121510733455517) (lf 1024065)) (node (node (lf 1335331) (lf 139652204838996) (lf 1335331) (lf 1335331)) (lf 106115489988768) (lf 107598382910851810972958756) (lf 3547567))) (node (node (node (lf 1613957) (lf 12214919222) (lf 1613957) (lf 1613957)) (lf 32438613270563) (lf 663631) (lf 69826438324327)) (node (node (lf 14027071633) (lf 11274838056) (lf 14027071633) (lf 14027071633)) (lf 3691405331) (lf 5973401673) (lf 7986667575)) (node (node (lf 103914654638235) (lf 139650862661696) (lf 103914654638235) (lf 103914654638235)) (lf 16980123837) (lf 1826911) (lf 3383707)) (node (lf 55528357404707) (lf 97926090784102505085681668) (lf 108203214782563847118798886) (lf 3244369))) (node (node (node (lf 79790579942186610048679940) (lf 15033491552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 90673421238059478307602444) (lf 14027399313) (lf 16040927409)) (node (node (lf 1253509) (lf 13087637548) (lf 1253509) (lf 1253509)) (lf 30239992635415) (lf 123709622509721) (lf 16846250171)) (node (node (lf 10805829783) (lf 16912449603) (lf 10805829783) (lf 10805829783)) (lf 106115691405495) (lf 1843297) (lf 3522841)) (node (lf 15369281669) (lf 98531217785703672605851654) (lf 7047258185) (lf 3375461))) (node (node (node (lf 112711552868493) (lf 13087473688) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 8043744303020015894674) (lf 1007735)) (node (node (lf 118207768879251) (lf 13893025846) (lf 118207768879251) (lf 118207768879251)) (lf 3825655833) (lf 14967070931) (lf 69826438225983)) (node (node (lf 106113677910173) (lf 14362992726) (lf 106113677910173) (lf 106113677910173)) (lf 1581121) (lf 1859683) (lf 3522861)) (node (lf 100617059360931) (lf 7969930299079227113608) (lf 7315742763) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 7315628109) (lf 139104127639725)) (node (node (lf 1187857) (lf 1695900) (lf 1187857) (lf 1187857)) (lf 11879686313) (lf 122610110881991) (lf 958549)) (node (node (lf 119307817394327) (lf 139650460008506) (lf 119307817394327) (lf 119307817394327)) (lf 12953559227) (lf 123709890928797) (lf 3195139)) (node (node (lf 11208532131) (lf 139652339056726) (lf 11208532131) (lf 11208532131)) (lf 811075) (lf 130307766132901) (lf 3227975))) (node (node (node (lf 319495) (lf 12886007872) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 1712335) (lf 16040943791)) (node (node (lf 5570224147) (lf 13892911144) (lf 5570224147) (lf 5570224147)) (lf 1466515) (lf 53332287332377) (lf 8523849851)) (node (node (lf 14832378013) (lf 1597519) (lf 14832378013) (lf 14832378013)) (lf 12684992669) (lf 105785658228184424664121374) (lf 3326217)) (node (lf 55528357404677) (lf 117111478853765) (lf 1071984270166999238) (lf 3424597))) (node (node (node (lf 110511187370117) (lf 15436144742) (lf 110511187370117) (lf 110511187370117)) (lf 6936768500368374268044) (lf 5839167571) (lf 15906513073)) (node (node (lf 1745053) (lf 116559775957036) (lf 1745053) (lf 1745053)) (lf 93696104730989123407855638) (lf 123709622395033) (lf 8389615709)) (node (node (lf 12819095707) (lf 13422420040) (lf 12819095707) (lf 12819095707)) (lf 106115691372719) (lf 123710025179345) (lf 3391779)) (node (lf 30239724216359) (lf 8486430125394151096454) (lf 15638257893) (lf 3506533))) (node (node (node (lf 918820095555379332) (lf 116558433779736) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 12544200349672429731908) (lf 1007715)) (node (node (lf 118208171532435) (lf 125356540198966) (lf 118208171532435) (lf 118208171532435)) (lf 3825541145) (lf 9224371956933029675162) (lf 140204578693311)) (node (node (lf 123708011454623) (lf 15302516836) (lf 123708011454623) (lf 123708011454623)) (lf 4362575929) (lf 7181492323) (lf 3424567)) (node (lf 6715398561535624495238) (lf 8560262142083443753096) (lf 16040960235) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 1695949) (lf 9224444023324234498218)) (node (node (lf 647215) (lf 138548666662936) (lf 647215) (lf 647215)) (lf 26941189365801) (lf 14295916741) (lf 679987)) (node (node (lf 1253401) (lf 12482797626) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 68725987057749) (lf 140203706269886)) (node (node (lf 123708011454621) (lf 17046683727) (lf 123708011454621) (lf 123708011454621)) (lf 106115691421857) (lf 15772475619) (lf 3391803))) (node (node (node (lf 1122437) (lf 10201653272) (lf 1122437) (lf 1122437)) (lf 1044931881915957412) (lf 14832738501) (lf 16980484269)) (node (node (lf 10805715085) (lf 15436316774) (lf 10805715085) (lf 10805715085)) (lf 12953460905) (lf 999917878962077846) (lf 974951)) (node (node (lf 102815008792731) (lf 13893107776) (lf 102815008792731) (lf 102815008792731)) (lf 12685107357) (lf 121510330736797) (lf 3293443)) (node (node (lf 15235080355) (lf 126459138850916) (lf 15235080355) (lf 15235080355)) (lf 1613893) (lf 1044961022799544484) (lf 3490121))) (node (node (node (lf 1630343) (lf 1105999) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 12396644407632502292496) (lf 140203773485231)) (node (node (lf 14161240211) (lf 126455112319016) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 53332287234073) (lf 17114833147)) (node (node (lf 2214846487) (lf 14362894422) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 123710025162911) (lf 3260687)) (node (lf 15369281699) (lf 7822338331541218279556) (lf 1908841) (lf 3473751))) (node (node (node (lf 6198790635083801870468) (lf 10470227992) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 102157552558725185994768402) (lf 130857454665904)) (node (node (lf 47830433718291) (lf 138550008840236) (lf 47830433718291) (lf 47830433718291)) (lf 104465887019158) (lf 6241869907) (lf 139105000063196)) (node (node (lf 8191210140627843104918) (lf 125357748158536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866551) (lf 123709622460577) (lf 3309863)) (node (lf 88858040197222780681601030) (lf 99135754527527676485877828) (lf 128108608430249) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (lf 31339370061861) (lf 1794255) (lf 68726792429645)) (node (node (lf 1433745) (lf 12215091254) (lf 1433745) (lf 1433745)) (lf 11215908654132681342992) (lf 1761367) (lf 2056371)) (node (node (lf 10330573028833030774806) (lf 13893058618) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 9224227824150619963546) (lf 139103322218715) (lf 1040449)) (node (node (lf 123708011454609) (lf 125358553464916) (lf 123708011454609) (lf 123708011454609)) (lf 106115624304800) (lf 1876069) (lf 3350935))) (node (node (node (lf 11074117765) (lf 11543085063) (lf 11074117765) (lf 11074117765)) (lf 1044931881915941000) (lf 14832738445) (lf 139104127393965)) (node (node (lf 11879456905) (lf 100066832859176) (lf 11879456905) (lf 11879456905)) (lf 1466419) (lf 5973401685) (lf 8523800631)) (node (node (lf 837756402579759250) (lf 125357211287616) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3482023)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 55530236715013) (lf 57731273482311) (lf 3260747))) (node (node (node (lf 40134925950981) (lf 14362001415) (lf 40134925950981) (lf 40134925950981)) (lf 59926403964965) (lf 14027432081) (lf 16040960209)) (node (node (lf 1745043) (lf 102266124582956) (lf 1745043) (lf 1745043)) (lf 1499191) (lf 119311441764553) (lf 17114816747)) (node (node (lf 4228112407) (lf 15302418532) (lf 4228112407) (lf 4228112407)) (lf 69823216705591) (lf 140202699579551) (lf 3375385)) (node (lf 125905424130181) (lf 1630279) (lf 7047274569) (lf 3211615))) (node (node (node (lf 1207006482650996740) (lf 102264782405656) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 7449600047) (lf 14698602707) (lf 958563)) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (lf 4362543159) (lf 14832853203) (lf 139104060407996)) (node (node (lf 53330676293657) (lf 14227767375) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833759) (lf 1013431976714698912) (lf 3424553)) (node (lf 100617059377319) (lf 114912455614661) (lf 15638012073) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 89464347826474012186542088) (lf 1925339) (lf 16980484331)) (node (node (lf 1695903) (lf 1597596) (lf 1695903) (lf 1695903)) (lf 11879702697) (lf 103367511405016791359471638) (lf 137454121795762)) (node (node (lf 10805780631) (lf 125356808634426) (lf 10805780631) (lf 10805780631)) (lf 68723839311931) (lf 139103053766813) (lf 8389402689)) (node (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (lf 565315) (lf 107598678058756990325784612) (lf 3178821))) (node (node (node (lf 13221798021) (lf 12482723847) (lf 13221798021) (lf 13221798021)) (lf 58827831877675) (lf 647239) (lf 13503584176538449985582)) (node (node (lf 14027202705) (lf 13087604776) (lf 14027202705) (lf 14027202705)) (lf 1499315) (lf 48934106505241) (lf 729145)) (node (node (lf 10537361549) (lf 13422362691) (lf 10537361549) (lf 10537361549)) (lf 106115557073053) (lf 69825498701915) (lf 3178761)) (node (lf 24741763391493) (lf 117111747322053) (lf 108203214755541699262988326) (lf 3342673))) (node (node (node (lf 79791760533807327459983364) (lf 15301640199) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130303739125925) (lf 15101206673) (lf 16040730801)) (node (node (lf 14295441541) (lf 109962706092076) (lf 14295441541) (lf 14295441541)) (lf 34638307581975) (lf 119311441666201) (lf 16846119099)) (node (node (lf 12819112095) (lf 16913031292) (lf 12819112095) (lf 12819112095)) (lf 106115691405487) (lf 123710025212121) (lf 3162395)) (node (lf 8412490009117514285188) (lf 98531217821735768159698950) (lf 7047258153) (lf 3391845))) (node (node (node (lf 95118293049477) (lf 109961363914776) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 1744981) (lf 974947)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (lf 35737953443865) (lf 16846151899) (lf 115457101795695841518534718)) (node (node (lf 123705863954589) (lf 15033172047) (lf 123705863954589) (lf 123705863954589)) (lf 35738356260913) (lf 6913040483) (lf 3309873)) (node (lf 127005338427555) (lf 8560226109437932765320) (lf 7449960547) (lf 3342703)))) (node (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (lf 92919941079177) (lf 14027432133) (lf 16980484325)) (node (node (lf 2214731785) (lf 14228357204) (lf 2214731785) (lf 2214731785)) (lf 106114751766673) (lf 122609976533143) (lf 8389566565)) (node (node (lf 10805780617) (lf 12885450816) (lf 10805780617) (lf 10805780617)) (lf 106115557187757) (lf 139103322218701) (lf 3219847)) (node (node (lf 11476967587) (lf 125359358771296) (lf 11476967587) (lf 11476967587)) (lf 1614019) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 1695943) (lf 17114718439)) (node (node (lf 1237139) (lf 116559507521576) (lf 1237139) (lf 1237139)) (lf 12550856883) (lf 5973385289) (lf 8389615675)) (node (node (lf 12684861581) (lf 1695939) (lf 12684861581) (lf 12684861581)) (lf 16980091053) (lf 123710025195735) (lf 3178765)) (node (lf 10773096719422698307588) (lf 125907571875973) (lf 1071984270166999206) (lf 3473749))) (node (node (node (lf 92919001391241) (lf 16912449543) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486564) (lf 6107603027) (lf 15638077617)) (node (node (lf 1745029) (lf 117659287601196) (lf 1745029) (lf 1745029)) (lf 93696104703966975552176150) (lf 1008925627905638600) (lf 114852565098911132447113276)) (node (node (lf 14966579355) (lf 13893173320) (lf 14966579355) (lf 14966579355)) (lf 106115691372703) (lf 123710025179297) (lf 3178789)) (node (lf 56628540153895) (lf 8486466157489704943750) (lf 128108608659657) (lf 3539301))) (node (node (node (lf 918828891648401540) (lf 117657945423896) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 12544308438262711230546) (lf 1007699)) (node (node (lf 118209782145171) (lf 126456051843126) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 1810525) (lf 140203773386943)) (node (node (lf 106113677893785) (lf 15435874383) (lf 106113677893785) (lf 106113677893785)) (lf 4362575905) (lf 6913024035) (lf 3473719)) (node (lf 8486285992611741450374) (lf 647245) (lf 15906726115) (lf 3506547))))) (node (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (lf 31338833174537) (lf 1679555) (lf 1941613)) (node (node (lf 9961593105864873607174) (lf 139648178307096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605737) (lf 14832836821) (lf 111830139851395718072385586)) (node (node (lf 18143619768329) (lf 13087752250) (lf 18143619768329) (lf 18143619768329)) (lf 7010609527555859234970) (lf 68725718556749) (lf 1040509)) (node (node (lf 106113677861009) (lf 17047347326) (lf 106113677861009) (lf 106113677861009)) (lf 106115691323553) (lf 15504007331) (lf 3440955))) (node (node (node (lf 11074084997) (lf 1277959) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 15906480325) (lf 15906480301)) (node (node (lf 11879456909) (lf 16912711804) (lf 11879456909) (lf 11879456909)) (lf 11879653521) (lf 999917328870719638) (lf 974935)) (node (node (lf 102814874558611) (lf 116561118134336) (lf 102814874558611) (lf 102814874558611)) (lf 16980091067) (lf 139103053717661) (lf 3326211)) (node (node (lf 12013887651) (lf 138553766936676) (lf 12013887651) (lf 12013887651)) (lf 55530505183301) (lf 1062975421309026468) (lf 3162443))) (node (node (node (lf 1122313) (lf 1695879) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 1253523) (lf 138549740404776) (lf 1253523) (lf 1253523)) (lf 12685041829) (lf 6510288921) (lf 16980599019)) (node (node (lf 4228128799) (lf 15033172035) (lf 4228128799) (lf 4228128799)) (lf 69823350956087) (lf 140202833862815) (lf 3293455)) (node (lf 11611218085) (lf 8412634141899923931268) (lf 7047274597) (lf 3490135))) (node (node (node (lf 7379382255801213173892) (lf 92369177608216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 14430150867) (lf 129757943038128)) (node (node (lf 30238650343447) (lf 139649520484396) (lf 30238650343447) (lf 30238650343447)) (lf 100617260679318) (lf 6241869851) (lf 139105000063164)) (node (node (lf 1318945) (lf 126457259802696) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 1013431976714764496) (lf 3326247)) (node (lf 96218610196643) (lf 99135754527523827993837576) (lf 15638241481) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 1925327) (lf 68726792429613)) (node (node (lf 1695889) (lf 12483526714) (lf 1695889) (lf 1695889)) (lf 106114751783085) (lf 48934106488855) (lf 1859795)) (node (node (lf 10330573028832560988168) (lf 116560715481146) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 9224218816401005428890) (lf 123709890977949) (lf 8523620417)) (node (node (lf 7084274890716363292816) (lf 126458065109076) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 869299194305052832) (lf 107598678076773038304280644) (lf 3440961))) (node (node (node (lf 13221601413) (lf 11543830572) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 14026940553) (lf 102265856147496) (lf 14026940553) (lf 14026940553)) (lf 3959873587) (lf 48934106603545) (lf 7986798679)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953559213) (lf 9298167940976811278492) (lf 3514795)) (node (node (lf 24741763391523) (lf 139654889193596) (lf 24741763391523) (lf 24741763391523)) (lf 46734412128261) (lf 56631493189671) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 14362402902) (lf 22541666230281) (lf 22541666230281)) (lf 90671650296583557193433100) (lf 15101206729) (lf 16040960177)) (node (node (lf 1286297) (lf 105564659515436) (lf 1286297) (lf 1286297)) (lf 31339772698647) (lf 119311441764505) (lf 17114816731)) (node (node (lf 6375596055) (lf 15435874371) (lf 6375596055) (lf 6375596055)) (lf 69823216672799) (lf 9371954918371161129118) (lf 3408153)) (node (lf 11611185285) (lf 56630687899719) (lf 7047274537) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 105563317338136) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 14430134419) (lf 958547)) (node (node (lf 84023517438318590189256710) (lf 109963377180726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772715033) (lf 16846135515) (lf 2089087)) (node (node (lf 10625756950164884619280) (lf 14228774996) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 7084410014100092207262) (lf 1013431976446263456) (lf 3457321)) (node (lf 127005338443943) (lf 119311039013063) (lf 1049465172316979368) (lf 3244399)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 89464347826477860678582280) (lf 1053962173398220994) (lf 15906726061)) (node (node (lf 1695919) (lf 13423050824) (lf 1695919) (lf 1695919)) (lf 12953460911) (lf 103367511432038939215052822) (lf 1024117)) (node (node (lf 10268893321) (lf 126456320278586) (lf 10268893321) (lf 10268893321)) (lf 68723570860077) (lf 123709890928845) (lf 794689)) (node (node (lf 2886000675) (lf 125358687682646) (lf 2886000675) (lf 2886000675)) (lf 581699) (lf 107598678076773038304034852) (lf 3195205))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 778319) (lf 16040943847)) (node (node (lf 7674638256168252833928) (lf 109962437656616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532083) (lf 5973401625) (lf 13872483031964266987576)) (node (node (lf 14832345243) (lf 13423370312) (lf 14832345243) (lf 14832345243)) (lf 139101174472877) (lf 69825498701855) (lf 3211529)) (node (lf 55528357437477) (lf 125907840344261) (lf 108203214782563847118569510) (lf 3227987))) (node (node (node (lf 92918464454789) (lf 15301927012) (lf 92918464454789) (lf 92918464454789)) (lf 130304812884139) (lf 8265082710607389065360) (lf 15906709713)) (node (node (lf 1745049) (lf 11543371820) (lf 1745049) (lf 1745049)) (lf 93694038668630720082395158) (lf 123709622493385) (lf 9372081034554964132026)) (node (node (lf 14966595743) (lf 17046683715) (lf 14966595743) (lf 14966595743)) (lf 106115691405471) (lf 123710025212113) (lf 3277083)) (node (lf 1368103) (lf 127008023060679) (lf 57731139051561) (lf 3424613))) (node (node (node (lf 112711552966797) (lf 10201194520) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 51132995625029) (lf 974931)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (lf 4362543145) (lf 14967070875) (lf 140204578824415)) (node (node (lf 106113677910169) (lf 15034081376) (lf 106113677910169) (lf 106113677910169)) (lf 35738356162593) (lf 7181475939) (lf 3359031)) (node (lf 127005875298467) (lf 8560262138234951729288) (lf 7181459499) (lf 3482023)))) (node (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (lf 128104447402149) (lf 14832771277) (lf 15906676941)) (node (node (lf 3288473609) (lf 14362574934) (lf 3288473609) (lf 3288473609)) (lf 12953460909) (lf 999917878962176198) (lf 8389566549)) (node (node (lf 972865490711134344) (lf 13087801408) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557187741) (lf 123709890863261) (lf 3227907)) (node (node (lf 12013838499) (lf 126458870415456) (lf 12013838499) (lf 12013838499)) (lf 1630403) (lf 130307497435301) (lf 3375433))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 129204361715875) (lf 1827023) (lf 16040911023)) (node (node (lf 1269907) (lf 117659019165736) (lf 1269907) (lf 1269907)) (lf 12282388643) (lf 48933972287513) (lf 8523833403)) (node (node (lf 14832345229) (lf 14227767363) (lf 14832345229) (lf 14832345229)) (lf 16980091037) (lf 140202833862875) (lf 3162383)) (node (lf 10773348923200854310916) (lf 125908377247941) (lf 1044962122311188646) (lf 3490133))) (node (node (node (lf 110511187435657) (lf 16912539772) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 5704933395) (lf 130857723298000)) (node (node (lf 954848893111255172) (lf 123156845821996) (lf 954848893111255172) (lf 954848893111255172)) (lf 93696104730989123407757334) (lf 977398781112287384) (lf 139105067180253)) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (lf 140200686117047) (lf 123710025113761) (lf 3309861)) (node (lf 56628003266595) (lf 1646665) (lf 128108608659625) (lf 3359079))) (node (node (node (lf 918828892453707908) (lf 123155503644696) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 12544308436063486623812) (lf 1007667)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665770) (lf 53332555817045) (lf 140204511707358)) (node (node (lf 123705863938201) (lf 15436734566) (lf 123705863938201) (lf 123705863938201)) (lf 4362543153) (lf 15504023779) (lf 3506487)) (node (lf 8486322024707295297670) (lf 745551) (lf 16846266603) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x271445387131122062c2b8851713f6277c31c89cd0cc5277e15482970131273644d88290c2e273404c829706c20e424e6c89b112a20a4154805f0cca02dc2f0807f07ba00bc1f949c58a321b9430a89cc825b12a444d88951052271445084b90e2e1c4426184c7113a2244453889710ca119c362812d0a9a15244ef86150c72284c380838306c2198c55ac4530131277e4ef841714d6122a096c6c508ce226c44a84a10dfe1c0c079863906b204b44ef84fb0dca27363118416938b150c254889b112a20a44e688910e26229c36286ff0e06190431c89d90ad6159c0aa89c4939b12a444d889510522ad44de86ff0e0619041b189cd01312ad6254844b0ade159c0c5851710ca130444e4a9b86be2a6a3d3c0b104ea026238cc7190f4e100a559c6990aea1642558c3dd0bca0f62096c15b02592a1e37686e90c2a188c54345f587ae297434785be8be317c42fa858e955f116c24940a187ce02841f24aad8c820a543324aab90361eee40487ba95531ab41a682da94bf0bb452f4aa7830a0e42552c3b90b412a8e19888649543036c4324a9f8b06168a3d4c7a908052a76189891895371b143814a9986ce0da404c4a978a861c0a54ac34d12652a4e34584a095231b2c36889ae949f0d545274a8f8e1a22a2546c32d0dd12a2e44480cf10cd2a263638a878d92105a542c52706721ba2541c44f09b615c2540c36106c6026253fc22b033608b253ec1ed013129ee14a822a94f315fc2d04a77838629a253ac61d0b4529ce30384fd0dc929c614d86250ccd29be2b3857102ae063a536c36d05c929ae21384250dc929a619e82ca94cf190404c4a658d8a1b92531c63d0e012986396880a94bf0d141c04a5d87ae128a52dc9ed0b6920763fb881c94b307a415f82e694af12a435b4a558aea171c2ca4a5386be1c02528c25b04ba10bc03d4a4f86ae0262526c7d90fee1ef2525c1ed14930d6c1744a4784e6055404c4a45852607b41154a43887610f41fc49c193821f52520c293013128fe40c87d4947b07041654a3b86b20c2a51cc2b9059528de31286e6946b12b422d847e9467188414f844f0ccd28c614c81c7044528be14d82a5119d18ae31586e6945b11fc515c9db100925064a080189453212c4b78098937324dc42089b88faf20243eb4a27920e20dc00c4a25925a062c4ce4a238bd6072c1144a21854a199250fc4250dd928764f587689437057409747778eee20843a64a19810e100c3a088130f51285e17182e702be040a50ac5270dd1284e36286e694230cc444b4a0f88ce128a502c0cd14091f8e40487e28f031cc43c0481f9042207a506c2b505c9282e3658694900f20244034a098afe177c2de4a078fbe200a502c1c503a600624fbc583019a037400c477b90121dea334c66d0cd227760ee85b29397147c2878416938f12dc4b0496788ce127a3a7c8190e9d05264e388b70dfe18f40a485c512ce171c4b281cb108224dc06b80d3018e00642c185a50b46109c1e249c78dfe18f40a485cf12cd1efe1af89ca829327744b486ff0c7a21044ae86410f7e23bc0a482f105e60bb445b887512420a944e3836313960264328805d030e02dc1c98331065e1c444b189f5085a01fc005802d03fe088a3fcc7f90d0d05264ee89690dfe1efc47781490e05271e5028390937f0a0c329864f042606b42d1483f854a05dc1c8473382ce011c088471d8d6216cc34182dc82931a5c31e89670d6221044ae893707b619044ad8935107e0d0c4e38803100a1ccc39587770f061f54389892106c60d6404c890901360aa435e82af05b60b6407081d703ba078c0f088b7140e0bfc180822f0172052404387410e3a1c6c002801b137e01740558875072603a4197896111aa129c4fb868f0d2611bc0d58018937f1a5c4b3822b044626fc4fb88d4940f0c441c98181112d27de0d681cb12ca15d44fb47498f3a1ca604387290e91271e4e1895d10820d8c4e38098940b05dc0c38098940705ec500c18d013127fe287856c938f271c388818d12c5271e34b86b70e22271c254856f12c5272e1b182a5013201744e549f98c4207442d147bf93ba25a437f884112ba18e4320870306be0db449080990f7e27e24fbc60f0b211efe420895d13ee257449b89ff082e143c44b472f8e5e1efa4ffc51f112d27f6130825f033a091a4fdc50b0a2e105a40bc819102d27e638a896293ef225c4dd89f588aa15b24f9c9eb100527c6199838a93bb1bfc4ee86e9067e225a4eec63912ba24dc4ee49ef8d6215d40db81dd0b2216cc4f6c7d30fbf20843ef49eb90421dda4f4c01903fa279e05e82e693cb002400981d48b1706842c54721800a021c38d88130e811c7e00287210e3d278e3fb87d893c311b425347918e621e424efc5110a46105a4eec9b7112d276e40c87b893b3143428e841693af0014201871f10021eaa4eac45b0d6e201439587b908f9274e30e89d186661b9a4e7c4150a61273622a818d0add272e115822d033607fa4e4c455054e1992393c0050e521c9a4e3c84112ba1c4c388892112c60d8c4e2c4550131270e38989209383206440249bf838e07442f7430586520c1412f49bd8d9a1b3c20b49bb830605d404c49b98382072400c44818bc607c411544138826006223dc47b0cde12024dbc5150a52105a4dac4930d0a0b6a4d9c4b1098e21f24d8c3b90915) (q (ReplayFast.packedGroup 6 0x2623ecc6310cc51d4e40e87d88e631cc43a947418e82021a58bc5750b612c460c58b10962b035c4c94b13874a0f9a588c68b09b215c420e848a950f264c06d88a894c30574098476f94c21dba4dbcb110d8a0cfc4ac86c7130e26dc5434b118d8a22a2396c72d0edd2a1e4c38959150d2c3e4f986b6961b09bc1224b0b8e2e268a584c1f105c527a63468013017a27a4173827d05c92c1e210841f0dd9275635389d490130edc2f385a08edb20243b64b0583960b2a3dcc5db0b451cae35087b90e56201435b86750cee2c0e2ca8a4d08fd2c0607e82e695ff1aa448047ab8f56100a3eac33d0dd91ee635087b90faa2bd257ec0cf11511d3e3a787b895f728fc3b54af98aea163a57bc0f909452bd62ca8af38d0211fa578c3a908f52bbe07c82e495db01440894aeb8d4a26b2574c6a5097a2b9e2e686b6823304641114ae58bda199a3d6c1b504311c8e20187230f592b8e0ed834905b11d463e8875093b31a242c089d90dc92b8636e867b0b212b7e07c82e695bb15fc1eb85dd0b7d2b6e35881dd05b12b6601c803b05b92b5e24283c495a7172c0ee8212959f07742e8821495132a1c373842515111f0641087c0958b10ac3008416956f02fc278812e940b061c151839093ef0c6c244c2b7059500b644a8829005a1a6434d88a3113a2814016869911461a5c45389f70912187455b4489805a1a6c44e848913ed2ade44a889b005a1a5c453869b113a1a6445183bf15121b924fbc02d0d36227434c88a3112a20a455b89f70b4d2ade016869911461a5c30e88a694670ccc509412d8afe0ee42ee85a4805b20a444a889b025a171455b88a1005a225c2e688a50ba6228c2bf8a3308962b1445485d911121c344488707054a229c30e86610c6e276420b86c90dc92b1631e89bd0b761bfc2a183d8946704b401688970b9a22942e988a30afe2adc45085c5113622544148a3311221c34454863d0cbe16ec30f83d9137a29c62a186fe946704b401688970b9a22942e988a30bb2222455b88a10b8a226c41482a50b72199c454861d14031c1c453402d956e228409685c5113622544148a0109a200b445387070e2622a4448844f0b7222941ee85cf0b8e222445182a5155a28cc333861f14e202640c68061016e0fd41de807e94e305ec1b183908b7318f433283ef93be0d8c113c5470e0900b60968ab71142280426885c511362254414802d159e0fbc56283dc805b04b455b88a11402171444d889513b22b4c454870d112200b4451861d0dca1a2436485a1076e105a016c44f112a226c4ec85c5105217542e38889114a29c415286650cce18fc3118417005a280c2b6402d913620a42a0855d0132018405b807f005e00b41fa85b9044d2b4e0968ab71142171444d88290d8a2b4c45185d50b8e2224452844f155a18f44e487010dfe058c04c4ad38d8a29be30e86e4940329bc0968ab71142171444d88951052113c5008ad311221c4c38688a711522b544ec85670ae2151c29f87a7082e188c32f4ad58c722b32569c5c51136225441482a513be22240bd85cf0ade15c4452854711521c1c45389d9158b185431b865e9403171444d88951052199433385fb140222941ee85c71146187c30e8417114e14f438387130ade22a44488a6782f606345334a6f825a2adc45085c5113622544148acf158a22942e785c71112228c22783f107f20edc0318061082e2b4c53782a50cce187445387071152190429f809902f615ba537c89b112a2244537871313b2229a569c65f0cca187415289cc958b2b3c0968ab71142171444d8895089e0fc41fc80291402197c3328427082e2b1445489bd15912b16056889b112a20a4383870d114e22444ec82a5158a0192500c89b112a20a431f863d11521c1c38688a7112227642b3857102ae2802567cab71142113c09685c5159e22942e785c71112228c30986670cbe0a9431c8ad1951e2242567c12d0b8a161431b85ba959b185432f4acb81ea0262564c53f0dfd2b1e06b889c958b062c2b84ac388d2122a560c29501312afe30985810b412ade55b8abd8e2e224255bcab715771c444534ab98d121c0255bcab70d8a2ae255bc12d156e2ae638588a8956f2adc31e88a50b8e274c4514ab78e02171444d882906c20d8c04c89df0cc2199430e84531146174c44b412d825a1a8c35286a9115222944468ab711421c5c3888891114e0d7c531c6c514c52ade09686a9111a1a9c44f86a5114a1a8c45485430c7a1bfc38286c506be273645389c58e262242096c89b112a1adc254812d11521c3438587071122228445389cd1572225c55d8865098212dc44e889f0a32119c29e848b138a0ed455b4abb9572225c22789cd0952226c44a8829031615c428c89d90a3a22743638615095a227c2a289df0cc618ec04c805f016e00ac03f83370dcd2ae64e684a91136225425e84b30992227444f88650a32119c29e818b091627142b8841d156f1b1c20b49cd8952273444e85190ad6159c0c5844f10ca132444b49cd8952130425e88651576225a096c6b70952226c44a812d113e12c425b84b3095a22844328897113a2adc4e68ab90a32229c38988911577113c0c5856e9573113c2b34ab78d1626f428b83b50915273635b812d113e12c445084ad113a12cc44b84b710ca12a44e649fb86661ba24e6c5470a7e226c44a8829089e) (ReplayFast.packedGroup 6 0x10d43a483d4938f222c189888e92b316942d18427078925560db821892a31ab416c4231855e076c11882d90ce60bfa4a6c6430b7525264ce85d5118125164a3897510a21c824a0c4550ae124f622a8666927725742618976926f00642638810923f1b5427d48ed91da271c43a48ed8966132443e48d380be114c05b48b58d462bac0fb87ea912b1b44184487380ae02da431c6d11475215e161830e825704ac2084853802a20a23dfc3610f7d1fc648687f09097003c4f448478d362752412c6b31759006642980189027217c4094811904a2042400c83310011ffe41d87fe9053212c4a047fd909e1ff23fdc85b0ff51fde41487f68fdb215c3f647eb90c61faa3f2c82b0fc91f4641787d08f9f21043e748458d922ca241ec03315ad206621e8ab0882f211c20b478d908a1e321cfc045073d0f7621e83dc87b310f41ec43db887a0f6a3e3c8470f8d0f5621a83d487a710d41e943d1886a0f421eac39707a90f4e1cb83d287a30e5c1e84417907a105a00bc017082d00360068416802b005420b401992920062409c955003120464398018900323b400c47ff923e00623fec94500311fee4a880188fef225400c47ed929a00623f5c95900311f9645a80188fa3234c00c47cf926e00623e3c93d00311e3649d80188823104400c439f873e00621d0c3a10031101e2038018873b0e7400c43a3874600623b3c78d0ecd1cee3c6873a810f1f3c04340058f9e001239cc7cf0e71119640084648ec720043b1479b90021e6a3d4c8130f511c6e409871a8f2f204c3cb473f90221cfa3c9c8110fd91d5640887548ee31e4c3b847738f261dca3a1c8190e85066640c81988f0b20643c247b78fa21f1a3d2c7d10f491e8e3fb87e48eb71fdc3d146878ffa1a1a3a3c7ff0d0d1d0e3fd86868bf31fac2fc44658f6e11920ccc75b0331021e3a380868e7f1cfc04347258e86021a002c72500092d4e21f8b5296db2edc5b64b4f96862d3a4f4c01513d12c7e01c8b1e95eb1a8457a4b258d422c924eac4ad13a92a261ce8a8893df172c4f74bad895e2eb2588c517162127661d189d897730af41724bb7853e2dba59ac5ed16692a0e0c58a82939724344e54b2988d22ca256bc39d15ad2ace2e38ab295d31a6c5744ab1873e2ac251ac69b14692aa61578aa89447018c5114a558d3229520f2c03b03c911961cc84648c6b10e431a453b886e14ea1d9c3950765015601b805480a700dc02943d5807a0f521e9c03d07a50f4601e83d0888b10cc22240ef807203ba3d3c4410f4d29de15c8a76878b0e741e24069807e01a2032c03f00c9019e01f806688af10ec22b41038082040a080c041020107f602181fc83f7010c0fd41ff808607fa2a7c43f0a9d11ce1d0847287870e741e143c7873a0f1a1e4c39d0791162e1d1858a8aa310fc2a843dd873e0f721ecc39f07b11926220864887b70e7c1ed406b807e01aa59bc27b166d047601f811c956f04dc55b4bb58aea16ca5d9c9170b9a24225d8c35f07212ebe1eb85ba975b116c07484928e8b1d14043471b8e3600125d5c05704452ea61d483e693c7077410a48219016278c2cb47898f261e223c1c8210f05291e0588a46974f1a242de4ba58bb21ada5d1c5431743113c2688566973f195438247f990421fe2148c2a1052202625cec23b06112e6e369830897330e9423c4b97968a10b4015807e972b12b4260887c972703fc1724b918d1a1c0a5c7c2e303da280a5c6c4ef09d61c0a5c5c42b085a097a5c4c68d05c52e1e3208662970b03e4252423d857a1b4c11e83089707107c215866297032d4c3828a81055211543314b7b8ba61ada5b6c31f16f62db25bfc3590e092df6303866296f71b441ac831f052e277c092830706160b0c59b870096f318f43304b77810e1cfc408875896eb02340458370937b190c3804907887e10ec2b747f1906e241c4de89108e8b1fc43a2430d8c7a2ae45624307861a1a341834aff8d462bfa5b9c4b9098221fa278c4ef09e20c2a5b8c6a70d5223da5afc6270cc52d3e5a78b5e87970e741e54b6f863a2db61ac838e9397241c4e5888e96d7178431e866496d3059c1c74b678c72185c33149bd89a226f25b2c559031a280c54086410e092a4e2a184d115261c0a5b1c0f309412cc60eb8b3096c308d417f4aab88b62aaa53ec2e505c603d453e4b5f8cca199c21585fb082d2d7627684eb093d2bae3518aea96b7109420f83f096930d741ad8098937b150c2b7841f08a226f45a44b59874a0fc25abc441087e23cc45d897f0e0a2d561a18ada96a7155c2a389df0cc52d4634586fe969f0e741cf83f0844f2a041134a41854629025a6c36b06da02625a5c0f9023d2d265408702968f1f044014b4580ba02da4e7c40b139d2d0e220843b0cc92d0622d8494967f07bc32385bc967b03842504b3b8afe2b1259cc6d1120e26f259bc60304852cd61538b3380c208aa598c34305b12cbe0708494965b038c0874a2b945611e2562c63d0b751ebe34583a10dd21b9c2768ac4823b02ac012811d00cd100e3d78402965715d42e58ad315f61642594c51109f52c9e34e867f0d061b743a98590964b116c25583a908fe29342c74b238a0a11f2590c67d08f92c7e07380e30e412c760eb82e695f30ea457c4aab8d3e1b74555847c942f07a450b4b1b81d21acc16d4b19879e16d240ec29d051e))) (q (q (ReplayFast.packedGroup 6 0x1e043d182dd0d0616d2675c543093e1294345846f0202057c3814cbb85de32ea24cc0e916361a1424c474187c61d02674c63d061a2b142e0858704fa07ea673c6850929182630481b113ad339635880e9079e2d02671c62715612fb62c78bed07c933862bf858303fd337e4ed84788f7b1e8c3de4cdd81c20b9a640c5331901336e28b8b3899b30d7c4ef865314a61c14346816114d9333e0a98157199d33360c081731692333266bc025006208a266ac45908f9334e1d2858e99a30cbc2814ccf97220b9255cc63d1572170a666c81d0715332e251849f02c202f40804a69838e29a265cccb90b4133261d285a0963b0ab458e4cc788b61242662c3e50b621f7c3cf4cc388ce122a648c595008e3242660c6810b6132fe3ef85b0997b199c32f82750c91083e107811299771a1433b89e8997300d41e24cb790da03444474ad795ae2332262c16d05ea13145764cb58c621bfa659c18105460e4a658c6c70dcd32be22d847d092232b64ed87c29827188c3764a4d8b1e293423c4bdf97be304c4474cab819a03745134bdf995a32ac48786a1122a0ae40e28bdf05951d36249874d0219285e15c8a16995b246434f890f1957036c4474ca98c3a1b9c54486890b41329e21285a8994b1edc3f3478f8f1e0e02640cc810dfd328e2bf85be994326dc5374a758bd229d264fc8e90d7a23fa64ec71b0f320f4264bc277192d326e64c8813173b0b0c5ce4c99858a049c1854c73963631cc4124c978346090a560c2a715812e3e5c78390992b071c15b83230595324e01880de99230e941f94c8f856a0b8a646c1530201322e0ee8adb0b6e32263d1877c990f122c642c033078d2b2e5a482e305ca07e45654c638c16318a3cbc2b505cd1cde230846313ad0f8e15882b30e3501561f18021098e12e402a83b30f2e1cda5dbc1b715a62cac3b48671176d320e07484b705be1dfc4f587b71006124c33786b696bf0a842268b5e98fb0bbc63e46458c8a1c02640c6310b6131fe14f8335071d31f602885d10d62077456789d505ba085c0da8289163d31ee14f832f072531e63078be898ef09fc0fd4c758b1e1a0423c429d865e0a72639c7b70efd31c646f83351141319e45280d918cd31be44680d910012bce06c87ce94bb03f42378a5c86972bcc2c7434986960d243924c6d8c3e184c5584c6b81961faa634c9a312d6266c22784d10ae1319e45280cb0ff531962bf89f898c715dc5f4429d871a0e4c14e8a8098c30cc444e4bc381b22f0a62fc26b04d2084a571c2af15c530be15780e7185d317634085b498b718e436686fe98b3032c06c878c98af1eac2bc871e98ab209c4498a1898a728fc4ed83b103722bd23bac2af15b50a363ba828c98a3028c089445d88ba11e2627c4c912bd31361af82e498970cc4197888a9893228406580d90031311e027810e988b2aa44734c4383a607440e28c418fa2032c4454ad985762002418cad9106130562bc8c1497e32fc46038a18987f25e44a58855143130f6236869498770ccc4fd86ed0c4618543648c0298030e4c600838c8f5b30ec38f80490f5930ee0d781d9042527a616c89e905b530e62a1856c986f160c2d34c358bce0f12619c0d9102530c64988331114d30be1a582da985b0ad41af82e29857260c00b800d002a204a429c96f10a52ca636486c710f200345944c298d8e1b245e4c61d1791309e1448218984b188c5e34c23889615b25e4c97b0c46005c0068bc898431a9c5574c1f889e15b260ec61d11c1306e30e88a298330a0c1c74c1786861c0260ac1b10b21304e06580d9144d05a6027816902252ca643c86c70d922ca2271c4e308fa14263918508803f084c00f82169823032c06c8810981f014410a4c0d8afa16d2605c33d067e222a604c3a107461a523e5c7a90e4711f420c847e8a131c8c3e58508980f0e641ca847e89c71174271847c980722ec6014c0581962222601c00d002e00543f24c0186ba277a5dfc1cf03862efa5ffc0e1068628325fec32f11c913fe22e84ff08f92fee1db85dd0b412fe62c882130ae6075c2de4853801a214a5fbc33f0dd11cf619f889c80db094c128806d046a1c6439e4bf587260e341ae881c978f24945e34bf38b8625fa51dc00d14752fc601c8037021d2fbe1f3859517db28fc3d04bdb86662f6a5f3c7710e622f9a5f5c60717d306dc2c84be7856a085c0eb82e701c2043a5f2c2e305ce057c5f1c0bd02052f864798017001a0054400474d8f821d325efc33f111d2f764ed847a97b70cfc4484503856a0b2a201c4ff0a06100a5ecc33f10c92f5e392879b07a52f5635881dd0b962f4e2ba85b497a3175c1d48af4956300345584bcf936e27ea5e6c3370a6f189437645358a6a14dc50c416b809e05ac0894bcb91b2188c5ddc00d17752f2600a87ec978f005c00a800d0ffd2b5e4868ad6978b0ae40e182ca977f032c4094ad7977e2b5a5e1c0cb10512f0625284a1008a11b4237801707412ea62eb8ba8977f1ba437686c70d9218b40064bbd8286032c0984bbb802a005c3e8468f87ae16ec347849e976f27ac56d4bad869a1ab415782ef155227a416c4b29802e00544084ad78dd21bb436386c90c5a2ac600b8015144d28ee00b80150fed214e00b885293d3076c4f44231869208c24f4c1d9163d1dde087877715510eae1d5847a93ab07640d782148e93) (ReplayFast.packedGroup 6 0x176c6324a038a52188c3754837830220da4e5c6370b0a2eba49ec2a50449242e31b85850b7920de0b980988cff15fc56e8c77175d16e65b582271569156e0be839289330d7c1c6838b199e1e9a1f7c5db1675089e31e86ff02c61c020cac7130e22244c383891b032a089c481890d106e0fbc4ef817b0a8e1c1424c863913950fbe1138607120620dc48683ee893324342258cf287df0e445338a030abe2e1a113c60712062f7c486883706860d7c1b18361150223a44ef8a0308aa24f435486630b8a18c431e86fd122e15bc25483ef0d6e200c4f587df0406089a1f7c90d106e0bc4113c29d115e23342f48cf484072b6c0ee86830b650656383891b0e26240c3888913121a20dc1f7890f032a245c31e849906860d7c1b183611502080c47489df1406026c22a85b9154e089c3318b6b0b8a178c48a8ce3121222bc46681b70ab627d466d86fe8ab71aa45ef8835120a242c2998543122212cc35b8803100a27ac3e08a3f136a16442cb80eb01da1a0c1d6872105b1126631e8bdf121a20dc38287010a8e14fc2a18b391622277c488844b10da1a9c2dc82270cc62dac25b85c50bc62454671890907b222bc4668ab905f601440db81d70d6e1dbc10a419587de243c383891b0e26240c3888913121a20dc2d58a83032a080c24c864114060e4415289df0caa22bc2a3856f05f61364436449984061c14101890d106e151c4ef83910316280c2af886d044e199417985ef11d20b560f68c8e84070d7c47482f3196d065641b890d0e22244c38989030e0e246c1f7890f0b5633944888a8312120f3c2598bb30d4a2f7c35b8803100a20344f587c1102e1e941018b8f0cfe14cc24884590cfa1b7427e81950886156c67783e4832b20dc48685ab19ca24442598bdf0d4a1adc40187df079e1f0424886810b6216d41358463092e201451f89eb106a241411389150b1e2acc1d681950e361d840f282d5093232da33fc3ef121e1c1c48d871312061c444898bdf121a20dc382834306be0d8454088e9140611544fa856f09fa136436e886d0cfe2c6a5c7c3ef121e2a0c10188af101a1e9440187df0f8220dc486871112261c4c4818707123616ac672891112120f3c2598bb30d4a2f7c31886410b622e3c50185730d0215d427e8491122a14cc2f4856d0886193466483e48407200c3ef87c1106e243438889130e26240c383891b0b5633944888909079e12cc5d986a5040618c42d885b70d02075c0ee8491092a23a429980e106be2e441754203906e243438889130e26240c383891b0b5633944888909079e12cc1018915044e11542258a8116721c02113c90d106e2a9c636865f044e198a636c90d18d92a9e29f850b0e0a33c42b64203840220343d28805147e200c3ef85ab17662424352871312062f7c2c68575156617bc63c85b5040623341f4829f08861992541c837121a1c44489871312061c1c48d83ef121e16ac67289110d4a2f7c26b844f154e2a0c2b3857110da151c29f8a03096e277c32086650cc617142f685e719c622bc48a88cd036e0bec5a9cab3164f270435b4aa78e22244c22783ef121e135c41b890d0e26240c383891b17be13f428b850b16ca2ce4558856f0c72151c5a989df0c26338c5a78915119a17142f68575115e06dc63c8b270fa627ac3808a5306862a9c4744ce58a86132c4b383db089e15bc5b2856687df1c1c48d871312061c44489890d106e0fbc15489df150205ec2a387050c7219544e54b8f900620143ef88170b6219ec36e43ef87de1c1c48d871312061c444898b8f0a8e243441b8cfb0cca190437e8ce499fb200c5744cfb921a20dc22a844b1502026459c8cf98c821c025c7c3ef0e0e246c38989030e22244c4868837171e11542258a8119e72ce43814b8f8e0e246c38989030e22244c48688370cca18e43208a031397272c2b647f1940e16da1f7c70712361c4c481871112262f7c48688370b8a089c1f789090bda113c5b585e7115e245c48a86a50aea2e3c1a1835f06c22a044748a0305e2077467989f50ade1fc425484db0d6e21b440180e913d60b7a679c70712361c4c481835f11d20bc4388891317be14fc2a186fd1222198c2568ce30d6e23344028a3f18f12e3e41b890d0e22244c38989030e0e246c11383ef1212179c48a844f16d6245c2ba86a50bda22bc2e28bdf171e14fc2a18911095a33cc3318ce3119a31e451f88050d6e0bec1c8818b10d9338e4868b6719c533ce41b890d044e1904672ca0307212e3e48688370e0a18e43208a031396307a113c2a913be194c11343ef8e22244c389890307de21b40c58cf2954f0bc456d43ef8e22244c38989030e0e246c4868837171e18f41f7870712361c4c481871112263394553888e99cb243441b8361140633ca5c7c71112261c4c481870712362e3c45782fb00a212f42e28bdf121a20dc48b8ae91006203c40289eb0f821cc43b8881719f223a467281dd1222085c2a1828314ce0d0c1b08a8115b6280c33f89f509fa1b72533c39114ce1c1267cc90d106e0d7c66c839102ce044a5c7c5c517be243441b85e9054a178c48a891715f228fc4028ae905e623a41af82b5171d33de0c2839299eb183c48a4cf3911e0cc41c94cf186c2280a390c1db03b21c82677c3a5091533b635880e9096a0f3c67684950d0a1a0416e8c890b6933b635887c90f8a)) (q (ReplayFast.packedGroup 6 0x31dc4ae4d5b812e103c1238245034e067412b82ca9ab31c1c4c34d5785f621e4067889a946324f451885ed023a31ea6aac1850a4215b2194c441087e1bfc4c342df8586070c19482ca85af0b7c33c82d69aa722f42ea898c9a971a0c33a82d89a8f097c12d8607035a16426a2c9c114a934fe3658a14993f03a469f4c6f8c5a186c00b49518dce10ac3744895869a2542384c359112905ce29089b70dd104a641988f3025206140c088f902e62a044808d450e1223fa295c68d19e505ce09488f3106605cc4ef838a88431b4467943058cca10843304135802a129a094cc9f18fe04d464f829f0a5620cc4798a4f00de050c18281290c4e185c5f04135993e0a7c41988f31aa631bc6a3838916ea056c04c81351a9609e412d4d53993e14ac0a1802b15b2352c1654c9f993e0aa41c94d518c2618e43314d458a5635126a7c3a9097a0d2a6a2c6ed1a92188c5f086c91a89327e1c988f31066351c480852b13be0e340ad8163028600ac03e842f084634942b68c9f11fd352630a86ec9a8f346c5c0817313bd2b6615c8ad88fe7021c3f94c3585f622b25c0c393071a0aa454048578d121c0a3ddc60f07521eea295c8571a9204ec41988f301b6351c47f8d4f16da30d420584150c02180c5c0852a986b09145868279071d2aae2d385a3084a30d242bcd49119604dc06c80db019e032c43588011a8e23fc55588570a3e1c4447c485790ae2f8264fc70911f12aae06c80cb10020ae427784ed0596068434a485791fe23d427e84150b12215c29588e9193e0c5c6a884c11a9e18e43028a710c0e2aac47b4d518d9a353e38389009a8f14542948d4690af1b4c42b4d4d8c26168a6a5c0cb038620026a4c13b18f51b5636a812906152e6e3008b9a98df002c0048c6e9a8f2f843638d4593f61b9c50185151a8718545f04d418c2a1b9a5b1c46f16c534fe02881108c8f17042dd86890b0e294c32381fa96ef187c3098c2a8f1f1a642ba8b2717d105be5bb816e8edb1db43c749558bae255269ec6270c2e30aa48fc129123d301e4db85110dc9138e60384e299070bcc6414d338da21b343678ab09a4310f422085c089c710dc27147ad85de1eb24f4c2ef13d11eee34f87ba8e8300dc3a04ccd872a34821a5c6a10695330619a8ccc936b1acc4da472180761c8265dc3991975080e358820299071acc6414c8b8d62322a29ac4370a69326e3578cc0950719c45414c798652326a39bc3990e6d315644c8c54942f004450b467f8bba19fa17ac69d18f105a617a8168909700244254cdb85de34ca57cc5c915f131de66d8a428f7315fc3dc4bfb8afe2fea404c61f101130862568c208e9300f43a44bcb8c4a2f2a45ac8b515fd272e2f089ca94f3187453c4bc381b62f0a608c0cf182130763128c1c929b16144a64bbb91b22eea558c90d156120663698c7687bb011440c43db808a0f7200ac04507b500364c3800d0029068e0d181fc9a770ccc6544741809e01243a0474796361e043a347bd8aea1a8422d83cf09560ea42da87bd08fd2c0e255845b0d4215d42e483a9160534e605780649a6f182c31a4d358c361b9a3a9c7530db934ce0ee85d119d900564c38017002a1faa698c0cb147a03643f54d2f8aea17242c8435586aa0c3c0ce824299831f043ef8cc10929328e0f88ca29a5b0a8c3ab4bab85462eaa695c3a908fd34a61a982bd05c5334e3038cd29947177c6514a458c321b9a013ca4503da0a4c694802704490f6602283d89a5302340338a449a4f2d245c980989a4b0ce429486ec99af1a4c24f40578546015c11640258016009466b8033045a1694138857f03fd2f4e2e48bd2942f004c50b4d2388de03f42534b198b9215d458c42cf859e16d2690c3a7075a275a68fc2e702be0b8a68ec66719ca1992684c8a301b23422119c0dd0fed066615785750d62078411981b30b6a06643f04687892a1edc34345f9846a17e268dc39307160d8441b4be388e61a520b0c16117c51f5e020804305d11eee36e881b0f761f5c63a449b958a18f41ec849b0dfd13ee28784fa95f31a8457c4d198082010c1734d1783da0dac1714d158d5e19ec33e85b5194a1252689c225004e08aa62ecc5d092905660f882e68187030c0ac4d11839a08b2687c4270ccd34365e1889c947b0ae451e4d0b83823122684c7ed0196228a683c6cb056e0c9c1854d05914e217c06580d9142e204a681c48b019a0e72680c331114133fe3ff80cb112133ee1a9838a99eb0d7c171839103da20da679c36119f133c6220843f0dfd33be19888a899cb17ec3244ce381b6224266dc405087610f401483f08eaf018411647458e8a1d5c50c81230d820c02544c61d15121b9c34485a682b305640814ccf8a7e1b3c381406980d2047a664c025023d00a601483ca996f0afc1cf4b01844a02b41144a3b85822c0244dc89b1475321e23384cb0a32321a63bc6cb0daa30aa632c27904fa06aa62bc095012e0dc261ec6cf18792d4621e843f08822d442534bb3838a28e25c8c4110ffa0e7c02089e0971f105c00a801707420e7c3fe8543094e127c2698100970f0d7c1c54a838cf21a0c54186b6967715dc62b4b3985460a4c5a48099162303d417444cf81f2133c5074ab984262ad63b786b6954f18e45294a638d8a089c53189df06c216e2541c9c10b21191e32383610e0129e62ed8a7894cf) (ReplayFast.packedGroup 6 0x143af81bc887b0f3c248440f81b2226a206c047042d0d561aa830a880b13f442343a7855e0b62194cafb04290256065889a811f02540478405081a103c34b872f1305023e04a869713061a6c4b7808f081a103c2028329074e1baa21dc1cb14e90ca604a8697130626dc194870d12490e9e293889a8653025434b89830d3625bc047833306521bb44c3851914850e1e34584a684ab03c41734095888210ec047865f012a09544c189f11ac5096e19386e684ab1c4c04a424383ba0b5a04ac08f08761104492809511760a943314095924a023c206840f087610fc20284411462025412a89770cc6090c47986a90b8a10fc2028441074e10f438389870e0a34cc1a18387055e241c16c84a913d6096a21ec689087a11040eb81dd17e50e9e6788d5884b7200c12d4255924a1c444c18255065310ec04784410cc610fc38283831425095e1578894812b249404a825712ed096e19486b684af095c388898284af27c412ac70b130d025621d840d081e10fc20280950487133c4c140978666324c2814095812e3562047c607012a0804121808f0b8a095c310861d0bb623644c18713124a0954178848911e50956194843b087e1c1c3888489130e25dc5bf8255121a1de44f586bd062e205c40186dd0d6e13f4254856684af023c121809512f6095c49283a711b206dc12d43a784ae249420686250e2634f2194c43d087e110435186a50d521a9c4c3897f11e625cc3828cf116a21a2417085c284b725ec2078405049218bc12d871712ed096e1d3828705ee1714303843b087e096c43c832912ba20844b7851909b2159a194c43b087e136c2b386df0651096e1d385c504b625bc260878f104225fc2f0895c874f1a8c4f8898684b710ec21f85190ace12a426b84cb12ba25cc02886a7156a255212bc97b011e171412180950c0e1034207843b087e101412d8bcb0f8e025c4c3825712fe178451883a7099f355444d43a7836e2574351882112de24e4421843d088225dc49d86b71006203c40287c10ee228fc6318be90b2e15cc34083a70b86075c1098215050a0a2402883e10a6a21e424884cf12e528c6206840f080a355a12bc097130e15d451886a3087610fc3c7870b095225dc2b382570a32357a3e3c97b036e171447982f10d5227c44c38a430f8e25742f0897f03ba2acc4f7878f0fa61f7437884a913d61dc412b82d7042a042c43c47c78d520bc44bd840507be20844b78c870f8e25cc3a884b3101a1ada410c4bd0752208435b4a438e1625da3e3c5190f8d096e04785c50486025421e8983091223cc17886a904b61adc38387110952261c4bb825710f212dc675897284b702544c1848911e61aa4178843d087e110440189eb04b61c1c4c38b7f0e0a24341a18cf1055e0b6434481d70b851f1e21d843f0ace15b426584d90952059c4b98c9f10f1096e40189eb11e60bc41008d5904ab23cc5bf8b57055e243204bc43f0882096a047c243012a0954047897b0baa181c207843b080a11043328283053e236431781b70f8e25fc2ba86a515661f7451f8771100a28c435b82190952025c0238a43127528c62ea840d080a0bec43c80d7019e25bc51889770a5a29463858bce9463095c26d84d312ba2c944b947c792f61754100843d0882191c690898703ae1a8c3858977012e2ae417d887904ae136426d84d30b7625bc4ae89730ae62c9204bc43b087e12a463b85190acd023e04a8201012e023c21d8441124a1c4c33289830c4a0aaa12ac243012a18744c18d6104aa080421e843b087e1104383898707de2dfc4bf86650e0a24342e7838706be23cc17882af16ae1c444f589771006295c48342578316241a0d3c575079e296c57c40959176025420686251a7a069c3898925038e28c20d3c095081a189469e88bb034e095a244c43f08821c4c3838925130e096e1af870484af0a6c12b87130e0e24944c3832f170d095e14d84410876199410f85e3012e023c0ff800b0e2624941978c7b04b604e45284095812a22ea12ac43d0d461a944c383ef12fd090e206840f0d2e1a645e48982812b12240d38607081e10ec2028441012a249415282570cca25ec31785c50bc617b410f897f04860ccc165868d04a9025624481a7081a103c04a897b17921c4c5bb4095881e10142c6862f15e20dcc206840f080a087c121809511e60ad43e34af1881a103c2028b4304361f1c21e809708821a4415a82b90b7607fa3e3c72f059512262448983081e10143178d610b2317a40e5893c8913069c206840f1792090c2448591012a23ca2c8c7c70b2127c63628cf08b230ad451e82cb05ce00c42c84095924a025c04a843f08820b341b78d648f8f1014206840f0e5f0cfc44d4489891225fc303843b0882288415285c50bda0ccc12a868d0d8a28f44f882cb18ae07241738591817a1f1a12ac95d0aea1ba427e89f104aa0ad46788c5684ab1a6451e82cb035a07242c887c70fb6031c066872f10f225bc2648af084870c9c36582b7061e025455b86e8834f025c20782550c4a091412181a7033a356a6b2c7051ac71c344c343298e1a0ca26adc327059512262f18d2084ab025c20784051306356c12a82430c5e12246b0c7131249357e4b784c110f1122618d8bb284af17a41528b4284ab095c12a84891ab52dfe21f844116fd357615980e305b931de4b784a9097a)))) (q (q (q (ReplayFast.packedGroup 6 0x4a25b9c55316e52fd628c8bf48a4b16342924ddd866628f2244c6cb091134f63128d3c96ef18745bb4ad9856a2b626edc05d044535e606782bd0d960c9c6838309018e1f5c6ad80d3033a104409780f5177134ae02080ff013131be1f182da8a1319f4284409d883e14c201bc03701392cbe637888495e72bcc44b41a38c4a068a58ecd7911051d66303865e8eab0f3c3e08b2f1639048e09187550eb112ae2558d2a8c5318a45dd4acb812a103c5654dd98d960c9c6e986e90dce25442868615012a103c06f4d8d812a1f3a531c8d514c636326ebc6c70d92226a6eac50d1135374e2908a8c95e7032c5794baf975e25a25c5cb8b114d374602882169b9f17b44bd875703da08923abc5ed12f61d5c04c4dcd87b60fd26e5c1e904492f4e1d485750f0a28fc17f8af9049a165258ec7df0aea2f4c58e87f89ac71a242c38d629b9307044094dc7819e228a6e2c397073616c26e1c45b095610f26e0ca0b1ab6030401883a08f7b17243de4dbf81a6204a6dec88903921fda6c5c1cb1b1536ee2ba85cb17d136e622d84ad08f90c8e191832511152a7e0e28a9e9b6f0be44424d5b856e356a017c02f0789316662c8898977f0cec5df82ca986711bc07e84a09717032c6194b2180a2176410c442d971610b45c1827b84f627f2284c5091641347e68f897b04452b5e37486cb15ad36d615a8a68964319ac5904bdd97ba20125accb5908f11ed6432833f147a304239dc73b0f6936ce2948515178d2a363658a8c9b330124089432d8d960cb46cc4d6194de358453c4cd58d2a13f466a4db18a521454678441b8a5218b437544198832106c2c94b73898e2dcc43d4daf801a14544544dad8f4a0fa26d5c79907a51a1e19f88a0859f0f3c2e485750e861a1c3f082ce9b53174c2f84c85990a330a6d3c0d3018e204a6d2c0cf1115368e06980cf0fed2c5e2e38b169aef1cf42cbca3d1aed164e2c9866d0b2d36761848d9d061d233647283151199368628883be9b3f0d0429b4d9d82b604ba6cdc0f70949366637489510dce14546cbc61510a536560ee8bb49b27077412b47e5818e034c3f24b3d855a1a4c59e82da9b2307140e987fa97eb14445fa4d65856e35926c7c03900760b5a400c1c5100106f60de83d294170adc5054d8d8c36025420787ce9b17074c0e287e49003074c4004d4595d20ea46a24d8987ce361e3ad880a9b0b1a6c34c898c9b072abc24b83cf12bd34ae22d86a11a55360622983f8845f08bc0d544f989f211ca6bfc5750b960bd26bec3b90bce0fc25e7c693179e2bda3b0c71b0ec207926bdc1c1039220a26bcc0cf114935de06380d3105135d606380d30ff935ce34b8699134d35c606788909adf033c4504d6d819e2272563c0cf158d31be06788a68657033c44f42778c2a31ba0d1c6cb065505be13b81a2813b02740b74d6b8a5200326b4c3cf112d31de01c803d092d00fe01f8c769acf034c3fb4d658d96031c6b1c0d318112f5e21a8bd69ac3109453c861d078a00d43dc405387ce02840294d279a4e1c0a6afc52319e1356601985a499e3103c00b8cf09aaf1c4c38b89a09aab1b343678016973313f45cc4d3f83e20ba269dc45316d529b607a8a6c949f07c452749bd8d9a26f2693c54d0131348615486669a37061c0bb80988887110c1f54cf58d9e152437f4cf1812a204266cc40f012a005c3f6432b86561b9a521c40f1485330632f80b5816a198265bc09912762e4a654cd191276241a64fc3430c6214cc3824c879a3224ec17182e503f203d404c4c7780be0262637c515001921e637489510dce22a443c88e6974f18f45d34c4f8982313a5d3c5e3174d0f762e183dd0b792e9e5d38a7098af190c2c285c289331b1424c4c258a2a14a45f04c018d2207c42df8d13179d2fd62918b808a2711d4267851297e711bc34a4bcf858232da5e0c4d10add2d5e28e8b56971f103c04a80170ff92e0604a840f002e00621e0c5d90baa25921dfc3c1077e2dfe20b8b6d812a005c1ce4b65812a005c20787fa96af18a45324b51877229e25a6c5830d29191e1eb863d0bc2191a5a4c2a908a62d3a5a1c63d14e12ce62278b258c7a178432f4af18bc22b12565c0170f9d2b0630a8c2494a7190404c44998932294a50ac9b714292ad64c5852111392a664d1852111512a26374861b0a2a214a540c14d022129f60cd81fa80db13840364a758c7a16f2520c6cd18551b7e23386de811f023c5204a6b811e34ea531c08f18dd296e0478d1a94af023c5c04a4f811e2ce2523c08f1511290e0478b8e9463023c69349f1811e33d24efc08f198116e604785b893b3023c66c4837811e20da4ddc08f14c5261e0478bf4853b023c14e4983811e32a24bfc08f159525ee0478ac092ef023c600481d811e20724b9c08f1781005e047801692df023c5a4495d811e291a49dc08f169924e60478a98924b023c540491f811e2d92486c08f16d9241e0478a7c8523023c14847af811e1eba479c08f13bd236604789d89177023c52747bf811e1efa04cc08f0131225604789ba90f3145430d800c908723fc35989988f8f0cb469f475f8066122a397c48b14d63212393c0af016a08aa36fc4cd136114d6287846d123d149660e862111c9144e4c888a70a4a144c61544cf8a4e1444291889a89130c84373444185e62c6a21fc0e105d106f6393879c800b) (ReplayFast.packedGroup 6 0x1adc4078e0b0f220e0434d86a709821adc407885f1276116c175810717cd1b062ec85cf0baa25a44d589a7167218f45648b7680d711541008283050e239406c806f16ce02dc615806b0a1e14fc60f4071856a2a74038453b9aae217c2a1804106d624ec44a8a9313ea143c29d8c2a8d0f231c06587f5059517de15a8d188b5b10245de453b8d9a308a1bcc1610e1a0de4246845b095e1c4c4c0895311fe210c34d80e91aae1c5c29d8919055e142622087790efe27ac4ed87b710062d0435b85ad0e8e1b0436185088b5b17141e685730b5a2b144d5453b8d36123442188a710be116c54882b70a760d9c49c88951c160bae22a85330a7e1bf424987c110061adc2e289c905d6197a29dc2b706121a1c16544e98f0a276c18082ff09d2052c2fb853b0f961f32705c9f50a1e308a1bcc37905fa05841b9871310be229c47f899909821a6c35482af1aae150c02084fb0d721b3c36686f91856147c5ff844b1a0e2e840b3889512ba1994313861f12d209f42e288e5134e1adc3b68805118e2f4c5d389aa89f701042a1885f0dfe0a0431c836f112a056c5ff84fb1855010654b8ccf00822902683cbff0896257433144fb88da13ea1bcc3790da2065464c437986f22ebe0ca891886f30de41b383690e26355c42f88a7133229c449c8543175d308e37f86391b2a2ffe28f8c22975f22544fa850f1526290e31c8a4286f30de4389899896170cfc373487986220c4c43c41618e1a058458581610e1a1c4c4d789c183fa22a23a6c69b0ba61adc4e08d4e8c07188c44d4379952e355a0b0c2f902c106a62e285c70ba62ebc4d5416182c206a430183430e1a1a9c4db84af08b61c0c2998bff06f21d32612c9510dce17ec6ca46039a0e1c344db83430e061c043018c25068a385a612c70d136e3092683c70d03fa26dc1a187030e02180c4468345111d180e15b8d07064e0c2427b89510c06365620b8d94984b30944464c95867a18aa612c33f17ee1b9c2fd8c2498f30c9c6fe41fd867e05ca0d4c1610e26229c0fe8713035212bc1a18d57153b1b343678c2b0d4e1a6c42f844b192a14cc37b8547141a038455787c110061adc2e283050cbe25ec175cb77118e17544d341fd8e26229c38981a9056a12bc1a181051aae01c6353869b10be123423a8a53011a022c0c184550e061c0466785330c7218f461589ab0a3e01c44a084df153a231c2e786b710061f0461080e103fa0baa343c19d171506a638988ff0e260d1448c82b7193212341a18475114e0c940d480d918f1058670583450686385434388f7020a1c344db8a0d02c21c0a343ce1506861c344db8a970e2e1a1c7094d95812a3652709ca971c25385638989991c2a1c4c36786cd18560d0c70c8d569c37229c28f89a09c3301044534e158e2e1c4c4cc8343152e2682705c3430e26382c64c899912220c9c15b8de112a21b9c2788615171d382e1a187131c16326470a8e178e2e244a70ac71306861c5c4d083271c271c0c38089510a9218e45c04e0b99322a5c4cc8911064e25443738de10c2a14345c74c998d8a1b4448c4473886e2f8a09ac97108e501062a18705192a18f40208134992b112c28f87050ada190444a4a93912a147c4fa41358a861a2c549813497c710d4663897094a71c0c380854714a507f60fe8013034a2f8a54ec97b15392ef628f80711779286e27b8a1a98d70b7c4a1c0d918d51b5606c8db90ff911ce4a1884d143106a636886d519321c041848473166e06a434a43238646325451e8c41988203644454b43915222844528b43113d37f636586e70dd225446e98e0a967718743734a9d80c202da466c615113518263698dfc88bb117459d85950c12163a214c8cd06322a72017c429005d32e665c85a29c231b242868a6e8b530edc2d44e0f818e28f40678dbd911e36f46ad4e0d8a1a2d3a22ec50108b936d66da86ec9c1718546ea4e098bda1992703c00f000e2042702c2b515dd32fe65f880283c70b6416d81e303c22c7a5bfc75f09160ed45bf4e0387720fdc1f880af01ba0192700c33b11391db6028876c9bff03640658a3d105137f6300830e9bf713bc36388530a5222723b6c3130ed937b66f688bc9bf30abc58d4537867a14da3d8c89f111a336c452476d850e1db44aa45a98c3e16a239fc73f0f6211126fbcdf1132137d630f85a099cf03a46734df381b6222a673c9eb0f82339a6f8c0db114d339e6738b1a9bdf1d7c6814233819a08ca6f6c0db111137ae06d88a49bd3036c4504de7875a0f9a6f2c90f1bc7227416f8bc29a9b16046a64dc9806a0e726a1c6231a8536d63118b289b53035c4c84c978b9a171c4b247f58392372201ec03d007616d23b3c7670fe91836306858e8faf0b941658a3d0fae03f40188c0889f31b2c19382b70612341c27c82cb147a1f5c01880bf082513e66da8c9705d1031606284f89b2b103c00b8c089ab335644ac43af875e11ea68fc0cf00592f4e3508bd28f1f174c3c745cb8d4a172a0d3c6af034d19ae3588d948a1319ac2844bd38b922f4a167c6af059d1d1e35987469043346468f478f8d3220822e5c5cb0f1d360e3578d8296770e6c59d41a78b92069a012c1cd00491f1e34c8da8865b1f1c1964d958b9636523dec6af0f79106e1a0841a9b731a6c6dc4dc38d5e370a5ebc03d17ad2c663578b189bc31b143744ddf8662)) (q (ReplayFast.packedGroup 6 0x2292441c883125d2a5e1b28d7895270afc0f48ddb1951220e45280db019e263c020888295130b2c15c8c6695032a040678882950324bc02080db131d06f6309861f081d0396249849101ca06f24e4c2f30d4a17341e789c894c328fc40b8ae089ef1c44498422980c6179411441cd89ee298202bc1cd00ad29ce2f18c01161103ce23780f30945298e1af8e048ea71a743a98d7e94a70e4c1c58187117501a666480688fe71fcc3a9c60f0ea527b623184610e6e33343064645963227b469740ef85ba0b640a680ee8777002c0e28aaa822b045405e8c8c876b0eec1da8b6c8c031b3432245898b1218040d54a43882e005c2078095073a0e842454a418d7a1fe20edc0e908b6200c3e08495104a203c39889eb05ba2c6c0ee81db02a2311c5eb4a07947e276c5e84a03815a0fd24ffc5d11ba127f644886151b6527d6056808d08a634724e4c0e90f8207f464d8c9f092d271e05f830a9383114c33246d38da61a52122c245035508be15787890f020b6417f81d7045d25062888d5e91b31b3c564489585c62cd449d43039ae221ba13cc30304f2090243cc4c70d6d210e2648b7a8ff71c1c49847ab8d961ba220ac409082a18ba29cc4ad08b61fec29c87ab13ae1e6c07583d309291fee256845b1842124407581bc8feb146424547f38bae0bd23ebc5e315891f3649688cf036e22c23e5c3450ee91db60e9876c8eff2bec2c9476d838a0e82214c4291262233c18b89028ea31fec2e387ec8df304b40e281d3073d16b60a981028a7714ec45882fb10dd14ee17c82f710cd14d60e585e90459067e0cd819f05c513ee2f38d8089f31a9c1e785cd0b69051e0a38a80883712cc35286990d0e2c621bec4390fe618d21a0c2df0e2637c218ac39707321252187c2af068a110216fc0410e262642150c61f0ccd09de44e834108362a24373416181d2227a062c3bf1be901b634885811b29010603680410e1a031448d8315135e26dc43c40c580da1c34454870d00da010418880c5136e280c5fb82770dcd0316036870d008226bc18c86c280db0be40208161018a271c386806d136e0c4451b41a193fa01bc04c4173855e1102061c2bd06161f5c06184f882c30584062853a82c301b402083111bf90316386806d136e010418881730a6901b6020806d0d1a1b442148713177e229a036c06d0e26229a036c0410622031421481610e26217c6ab806d0116060c15084550b5a2d9c615853f13fd05860b08d56833b1adc4f9844082c3031402083730e26246447f82af098205841be84fb133203a437c8440820f147c2878416818b355c16f80410ea20adc188847501b2032c6048107059606740d080c5061d041e0208751152e0d9408342df85be1c4c5c540c5818a1a523a8c00f000e004442f83190fa1078630a8bca800b0784002410792720d9c2a18a93020d1d1e236854909411be63bf87510219010638680410e2626bc38b89c113450e6e34d85d30d6e20144ed8a3f07351b0e63588e68d8313d42a84687940e1ada2fbc8d50c5a298a2a5c45315c901b649d8a5280830be403680410a771c5c450404180da010419f870d136e14d65fb85150e1a26dc4a886e70e2e142630a8b8089d318545e441fd8d66339a0b4c15506dd01b6274870d008207f40168805101e1dcc39882b5147e276c34d84c10e1a07f444c8893136e11d408285090736225c29a8dd91112223c0b485d518a614ec44f845b1b721c8c27e86e914ca302c30386150c4606dc143806d113514ee2a18ba318b614746ea4535889e0ad42f685f715aa14d444f8db9146a13f41d28a650c46226c667836d127625ec69d80611b9914d62f6844f155a32dc2688ba3054e3832284cc1b11461b9446c8cd489d31c3402081fd111a00b44028a3f13b6200c3ef84c10aa626dc08284e9113e2d0c2a18a7118b618c429a8509114514d65ab8e111135142644686a9073615d42e388970b6213441e68cea89d31c340fe802d100627ac0b0844118f20abc447439b8ba60ea46a78a7308f50de603083f486d3152c38142eb889e150c5e041078a8612343688535152e29c41b48a4280d71acc34f806a80e30d94171406b8d7a12bc22d80e9055e0b6c63987470ef210dc1cd84e8808301ac0208713114e0cec47283791aae0ad429d89990d4e116c143869b0982217c0b08475020a01c41b5893b0d86225422a851f17fe250437d86fd05d6137c36081a90d6e269c40781b70f221dc41c0810704310de603580410e26231c15a8105114e0de42468d0486f3217c68b8999196e355c42f88950a8627d45ff8e0b0a1e29020d4c61f0bce197a020c1610e26229c47f83250676130434d86a9123223941578d570352231c020899908b603a458d877f13d61edc40184950d6e0f342e285cf19d226aa020c91910be0dcc27d80410a861b3c36686f91856341c28f8bff16ee2e840b389a70eda25a20d4c98111fe254c48c87171aae0abc354869b0982229c0b083730352266422d80e90a1106a647f8919055e1aa434d885f09f601042a186890d721b3c36686f91856341c28f8bff16ee2e8444a89a712d209f40d48ba70d6e26ac5e9880480d70de438988a71aae0ad4343853b1332130442f810500e20db41b58365127622542d6806b0d871b0c3678a408d87217c1b5889512760ad429d89990d4e1a6c26081610d82) (ReplayFast.packedGroup 6 0x1e9a479c00711e522ee00388ba8b7f001c2df4099800e02624e5c27103f526f62598ae693770bc40db878e935b2f3c07c8cc893571a6c26086b68e831ac42e7869b0d6e200c3ef81dd1572085414287410e4a0b740ed879b163e149e1e88c0c86730ce42938a8518521bb2094c8eb02522232068c4cd093d010e02180d0934b001c56c8c0891b323643fb4937864e1eaa46cc8110082036c41443798bda114c1bc481f8b7a07c41ed46f586660e4a35fc0070d7e0d3415783a107460e7c4f5881f04ae2aa456d8b1b03ae038422087fd094e18c429986f48feb001c408839d074212a426089370fea20a242dc64106c21c12068c7f701a220420adc8d902b516ae2d5885a8a9716ac2a540c38b56030a4cfc5ab13e91f5e3eb815a845308a40ad498f94e6056a37cc6f902b525fe53a815a8f6316ac3d8468f8d1e056a4becd6302b505660ac815a929f2c240ad494d9946056a497cd6102b5247e527815a922f321c0ad490b9412056a47ecb5102b5238e69d815a914b16ac57548639a7e056a42fc9bd02b5213e592815a90972ce40ad484198ae056a41dcaf102b5191e323815a87bb0f740ad449b8936056a417ca6702b520ae2d58cbc8b7316e40ad47bf99d2056a186c30d02b519fe33f815a8f73272c0ad47879216056a3bdc7b902b51d4653c815a844f089c0ad46d59376056a1f7c3ef02b519264bf815a8c8729740ad463f97f6056a31ecb7902b518de5fc815a8beb25340ad45ef967e056a2f2cb6b02b5178e2d5884a8bc32b140ad412d825a056a2efc5f502b5177656e815a83eb07d40ad41f983f2056a0f7c1ef02b507ae0f5815a83ef07dc0ad43d787ae056a2edc63f02b5170e321815a8b8318dc0ad45878b0e056a0f8c1f102b516fe2d587be8b7b178c0ad45bb8bbe056a2c5c5e502b516162d585ee8aff17740ad44818bc2056a0ffc5ab03fd11062e1815a885f17040ad44178b7a056a1edc5bf02b50c1e2dd815a858718f40ad41318b56162a090c58502b5041e2bf815a812316ac1ed40898b56192200ac5ab002901ae240815a808b176c0ad404380820c1a00cc3590da21c02008c2b70636218a007c3430ee9001e003800f00221fdc0088007001e010c00c871710761c2c3f5871110be0ce44db8bf7008a185450940458a2a14a420b404385861aa402280430022001c007806b020e148428d885f10521a5c38387eb019e1b3462b86391c0e056c53882f30982213c0448841089e024435b85c50ea2024e309865e812301ac00381070a42217c008800f0e0e1fac28d88290d9a18e453884fd100a276c36a408989820bcc4e48cfc80d701ac471883b11fa024c14f839280d723f404980910112001c0078917024204c40358143081601f2090c91f10be0044003800f0e0e1fac389883b105e245c51383170d7a23f40498089081214fc03e856d1722050c090842f06862e7c1c7442f85860abc18087870ef61104452406b923e217c0088007001e1c1c3f58713107620bc48b8a27062e0b0c47e80930aa6024420b813108962ffc0a18c39085e213c49783430dfa198c152806b105524be049891f10be1c4c41d88fd0719247e47e86ed1a92188c20b86c917ed245e48b8a8d10bd245e47e80930022001c00787130e0e20ec3f58359071923f619f885f0e260cc441d4093812602440448011000e003c0bf81851c0e1ffc020870d0e2628a442f833f1429238e3898d9f10bd236631e88d8918b0a942f48666914b004460848839572027c10a483380a2278a132c05105e62c84567826504290c2619887f6860f2f0c3fb42c39066001c56c8d1880d72f0c60882ef00d5004e36887010e06004c59b8309060e0b1450d401380260b0c50d830a90b70a04324474980c603e43a48a4b1a35216619b8d348237346c08d8a4a8e9313545a54743863e1c240c0883711762b22384c38d07260aa445d4609924a349a2a5c453011a17b43328ce50a9515e61528bb1140a346c2958ca880b301646884577866e291a282c5e71549056e452815b150111fe15b870888f71a642ea887882b724bc0ad43578416043a175c2eb123e2e8a0adc15b13490996132874882b70d5c0ad847b14a226aa1abc47b13560d5c36486c716ca14a4452435788f626ac373861506ad0dc6340847c86af11ec4d5895116ca1454452416f856e356c1ab8ab70c120d520adc47b133e22944d5816f110606146e98521072627ec37682730d921b1c362837116ca056c217814288f7263c452847b0baa23141528cf715a911ee4528b1d0982220c47e82f30d321aa40b786b7100a276c51f847b0a0a267c0c2847f08ee0d2c3078c7b11c511fe28085070d320bcc26086a90d6e20144ed880313d62b941a1897d129e216442d874305b615e42bb80e313ae0ec423f485b855e245c1ac8a9c88f7220c47e8b1d114a05bc34c82f309821aa435b880513b6216c23e847b07622bec4628707135a32cc4924afb900627ac1a1897d10b632ec04d892515392b9635e86bb122e0d644d64ae1856e2c1256ac711133d05be1c6885b07160a5c0b74ac9852e0e2a544c699108526964d288a51512032c6c8416f906e2292061c2b51af21b2c18480c302de0b8a555c393071a0d740474a9d8e0e26b24c7cdeb131d220e4418a9d056a0b2c42d88a518ce067c4b7818112ed2a76441892f8662))) (q (q (ReplayFast.packedGroup 6 0x29f628e8c1294cf1ba44a88a618a1a2522509c33313f615c42b584f50d8e2c1c4a449ed8a321ba24e4c877137b035c4b649a38ace15c40ab818d133b026447985db0cc91a7626d818b0ae1117634e845c932b1a744f641db85de076a3aac6af0ea91afe35686be83c71ac40f14851808a29f225ac4b513911fce34e87f290671abc42847618ba220ca01dc03b0ec1102634e8a60818b1024062401386b2004a4c5c4d7155510f6357843c8b931abc4de441b8b92106a4a3c2011c1d08c60aa82308547061c15141a9889206a22b7c4d7128d154e28c8ab489bb154c26e41918aa60642297c5530a5d14b62a9852c88af154c22b454f8aa6153a0f3c56f03cd15a62b481e68adb15b40f3456b8ad6079a2b3c56703cd15c62b881e6831306240f3418d831a079a0bac17503cd05e60bc81e682f705ec0f3453d8a7a079a287c50f03cd143628681e68a17142c0f345638ac6079a0c5c18b03cd15762ae81e68997132c0f344d389a6079a268c4d103cd136e26d81e68ac315840f345658aca079a22ac45503cd157e2af81e688a311440f3444f889e079a2acc55903cd155e2ab81e68a8b15140f345478a8e079a2a0c54103cd14fe29f81e68a87150c0f3444b8896079a28bc51703cd147e28f81e68a3b14740f34447888e079a28dc51b03cd05fe0bf81e68307060c0f345218a42079a2aac55503cd136626c81e68a3314640f34185830a079a26bc4d703cd212e2158ca682b71b540f3870d130a212c0ad861512eb188c4a449638b822b324a4c017012a103c3c646d58e2e248c38586d51309251e34586c70d922aaa4a2c3d707b521fe43f887692571764264805107d2361c35b49138b6e322416e490d887210d421985750b920ea466248f98aea17241a748df8f821f7c24888c18d020d3a450c34f194a124243fc04112d921461b48b4713790bae25c8ae9095a079c4ad82eb12e1191e38389808a1313245734369896610f21a7c435087216c2098c1311879079e6f48d6f03ce2ce44d141e7931621fc0f38249008224ac638829f14262282160c29f166d046650a81ed0232292a035ca6700d5095636783688463054c5dc41f787ae332a0f5c2c104a9079e6b7887f03ce2adc49541e78a1207ac0f382b505c60d7c1a741e783d6079c28486d90e0e268c1618afb04620a942de8787159107ae0f3850903ee1c1c4d181eb0463079c32341f783ce07dc62441eb83d631220f3c23103ce342c6808231054a088c49e85ed0f5b04741c941e79a0208c44508c491672079c4d1883714111d060eb893c8463230446f85090d4a35bc43f8de9131613042e7869705f61adc4028a3f1afe26746808c49038a140c47c8231069f1c1c4d14231869e1aa46b7887f1bd2262c26082fb0a121a5c2e786b7101e1dc439888030f0627ac0ee88df12ea251c4288b250026244c18b82af15c60b74071842105060a241c781671b3225140d782310e8110863d68217009e1c92009c421121a004a1a7c6a91ade21fc6f4898b09820bec28486970b9e1adc40187df13d6077461780e71226090c38e834f0c6200644d1464791f21aa46b7887f11820bec6f4898b0982142434b88df163626744a4860f036e2a0c4dd86b712c6076c323899483d707040f585bd12792ce6383850894830abc5204b3794120e2c0c38924966b0c6c5274b1b808a2c6a592c34306b22b6c1578912963b215c42d8705142a26fc1c84b1b820e0b0c2f08a7d0c262c6c30f8b8119ea0f6258dc10710122e043678b1399e6089c47985b894fb2bec083863d0b4609c453e490d906e2432584c58307452bee022810712fd2b961618700959318f4182862e84630bbc157823118f91be606686f89343058c1c6450993422b24495833315ca22842948515170214246584af194e205de0bb88f295d701145354ae5959224ac4d0833318261ba437686c90a112b7636489fa95b318743bd4a2d8d3628b435b4ac99592228256ac2c30dfd2b26067887f0082036c4c54ac58b7a10ba55bc0411bd2262a1b4c92506d20262555cbf516fd06960d282e2893b127408f4a9d8b7a0a9430a85c10cc12a3602e811e950b285408f4a81858616f453a4a798b8a29d638086ff0cc233040b1893904e624ec1b74a7391760c2a538c97707160d6c50a4a67931e01744b74a5d92de0e422bcc35f0af1296e1e68b12845307c41144a578f821f7c62e40b1871a09c40a980b101310a8e1518b4494a7119c34a4007800e2aaa3a4c0070e91046e003811a8e87001c3a14709800e1c22304c0070c1115e6003857885d7001c175476d800e1db21dac00707692256003889494a3001c6e44a4f800e294a0d0c00703411d5e0038756948f001c6f74a31800e373a4bec00712f928a60038dc09437001c6b24499800e126248fc007123d28560038d1a811f001c0474a13800e296a504c00714ad27d60038d028937001c24d49f1800e28c24f1c00713e1277e00389de8b73001c2dc49d9800e276241bc007106d1b5600386d4930f001c4c3429d800e0a72324c0070c9125ee003897a92ef001c4bb412b800e04aa40ec00710390e76003839c8747001c1d14411800e1042209c00708250e8600383a0880f001c203496f800e25ba4aec00712b924ee003893a9273001c49c4925800e2492486c0071219241e00389068523001c14847a7800e) (ReplayFast.packedGroup 6 0x22e446b85d5036e0bec31b4a378212260444c896d0d3e10dc21a83f907ae25c4353845b198e1f0c4ed84790c8e13f44c285670ae214fc4ae885f129119be084866f1301213e084884f1301288e0848981084e288a427c84f1425280e388844e8bcb17944ad49c9890210041ff83fd010a020c04086a30d4e1aa44c2813511e20b0c1eb87b919ea0c344a4893b0892280c18243e9890222644b6840107fe0ff40428083010212b425c83e9026917964ba844f021226043238713130a248c16185e511e60d8c2cfc5470e0911c61eb84d107e10fa61eb84d1078b113c1f84059820e272402c88f1056a01141f485bb078a2afc2d0861f129211c434a86cf11f226121e2c9c9020e01141f481d3113204244c0859f078a1074511c65f0cdf0b0c50943e99132356202cc9c912b60fa445c85d900b222644b684bd020e04244c0869f086a10cc35488f911be25d45d2898510ee200c40687c10f4a11cc1f284d30a860e945b185bb008a16922ddc1d30cdd0fa64e48899020e16ec0e58d5880b3272444c810707d223c417982ed05e221dc49188b90b76072c4ac82a500b10fa64e48107113225b41f4892300820bdc43b88b901a616ec0e5895887d310041ff83fd010a020c0408a2311720bec1f44a23856a16ec0e58b05129e07c41c1822494271c1c4c249c9913225b44e488770082248c084898112ea1c1c4c2844f0586213c2f281a90c260aa414b82551291272608489810e22191c26d89850e26248c0c5844f0bca26f60f3854711e5268626a8545013200fc22883f892eb04243888980869f171c1a7489981b62262495c44f09ae14f41eb87b9076a0fc21a7c575069d23e6084864691bf04244c08697086a10cc17d892a8dab10041ff83fd010a020c04086a30d4e1b544c246f985f62bb2337c1c50f190fde22585170acd081e382815388aa2492096c57f09ae1be41dc812d07ee0fc40e581d301ae34e2059c56b0166159a084c66f1246081c084815311f21c344c2887f8a86316a0a9c66f1246081c08481530a86237a0adc98b0ade18543724153840e21fc337810902b615ac2b380b3089e0054252815312ea036c06b818e92eb081c43f856b0cde248c20083ff07fa0214041808112da010443b817f18a921fe3378923040e042426984cb10fd23e6103851d14c119be10383330cde1b1c55548c18a3a1bb2337c207066635045334207840e1c5c4918ddd18b112c6069878c87d32ad443b42078e2e22e4084815b0872248c199870b07d226144db896d146e28cc6798b3b0d36235c303860912f227bc1548b8711e1042608482070e2e248a103c20712da04241f4c3330e1626144db8a331bc225445664207956e248c21a843702b625c435781090962331c3e287a308020ffc1fe8085010602041998207069e1c2c2ba89b7167630fa103c15b08020ffc1fe808501060204460410982b625c4357840107fe0ff40428083010210dc21a8109040e248c19983e910ee12dc337896d198e1f044018ae7135623062e285c714d630fa337c3330a3227ec37686c712e90fa6103892302b60ccc21b83e909b613644ad896d0d36116c573883287d3056c103892303161abc21b8435142613f428c896d0d3612b4657420782b61abc21b84350cde25b434d804108b612b443b84910f8a1f043d18803040e256c22783e909b6159c0f3850d02f223021f4c3e911bf1c344c2466f8cde237a360c5190d82159a46fc5190ace1c344c289b711432994360c64d0dfd19be28c815b08020ffc1fe80850106020425484d709b2256c43b85cd05f2237c401870d0b92261434c8a650c3a30fa084c109130a19bc38689228cdf0424199866d0dd21b040ab89a08cdb14342ac89a10aa1042629f854702b625c43578437086a04244ad88c1137a237c40188f90cda19bc45048df8d5e10dc21a88de937b12b425b89c891f31b140ad86af086e10d41f487e10fce28fc3db8cc7092225b422c868109ae14644d886e50916334c4bc48c182b617142e785c7117213a44bd843b889e199a1f4c15b08020ffc1fe80850106020421c84350d6e0d3c2db857503ae30fc1f4892305ee0be445c8a2310ed0fa636283e8821325c408487c50f46081a1f4c3331466186453341098866056c2e68971096610d4460879f07d2200c3578437087a125c4de866f10ee04242e442078866056c2e684b3086a23043cf83e910061abc20083ff07fa0214041808108720d3c47c85b70cda15cc61f85c90876081c45c49bd82b625c43578437086a331c4de48c18d5e10dc3e087df118210f236ac5430269056e2008081010a020c1fe83ff02b60cfc62a415b8daa2614362815b12b610d421989510dce1ba430384fd159a25b425e869b163625e42e983a907ca2fb43d0868119bd2c6e0ad86d5130a1b144a886e70dd224bc566c5110c2a252236ac6d502b6256c21a84330d461a642e9870d0e16248c1998acd15ce1adc40687a507ca0ea44b685191a921ba437689758d9225d2573cae7031605ec0c6887711e60bcc1c5896f11e12b9e1c98977054a23c417888b8959b12a426484bd10ee25b40c5851914251b562008081010a0ff41ff8083187e1c34575892282b71b540ad89229593150c5c24ab7808221dc20083ff07fa02140418081156b033c62a46d586661b54240844f12c6299c555c6c91292)) (q (ReplayFast.packedGroup 6 0x108638689b6806700cc21047598066265229cc0330a711176019845c8e8b00cc4eb473f80661cfa0f1c03303c500de01980368e6f00cc66644038066100a394c0330e891c8601987208e4b00cc39b434980660d2238cc03313d11b860198a188d3f00cc5f845e580661c622f1c0330f5116ee0198728810f00cc04345af80661c922cdc03317590ffe0198b1e840b07c4485410d886a072c0868c051b1504364db86a30b7616bc2cd85c5086a07140e981ad0d96081451380c710da0bec02889ab101e01143b88acf021908162d785bb097a1a6c4db86a30b36171421a81ad040a0ffc2f280c70bc60bec590876f1355178e2e285e310d517962e285e310010ffe2dd859b0bca01441ff45e58b5e16ec25e89b70d46166c2e285e505f626ac5f3880e8bcb0ffc2cd4205897a1a6c4db86a30b8a0ccc21a8283040a1794396880b0d6e0bc417d870b0d3e0e2c1c98211831a25ba102c9b70d46171421a80510422081435b880313d6095c34f83ff866610d40e58569086601141ff86ec8d3f21ac063880087ff0ccc36383fd1b620ffa2f2c283066610d44db85e5021a031c5388800821b171421a81cb0ad210cc0868b2910d60114323cd2507fd043625e89b70d460ccc21a81ad08660bec4d58215101e075c39886471002025c08689768c8f0ccc1b981290d1a279a2f2c4bd0d3617142f1c473008916ee2d7859b086a072c2dd85e7116d16ee34d85c5066610d40e281d3039615a421989b70d921b1c36580450bce1bb43e78909012a031c692851d07fe2dcc23988ee8b5f166c21985af0bce257a2d7c435039610cc45e81d3038a20a4063887b05f61b2c48786c70d92214c2b481ad136e011469283ff11ea10e450e87608b370ccc21a81c50ad21b2436386890b42294450f80948ad31b1c364858d17911216199850288e71a8c1788b0f08730bc46c94435936e1a34165870d17b510ce36486c70d1a1a241df84330b4e1b841654433806210d40e28432886f0ccc37644358d8e1b2401884350b3626dc04a80170e1a1ffc19984cf0dd910d636386c9077e1a242c68bc90b4110ce066840688031c345e343ff8bc6025a1fecaf112ed0b4e34182d30b690f0e22883f2869f15042b4410d82ce20dc08680e114910bae4ef8986810b032c06c80cf01060cec0428bc50ffd04263e089eb0d52130434d845b01d21fe424a85af05b902160678083019e010406c80cb10220cec5e2408390d201044674057839624941b0835f00ae2c040ff82b90b062a7c2d28959084e12146aa869480b30164040cddf1119016615a82a5170e278c1998aba806704244c0871100661a9444c896d021210dc21c843500b225c42568cc70f8a1e8c32389850b76248c04088b90b9e0bac2db88f103ae30b2040c5bb124600cc2008081010a0ff41ff80830d4a10d421b889912da01644b884ad198e1f143d1834f187e0424323898503960f0c4ad85eb1a5a2494152844f07222ab41e4c17b01310166084898100b2150c509405980661a9402c895b002a16ec49183c31172237c175887711e2134c5c243c38802020404283fd07fe020c44c896d00661a9425e890d187e173421c84350866164415281d70a6a16dc0238dad0fcd016608489810786016447884d1021212c417588b908e624941e442eb80661a940848981113225b434f8439086a173c17881dd11f216dc4c287df10060bac35b447389a212c42f288f9130a1c0c38284730d16128407d86d58c8202622f2c4d100c6062c08f839101ee023a239c05909a223e44c287030d161b3436784a112920404223817b03cd0166268889912da0ad46198059117211cc43b8041124612c416ac9f112de0b52258c451031a079a239c0f914b212c202cc4d1186622644b6840107fe0ff40428083010211cc2f28c3f00b2248c020870d10ee261406980f9089e316c2f38567109625ca02cc50308020204042808307fa0ffc02c45e580661a940848981069e1f8451f8d7f11ae16ec66889228b770424389898088e700cc3528109130216ec4bc834f0fc228fc6bf88d70386073c3c643e9900626aa09ac1150ad501661988c548067016444c896d08020ffc1fe80850106020401984a9095a12e425e813512b60f5c240844f07d20fe40148425084e159c2b8865f0cce15143d34033821200cc1e4c647130900ce219805912f20f244ad85d3113225b41d4843507ca1e7c3e085e5006625d422582c308e5179644c896d086e25c43538be288e7150c67a8c5b12910f26019810914062602019c0330bc90f0e3898922806700cc1e4805912f222644b68109130210d421985d307520f943cf87a50e261c1c3e0880d124626141e182c3144222e2019c3c9006601644bc8109130222644b6869f086a10cc33a86a3139226144ad82c30ba60ea43ac8bec879301644bc8109130222644b6869f086a10cc2e284810b7a256c45c83a907ca25d43cf87a10f4a1f044ed880d078619d433b86a30daa2fb423c89850c0e13f4161856d0cc6257438243c38212260444c896d0d3e237c5d284730c8e1c4c43b82f1130a248c53188f08067016444c89750786120401983c88cdf150c2b343c3874a01644bc8109130222644b6869f086e10d451183c30052213c303866f0cca0a0c51b84db09a221dc4b880410d4e331c49187c90f860a9414f8771147e) (ReplayFast.packedGroup 6 0x1a6404e80bb174a200c40788050fbe1dc451f866b0c62130c3308283053e084c0db88da8987181c3128dbb11b502ee4af84a90986313c43d818b0c66151429e88f3017615c4333851d1b2d02ee2258455017518ce0c584a503ce15ac07b844b08aa143447980bb8132214c31d86150cc1027600c898d0d32005417885cf0d4a264404e8019131a15d434c82010b0a257c17881dd0b9e1a944248803100a27ac3ef8a3f0cd60bd431888db053e1984303882b182a163c2708cf513261aec319873705661fe405d82dc8033005417885cf0d4a0064401869513221a5c04ec70713261adc4af84a90986313c43d818b0a86282424f856b03ce0cc4236809c8aef11540f340198fbe27ac17881dd0b9e1a942bb82dd0e3a090c1578631121e006437889928aef27ac2bb86970d2a2642425c079167515de070801512be0bc40ee85cf127e22d4407877111a621ec3b089ff11ae06b414188db0aee0cbc310899104c237941788d93055e264c56d8343071e0294388884a91a70bc4469890f1b260abc4c98adb0686237c47982a9052e15341c3860891bf22941c848d783ba01443b089ff13aa06d4142828907fd234e18d88b9818e034c5d98828916b00544af82f10b9e1a9435b85090952130c43d84a50a8615144c988f31b262cd448748a582fa227244cc185071d159622a856514b921de62d8852909f22740c2850f0ad9212e492881118fe2272415c6270c2e214a408c29f02f60264320885b0a7e157c5b386630c4e214a039c4550952079c2b885430a7e262429884b7096601cc43d88d312bd1ffe25481e68f53193422a8705124a1e7e38989268f1b17b421d46738a861c0a32ec97b0cc9195e25b89888ca31cf437346438aa61ba22cec50d0a3a10022ccc079125d13ce38689268867143442941f583ea136c07c85dd07ae12940fc89a0869f136c499818b069d08fe0648357110e1c4c4998cef07f90356389893280bf03e40c5811f135a017c4b78aee81931c441ab88870d2e240417884330f3e1c4c06489a901aa25ac5748b1481ab221c499818b0952113c2b880d50f52264a06ac933031612a42b884fd03ce12b44cd854511e62cd463d83931236239c18886bd0ea503263888357110e240417884330e2624cc0c586970f3e12a4064844f0bce15c40f384eb169e23cc2a2899b012212b46be899281931c441ab888712020bc421987131266062c34b879f095225ac00a8ae90b92264c4cd80d509e6190c32b844b0ca2115432e878d0b321674339856b019214f42a287eb001a026411f86050d1a31941c8478d998619ce2ab89668c8712a4499818b0f5215c2279c18b09e615c40f385170a16151400688f30c26199a279c18b08aa190c2b58cc30a7a15141df88f30132184c279464388aa112c233850b0aae0034250861301ee23cc04c84f38c761982219caff12020bc41ab88870d2e10cc4b584f3174915fe0e2839e89e725ac25e8b1488672bfc48082f10e220d5c4438697089e136c24087131266062c2b881e709d62d3c479854513360d3c4d485d50d6e12b458a434f889e12040838093105507d624084db089e1ee41eb84710bba19fc1fc83b703ea005c01f8b5d02f20d3a1abc71106ae0bec3ff87070d2e1e7c38989330afe10cc3538aff13360ad4321845509e627c2321c2fb0ffe1c1c34b83570e2624cc2bf843315fe31ec473897706221a9c4cd84cb0ce6079c2b8853d09fa145c3c6800c88671e7c35b8ba50b8a17544b589a909ae113c08384330ae115fe3cf818d02f60264279879f0d6e2e942e2896b0ad3113c40044f395fe25bc279435785f61c1c4c9804112660d5c4d485d513562bfc38888a909eb0cc40c28976877b113c24084d107ae2004238857107f22d6c01443578e221a5c17d87ff0f3e01143838993008224cc1ab896b174a1a9c57f899b056a0ef422a896f13e213ce0fc8c8e877b0104499880119de25da1abc69705f61ffc3cf857f020e1c1c4c9804112660414100844f0126190c35b83bd133620042b4856d0a6620442a084f309ea23cc21a890101d220943e487310f0222a4198838f06860d5c16b48118afe024c08388108ad3041c2b488109057113c0f3857109d62046404800c900306340bd899c877b15fc227809309a20f5c23883f9076e0ef400680650a7a12c2321c57f0d4e2bfc4cd84d10bba11c432183bd11691ffe26087a705f61fce06d802c8f8711a428589b08f4f1c1c4c940d188ce0f5c3d380d08f53146c45447a7890224aa3c6c2fb0d2e1e344b5879f025a26a42ea86b70f721a9c4cd479f8b9e229435b478d8d2e2e9433a86a50d4e2bfc3f985c113360ad44d48613008a1984660829713e11a5603c89d28c7f010449989b7066627ec37389510c2a36ba2b4c8a90e22143a21ac2b50d29024e2e080928867145c552850b0c2600320e8c18d05520e3a086c6c513f501e621a810d038a01e2086c1d3086901e636386c9136e0434200840703a201e4063853a80f3108408686c70d9226dc2008079080e07444588433018e21ba219c433124e1a6c2b486c70d9226dc200863f1242176435184bd0d6e20343d2880f0ee210d40d6868900a208540eb80450ea2296c1ed41d1839610d203cc43503a2043436386c9136e10042b486c50e161474376844b067e20ac2ce843100f2029c04680890cc5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c12f84b104aa2d3a189c5c70aea1a9440188050fbe28fc2d98ab3035a1d02187c92518c20e2a16fc71703c61bbc6b6887b117a0be416f89b702da00644af85ed131a171c2ba86a50d32113c3c684330cca10ec37183270c6214fc2b38597121e134435b8989100627ac3ef830f0b6623d40eb82b5112905b60f186ef117a35b443d801912be26342e386a50d3200ac46d828312f60a9449382f905be26dc189816d0e2e113c2a3832d0d6e203c3c8838106861c0a196c4a9096e079c4c4895d0ce505b60b3816d089e151c2a9856c83c722f44c981e3054a13ca0f1c8bd13261c2c0f14313913a0c4c196890e846b264419986f51bfe0e2c0aa819083c700644af89930bda113c386878d0cca249c2fd85ab076609ea0ccc2a70a95052e15a8a6c822b031c6bd409f8bda2ab203fc80f100a1dc451f8c91043101c62f682a5169d00661ef8071131201fc47a8115124e006445e814b054a318404f414b90f60454493814b0332264419984330d8e1b2421d88c110a5066603f88f505e61a944c686991086201451f880f0e62200c4f584c9022a249c1ef80711312006445e82a5002a15d401588db0c1e34bc38381ad132627dc2a1890f055e1af43fc8459094e038416e82db03ae0d0c11187330721052e388807f11ea045449383df00e2262400c833b117904c604d81e2822b045443d8131026b2644270873d02961c5c219411580e22624386899300fe0f7c00a81150e2e134c2a181350949045638689930e2e134c2a18b5d18b612944298115083e079a0a5c373136e1b1c387859c82631b641a0407f80fe249c389807113120ad44c8814b132626dc39e82cb0dce10ec30a8130829713cc03fc071131201fc4c9870713220ccc1fe870b03a103fe06084a280ff0ad462680ff11e631845c3407187be26342e385750d4a1a6401588db109212cc1e78199056a1e244c98071124e31341af80e1191e075c27c8d150fc21f9c3f18a3f0f6e360c24a853308c2118c54d87030e0a264436886310c1e243c322858f036617e439b407183321e244c982b5131a00ac46d807105ee0be445e887b19520a9c02e87170e26062422a8991016e26dc06780d300fe188c28e86e480e3264c1e784b307be171c2ba86a50d32212420d85c903ae200c03882e705c61e0c3e087df121e03841a1893b0b620c4c6c18495013609ac342867d06020bfc0a5823506f91e2627981990e1613d444e41d1805626441998977042207421d9c33303fb1c1c4c84199931a23d43d488bd0332264c386892703fa21ec38383b283fb0f3c25983df0b8e1a9434c82f301d2210c40187c103fa326c3798d828333263447a87a9117a1a640cc81d70f1217244018805096a28fc43d88111056249a427c1bb075a1652415c7131aee2642408c98d0d3200ac46d82a50766183c69788df035a376c02a478991ea0bb4179892710f60a943accc61166d06664c687a9117a0f3c25985c70aea1a6401588db1092106c27c82ed05e61fa43f0892710f61e2451f82a507662cdc59a860f0e220c444878d2f03161af4157819903760e44167834316c21d623d4c2f103ba106a337c515113914b6296818a86772644199833a8a630c6c1ac827a884b0d8c492808f067b06341c9433b9bfe2272160c96f031a001a13dc38b071a05ec04741d18a060e2c1c6818502f6025c04789e48387109429841a1838e07c42de829b044904e61b685470e0502960bd818d103a24941c540738a86127a015c33d13221e7c0e1833d13221a5c13b8de3121e0cbc14f802b117a1c443838993058221ec17d80a506be0d84492836311ea063422a82af0d5201ec5b3866713d606842e2880300e61ada052c29f071e0744408407b8686249456d84550586198a015c29f065e071c1308c7b0056029409c807a84bf12a419d41c39c020cf44c882770cde097c33184230386098212fc40b1bc609dc12f80771139097e13d825e8cdf0a7c3cf433d867a09dc3738dfb0dd909de3d489910c5a186c13b885286772dcc33742eb86760baa3d4c70713261c44415853f0f521c4c4278926916b0f5c5ae483789a2159a13bc6c904ed070e0e18d0c85230a44331479582f6063404c46bb856e271a319c837113918264db8c9489c326442708bf71139165e25484b7189e131c4c4844f0ab714f42b344e193221b2421d873d0dd9130e03c8a6e8877188c6cb44338dce1ba44a8861508650ece4c883330b2d027e2ad889c80ab24943d34021931a1a6417881dd0b9e1a9449f86310c9619ac3f487e10fbe1dc451f88030d6e10ec46d81b713de318c10a821314aa184404f802100aa0ecc3ca83330bca1b9c46084e10d8e214a21dc337179a10ec28688c110a61b1c42c443b8e1628cc4c9409d8d32006404e86310cd61f8451f84c30876236c14f866708a6113c3858993136e1904304443b8d32173c35282f10cd61f7c40186b70fc228fc3f4877103ba06dc4f7821504262954308809f0506015421d409d8d32006417881dd0b9e027430386230c4a185426188db10a61f4c3ee81b70b9633d43ef8771042a12a44c98bd5008e1c2c1e680bb889e0fe204ec69900320bc40ee85cf0d4a198432f8283053e23cc22788db036e084c55c876909522dcc3ef80f717aa0f3438584a50a9a264a00cc2f103ba173c10086a512be005400c898d0b0a) (ReplayFast.packedGroup 6 0x1f3c0f4882080d70ad4003892100ba32a4386896a800f001c08b8134800f046403585790aca001c3a480f915be28ec00a82a305d2296434984a70062134c1af84110a9d001e08c8007054603c408a82e1006214ba08ac11903820464003818b00620a8c078806b012215e42b2808f022a06b452887fd0bf21fb458187cf07e6114410e400785c2031c08d84070612001a2bcc1ed142a15e400345f9839604622bcc2c9023115961ae8b108a5f1c2c2bc87ea822b046406b811489bb2e5c2b8440783920462170c1c102310a8e5258a84844332b4249421d92de0b241c4413d88261044203852f148504d608c821d00ba25bc1744119823215e41e241198e1604642fc81e905c2088408f813509a635d209ac13d026a046403585f905c213742a581d705461ef444b42a38442046400382b505c20b941c1822d0bd2228c09ec119000e0ad41708221023e1374172838312de04f42b282a2826b088408c82e1023e137426c8134844317e408c805d044229722a5c06309b6047a26ec06b0232001c2bc84dd0a960a941c8454b92de0e0c2a544dd891a0b8408c80d70e7a25bc02e84dd023d1cf650682e18bf207b417045f98232001c39e808f07062c42170c0f505c2281404c41198bf20462035c91f00d51cf6111811900ba2972399c4cb08ce01ca391c18902f20262387c46b074105a626986730dfe02cc0b4856a8dd7114404c46858dfe1c0c0b4c93b12720a040b4467d8a8619f449d86728cfb062422881e68cdf15b42b5844f09bd194626b8647889e15c20c9c193140114e6400856c8327064c43280e905e600b440189eb1552223c40289db0e160c9c36586e909fa36e42a9419383261c34448419394021c2c199818b018e0e4c14184ab05e200b4401880f100a1f043b889db147e034c06b87f7113a0ae453b8bb30d3612b422d82cb1116228c39181ad0baa2b4c63181928957031c4448ddd1acd064e41388930d52034c0638a350fee064c5d988a309560ec429c4645889e197a319c46301d6124a2fcc293142917d619087ab091213c427445f181ae22e2168c68505a2124a2f7c8b10d2a230a2dcc3270666240a2d9c9470f6916ae30e86ea8b43062c1c842c1854a0b041c5459f8e0e22a22cbc1f11a51149e15d8bf289e703a407385af07fe1e6c29344e19766250a252c3e318de0b6407181d90e3510ce4db84330c2a2c2a24dc17f09b615c2219c433136e2fda219c5151ad510760208a868837072c6a643c5878a2a1a1e4c6bd062e1b721e2cafd110e010449988a9066234c21d9c3cf0aea0ea43508803100a20343e087df147e1e946e18b41163216c4050814f04d617c41be41ef83de29ea1d6c5bd03e21e1a1c0c9db147e31d21a0c5190dc90cee1008d5309e62bec4c9432d8bda0f12189c5cd0b920f3c65f430f8306026216fc51517ed08d609a89268463168420e865e80ab187402a41fd826a249c00c87131322187403c8650813b134404e416d8e0a215c4df4135826a264c0b68c611411015e0e585e9054a0e441b0805706c61d5a0b6c16d052e18ca0b6c13513260c3c0c0889c826b0064279869503f902e618d897719f608c4479405580f2096a015c53f15a90066010879f00421e9c05c81350042006401582c300aa23cc1b187050e22151a02ac2c310f61b644c688db0e2205b411a854319ea316c382885300aa11345c1818d0ad905b60b6863c846b262425b86a705861a642e285bd09021adc45e895f07b2203c40281b700a21dc451f821505ea075c2b9844082db0b0c18286650c5e1154492885e8173008405c82a50e0e1d644c940b98056236c0108235026a263430786d900321a6449f88bd1aa606dc0b688f50d521c1c4c982c30026243c35e88a5055e2824388825f11be0d0c02a809b11c611544af866305be150c4c484b30d6e200c40289eb0f0628fc16d82d90602164c07680b9075a1c8216fcc5b0ada10ac317425f91e60e0c2cf40138636004a11ac317113a1d0c487416d8042006415a86490552061c5d887a6826b008400c813510f605b445e82f111ea31841fe416d80560064010813510f61b642de82a50e0e264c1618b370c7a0c1431785fd0bfe316c2fa885f0bde24941c285b900ba126c24e83d8826b0bcc17d88f5117a0ad44a7835f0f4d00864c88135124e0084364866f13f500864c88135124e0ccc21d86e70d8e214c692889c8033008449387170056236c0b68021124e0a1c6b6887b05f626340db801912be171c2ba86a50d32113c3868993046a262404884b70b961adc303860f00fe264453285550a1a147443b4235889e13442a1856718b61c4c4c881e38a1a147442940219ada21ec00c895f03c612a425b8b731312113c04e899303a223cc383802083a305ec2a281e6813b113c2a184b110b60f240f340218032257c6b681e316e6113c43d84b7131205b44c6899103a20ccc47a8433013a1b24010843b0cc5078e6b6887b02da0bec100898d0b8e1a6401588db0b96181c3078991066628cc24486e71326243c36386c908e6214c32388f482db35b443d88bd03c605b416f8927046a0bcc47a82b513c6227211ac2df124e05b445e8d6d0032257c12f8453089e1c4411a425f85be249c0b681e30032257c45e85ed1ada21ec4c685c70d4a1a643338665013e181c318831310f21adc25484b71312)) (q (ReplayFast.packedGroup 6 0x1c1c1bd446d83ae07742ec85d506fe0dec2e28a6b08da17140ee810703ae176453585d506fe0dec4a28707133111b6383896888c703a4257810e88bf113c34e443d820e102c049844f19710fb600b840f012a0e7a1f2c04111010c3e4bf8689061d0e664fc800486ff17642e28afb12ca265c1eb82c3085d0dee4cd89a90bba25aa1b4c58707450ce643e804113110c5603c862a815f199418284570e4e02340578a7f03fd04f606e848702790a4e149851d1c350a4e6158521113509d622789bc84d7113c2b342598e46079a0adc44f0ab6056a129c5191986150c4b383ed0acd09462eb84bf0752276c51f8c5308be11e2127c6af079e1f043ef8c811b8508ce0ee86b113d61f7c4ee871d0afa0ffa0f2c29f0009077e18e8004837727bc00240bb809a0202029c053142a0d84149838a8117179c03c84db1306113c37286670cbe143428e8275178e1c8c6a6863912c6079c12c808b0556026405d85450121022e2f3808b133e154424e84fa8367113c2408470832f0ccc0c5838c829f28f411940a1866e0012029c38d07260d8c047404d85e612ac432403d89320f1201dc3530186165a00ec92d131a269c19c88a280070f3c25985750d4a1a642e9803b000606ec231837f17de1cbc3e987dd009a007417687df0ee6079458c85b10ec609ac386837b0fde093c12985f30c6900ee1e784b30aea1a9434c85d300760dfc2ca872f0fa61f743ed82ed05ee0be43ef87730f4a11b40298b190b62065c39a81df0e1a0dec12887931a6d00ee1e784b30aea1a9434c85d3036e06cc01e803b0f8a1f043ad88030b920bb417c846c807b0f3c25987170aea1a642e987e10fce1f7c51f87a51006163c1f280a10b92184417c84450e76014a01dc1b3036e0f3c25985750d4a1a642e98b190b6209ac01d80a10f421e9451f880d0f8e172438682ed0c6a1d9c0f2403b96320f3c2e986a50aea16c413581b3036e12cc38b869900760bb41b486b680770f3c35285b104d600f425981e500761d941cc8315010e053c21e4369879e12cc2ba86a50d32174c4018805101a1f043ef8a3f0f4a00f42d8858f07ca1f1c308872506d21cfa1bfc4b30d4a1a641bf872e876715d440187df007a1c341d944958996259a061c327018511ce30586110bc5118e34c85d3109d00ee35283cf0b6209ac01e81e500761d94231808706d312540a7836888db079402987390ec90c3e11382c30cc223cc53a42e9844e0b0c2de8a81011e1982156c5cf08e508d60ba830e816b02d422b41b18ee228fc31b408381b608d2018c6c71489008e365869308da11bc3d78d9c800b00143ab88e4800b37cc26e888b0106233c19980050a2a14a45dd86c703c21b9a002c6b911b6130401888cb05e6020c46783330d361aa417488e10f4e181c00288d5108620144ed874c800b020c46783330f4e181c17488e10062232c46d83df000a008c07483bd11b9008e04188cf06660ba447080231156175401888cb0d520bcc4d5880313d61d6404188cf066600c4465810d188a2b5a011c083119e0ccc17488e10f4e181c1ef80050b1628bc22788010de9001601888cb05e61a6c04188cf0d52234441685c70aea06c44d588ab1006201413d89eb147e0d0c559858f035a008c16582ad05b60b6407180048f4f230437686e70a1a1b1c5dd42e985d201e437341b18062232c35482f30b9e26ac407877110061f7c3e089eb100a1304468882d18a619ac0d8863101d22094121853306861bcc38288e685a3320c4f587c105a20b720d8c5d50d320bcc35481dd0cd62f546ae83d10f32129438d83e304da06c416e888309e507de23381f68dd71e542b585710a8e1baa2b4c5190ad219422a7c4d70f850ba62a7850d05d11e7e22781e68107020c44547598a42222a041c0db06e6236c06780828e5f171c5938a548d731c2c38b875911cd08be233857909963214523872f084e0ae434486b9136e1bb41a68311059208ba3c4c4b510051d6608688ce8c1b14cc419430d858616f4382830d0a860f6222fc68108be183422e475791161c1c4738713119e1c440c287499896282236ac5bf054a281441f86d50cc11a1e35485cf0d0e1d0e35485cf13b91cf60c5831b141114be479838e85d301e4374414b86be052a0cfc5d905f6303a018c73d0a5e00c4174819b188100c639e852f033e00c405e87d08e830e343a0838a816302c41c5474182f623ca297c503189614ba0a5c5a1029623ca02cc2b5059a016468b84108e7b14bc1af88e706b61c2c383879511ca0ccc4bb42e183e2162c17046f790b61b4e3ca856c8c531bdc2a388f30cc518663668aa68bf3148453245ad83ae2ed40f845798996330a2b2c6d115c907962d885b504d607921bbc3770df1158e22784d7025a02446be412182421b4a2a7c6190c5114be26e8105010637cc46d44dd9b4a21a2234c5110d9211a4397446b8c821e5420889250dfa15da208c795072106660cc896e880f1a4c23584670b5a0b92195c4cb141d0c262b1839085c30d744b7808f16650a9e2f680ba848b161c4208244854714fc286856c843b302c453413592fe0b0c24083d90881046e1e68cdd168102de0c4805d016e137409f85708177018c26d80ba81f3031c19580f914b2368a08cc42b171d045e2698ac880d7031c0354115857e2a4c1538ca880d726e403582b501a6) (ReplayFast.packedGroup 6 0xd0c3a18669125a085c12b80d581aa24520cac1dd0b9e0bc435489ab0d6e19c46b986990cd226343f4812b0a321e044cb893715b6132c5ef834d045e094c4d4412f8b9e0bc4354812f10f226ac23d8d73131a1c5c385814d925a26a40868a330a2213a2097c4c703ba173c17882010d52200c407880513d61f7c398877113b63574101871d1b8a1d0c33585b7007203a4073857d0af6269c00f828304ce05341e883df11ae04bc2c28005183a026c145892d0cce0cdc5838456829b1e740b585ba825f1f7c0ee89eb0e3a039c01c866b0cd21cc411985bb098a082c00e412b8fbe200c3f487810d5203a425b82dd0ce21ada008c0eb00220c440ee85cf05e21aa4095894b10aa04bc401880f13d61f7c3b88d5d0e86080c38e85b70afa03a400f83750e2224b435482f1025e200c4f585cf0fbe080c0ee880f0ee235744a587430afa215438e80e90b6e007c1418343071e0614451412f8d2e173c1ab88790e260532095c69701d60bc42ba866b093a1f7c26088030fe607f2008c6970b9e0bc435487070e261c4410b849d0e8612a426484b709821fa43f087df03fa1e044018357029a004406ec9291242150c43f826b07ee142c5e34011947e35fc002829f065e0d5c26081fd0e220dc415780db032a03740668359058e1b44008817b173a04ac097437185e22b6c1a1838f030a00b2085c10b042905360a6892c842f07742e782f10d521a0c2ba89a9125a053440189eb0fbe352c16e85b70686038407483cd132e19cc2a18386803f27fc00f8c9c829b1adc28484b712ca02744cb40eb81d621bc0a681bf884a22120a6c0eb0e2621ba075c1dd0b9e0bc410086a9039e221434b84af110210f435b849d10061f7c2db83cd099a03ac43d814d10ea0f3c43e873309f5053626b80ef8bce380a075c6a90b9e1a5c17886b7100627ac3418adb03ba0d0c2bd857d0d02208c43880ef10ea2a8c07540ef8d52173c34b82f10d6e20144ed847d079e1aa42e7869705e21adc40189eb15b6077416e814d101e1dc428085070bc617943a5875d01de000451683e1159e085c0df826705121b82075c6a905e21a5c35b880313d61a0c16e880f0ee2208c43883df06e2140428385e310ca1e640c283d101d61d1460c801e86e31aa434b82f10d6e20144ed8370899b073c44286a90b9e1a5c178843d0d6e127440289db0d022a84591887a887b073c4428711095e22040e78885099a10f427dc707110d13365ca88ed0ac621ea21ec09d10ea005425e843c895f073c44286970b9e15d4335849d0fd21f843c08a3f1afe1c1c0028711110e12bc43d8b95097a027443a44af853e0cbc25482f1099a13741c78b6f095e01ea26ec79519e6216c2af8628899b181c31386170b1e33c41d2850b158512be157886c893b0bc434341cf893a073c4fd851510c912760e7833312a2350467844998c5a0cdc14f842d1799073e59486231a4a2192061c3530d962e7424280c31452073c35d8368890f1094437833310de121c24c8886890f1c2c23844258e2e11c213dc42504f511c624388870e1a21bc238849c85c3113c240880083330664170449d93f60ccc6da449b8bd232e2243c47117b23782238c52110c911b61fd84d1012110f6399887a880707e420843db808a08c630f8230877f2d7c00243af8a862b521bfc6150c4610021bdc53700090cb625488ed012226cc196430f85060a1c33382598c420012105c40309fe0ebc34f42098d4a2c5a0b4c44f04b104b62a1816881e7148c53240d5934e0adc2fa403583ba08042e282090416175401a80d5078203cc4d4870b089e04b44968801061e0c741a7c707134d0c7628e89630a1a3362187c70b089e117c328856d11020dfc6a9412d8baa0354079870d135103ce06a83c10baa17140ee81d712fe1a24589892d0e26269c1878ad509d21c5c29f40d5825a077408381d70b8a25fc079870701a907de4178004825b0dcc0798711025a1c1c079412d83ba17140fb812d020e075c4bf80f3006a082c10482cd069e03244c9888706f6203a0fbc1dd020e075c2e2897f01e617640fb42c7853e0c741c741f78e0e25aa079c1dd006a12342ec85c503ae07dc4b483d9085e170407941f783ee077408381d70b8a25fc01a820b04120b1c4d7870b025a113c4c88041126220041df84fd07b510ce287829287b736e43a78462877f2644082848d0cde0dfe29988250f920dee3988462858f077408381d70b8a25fc3a882c7077218fc4c941f783ba041c0eb85c512fe07dc02d82c78ea20ee4261861d0e1610f4535859c83ef041c44289af0e16113c04988091856229c287849a80b710cc45440358baa17642e281dd03ae0dfc1bd81f700b6121c01a82c713310cee0638412858f1c345358928806b041c2ee83db12d201e456c8751006a149c2bf40f38ea212bc261405b8baa17141e08881132e127426a8945085e03cc2ef85870bb61fb407b805b1b0202620fbc1dd03ae0b342368471020a175410082c7078224b44cb80411aa613340fb42c78bb2171408384dd0bba1e1c4908969008201e456c875106760efc5298511058e16aa26ec92912c2266402088fd067512be6d08598893b17541e083d7132d11b60eb81dd0baa171423683c1132e25141eb86890d2210bc24389a7066627ec3738c250a2a306a243c1d703ba11c62ea85d906fe))) (q (q (ReplayFast.packedGroup 6 0x27ac56d834314221d0206ac1190022006c010808b0d2e1b64048815b01aa004400d818b03ba173c17882010d521adc24e88030d0627ac16e8adb01c20d0c08f8069015a16820adc18b089e179c22f856303ce0fc427580cf0385046600d801103161aa417885cf03ba008434b808b027a04643a1866b0b6e19ec4b284db08be13f40ad8815103627ac403871d091e1ada0adc69702b61c1c4d4415b889e282413a831108d62df436e411980221aa417885cf0d2e1f7c40180d50d6d022e010801b0022022c4cb866b0fc21c4c51f89291afe03760c580c998f60012045c08b01471c4c494408b8b9e0774008801b014627ac17887df04060d0c3a1857303160e443a088f30e0e266c12f808b0a8e19543ff819481471a5c17886a9059a1da440186b70e261c1c06484a91252062c50480a311e60e0c2a38b1c81470e44235892508aa079c2b886631aa213ac08c408b937e097a01cc44f0bce199a010c0211332004401c8d73134e15d406a849c8073006c01c89310022266404881dd0b9e0bc43548ac70d3612b422d813d0d6e25a440284db089e117c2f389db09fa2d6201cc9990122006c00881dd0b9e0bc4354803913221a6c256813d032a12744b4857509b6113c4d385e7061e10341fc40218042077417880a3011615d4335849d0fd21e0412b870d0022035406e89290912244206ac4ad158d022e00d801103ba173c17886a901aa01e430e86e70e1a022c34a8929027a2482045c01b0c3a0044199808a81ab1bbc4cb813d12ca136c227870d144a24b42b881e7066619b2051c01b03ba173c17886710d361a6433481fd0fd214643c084c315b6095c1a183470145008600d80211336035400d89b703ba173c17886a9027a25ac0a68341132603bc25689a9032a01b20a6c6070c3a18940dd89a881ab26dc34d869903fa26a430e83408043004406a8021029a1a6c563414d8c4a001430e8607003600440ee85cf05e21aa409e89ef12ca13a426d812b8a1a14fc1354021803626dc1a080ef0256008209ec3cf0fe21722095c01b0986143428e84fd136e1b9c1a081dd0b9e0bc435481fd0d36116c25681950d6e12740368803100a15cc3ef89db0b6e11e41e783a50b4e0eec07581d31b19008600d83410b9e0bc4354898d0d3612b435b880313d61f7c10183431466008449687cb122903be34c8575093a12b40fe40d58022006c4db80d513121a6c06e85f9113d03ae2c089b70c72181402a86090776090413c826f0e0a155c6a840dd8c0e187431281bb132d035626c83410d821854311853f171d006e00d84b9158e0042051c0d5125900e606b801080371c5c00d871117b630c200dc711003600440638bb3109636fa00dc01b10061f7c3358dc70021008619382b7126e254437384f11736336200dc0110b9e0bc435487110d6e1a6c34c87170e16006c4d3814d1319006e34d801b003f028c0fe401b8d3636a2008c1dd0b9e0bc435482cd01d6004400f801b098e065401088790e2204bc33886690e2e1c2c3f487e70e621e043d2883115b60b741a18039014626644d789690dbe179c5c680cd01b62ddc54f813c81471a546714087923a1a544a9403981ce077402889ff04ce00e446b8397072a0f9a01cc16b010d008617888030fbe07742e789eb0e3a03ac3548dc5003e006c26385b7101e35743a1857d0146080a00fc1dd0b9e0bc435480e9096e04ac38e8669161d006e00880eb0b9e0bc410086a900421a5c00d835713561c4c35b8509003e313c4c4809d124d007e25480dd003e005404e8090803f12a439980ef11d9006e075801103ba173c17882010d52200c40789eb0fbe1dc46ae871d1b8a1d0c2db820300720384073857d079a007c13380a3095213241e887990f3a1c6c2dd801b013601940ad80ef065623b20adc4a9189e113c2f383f881470bc42e781dd0ee200e400f826701ce1cc405183d10f321e7438d85bb00923142051c26701ce00e43b887310b9e0bc446b80a306ee021a051c0a30df1021e043828c825f26ac0fe40218022082c0ad8011041604bc1ef80150b9e0774075802105e21aa44cc8467099608bc33886690fd21e0410b82dc845f0f7c00a84cb08ce0bc40ee85cf0d521adc40189eb0fbe1c7410bc0e10945082e2e781dd01d60044010819505e21aa4105895310ba264402089ab0d3624c4401849d13d61f7c2be8d5d040616dc1a1801f0506229c0c28331071d082e07580110042130c105869b03f9082e27e85cf05e21aa435b849d100a1a044ed847d03f901b603c861d0986179c227865f0a3a1434333806d137d06562e782f10d521da439687df101619a435b402189921304010812f825e056e28c84c2825f25a44cc85e70772153c36f8abf0a2e30aa008c0eb0b9e0bc4354820b100626ac0fe82f10b9e1aa41058803002203ac09789ab032a12a426484b702b61a643e9821711da26642b783410c0e18940dd42178b9e15d410b822f0a36229a117c4c912d2113c34c84a90ca2159c2a185450a7a26bc38689310f2a23cc66183a5076a163c31d8b7c842f15d434c85cf0a3215e41d28a550b1e06dc30387d50009056e4d3898d12ca265c28c846702b5082e0758011025e07742e782f10d5227ac3ef871d0cd616dc07080e9079a265c105804106562632105c0eb002204bc3ef866b03ba0bc42e789eb0406) (ReplayFast.packedGroup 6 0x6402dc20100930dcc5ed848507fa096a00cc15306f6302c37386c708420ac400c825102a6302c37386c70d920dec13a81cf019e14b4064401980b6054c60586e701aa094400c84210d8e1b244db837b020a0ac413a8ab119b2005c20780950d461a6c26082fb0baa1adc40186bf17c2012404b42b19b66224202dc15318161b9c21086c70d9226dc346837b00b622c4200815104dd016e13a805a84a3054c60586e70d8e133c1bd405b8476300a007c0450c79003602d89af0e2222a402d89af001e0f14464841d12660d5c4078731100a26a42ea82fb0d2e255c43084f515fe240406d8993001a0f7c1d4825100a2141c6278a3f13b6314c596845c801f003c5434237899615e42b883a50885003e00788a8827b15c42b6853d09bd003e020893306621382006c04112660614007863f135e0d5c26082fb12ae21844b5813d18d2266c28f850f0f720032007c63f135e0d5c40189eb008224cc17d895710c200cc3618237001e246a150c44b0541009e15285e9004e1042155c8bb031a1c220bbc177149e0aa445d4177871a05dc527429f9ab6096e12d8c9281e71bbc60380f305150a76442804113210a6e43a804112bd0a6637b86fb0aba0e420efc8eb11d2077c094428b802e0a2a148c5e91a99067635482f303390a3e13c898c851b0ec457a428b812a103c46c4285912e1ec44324281808207f213cc3e51259029662580a50e910986363826084ef0bbc0748776803f109c215848a800b007c002427589320012061c0c3000909261638004816f092405b424584920912137c42d00090296052800484db0a44002426784ee00120d1c1a3000906860d0800480270924009416f849205ba130c85900090976124841484b709244f2424d849210a2125c2490f99090e69e80048483351c002423f973a001211ec24906a908ee53480048473261c002423798fe0012119c81d000908be5e68004842f08f4002420b84922c32037c06f0009080e11c800483c30a3c00241d58c3600120e9c2490c5d01d603a8004838f08ec00241c3853200120ddc24903a901f6124807c836b0924155407780ee00120d7c62d0009065612e800482d7098400241618c2e00120adc6270009054e312800482a30a6c002414d838e00120a3c04f184d0126175800480670bec35481dd0b9e26ac40189eb1aba203c3b887310fbe1f0400884c10d36051c01982151106317c02484f304860b741f1814c806707746ae81b5035e1c6c3cc80331a960b5c2da80e907a100ce0d781dd1aba06d438d826d029a0b7407383ff051200ca0a6c26d0f161e640208683055e16d41e888250de605441a8414783ba01443b088d713fe27540da824305120a1438f81470b5d04f6407873110061f0407481db16820ac415983d30f32118c024871a82330d944a740f78f121722077c2b51a2d035618a8004811708dc002408585120df2036c4670996150c2504055810a224200fc7050a86151c40e801b066a226200dc16110c9004600d8021003e150c00884d303ba173c17886a900aa0abc045868b0ce62d5400d80110042134c00f85430ce61bfc14087230ad6079c20f81dd0b9e1aa403640558036004401084d3003e150c02a8c990ce61bfc14087230ad6079c20f834303ba173c17886a901aa01b63be87a30b6e0f3466b8b5d00d9035620f854304862cf4070874700db21fc6ca40558036008400f80110b9e0bc4354869700da1c4c02a406d8a86134c0ee82cd05fa0abc036808b0d1619cc37f83430502322c1b783cd1b35022e250849f01c20f34489406d8a86134c0c5829d03ce15ac00284fd00d20d0c5cf85a080d30c5c35e82af03ba2b6c3bc877d0f0a205c39682ff0dba0934125821280ab006c010801f0a86004426980550316079c2b5841f1a66054c33940558036008400f85430022134c48186d10ce60d9c49c87230aed007e00d8069003e01543868707120624c42dc89370d9635042ce4055803e01a4499891b00aa26a434c8713135e2a440a6825a80ab007c48d806912661c4c02a89ae803f01a417882af01162b6c3be87a30e860abc178806901162b6c4f588030efa1cb400d81dd0b9e15d406a870d0e0e24b4498801f00da2ba449040d58aea0abc178806901162b6c4f58803003626a411f89af1532130a045c345152901a600882f100d227ac4018d1e80d3008400d801105e2022c0c584d30402035407782a911e603dc03440ef8316080416685a1166a0d0c5ba824301c201a206ac18b09a6113c22f81e703a214f447985a1169e2cd41a185e70eea2452045c01101ae004434c8575093a006c0c5837303fa12f4045896b0e0e10e44b485b90e122422045c0110036062c01084d30116033c06a844f08be079c0e884eb139e23cc59a86d681ab006c4db86cb06661b1c364843914fa2ac2045c0110036062c01084d30f3e006c010853d0a8a19ac3f08a3f0022062c178808b18f623cc00285a1166a35fc1a187751231022e0c5819706661b9c1a183930c0e07841418bb68043008404580d502320044389892d01ae03ba08cc0d50116008400d8011027a136c08c413d8d520bc42e781dd0d2e04f44e141198116024400d844f0bce158c1f883a503fa173c17886a9095a116c51640d58036008404586a905e2173c0ee8697027a004406a84a909b61adc24e88030d06)) (q (ReplayFast.packedGroup 6 0x1c344db83411152188c30a802382962b52009c035007a004c44485bd0046229c152803111520b0c1828665006e249438884548063008c50040138046229c01e801305ee0bec178889110ca223415a86490552061c5d8859e802700d401888a3007a07dc083802d100627ac01188a70e0e22a457d82c30026075c1ed888f006e0d0c1af888d0d520e9a01bcae510be1b3c44d4031806a00b44028a3f0046229c01e85d50e221c1c45482c3006e00c4572885f0e0a0bd40db860f0d9e151c33a878f113623cc44b8481060900de01e82c30baa00b44028a3f13b60d8c49288f311c6115444b8663097a0ea4303834a806b008c4e6403185862b9442f87050d9e226c2a3815b089609b2011c03d0046223401a83270062017c448804110ca2ecc50d4031807a008c446803508ea00dc4488597006100de011888d006a01043868865152e22a2018c32706a6030c6bc829e804700dc0168805147e00d4365869b007600c42ea8049113e00fc454870d11220c840118a0b0dce068c2b98bea807f00f401a86cb064e00fa024c03d006200ec10086a9059a00dc016880513b6200c3e080350d961a6c256845b032622a456a853309220f343df8481112e0ea423c84fd126d00c601a803d1146041c50583270d9624dc018895109da226a01dc03505fa222402b8035007a224419088890d960bf415b8d5b1bba0c8c6de80c1017e048411e4037806e223417682f1009a224201bc035006e222417b82fb112221941a98d78806f00d415e803d0076046456840358db200f40248bdb043a01043868865115200d417b82ed111222340f880f9056a07ac24680d312fa1fdc1ee81c1152606ac2e1820a806b01241888bdb0e1a22a4020886508421b6410e8333111e00f40168803101e27ac3c8877100b222343548345055e0b6416d81d715ca089c57d836f1146098c02d8889050e00d40db8a5f0e2e08640a2803680b700f4572827315f6228c2de82e903de08943038063035a1e3c44b4059805a200c3e0804917b61c34454804110ca1b6410e803d056a245c0468059111205640f880f901a603c425686a70fee046c0e0824480b301245ed804110ca0ad4016880f0ee2200c3e0803d0e1a22a421086d9043a0a1c02c805b1146175410981d70f2e2b7c070889f184214cc56a405b85922b6202cc6d9043a06b40db8ad91145012602c88910092223402d82f10175016e01e80591122223c02d88a9012e01244468aeb1146064c44f86a3112600b4401880f100a27ac3b889db147e2aa412b80e103ae02942ea81b70156219405e839305060864023811f095213545e88896817b1c2c0c540ab836e17542608c2f01c6051c6298720814b222425585bd054a344c11586f5071602ac033815503220b8204bc22f04c207940a9826f1bae1b9a024c05911220ff401e847500be0ad400c8097009202f40ac405f820e01e4242843501821db202dc03d0d8a00fa02cc03d08421c34454803f95aa3784373895109d6233201ec03d11221c5c01f405780820c9c2d9403f80b2181c01e8891007e0bb40168805147e1c344548057114e010443286150c46306c44d8af90a1a14fc44b84db04d5016602b88a700b200f444884750e1a22a401f82ed005a108402088650d4a1b9c372850d0a3a226c075887f0c72228c44f809114f212b41d982a7112d016602b88a7007a224401f82ed005a200c4f5842111121f2c44788a7064e24dc373850d0c2a0a4a01fc03d11221c344548057114e108402088650d36223402c805b1112173c17b802d100620144ed803f112e005425e8117113e116c419824f0af6138a02dc057114e223401e88910082219421080d3018e26940e0811480b300f455e403f807a224402b88a708421c3445481390082219434d84db0cfa227c04884ad08b6016402d8099007e11441e18b990ae1016e1b586010e0614fc149889b088e15c202cc72306d633e202bc9c5007b00f44538707007a229c4548711014a00f44538893104e017c43280d5005a200c02c888d00662224152853104f6223c18886bd055e042402d889f114621fc02b838502dd01660168805147e203c3b8803d114e18641af8c2d03ae016444485cf1afe228c0b788f30a8e05b20b7c3910822137442d861f029714fc44d40d585f60bcc444888d00b30a941af805880bf00f4453869b0e7a062c447814b0d7a2234157805f05e21ad44448057054a228c2d089250b7e11542f680b7112e134c44f845b059d017e39e888f02962234157803d114e1af418b818b141200b440189eb00b6228c02b888900222b6c318834304be168202dc805102e28fc40186a50d36171c2ba860f0b1e1fe423b86dc807b1a5401e86cb064224dc15b848912a2068c30a889b02de13c201ec05b1112017c1b98bdb05821c2c01e405f86e6017c5ed89fb0dda188c6eb405f80b62234026802d100a28fc4518889054a017c30386e315662be40d68897147217b449e838b04fa07fa02fca3300b612ac44482a50db20dcc5ed86f507161b9c5ba81550d921b1c0c8829280b71b6402d84a90972130425684bd10ca227c44b845f00be113c286888d03a20a4c00888f30c2a1f6202dc88f08ea035445489b700b622341788011055e00b4318880313d6305c56d405b80b6186454d822f04ea13ac44d40d5911e1a6c23a82ad111a) (ReplayFast.packedGroup 6 0x10e28c84d91485000e362800313f601cc286806c8007000c5328073008601b636c82928087000c2868a648007000c03986c50c46010c04b8bc70a7e027a021c623000601cc362804305da029400b840f012a2692021c0830d4a01b405585c70d32054c311861d0c0e000c03985cb0d6e201451f80bb017a005c20780951596010c57c8828817b1b1429f846903fa010457c814908e102ee039812b002e103c04a828b18060e7c153406d8c46000c03986c5017602f4360826b0a1a078c00b840f012a01b205ec5430a7e005c2078095171e0e84256898b10a502ee31180730176150c29f8b8f09662b2a05dc00300e61b143608c4f08e2052425984bd03c604b44c440b38b8e0232055c6230c3a000c03986c519b2029629f850d013f15ac0598684811b1a9434c8b528107054c31180730d8a2b541d7853f15822f2400b840f012a2e3c34c86a707460e7c2f0813510761f5c2e281d71596300c259809e800701cc36284a90106150c29f855514de0234311815315822f2400b840f012a2e3c14586990d4e0e8c1cf84db09b22b2c21d85d300061f5c09a8c0303ae027e14382f7036e2ae2046c0830aaa2992041c6c501061584450400380063362041c0730db2029404187050c820272041c0730106023404f8097013a15b204fc08300e61b6404f804108e20624052c56d05460a4a04fc08300e6027c26c818903c615b204fc073013e03cc0fe409f81060234039862305160a8c04ec2350009020e03986c5013a07f44f68519068213642b6862302aa063c0998083108a0a2a04ec0730db202742868292813b02740208471007615b204ec6c500e6025c342856c812f143428e8bc681170a6c49040038752000a03dc339125101ce30a8a6500e31484002406d87420e7c25484ad00e61ff2026c04d1161018e38888c680b7036400240598196001202bcded006a22c40208a8a80a7004c29d404d808237b2024c2df000900ae015800c807f15cc2ba881e807705fc002403586620012018c51b00090036009800d110d00b619f8004804f135c170864680470614002401983460062010c0db0009006e27a80048027033c002400f910a26646fc8918800b00c41b98005114e2f6c4538013113a003c37386e90c2a144a007c8a7002622743638dd70a26304a002c59f000a1c440188013113a229c00785130219003e01886151465001601a802d100627ac0188013113a009c44686a9000a2224007834306b20d84492888f0f2a0abc16d80e1004201b400d402189b22a32007c031000a22241528027111a1aa401a802d10061f04009889d0b42219400785330a7e150c44f801b096e125c0108d690619008626b844f013e01c4375400f8062003c4518035005a200c3ef8013113a216c38287950c620b0c1048057113e35a426b879e800b00c400788a3006a00b44028a3f0076229c00281e5055223cc6bf89250a8e0b0c38240058062004c44e8021111e001434586cf0d9a226c22585170dee18a414c801e804300ec4538031001e228c01a802d100a28fc1ac831b0aca0e3c6bf8795011611fa002c027111a1aa40188035005a200c4f58013055e00fc011867315ca00840ee8631158e001416e4023807e009c4468031006a00b440189eb068601ec56d815b02c2008a01fc03b114e003c45185d5004e22343548035005a201451f880313d60bd46bf857315ca0ebc5988134807700c41b980130d8a2f6c32140278062009c01f803b111100fe1af84110a56345a01dc0310c3200ec29f889b0896150c00788a30d3200d40168805147e00fc67986890c52181c0ad8dbb03f204d201fc031004e0d7c208403b804e00c41af885b0821009e018835f001e228c01a802d100a28fc0f282a511e622242a38a9b0e0a229c6bf82c2801f00c4009889d007e229c388870711520124007835f004e0aa447982970a8e09544ec88570075009e018803f114e1c1c4548711001e0d7c024816e801f003c444804d00b200fc453870711521c44009889d00622234428801100ae18c412f8ac700720a12007c059007e229c38388a90e221a5c01a80310026227415285e90f1a231400786d5112e115402b8865124a227c01380f71119013602c803f114e1c1c4548711006a00b44018031002622740268889054a1e3402982c1001e225c432888d00ae12d444f4059809200fc453870711521c440188013113a187c44d850b0a7e1bdc3268206809b00fc453870711521c44018804d111a0d7c3a0404d840200fc453870711521c44009889d00620b34428804d00ae158c14240578e66027400a404d802617c2024c035007e229c38388a900621864446871110fe227c34b8613002622742c08505112e0f641f780f7158e219201fc695006100f615587408077031444d403785722d3201ac013113a00dc01a803106e6004c44e814f17b62aea01ac0310026227401d88a9006a222406b886505e62234077835f054a104201dc03b140100d60098035113900ee009889d00620ccc0a78037911200d606b82fb10c900c64488a8f11221c5c01a88a30d3200c42ba86a51122004c44e8713114e154c3628a65007600dc44f853f0d82136426b8865112e0be465a831280771ccc2658253002900de53286150c0500d644880130e261c5c38688a70aa63282018c8910026227438988a70e2e)))) (q (q (q (ReplayFast.packedGroup 6 0x17613b805d05920b0202ec03100b901ae1458bc680bb06b400382770856181c00181fd056a05340e581d3051e0eb42ff85fb15661f4c3e08165001a14cc2ab80d503de017410c8b9505ce03846c1807a80bb087c10d8664800f09dc215800301ae001c0a681c10392072c19d81d2800f02dc13b842b09fa000c0fe8007034208a41d680ef03a5001e07c84ad0d361a9c246800700060244153806b079e059413d80f90c0e073c0dd809912f6017429a822d0446192c0eb800d034e03d60c5818919b102de13b80f512f602dc391809908aa04fc5a240b784ee02dc003800303da2e240fc81658e1a1fea05bc27701ea25ec07c848d000e10ac27585570aaa080c0b280b70132241c0cc868d03ed05960b08243026f1c4c5e340f584ee03e435384fd02f203d4431854b00d60f3c259803103fa1a6c09b816504f714cc6574277802609ea137c26f04ee14ea13ec19d03f109ee137853b0036020213cc44f09020fea13bc2fb115a015c062427584de30d44354049818a00f40fe83730252008c1c982a500260124137c2f105e6219a024c42b000602fc094826f0c261ab4383834f110a231c48c89990baa01244f989aa84df1c1c615426b8d12062c0c4826587da0c1a0d2c19311e6272c0f1858703ee07d4183818b031206941f683d9089210ac32f42138ed6084a131c023006a0e4a0fdc263136e064c0fb800d03c6076c0ce88f3013209944fd89d109d6185420783ed012a005c1b48307088216f40fd4269875206dc39542658c461134331402987e200a41fc42638e16000a054c0a908ad097e24089c084b70a944c7425580820292129c003126109460c98ac4849f119c26580d50941091600187fa847b1204322423583d6063c0fd422f8c6207d2115c05b19fd089e29980d51b8624a210ec0c10ada037e1048bc68183060c06040618bda113c04c897b043a018406f846c843b25ec2f680df06f108664bd8e08841f0584136420d833207da0a1c199013100160a1800482eb05d4002418383060012104c51f000901be037800482830504002413f827e001203ac075000904de09b8004827704ec0024181830200120bec17d0009081e18f800480ef01dc0024125824a0012093c12700090226377808884071bbc2a8400d8dfe00320fcc703001907de380800c83eb1c1400641ef8a8e00320f5c3670019078e1b1800c83b70d8400641cf86d600320ddc36d001906ce2a4800c834b153400641a386b200320cec35f00190666320800c832f18e40064193858600320c8c6fd0019063e1b2800c83171b3c00641898d9a00320c3c6d10019039663b80e4830b0834107417f8bb209920bbc4bd073505ce2e888d682df363c25240f18d6603c20b6c6a1149905a625d8a0682b712f43a64159896e0672042c2690109055634c872e82a71abc52b414f8d5e0c4a0a5c6a91375034606883bc8293041c1ed414589b605a209cc35f033104d633c82d282671a94284412d85de1d82095c2fb08f5047e359863281270114049411b8bd2106a08cc4bf0755045e38789f4822b143456e410d8bce16a2084c31b15c103de15f81a4814302845fe40f385f20bcc47540f1896e03a416840ef81f2253424683d881d714fc00640b1856a323c05882e481bf112c68740db8efe084a06cc325000903562a1800c819f0dcc00280d5019e09e206ac0db131902d605a865e819725bc1c184550ccd03164bb82110e81030e2298d20818315b405fc50f0009019622782e107ae13440fa83f90ae2019445a8b48817b145400240bb8866001201ec31b007902ae0108c4e814b00840fe409f853a24c204bc2030c0901ce29e883680db130432b4049869a05ca021c44f0cc9000e00186c90091000e001800d00860dfc001800d008601b42ce802d0dd901b636380710dc9010e021837300e601b42e385cf0bdd01b634a80730086025c28e809f0baa174c601806d116d027e2e2831d1186113c1e04097812e13a421b409780e6010c2ea8c3a811b171c2e788c280e7010c0398519098602342e685c709d2011c4b2408d80e6146402185c5153a15a421b8623012e2f22039c04300e62a7404f86231792005c2078095073e174c3e782a70119027e0398a9d054a010c2e280470cce16642258cd9012f174c5654073854a010c2e285cd0b8e13a4023866712ca112c0398aca8087010c30a86c713a1020e0db8d4480e718542058581093501b6227848112c5011e152878c8087010c03684368087188c207804308e201cc0238083180602362de82a50dea0b843ca818d00ce07ba041c003001a1a8c02184710c46103c00b80950fea01cc02380831a862f2434c86b702a6187430381b71506023421d878f03b62b2c1de8b8e811b025400b840f074214644fa84d7099624dc5658b8f1956014413b40838c46103c00b8095073e0e8c0a9861d103e06ec24240738c460bec1798c031a860ccc16040478c46103c00b809500861fd45e481530c0e02342e581ad18060a9419982cb0dea1a340c289ed01bd010e3118017081e02541ce839f07422f2434c81530c0e010c21d8073095212b425e8b8f15962bdc0d9844f054e0fcc6a185751806011c5f481b705e2077419440738316188c2078017012a0e7c5e48699000600340cb833312ee0e4c0bb8d430c9e196413982a51562300c0fd82ad085d) (ReplayFast.packedGroup 6 0x1c0f3866309d6080c0c840298026000c442826f0052000c442826f015a231c4b48083006100a60018029006300c44c84029800602b44a9885d000e11d401484db013e221402388c7007700cc00d88fe805311d405d844f015a1634003807f0052024401d8047019100ee001803a80ff11d422780030bda01fc04880c9007724c404f870d007603540f3407f800617b4463844f0aea171c352807f1262032600188c7036e171c352869901b6006c33188ff050623cc0ee81d1157212b44cc407f836e113c34c870d050e032403f86b681b7000c318819701fe1c3400d893080532d6c01440c9889e000c26084ad110a266406a81450332198c13981f4815b02b42e080ba815b000c01889910d32001c27e80ad0d4608f44b485d3097a0ea45ee86b6815b000c01889910d32001c27e823d12d2174c25e83a902f226640b2818b03120a4a051c661000f000c00b803d000e01ee3868930800f000c01e8b2f007a000c0188991017e090c5bb89a7085630ac2fd807b0192231c00386070982172c09c407b800602fc01e8b77000e181c27e8031034100f63838017826e10ac00b81650d16062c0c48100802f02fc00180171332028c02e803d00f602560fa81ef11e5005e07a805d089e005c0af8665012a0aa447980ef03de07d204ac5ff02c602b42e78094815b01742278665050617f42ff8003082e00340eb82710aaa07bc04c80ad04f20e9406d85d5134e1c4c49640db82c2001c30380030242269c0db80da824308042fe81610bfe000c02e80070856181c27e81a7024209320d3c2010e2624b412584090425058e02e8003089e058c10c81ef0019058e46387131161057e2e28095800e13f4018884703f901ee02e803d00f5005e00180f500ba001c21581d3002e171427e8031108e099a00bc017012a103c1ce83ed089e19941f881e509b601aa07ac05d089e10ac30985e7037a0fb400b80950cca0e741f883f50aaa136c05681f501de01aa02ec42b00ba184c09b80bf037a005c04a83a3074204045c780f5034d040604a83ed01aa127c25384d303ea057c035819d020103d602e8613085602fc56580031856081434d813704b2001c22d80f510660c6418b8533178e058c63642058856017430980bf0062214a0d3c045005503d634b805d0c26001c215860709fa17244028713102e2f1c36e80490d7a068c636405d826e10ac0d380f50062263402e800709fa0594423899680bb069c21585c5192e0f04135805d1185069e21581a70b8a325c2e983c1032609ac02e88b6834f001c01881a70856072409b816512c210144af41c98316062456541a7800600c46b981a7097a07f20d3c0070c0e13f40d286b7100a069c1d481fc834f181c27e838103f9069633a867703fa0ea40b641a19ae625a44d389910ba612f41d48381100a1adc33a867702d905e6353845b14561ada0b2c0d50019058e0d181f4829b035424a4121889e0adc2408665001a07dc20b82710aaa08d40da800b015a09e41e584830241012601a8740807b00c42278137007a179c33282a911e625741c180ef02c6079c2688048807b04dc06481390036023409b80c9029a0d0c01e81e504c501a644288ff12321304156403d807a00c40fe813906e6001c001825d006a004c034810a829b000c02b814d02a3078c07788f3067901a66c284fd025201a4482886d106a00ca085c607110a269c12188ff1ae6172c0db8dbb03ba1f4c3ee89eb0ee2042c16b414d8e0e231a09fc2af02b104e609f81390cb2098a09fc031026e10ac001844f0192120433281e5027e03440e98035018a01240d28786827f120409f414b989e12f443a413981f200c40fe8373026e181c00181390cca0794154813f006a0314094874101de1c1c0a0c8c7134e052c4b4413f885604dc08386130056184c05f8707052504e632d8262826f193c131842b0bf602fc09b829281ff231c00888fe81fb072c0e9814c800f001c13b8013016e03e6152826281df078c0ed8098819317b42278a20816f03cc43782ed10d501762de800d03ee155c0b1865c805709ac0158264800f09dc215800300ba001c1d6814102a2193c10281d2800f001c05b842b0192184c066c0bf00d5032613b86a5019a000c00380b701920174215860701f2171c07e806b03a613bc285815103fa03bc318864b044a07b42d680890fc228fc0fc8af9037628c404540fd800603242ff85fb01dd03e644082f9125903be383800c80cf1994116845500cd03360018007016e032413b842b09d6155c03585fb019a19944bd870703dd033613b80030856001c05b84eb00d6184c0b085fb0bfe0eb406484fd019a13ac077870701a903be215806b142e016c20940cd8bda17140018009078e1c1c06a81f7065a063c1268baf0e261af44968921019a1eec0fe40c99b6e24c205bc05d000e09dc2158003054a0b0405b80ef12de0d741c2813908aa04fc0a0801501f213ac2aa8203019203f407f41418b7a07c411240f984ee0b04003805d01de0e144b7845503ce000c09f8139054a02dc21580150192348c01884de819303240f480f8827f0a940a0887281f31c1c40940c9854a2eac11285e90e0e204c15f80c90b12074a077c2a504b60c241c88411031a05ec2ac81ed149228c4111801500ce00240818cd705a902de0ce807b872210442ac819903e9)) (q (ReplayFast.packedGroup 6 0x27ac3e089b5068605fa00bc061007e005c00f803d115a015c058403d8032183c34c803f0d520bcc01e804103ea06640c98795011a015c1c786550ada079c27e84a90d6e201440b8043079222ba020c03f03c623cc04a403d85e61aa430786990a6607bc06a88bf096e03a44798031007a1adc0218803100a22bc3e08a3f102e0c5c35e882509261b7445e84590d0213f42c78057074a0e3c2ae848a807b17142e38160806307bc47980d5117e0d0c0d180ef032222bc22a8665055e048200fc019002e183c030803f05f600c40378061002e00f400c803f00620bec30781ef01aa23cc00f85cb02c2064c04884810d120f642018440803f01840828017003200fc018803d01aa02e40f788f3095212dc055806d1222113c18b86bd00821d4c27e80ed0f2a06640808663080e062400f40b9817200fa01ec019007e00c417d860f007a01be0fa81990f2a064c2e584a90f3e02aa01ec019007e00c417d81b70baa183c34c81ef01aa2dc4479806f007a23dc25b85cb0d6e064c0cd880f03ee0f6447787710d1211040eb819e807b00c417d81b70baa183c34c8179007a172c54186b70336203c0fb83d90ee21a2422081d7033e058c4b0403d85f606dc3078699095212dc26080ab1222213401e82af062e1af42ba8d7f03ba2cac3a987d3051227ac5208adb1aba1394232834880df006401f80d500620bec307818700de23dc25b85cb012101be0c3803f003200c40bc81f680630bec30781e301de063401880fd0b9611540c988f3034d00c60f188f3033a03545b8819101de06340f1834305f606dc2ea860f0d3200c42e586b71006203c40289eb0ee228fc17a857303360f6422081d7033e352c477401780c200fc00b81e500de05fc04ac0190d3200fc1a181a3033a03bc45788ad031a1154157856d03ce069c00381930cce02342c2815909a222fa037c03f03ca05fc07581ef01de064422a83bf041e300a00bc03f009a00fc00b806f03ea06643ca81e5012901be0f7823302fd005e01f81a303c6005c0774031895202ac2278030802f00fc1b98c4b00de04a40bc845504da005c09b40fd895212c4055406180c200fc009807f10d503b625485710ad6113c06a88ec812b312c1c74061828e2a2c030803f01da008c01a838f02f20252076c03f004600640db85d505e2183c35486990686068c0f180ef0136004c438882310da0abc18b86bd02f2115447981a70a66035443e803109521adc401880513d61e0c3e08a3f08122b8c16d8301023e106407684e70e5102de06a887c80c300fc0118c4b0276098a026cc4b0161010e01a818703460adc0b3830a8083064c01e401f803e074a01fc021007e004c0fe80410e26083201fc02103c2010c02682b5007e03540298127013a018404c8455043901860dd8b92807f004c0fe801903d624c43078043009a24a401f85ed089e073c05b897b043228c43c681970332064c03080fc816f05d40f7866e8087008400c804d03d6004c43780b711d61aa40fe815b124205b449485ed089e010c0e7866f02ea060c0a18218839f02fc1048007178e05de0cb865e80871aa429981ef104a25ec3e0804307d105b606a84d10bda113c0f3856702ea02fc4bd8b4e82b7056c49889b702ed056e544880513b6183c0ad403f895a116c24680190d3224841ec85d3075200fc0b6858f0fa61b6c3aa81ce808717142e385d30326010c490412783da049a0e7c1f104a1063e02a81fc82cb075460140ff81aa061c0b281f90c62064c0c780fe836306640e740538312065c0b2404d80a601320a3c013041901360098147009a219a0a3c14700261c4c12a820c828f051c0f08930828f004c00c81470409069614181a4828f21bc010860f0baa1a640db81fd0982172c0c981471242113c2408665050606944d586a71252134406a868e834b203c0d88804828f183c26085cb0baa1a640db805107521e3c2c986750d4e06943ee87db17de141c3b887a507aa051c1f5879b0f661112106c4711109081600981eb014a11d402084710e26027a101c05b11b1039635385d50d3202cc60a80e4839f073c0fa41eb80aa02920f0c9b700e2074601686e8839b061c0f5820c8337120412f830501e905160f7856c807b113c240823d007a268a09dc38d03c608ca09cc1a303ed033e4db807113f5007611c82110289006609d88fb0272269c067892d003200740fd894b10aa004c68488811bba00cc461413b8272269c067892d066612144bb8d09027606040cd86e912de2e22018c0310ae105f601a817d071a0e4c0f188f2838306442b641a78ada00f4331417f989605fa0d0c0d503e905fe011838e82f318c4008819282cf0494011852e8273033c49680350271058e17986a9096e03a435b89f305b905860c98665060a115407a415f8686125c64d8533045d04460b38385087e044209cc711027102c60ce80b082a3060404c414587160e340f087948273033c4968741019e24b43838150826f008c02c856d039a0012093c1cf05c504862e28158820306740fb40f5832603bc135809081cf176413440e380a2038c07380e905e608540bf8de70e41036e06a81f881931a3460586e8815b0c1c0b283d88143014417d8a890ede2552048c19303ed020e47f807f833a00d40584075814201bc03a88bb047e204c162812714e5011e0e08dca8063) (ReplayFast.packedGroup 6 0x196383801f019216f4038802500f500ae0648193008a02b422780b9012600aa005c481018a002c03240d1889e07940148666815b02b4064819301a209aa056c0c9032602b205ac7170e1602d401f80b50e2e13da07ac0210e22027a05ac70b01ea1c4405a4025806a01dc04182bb004a0e7207ac4810326066c05c82a901e903f602b80830fc90376017816a80a30e541cb89350156014205ac0c90326011406e826b016a0034183808d03660f62028cba50bb201446c4400999c2002207bcb09001103c6086800880cb019400440ed918a0022073c29100110396084800880bf017c00440e38542002201bc0370011021e043800881c3310c00440398072002206ec149001101e603c800881a308c400440cf8d2a0022049c0930011032e08d80088193041c00440c58cfe0022022c0450011030e3bd8008817b06f400440bb8a6a002205cc1a9001102ce61b80088163356400440a99b160022050ca9f001102564ac800881231494004408f8b220022046cb770011020e5d98008804b00940044077960a002203ac613001101c62d2800880df0714004406d8bce0022034c61f0011018e2d1800880ab169c004404f8b060022026c581001100ee1cc80088053096400440278bd2002200fc1cb001100761db8008803317ac004400f884602a2004c0090e1600840fe800f00aa0022007c04d001e007c62582f1003a0202007c027001e007c06e400f8046007c6258019009a175400486a30d320084386820d098204bc401880513d628fc629800312a6003c0f282fd005200ec0bf806303be0d0c04d87190d0609040e38b8a801f006402685d5041a130401080090d4604bc40687a5100a314c40189eb0046007c62586990e1a254c48c81e502fe25dc1a1812900d2003c0b7859b027e0ef43cc804f07aa2ea403640298046312c1a98217017600a41c4803b04660494002403b80ee00ea026c009009a015600f870d00a901360048707003e013446381c304c50136038804c80db25a403681150a3a0984565406d989625a408a85f70dd9013662581150dda032411d804c80c722ec124404185f60bc4435403b903201d2014c071126d007e00f80278e0e002200fc0090d46006434c801f0e1a094c0018063020a01b401488c704de06dc2ea803b03fa010401380ab12d21adc028880f101a1cc43b887a5042a075c03788ff056a0314088823717c901be00c85d50d32002435186b7101a1e9440787710e6202841448051036e254c071810e8083007c004803b03fa0064001806d118e06dc031810504de00a435186990aea010405589690b0a02cc0aa80a10c0e0e9414186610af218c40a789988083007c004870d04a600ec0fe8063020a01b41378003118e0064014844f09ae19442b3817b0f2a23cc02088ff06b6101c52380f703e62e2421a40418a6600642ea81050006254c42e8009059a004402086311332198c29e86f1021500ee00c801f000601b44638063020a09bc260803b01ce25a201dc03b00c6130400c801f000601b446385d5020a09bc00486a3135620146298a3f10061f040db870d04a600a44a9885d07be113c06884810a722664299845b0082308407288ff01c2181c15a80c501960b9201dc01f000601b446380630012254c42e870d0076094a036c01f00121c3407c825280c7051c00fc70b0013002400f8c4b03ca01ba030c343026203ba004c0090e2201b400f81fb1bee018c036801f03f601844428019036e00240418607011e25a40b48035100a02c409586a911fd020e036801f03f60234041408f83261204061865f089203d2046c06305e21aa40368193003e07ec00c85d50d3206dc10080090972050435b8481034a066a031c009011e0234031408f811e007a046c06d03f6007a042c187027101b600f80090032004c0468091006a0dcc05881290e22077400882f1036e1a942e3869910ba2214263812b0b962ae4401860b050627ac042806d185e2462048c009003e0234031808f854a00d4037c38b00de0e4a046c013003e002400c86a50d320ccc05889b713a2181c4fd8615011a36ec51f8805025621ac4a082f116e6172a046c9b713a21854199895113f602f460182a50dea0e2c037c18101dd01b60c381a3040e07341c781f902ae0542030c17d003d01360d78164803f007c0268255007d013618187170011012602c8202807f2f6c4db803d83a227f4373401f803e095401e401f803e2a8406b801e807b13dc004401f801213dc38a80178026027a004c03f019e0024024803e8013002401f81e3011e098a004c03f0032018400b801f001200f40ce827d03ea062c0c48c2b0052066422586d2807b231c01e88fe8013007c0308017118e0bec00c85d512a621740828699007e14cc0f780d5133212dc35386b710061f0402088ff033a00a447982b5191e0b94208839103e60384081855d155e002408b89908083175434c86a705f612dc35b8805147e318c40187c1036e03a408f80f1092e124c0ec81dd0d0211845f4859508e61cdc6d5401f807e01340308017118e00642ea8699007e23fc00f803d807a05e40fa403d8d520bec2ea89530d320d0c0d180ef1232026c07e82af0d6e05644018805133227ac4ed8a3f0e320b6c0dc828d01c2093c4c8401f91fe1aa446382fb0a6607bc06a8233133212dc07486b71006))) (q (q (ReplayFast.packedGroup 5 0x2da40c2402b80161a942e78005004a1adc40189eb002218c40ee8875008624241578adb02c60d0c0d0896080470214436400180161a5c3528019000a0054388802500b200f402b88b310ce09d40998803101e20144f587830e62276c02286bd185e014c45f814d01aa07f401180e101520c5c2378001094e03ec47940238016001400a814d03fa27ac61786bd05fa1e0c0148317000223cc0f180d501b607d434486530c9e018a000c00b055e0dcc011838f068603bc030830101360004025811909ce00ac0894029805207940ca802f02d5014e00587c10b9a1a941e7813f01d2057a017c00b000a00540a68053005e02cc02a82470d12076c06d4045808622ba01ec005004e0a9405d803d023a0e4201ec2a5017601141c2803c808b00143d640198e0e016c01a801900be0114005833306362464178843913d6200c5748ac6808b033c02240198e0e006401ac0cf11fd00663838019006a1c2c0058707041a033c42e895300cb00cc052405b800a033c4b4401980161aac00280cf12d2231c44285cd003e039401380e7011e0a94179891903ae006412b8ced13d62664401812f0e16132c233806701461d7a00cc01900150166002805b116d00d601a802d01c20014010802903ca016202fc0fd018e007c002802701a603dc06b809480b700d40028a3d15e5016606e80548007000c4cc40518006231a026c00b03ba004431881f501d603540f7802904da1154225809900a201245c7804d0312025a028c1c91596013404b40498016173435285c9079e12cc401815313d61f7c09a82d909f20d0c340860d03e90096005801511da0534012403d854a0014077845501da199402e81c08063002c352805110e10096055814b10f500160678004803309fc04440058026009400d8019006a00f4005802306e6113c0368129002218c405c865f0cca001c47982a90ada05742a08005017a01f200cc049003200c44634049806a01ec2814019806a0062018c0810d2e00d401180f9089e01b44338707006215b41048007017e05dc6014031806207bc297401d803a10c201ec06d01a100de0c58036804b00d438880831715006600c801f004a01dc3488070805b0164027805b074500ae09181708017004c010800b0056017c2438281005a01e401e402b80260124015800b009201fc07a4049802600840248707013d012601a80830e0e2e2a005c0b50006002a022c0831b4d005e024822a801702d401580b500420194383801700261a8c005806f1715002e0228021019202c402280c900e20e940618007004600844c8820d098223fc00589990cde116c0748533044228d203dc0590151) (ReplayFast.packedGroup 4 0x242278017000e01a403a806b031603ac006856d0332027200bc001089e01b401c865f032e06640da80a7002e2f1c104801c802f03ac06040058002002c0048019004207f401380cb003e005c0458ae910061f04113800500d201ac0c5800d001201740cc864d013a04f2002c0010009005e000801701e2033200bc0010012113c00b866701c6199403a806b033203ac039809d0cdd00660048001007e13da00bc29512f602740a24011804200040c7400f802e036402781e9008e082c0d5400980021c343858244800b028400b4003805a00ea000c00300360002001c70b00fe00060098001006a003c00c8001001208340058201000a00541b9805b010e336c067800310ba053407f81fd00660384014400f80320004004803d00a100260008009019e22140058373010e004431880cf10ba019400280e1189602440f2816b001e198a004c00b0002006400280cf118e007c013808f054a02bc0cc800903fe018c038808d00d220f401b40018102002c34b86a50032001400080110082173c0ee863100621c4401286b71006203c4f587310ee200ac0248023055e2b6c16e8343009a07d40b980b68047002c0028019004a004431880410046002c0ee8005002a04b44ff81ad005e20d4488814d03fa00cc014cc4b005100be141831b0346)) (q (ReplayFast.packedGroup 2 0x6fa001c7130003000443780050a7603cc0138001003e0ad416580cb001e000a002c00b0002002400c802103fa1a6c43784c100221a9441c891d000a22c42e780330d6e23ac40187c1000e022c00a82270362027400680170ada19bc22a844b1a5627840354017800202fc06f400d832e062400640078002) (ReplayFast.packedGroup 0 0x26008400180010502))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  intro h14 h60 h64 h74 h90 h92 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,(R u37 Z1880 37),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z306 7),Z3954,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),(R Z2143 u10 10),(R u57 Z2926 57)⟩,⟨⟨Z540,Z4049,Z540,Z540⟩,Z1470,Z2335,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z798,Z4128,Z798,Z798⟩,Z1627,(R u121 Z2519 121),Z3579⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1002,(R u101 Z1934 101),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z341 7),(R Z3973 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u120 Z1224 120),(R Z2219 u123 123),(R u57 Z2954 57)⟩,⟨⟨Z599,Z4067,Z599,Z599⟩,Z1530,Z2371,Z3322⟩,⟨⟨(R u65 Z847 65),Z4151,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1070 u69 69),(R u101 (R u71 Z2000 71) 101),(R u120 Z2841 120)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3992,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u121 Z1277 121),(R u60 Z2239 60),(R u57 Z3123 57)⟩,⟨⟨Z698,Z4086,Z698,Z698⟩,Z1546,Z2412,Z3384⟩,⟨(R u90 Z892 90),Z1758,(R Z2645 u123 123),Z3716⟩⟩,⟨⟨⟨Z186,Z3937,Z186,Z186⟩,Z1128,(R u57 Z2076 57),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z493,Z4011,Z493,Z493⟩,Z1384,Z2276,Z3193⟩,⟨⟨(R u71 Z749 71),Z4106,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1588,Z2472,Z3500⟩,⟨Z932,Z1822,(R u120 Z2679 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,(R u101 Z1891 101),Z2758⟩,⟨⟨(R u71 Z319 71),(R Z3960 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1194,(R u74 Z2161 74),(R u121 Z2939 121)⟩,⟨⟨Z554,Z4053,Z554,Z554⟩,Z1495,(R Z2353 u14 14),(R u64 Z3267 64)⟩,⟨⟨Z802,Z4132,Z802,Z802⟩,(R Z1653 u92 92),(R u121 Z2532 121),Z3596⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3898 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1020 u92 92),(R u101 Z1938 101),Z2796⟩,⟨⟨(R u71 Z364 71),(R Z3979 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1228 120),Z2223,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z635,Z4071,Z635,Z635⟩,Z1534,Z2375,Z3328⟩,⟨⟨(R u65 Z856 65),Z4157,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1726,(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,Z1076,(R u120 Z2049 120),Z2858⟩,⟨⟨(R u74 Z470 74),Z3998,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u90 (R u74 Z1331 74) 90),(R u60 Z2243 60),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z716 7),Z4090,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1564,Z2420,Z3390⟩,⟨(R u90 Z904 90),Z1762,Z2650,Z3724⟩⟩,⟨⟨⟨Z190,Z3941,Z190,Z190⟩,(R u7 Z1139 7),(R u121 Z2096 121),(R u57 Z2914 57)⟩,⟨⟨Z503,Z4034,Z503,Z503⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2291 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z775,Z4112,Z775,Z775⟩,Z1595,Z2483,Z3508⟩,⟨Z945,Z1843,(R u120 Z2686 120),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z987,(R u101 Z1898 101),Z2772⟩,⟨⟨(R u71 Z327 71),(R Z3965 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 Z1212 120),Z2191,(R u121 Z2943 121)⟩,⟨⟨Z571,Z4057,Z571,Z571⟩,Z1500,Z2361,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z806,Z4138,Z806,Z806⟩,(R (R Z1657 u92 92) u128 128),Z2563,Z3619⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3905,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1025,Z1957,Z2806⟩,⟨⟨(R u71 Z368 71),Z3984,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1250 57),(R u60 Z2229 60),(R u57 Z3014 57)⟩,⟨⟨(R Z651 u69 69),Z4077,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u90 Z1538 90),Z2380,Z3339⟩,⟨Z868,Z1732,Z2615,Z3689⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,Z1098,Z2055,(R u120 Z2891 120)⟩,⟨⟨(R u74 Z479 74),Z4003,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1353,Z2254,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z725 7),Z4094,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1577,Z2434,Z3437⟩,⟨(R u90 Z908 90),Z1787,Z2657,Z3763⟩⟩,⟨⟨⟨Z288,Z3946,Z288,Z288⟩,(R u71 Z1161 71),(R u121 Z2109 121),(R u57 Z2918 57)⟩,⟨⟨Z522,Z4039,Z522,Z522⟩,(R u60 Z1403 60),(R u101 Z2311 101),(R u64 Z3220 64)⟩,⟨⟨(R Z782 u14 14),Z4116,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1605,(R Z2487 u128 128),Z3515⟩,⟨Z952,Z1865,(R u37 Z2703 37),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z996,(R u37 Z1910 37),Z2784⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3969 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1219,Z2196,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z577,Z4063,Z577,Z577⟩,Z1515,Z2367,Z3318⟩,⟨⟨Z833,Z4145,Z833,Z833⟩,(R u37 (R u1 Z1677 1) 37),Z2570,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3909,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1053,(R u37 (R u7 Z1974 7) 37),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z398 1),Z3988,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 (R u90 Z1270 90) 121),(R u60 Z2235 60),Z3105⟩,⟨⟨(R u74 Z689 74),Z4082,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1542,Z2394,Z3357⟩,⟨Z880,Z1752,Z2639,Z3708⟩⟩,⟨⟨⟨Z181,Z3929,Z181,Z181⟩,Z1113,Z2064,(R u120 Z2898 120)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4007,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1363,Z2262,Z3158⟩,⟨⟨(R u71 Z742 71),Z4102,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1583,Z2465,Z3469⟩,⟨Z919,Z1813,(R u60 Z2667 60),Z3780⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3950,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1169 71),Z2138,(R u57 Z2922 57)⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,(R u60 Z1413 60),(R u101 Z2320 101),Z3252⟩,⟨⟨Z791,Z4120,Z791,Z791⟩,(R u64 Z1616 64),(R u57 Z2497 57),Z3574⟩,⟨Z961,Z1869,Z2722,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,Z973,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z315 7),Z3955,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1182,Z2148,(R u57 Z2927 57)⟩,⟨⟨Z541,Z4050,Z541,Z541⟩,Z1475,Z2340,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z799,Z4129,Z799,Z799⟩,Z1634,(R u121 Z2523 121),Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3895,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1017 u92 92),(R u101 Z1935 101),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z342 7),(R Z3974 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1225,(R Z2220 u123 123),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4068,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u90 Z1531 90),Z2372,Z3324⟩,⟨⟨(R u65 Z849 65),Z4152,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3918,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),Z2011,Z2843⟩,⟨⟨(R u65 Z424 65),Z3993,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1279 121),(R u60 Z2240 60),(R u57 Z3124 57)⟩,⟨⟨Z702,Z4087,Z702,Z702⟩,Z1553,Z2414,Z3385⟩,⟨(R u90 Z895 90),Z1759,(R Z2646 u123 123),Z3718⟩⟩,⟨⟨⟨Z187,Z3938,Z187,Z187⟩,Z1129,(R u57 Z2080 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,(R (R Z1389 u92 92) u123 123),(R u37 Z2278 37),Z3204⟩,⟨⟨(R u71 Z751 71),Z4107,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1589,Z2474,Z3501⟩,⟨Z935,Z1833,(R u120 Z2680 120),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R u101 Z1892 101),Z2760⟩,⟨⟨(R u71 Z320 71),(R Z3961 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1199,(R Z2164 u122 122),(R u121 Z2940 121)⟩,⟨⟨Z555,Z4054,Z555,Z555⟩,Z1496,Z2356,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z803,Z4133,Z803,Z803⟩,(R (R Z1654 u92 92) u128 128),Z2537,Z3608⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3900,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1021 u92 92),(R u101 Z1939 101),Z2797⟩,⟨⟨(R u71 Z365 71),Z3980,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1229,Z2225,(R u57 Z3010 57)⟩,⟨⟨Z644,Z4072,Z644,Z644⟩,Z1535,Z2376,Z3331⟩,⟨⟨Z859,Z4160,Z859,Z859⟩,Z1727,Z2594,Z3665⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,Z1080,(R u120 Z2051 120),(R u120 Z2886 120)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4000,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2250,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z720 7),Z4091,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1565,Z2424,Z3424⟩,⟨(R u90 Z905 90),Z1763,Z2651,Z3746⟩⟩,⟨⟨⟨Z191,Z3943,Z191,Z191⟩,(R u7 Z1148 7),(R u121 Z2100 121),(R u57 Z2915 57)⟩,⟨⟨Z509,Z4035,Z509,Z509⟩,(R Z1393 u123 123),(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨⟨Z776,Z4113,Z776,Z776⟩,Z1597,(R Z2484 u128 128),Z3509⟩,⟨Z947,Z1844,Z2689,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,(R u101 Z1899 101),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z328 71),(R Z3966 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1213,Z2193,(R u121 Z2944 121)⟩,⟨⟨(R Z572 u10 10),Z4058,(R Z572 u10 10),(R Z572 u10 10)⟩,Z1502,Z2362,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z811,Z4139,Z811,Z811⟩,(R (R Z1658 u92 92) u128 128),Z2564,Z3620⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3906,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1028,(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨⟨(R u71 Z369 71),Z3985,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1251 57),(R u60 Z2231 60),(R u57 Z3015 57)⟩,⟨⟨Z681,Z4078,Z681,Z681⟩,(R u90 Z1539 90),Z2382,Z3341⟩,⟨Z871,Z1734,Z2616,Z3691⟩⟩,⟨⟨⟨Z162,Z3926,Z162,Z162⟩,Z1102,(R u120 Z2056 120),(R u120 Z2892 120)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4004,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1355,Z2256,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z736 71),Z4099,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1580,Z2435,Z3439⟩,⟨(R u90 Z910 90),Z1788,(R u60 Z2661 60),Z3775⟩⟩,⟨⟨⟨Z289,Z3947,Z289,Z289⟩,(R u71 Z1163 71),Z2112,(R u57 Z2919 57)⟩,⟨⟨Z523,Z4040,Z523,Z523⟩,(R u60 Z1404 60),(R u101 Z2313 101),Z3231⟩,⟨⟨Z787,Z4117,Z787,Z787⟩,Z1606,Z2488,Z3534⟩,⟨Z954,Z1866,(R u37 Z2710 37),Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,Z997,(R u37 Z1913 37),Z2788⟩,⟨⟨Z334,(R Z3970 u14 14),Z334,Z334⟩,(R u120 Z1221 120),Z2201,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z579,Z4064,Z579,Z579⟩,(R u90 Z1527 90),Z2368,Z3319⟩,⟨⟨(R u65 Z840 65),Z4146,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 (R u1 Z1678 1) 37),Z2580,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z402 1),Z3989,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 (R u90 Z1271 90) 121),Z2236,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z691 74),Z4083,(R u74 Z691 74),(R u74 Z691 74)⟩,(R u90 Z1543 90),Z2406,Z3359⟩,⟨Z883,Z1753,(R Z2641 u123 123),Z3710⟩⟩,⟨⟨⟨Z182,Z3930,Z182,Z182⟩,Z1123,(R u57 Z2067 57),(R u120 Z2901 120)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4008,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1364,Z2267,(R u64 Z3161 64)⟩,⟨⟨(R u71 Z745 71),Z4103,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1584,Z2466,Z3479⟩,⟨Z922,Z1814,(R u120 Z2674 120),Z3782⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3951,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),(R Z2139 u10 10),(R u57 Z2923 57)⟩,⟨⟨Z532,Z4044,Z532,Z532⟩,(R u60 Z1414 60),Z2325,Z3253⟩,⟨⟨Z794,Z4121,Z794,Z794⟩,(R u64 Z1619 64),(R u57 Z2499 57),Z3575⟩,⟨Z964,Z1870,(R u101 Z2729 101),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z976,(R u101 Z1889 101),Z2748⟩,⟨⟨(R u7 Z316 7),Z3958,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1183,(R u74 Z2152 74),(R u57 Z2928 57)⟩,⟨⟨Z546,Z4051,Z546,Z546⟩,Z1487,Z2341,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z800,Z4130,Z800,Z800⟩,Z1635,(R u121 Z2525 121),Z3591⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3896,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1018 u92 92),(R u101 Z1936 101),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z362 71),(R Z3975 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 Z1226 120),(R Z2221 u123 123),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z628,Z4069,Z628,Z628⟩,(R u90 Z1532 90),Z2373,Z3325⟩,⟨⟨(R u65 Z853 65),Z4153,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1712,(R Z2591 u122 122),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1073 u69 69),(R Z2035 u56 56),Z2847⟩,⟨⟨(R u65 Z431 65),Z3994,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1280 121),Z2241,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z710 7),Z4088,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1554,Z2415,Z3386⟩,⟨(R u90 Z899 90),Z1760,Z2647,Z3721⟩⟩,⟨⟨⟨Z188,(R Z3939 u14 14),Z188,Z188⟩,(R u7 Z1135 7),Z2086,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z497,Z4015,Z497,Z497⟩,(R (R Z1390 u92 92) u123 123),(R u37 Z2281 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z754,Z4108,Z754,Z754⟩,Z1592,Z2479,Z3505⟩,⟨Z938,Z1839,Z2683,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,(R u101 Z1895 101),Z2770⟩,⟨⟨(R u71 Z321 71),(R Z3963 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1206 u56 56),Z2170,(R u121 Z2941 121)⟩,⟨⟨(R Z569 u10 10),Z4055,(R Z569 u10 10),(R Z569 u10 10)⟩,Z1497,Z2358,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z804,Z4134,Z804,Z804⟩,(R (R Z1655 u92 92) u128 128),Z2541,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3901,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1022 u92 92),(R u101 Z1940 101),Z2799⟩,⟨⟨(R u71 Z366 71),Z3982,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1235,(R u60 Z2226 60),(R u57 Z3012 57)⟩,⟨⟨(R Z646 u69 69),Z4073,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1536,Z2377,Z3335⟩,⟨⟨Z864,Z4161,Z864,Z864⟩,Z1728,Z2597,Z3666⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,Z1083,(R u120 Z2053 120),(R u120 Z2888 120)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4001,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1341,Z2251,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z722 7),Z4092,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1566,Z2427,Z3432⟩,⟨Z906,Z1765,(R u60 Z2655 60),Z3752⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3944,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u7 Z1149 7),(R u121 Z2102 121),(R u57 Z2916 57)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,(R u60 Z1401 60),(R u101 Z2307 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z777,Z4114,Z777,Z777⟩,Z1598,(R Z2485 u128 128),Z3510⟩,⟨Z948,Z1845,(R u120 Z2692 120),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,Z994,(R u101 Z1901 101),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z331 71),(R Z3967 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 Z1215 120),Z2194,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u74 Z573 74),Z4059,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1504,Z2365,(R u64 Z3280 64)⟩,⟨⟨(R u1 Z814 1),Z4140,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1666 1) 37),Z2565,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1032,(R u37 (R u7 Z1971 7) 37),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z370 71),Z3986,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2232,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R u74 Z683 74),Z4079,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1540,Z2385,Z3351⟩,⟨Z876,Z1749,Z2618,Z3696⟩⟩,⟨⟨⟨Z163,Z3927,Z163,Z163⟩,Z1109,(R u120 Z2057 120),(R u120 Z2895 120)⟩,⟨⟨(R u74 Z481 74),Z4005,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1358,Z2258,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z739 71),Z4100,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1581,Z2462,Z3441⟩,⟨Z913,Z1791,(R u60 Z2662 60),Z3776⟩⟩,⟨⟨⟨Z290,Z3948,Z290,Z290⟩,(R u71 Z1165 71),Z2117,(R u57 Z2920 57)⟩,⟨⟨Z525,Z4041,Z525,Z525⟩,Z1411,(R u101 Z2316 101),Z3237⟩,⟨⟨Z788,Z4118,Z788,Z788⟩,Z1608,(R u57 Z2490 57),Z3550⟩,⟨Z956,Z1867,(R u37 Z2712 37),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,Z999,(R u101 Z1932 101),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z339 7),(R Z3971 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1222,Z2214,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z583 74),Z4065,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1528,Z2369,Z3320⟩,⟨⟨(R u65 Z843 65),Z4147,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2583,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,(R u101 (R u71 Z1997 71) 101),(R u120 Z2837 120)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3990,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u121 Z1274 121),(R u60 Z2237 60),(R u57 Z3112 57)⟩,⟨⟨(R u74 Z695 74),Z4084,(R u74 Z695 74),(R u74 Z695 74)⟩,(R u90 Z1544 90),Z2409,Z3372⟩,⟨(R Z885 u26 26),Z1754,(R Z2642 u123 123),Z3712⟩⟩,⟨⟨⟨Z184,Z3935,Z184,Z184⟩,Z1124,(R u57 Z2070 57),(R u120 Z2904 120)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4009,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1365,(R Z2270 u124 124),Z3183⟩,⟨⟨(R u71 Z746 71),Z4104,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1585,Z2468,Z3488⟩,⟨Z926,Z1817,Z2676,Z3783⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3952,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),(R Z2140 u10 10),(R u57 Z2924 57)⟩,⟨⟨Z535,Z4045,Z535,Z535⟩,Z1447,Z2329,Z3257⟩,⟨⟨Z796,Z4122,Z796,Z796⟩,(R u64 Z1622 64),(R u57 Z2503 57),Z3577⟩,⟨Z966,(R u37 Z1873 37),(R u101 Z2732 101),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,Z978,(R u101 Z1890 101),Z2753⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3959,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1193,(R u74 Z2156 74),(R u57 Z2929 57)⟩,⟨⟨Z551,Z4052,Z551,Z551⟩,Z1494,Z2346,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z801,Z4131,Z801,Z801⟩,Z1640,(R u121 Z2529 121),Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3897 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1019,(R u101 Z1937 101),(R u120 Z2795 120)⟩,⟨⟨(R u71 Z363 71),(R Z3978 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u120 Z1227 120),(R Z2222 u123 123),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z631,Z4070,Z631,Z631⟩,(R u90 Z1533 90),Z2374,Z3327⟩,⟨⟨(R u65 Z854 65),Z4156,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1724,(R Z2592 u122 122),Z3661⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R Z1075 u69 69),Z2048,Z2850⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3997,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u90 Z1319 90),(R u60 Z2242 60),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z713 7),Z4089,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1560,Z2418,Z3388⟩,⟨(R u90 Z901 90),Z1761,(R u60 Z2649 60),Z3722⟩⟩,⟨⟨⟨Z189,Z3940,Z189,Z189⟩,(R u7 Z1137 7),(R u121 Z2093 121),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z499,Z4016,Z499,Z499⟩,(R (R Z1391 u92 92) u123 123),(R u37 Z2285 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z758,Z4109,Z758,Z758⟩,Z1594,(R Z2482 u128 128),Z3506⟩,⟨Z944,Z1842,(R u120 Z2685 120),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R u101 Z1896 101),Z2771⟩,⟨⟨(R u71 Z322 71),(R Z3964 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1210,Z2179,(R u121 Z2942 121)⟩,⟨⟨(R Z570 u10 10),Z4056,(R Z570 u10 10),(R Z570 u10 10)⟩,Z1498,Z2359,(R u64 Z3274 64)⟩,⟨⟨Z805,Z4135,Z805,Z805⟩,(R Z1656 u128 128),Z2562,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3902,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,(R u101 Z1941 101),Z2804⟩,⟨⟨(R u71 Z367 71),Z3983,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1248 57),Z2227,(R u57 Z3013 57)⟩,⟨⟨(R Z647 u69 69),Z4074,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u90 Z1537 90),Z2379,Z3337⟩,⟨⟨Z865,Z4167,Z865,Z865⟩,Z1730,Z2610,Z3670⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,Z1097,(R u120 Z2054 120),(R u120 Z2889 120)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4002,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1349,Z2253,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z723 7),Z4093,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1572,Z2432,Z3433⟩,⟨(R u90 Z907 90),Z1773,(R u60 Z2656 60),Z3756⟩⟩,⟨⟨⟨Z287,Z3945,Z287,Z287⟩,(R u71 Z1158 71),(R u121 Z2106 121),(R u57 Z2917 57)⟩,⟨⟨Z515,Z4038,Z515,Z515⟩,Z1402,(R u101 Z2310 101),Z3211⟩,⟨⟨(R Z780 u14 14),Z4115,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1600,(R Z2486 u128 128),Z3512⟩,⟨Z950,Z1849,(R Z2697 u124 124),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,Z995,(R u101 (R Z1904 u69 69) 101),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z332 71),(R Z3968 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1217 120),Z2195,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u74 Z574 74),Z4060,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1509,Z2366,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R u1 Z823 1),Z4141,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2567,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,(R u37 (R u7 Z1973 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z386,Z3987,Z386,Z386⟩,(R u121 (R u90 Z1268 90) 121),(R u60 Z2233 60),(R u60 Z3076 60)⟩,⟨⟨(R u74 Z685 74),Z4080,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1541,Z2392,Z3352⟩,⟨Z877,Z1750,Z2619,Z3701⟩⟩,⟨⟨⟨Z179,Z3928,Z179,Z179⟩,Z1111,Z2059,(R u120 Z2897 120)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4006,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1362,Z2260,Z3155⟩,⟨⟨(R u71 Z740 71),Z4101,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1582,Z2463,Z3446⟩,⟨Z917,Z1799,Z2663,Z3778⟩⟩,⟨⟨⟨Z293,Z3949,Z293,Z293⟩,(R u71 Z1167 71),Z2122,(R u57 Z2921 57)⟩,⟨⟨Z526,Z4042,Z526,Z526⟩,(R u60 Z1412 60),(R u101 Z2317 101),Z3251⟩,⟨⟨Z790,Z4119,Z790,Z790⟩,Z1614,(R u57 Z2493 57),Z3572⟩,⟨Z958,Z1868,(R u37 Z2719 37),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1000,(R u101 Z1933 101),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z340 7),(R Z3972 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u120 Z1223 120),(R Z2217 u123 123),(R u57 Z2952 57)⟩,⟨⟨(R Z597 u92 92),Z4066,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1529,Z2370,Z3321⟩,⟨⟨(R u65 Z845 65),Z4148,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2586,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1062,(R u101 (R u71 Z1999 71) 101),(R u120 Z2839 120)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3991,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u121 Z1276 121),Z2238,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z696 74),Z4085,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u90 Z1545 90),Z2411,Z3382⟩,⟨(R Z889 u26 26),Z1755,(R Z2644 u123 123),Z3713⟩⟩,⟨⟨⟨Z185,Z3936,Z185,Z185⟩,Z1126,(R u57 Z2074 57),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u74 Z488 74),Z4010,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1366,(R Z2273 u124 124),Z3192⟩,⟨⟨(R u71 Z748 71),Z4105,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1586,Z2470,Z3495⟩,⟨Z930,Z1818,Z2677,Z3784⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1174 71),(R Z2141 u10 10),(R u57 Z2925 57)⟩,⟨⟨Z538,Z4048,Z538,Z538⟩,Z1469,Z2330,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z797,Z4123,Z797,Z797⟩,(R u64 Z1624 64),(R u121 Z2516 121),Z3578⟩,⟨Z969,(R u37 Z1879 37),(R u101 Z2734 101),Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
