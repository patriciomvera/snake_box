import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2305115 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17047486560) (lf 155653) (lf 155653)) (lf 56628540137507) (lf 1744981) (lf 3506497)) (node (lf 647185) (lf 4362477585) (lf 6510321693) (lf 3449251)) (node (lf 1237015) (lf 106115557187765) (lf 909361) (lf 13892812828)) (node (lf 12819095703) (lf 125907840311429) (lf 3514795) (lf 13893058618))) (node (node (lf 4630585349) (lf 26940786647049) (lf 103367511405016791359471638) (lf 3195211)) (node (lf 3288604689) (lf 3691405331) (lf 8265145767599913156766) (lf 12080021511)) (node (lf 1253401) (lf 34638576148527) (lf 2007269) (lf 123156577386536)) (node (lf 53330676293657) (lf 99135754527527676485877828) (lf 3408153) (lf 17047224384))) (node (node (lf 1237127) (lf 102815948431523) (lf 53332287332377) (lf 3539287)) (node (lf 1220629) (lf 34638307581975) (lf 1892455) (lf 14362402902)) (node (lf 972865490711134344) (lf 140200551833775) (lf 17114783959) (lf 2080940)) (node (lf 3422855203) (lf 1794255) (lf 3309861) (lf 2080963))) (node (node (lf 92919001325701) (lf 7449600047) (lf 14564270233) (lf 3359079)) (node (lf 99516071190675) (lf 35737953558569) (lf 7047028777) (lf 13087473688)) (node (lf 8117288054694580748428) (lf 869299194305052832) (lf 2089185) (lf 105565330604086)) (node (lf 125906229436579) (lf 1712335) (lf 3522869) (lf 1867983)))) (node (node (node (lf 1204357) (lf 127004935774371) (lf 12544200349672429731860) (lf 3195205)) (node (lf 1187975) (lf 106114751766697) (lf 121510330736797) (lf 3391869)) (node (lf 47832446984211) (lf 103916399599773) (lf 974947) (lf 126454307012636)) (node (lf 18144022470681) (lf 8412670172895966150788) (lf 3195149) (lf 15302344762))) (node (node (lf 13221568645) (lf 89464347826477860678582280) (lf 999917878962077846) (lf 3178833)) (node (lf 11879456905) (lf 1387139475112869908) (lf 12986944728738600517712) (lf 12482723847)) (node (lf 84626873552489231146975240) (lf 106115691405495) (lf 16443547829) (lf 12081004596)) (node (lf 123705863954589) (lf 114912455598217) (lf 3522841) (lf 1695939))) (node (node (lf 22541666164741) (lf 6936768500368374268044) (lf 119311441764505) (lf 3277151)) (node (lf 46732801122323) (lf 93696104730989123407855654) (lf 108202919607636519910162470) (lf 1867911)) (node (lf 102815008792731) (lf 1581121) (lf 16577650871) (lf 12080144436)) (node (lf 11476983971) (lf 1053962173398220994) (lf 3408169) (lf 117661166649416))) (node (node (lf 110512261177481) (lf 16040468655) (lf 6376087635) (lf 3285391)) (node (lf 117110136283283) (lf 35737953542169) (lf 15638257833) (lf 116558433779736)) (node (lf 4228128799) (lf 811075) (lf 3162371) (lf 13893025846)) (node (lf 99517145063557) (lf 1712209) (lf 3473719) (lf 2080975)))) (node (node (node (lf 1335443) (lf 127005875364007) (lf 1098999269854716100) (lf 3342663)) (node (lf 1433735) (lf 864788446912544912) (lf 1008927826794610844) (lf 3506557)) (node (lf 100615582834835) (lf 103915996946589) (lf 1007699) (lf 100066832859176)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 3260687) (lf 109964048269376))) (node (node (lf 13221798021) (lf 1044931881915957412) (lf 1777753) (lf 3473749)) (node (lf 1543675923) (lf 103366241058964) (lf 15101206689) (lf 13422362631)) (node (lf 84628054252200188107194376) (lf 106115691372719) (lf 7986798647) (lf 1409091)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 3326235) (lf 14362894422))) (node (node (lf 40133852274697) (lf 846773498580074636) (lf 14564384921) (lf 3408225)) (node (lf 46730922074117) (lf 105015642742935) (lf 1108016365787996326) (lf 2080903)) (node (lf 981871590655615122) (lf 1441187619047669792) (lf 135256306680024) (lf 13893009460)) (node (lf 29139809902597) (lf 13758931085) (lf 3522857) (lf 17047289928))) (node (node (lf 147335631970308) (lf 16040583343) (lf 122060556427418) (lf 3457393)) (node (lf 99516071190661) (lf 11585104751532957909034) (lf 16040943787) (lf 126454038577176)) (node (lf 6375596059) (lf 46734143692805) (lf 3252619) (lf 15302311990)) (node (lf 125906229502117) (lf 12396644407632502259728) (lf 3391803) (lf 126458065109076)))) (node (node (node (lf 1089541) (lf 8486322024707295297670) (lf 1761367) (lf 3457353)) (node (lf 3288473613) (lf 3557187619) (lf 12913153249393756454942) (lf 10201653272)) (node (lf 118209782161559) (lf 35738356244527) (lf 679987) (lf 11274936360)) (node (lf 53328528777233) (lf 8486430125394151096454) (lf 3227925) (lf 117660629778496))) (node (node (lf 188423) (lf 32438747488291) (lf 53332287348809) (lf 3408215)) (node (lf 10134659219) (lf 1098981675319459988) (lf 134155989721252) (lf 1695879)) (node (lf 88520954912905) (lf 105015911309471) (lf 2023655) (lf 14362706006)) (node (lf 8265006124671624773776) (lf 1695949) (lf 3244321) (lf 1867971))) (node (node (lf 79791760605864921497911300) (lf 4228259887) (lf 14564368537) (lf 3514795)) (node (lf 46732801122309) (lf 135252212498582) (lf 1908841) (lf 100065759117336)) (node (lf 10478164982626875768844) (lf 12953575613) (lf 17114718431) (lf 15302295604)) (node (lf 99517145063587) (lf 663631) (lf 3391797) (lf 14362992726))) (node (node (lf 112711552868493) (lf 4362477615) (lf 6241869909) (lf 3391859)) (node (lf 117110136348821) (lf 855787295844155546) (lf 140203773485287) (lf 98966515908636)) (node (lf 10805829783) (lf 125907840344261) (lf 3350935) (lf 12482797626)) (node (lf 30239321546787) (lf 5839167571) (lf 3375425) (lf 126458199326806))))) (node (node (node (node (node (lf 286739) (lf 15436906598) (lf 286739) (lf 286739)) (lf 56628540203047) (lf 51132995624981) (lf 3522881)) (node (lf 647199) (lf 97318524526761) (lf 6241820701) (lf 3187075)) (node (lf 30238247673875) (lf 106115557187757) (lf 860241) (lf 117658213859356)) (node (lf 14966579351) (lf 125908377182341) (lf 3547567) (lf 116560715481146))) (node (node (lf 2483200005) (lf 89462576903014139050622984) (lf 103367511432038939215052822) (lf 3244363)) (node (lf 5436219409) (lf 1482805) (lf 1843297) (lf 12080701492)) (node (lf 18143619768341) (lf 34638576148511) (lf 2007253) (lf 15302197288)) (node (lf 53330676293649) (lf 99135754527523827993837576) (lf 3424537) (lf 13422362691))) (node (node (lf 1368199) (lf 129205167038635) (lf 48933972287513) (lf 3490139)) (node (lf 29138736029715) (lf 65425170161703) (lf 65428391780391) (lf 15033171975)) (node (lf 972865490711117960) (lf 140200551833759) (lf 17114783927) (lf 100067638165556)) (node (lf 6644080675) (lf 1925327) (lf 3326245) (lf 13422420040))) (node (node (lf 110512261111941) (lf 11879702699) (lf 1794139) (lf 3457383)) (node (lf 117108257235091) (lf 35737953558553) (lf 15638257893) (lf 109961363914776)) (node (lf 8117414157133615939732) (lf 565315) (lf 2089153) (lf 12214362166)) (node (lf 99517413531813) (lf 1695943) (lf 3359031) (lf 15435874383)))) (node (node (node (lf 1597573) (lf 100617059377319) (lf 12544182333624451366932) (lf 3227973)) (node (lf 1302673) (lf 97318390276241) (lf 1008927827197329612) (lf 3416479)) (node (lf 47832447049751) (lf 106115557138605) (lf 974931) (lf 17046929436)) (node (lf 35736342749213) (lf 1630279) (lf 3162383) (lf 126456320278586))) (node (node (lf 13221601413) (lf 89464347826477860678565896) (lf 1108007568621101206) (lf 3375445)) (node (lf 11879587985) (lf 11363446580124630417428) (lf 12986944728738600517664) (lf 12483354682)) (node (lf 84628054252200188107210772) (lf 106115691405487) (lf 16443416757) (lf 12215222326)) (node (lf 106113677910169) (lf 128106595131529) (lf 3195163) (lf 14227767363))) (node (node (lf 40133852209157) (lf 846773498580123812) (lf 15101272279) (lf 3318163)) (node (lf 29139004497941) (lf 93696104730989123407855638) (lf 108203214755541699262988326) (lf 15435874311)) (node (lf 102814874558611) (lf 35738356228129) (lf 2023657) (lf 13087703092)) (node (lf 93469629776035) (lf 14027432133) (lf 3424553) (lf 123158724870216))) (node (node (lf 110512261243017) (lf 11745452199) (lf 6376087579) (lf 3375473)) (node (lf 86321931657349) (lf 31339638497305) (lf 15638241481) (lf 117657945423896)) (node (lf 6375612447) (lf 1614019) (lf 3187075) (lf 116560447045686)) (node (lf 125906229469349) (lf 6510223433) (lf 3506487) (lf 117661971955796)))) (node (node (node (lf 1597587) (lf 6715398561535624495238) (lf 990910679573102740) (lf 3375433)) (node (lf 927837191354318982) (lf 864788446912512144) (lf 1826911) (lf 3539325)) (node (lf 118207768879251) (lf 864795044384964764) (lf 1007667) (lf 102265856147496)) (node (lf 35736342732825) (lf 98531217821735768159698950) (lf 3326223) (lf 12885549120))) (node (node (lf 7231862348606289805445) (lf 1044928033423917192) (lf 53332287348821) (lf 3490133)) (node (lf 1812111379) (lf 134153036538020) (lf 6913024035) (lf 13422878792)) (node (lf 119307280507029) (lf 106115691372703) (lf 7986667575) (lf 13423181896)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 3490077) (lf 15033172035))) (node (node (lf 40134926016521) (lf 1433647) (lf 15101272277) (lf 3440993)) (node (lf 46732801155093) (lf 104465886920854) (lf 1108013067185733798) (lf 92369177608216)) (node (lf 981886983952621714) (lf 1441187619047604256) (lf 1007707) (lf 116560312827956)) (node (lf 1315073083908046852) (lf 14832738445) (lf 3195179) (lf 14227767375))) (node (node (lf 86321394720901) (lf 1450033) (lf 1810525) (lf 3482023)) (node (lf 117108257235077) (lf 11585104751532957909018) (lf 15973834922) (lf 17046896664)) (node (lf 4228112407) (lf 1459205866317692932) (lf 3285391) (lf 126456051843126)) (node (lf 125905692565637) (lf 114912724066449) (lf 3277119) (lf 17047388244)))) (node (node (node (lf 872488965) (lf 1384489) (lf 65427317907527) (lf 3490121)) (node (lf 2214731785) (lf 3557187603) (lf 12913148743045081579550) (lf 10470088732)) (node (lf 118209782145171) (lf 35738356244511) (lf 13651140118577370775602) (lf 13892911144)) (node (lf 53330676293661) (lf 8486466157489704943750) (lf 3227927) (lf 123158187999296))) (node (node (lf 319495) (lf 163830319898658) (lf 53332287348761) (lf 3424599)) (node (lf 10403094675) (lf 1499191) (lf 127558718357668) (lf 14227767303)) (node (lf 720660063086346376) (lf 140200551866551) (lf 2023639) (lf 15033794656)) (node (lf 1335331) (lf 1679555) (lf 3277089) (lf 15435874371))) (node (node (lf 84122371432581) (lf 7449485359) (lf 15101272265) (lf 3539297)) (node (lf 83418980732527781374738436) (lf 35737953558581) (lf 7047274569) (lf 102264782405656)) (node (lf 121506840682651) (lf 12953575601) (lf 17114718399) (lf 126455917625396)) (node (lf 125905424130211) (lf 647239) (lf 3424565) (lf 15033172047))) (node (node (lf 95118293049477) (lf 35737416572945) (lf 6241869853) (lf 3539315)) (node (lf 117110136283269) (lf 104466222637226) (lf 140203773452463) (lf 102265050841116)) (node (lf 12819112095) (lf 112713432342661) (lf 3416479) (lf 13087752250)) (node (lf 30239724216359) (lf 6107603027) (lf 3408193) (lf 17047404630))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2080996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 51132995510293) (lf 3547567)) (node (lf 647215) (lf 106114751783085) (lf 121510733455517) (lf 3219847)) (node (lf 30238650343447) (lf 103916399665325) (lf 1657385142991847472) (lf 123155772080156)) (node (lf 14966841503) (lf 7822338331541218279556) (lf 3178761) (lf 117660227125306))) (node (node (lf 4630814725) (lf 89464347826477860678582308) (lf 103367511432038389123694614) (lf 3260747)) (node (lf 9731940489) (lf 31339638464533) (lf 53332690051105) (lf 12214255623)) (node (lf 13745439023113) (lf 11732417495893935505438) (lf 2007221) (lf 126455112319016)) (node (lf 87046200935750735069642768) (lf 99135754527527676485877768) (lf 3473689) (lf 13423370312))) (node (node (lf 1630343) (lf 97318390292645) (lf 53332287234073) (lf 3211615)) (node (lf 46730922074131) (lf 65425170161687) (lf 108203214782563847118798918) (lf 15033491552)) (node (lf 10404368998033204142098) (lf 9371810785588751483038) (lf 16577781975) (lf 102266661453876)) (node (lf 6644129827) (lf 1794243) (lf 3227943) (lf 13893173320))) (node (node (lf 92919001391241) (lf 11879702695) (lf 6376104027) (lf 3506535)) (node (lf 99516339626131) (lf 31339772715033) (lf 128108608659657) (lf 10201194520)) (node (lf 8117414157133615890572) (lf 581699) (lf 1843393) (lf 109963377180726)) (node (lf 95119098552453) (lf 1827023) (lf 3408183) (lf 15436734566)))) (node (node (node (lf 1204359) (lf 127005338443943) (lf 12544200348022960848916) (lf 3211591)) (node (lf 1433745) (lf 106114751766673) (lf 1008927827197329564) (lf 3441021)) (node (lf 84023517438318590189256710) (lf 106115557138589) (lf 974899) (lf 11544100904)) (node (lf 35736342749209) (lf 56630687899719) (lf 3211535) (lf 17047175226))) (node (node (lf 11074183301) (lf 92919941079177) (lf 1108004270018969750) (lf 3391829)) (node (lf 14027071633) (lf 1387137825643986964) (lf 12986944728738332016672) (lf 12886007872)) (node (lf 84628054252196339615170568) (lf 106115691405471) (lf 2023543) (lf 12483657786)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 3244315) (lf 14228676692))) (node (node (lf 40134925950981) (lf 846773498580123788) (lf 123709622509721) (lf 3342687)) (node (lf 46731190542357) (lf 93696104703966975552176150) (lf 108203214782563847118569510) (lf 15436144742)) (node (lf 120409073885339) (lf 35738356162593) (lf 16577798361) (lf 109963242962996)) (node (lf 1351717) (lf 14832771277) (lf 3457321) (lf 15302459464))) (node (node (lf 7379382255801213173892) (lf 12819226791) (lf 104576584825608357357961242) (lf 3408241)) (node (lf 99516339658901) (lf 35737953443865) (lf 15638241449) (lf 123155503644696)) (node (lf 2080595991) (lf 1630403) (lf 3195139) (lf 117659958689846)) (node (lf 125905424130181) (lf 53331750363153) (lf 3522871) (lf 123159530176596)))) (node (node (node (lf 1597603) (lf 8486285992611741450374) (lf 1098999269854716052) (lf 3408201)) (node (lf 1187857) (lf 3691421747) (lf 53332690034775) (lf 3383707)) (node (lf 100615985504407) (lf 1564735) (lf 811091) (lf 105564391079976)) (node (lf 53328528777241) (lf 127008023060679) (lf 3358995) (lf 13893107776))) (node (node (lf 1105927) (lf 1044931881915957384) (lf 48934106603593) (lf 3539285)) (node (lf 1812127763) (lf 134153036538004) (lf 1594330349826490402) (lf 1695751)) (node (lf 88520954929289) (lf 140200686117047) (lf 1684411688424226870) (lf 1695916)) (node (lf 106113677861009) (lf 745551) (lf 3522845) (lf 15033983072))) (node (node (lf 40134926082057) (lf 3288719403) (lf 14564368585) (lf 3473761)) (node (lf 29139004465157) (lf 135252682399910) (lf 9076870068535266164902) (lf 11543969816)) (node (lf 1286173) (lf 11806208975238511067168) (lf 1007675) (lf 117659824472116)) (node (lf 1315079680977813508) (lf 990906280989720716) (lf 3309867) (lf 14228774996))) (node (node (lf 95117487743109) (lf 35737416622121) (lf 53332555817045) (lf 3539313)) (node (lf 117110136316053) (lf 11585104749883086422042) (lf 1957999) (lf 92369446043676)) (node (lf 6375596055) (lf 1459212463387459588) (lf 3293443) (lf 17047142454)) (node (lf 125906229436549) (lf 123709085556881) (lf 3326271) (lf 123159664394326)))) (node (node (node (lf 1409359877) (lf 26940786663461) (lf 103367511432038939215151174) (lf 3539273)) (node (lf 3288473609) (lf 3959873587) (lf 140202699612375) (lf 11275395112)) (node (lf 7895918115861830975622) (lf 35738356211759) (lf 2023669) (lf 116559507521576)) (node (lf 35736342700049) (lf 1646665) (lf 3277079) (lf 15302393920))) (node (node (lf 581639) (lf 96218878664867) (lf 48934106505241) (lf 3473751)) (node (lf 10403111059) (lf 31339772698647) (lf 1099005867796758692) (lf 14228185172)) (node (lf 972865490711134356) (lf 140200551866543) (lf 2023607) (lf 1867948)) (node (lf 2617548835) (lf 1794253) (lf 3178789) (lf 15436636262))) (node (node (lf 92918464454789) (lf 4228243495) (lf 123709622395033) (lf 3309923)) (node (lf 83418980840616371454885892) (lf 31339772813353) (lf 7047274537) (lf 105563317338136)) (node (lf 121506572230797) (lf 12953575585) (lf 17114587327) (lf 17047126068)) (node (lf 99517413499043) (lf 778319) (lf 3473717) (lf 15034081376))) (node (node (lf 112711552966797) (lf 4362477609) (lf 6510321749) (lf 3228023)) (node (lf 7822230218758660702340) (lf 104466222637210) (lf 1076488969238724782) (lf 105563585773596)) (node (lf 10671579287) (lf 125908377215173) (lf 3449251) (lf 109963645616186)) (node (lf 56628003282983) (lf 5704933395) (lf 3440961) (lf 15302656096))))) (node (node (node (node (node (lf 1106053) (lf 17047535718) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 12544200349672429731908) (lf 3178821)) (node (lf 9961593105864873607174) (lf 106114751783081) (lf 123709890928797) (lf 3375485)) (node (lf 47832447000599) (lf 103916399665309) (lf 1007735) (lf 15302098972)) (node (lf 1318945) (lf 8412634141899923931268) (lf 3227913) (lf 123157785346106))) (node (node (lf 11074084997) (lf 89464347826474012186542088) (lf 1108007568621101254) (lf 3342667)) (node (lf 10805715081) (lf 1387139475112869924) (lf 53332555800609) (lf 12214919222)) (node (lf 48929945329673) (lf 11732412989545260630046) (lf 16443547861) (lf 17047027752)) (node (lf 88521357631641) (lf 99135754527527676485861384) (lf 3490073) (lf 1695811))) (node (node (lf 1122313) (lf 103915460059301) (lf 14564384981) (lf 3244383)) (node (lf 29139004465171) (lf 93694038668630720082395158) (lf 108203214782563847118798886) (lf 1867783)) (node (lf 10404369013426501156891) (lf 9371810785588483047582) (lf 16577781943) (lf 105565196386356)) (node (lf 11208532131) (lf 1925339) (lf 3375401) (lf 116561655005256))) (node (node (lf 110511187435657) (lf 12819243183) (lf 6241869851) (lf 3539303)) (node (lf 117108525670547) (lf 35737953542185) (lf 15638257865) (lf 13892780056)) (node (lf 2214846491) (lf 680003) (lf 17047486656) (lf 12214460470)) (node (lf 125905692598437) (lf 1958095) (lf 3424567) (lf 2080847)))) (node (node (node (lf 1335431) (lf 127005875314855) (lf 12544200349672429617172) (lf 3227975)) (node (lf 1302663) (lf 106114751733905) (lf 1008927827197264028) (lf 3473789)) (node (lf 84023517546408279781031942) (lf 106115557073053) (lf 1007715) (lf 98967321215016)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 3244303) (lf 13087801408))) (node (node (lf 13221666949) (lf 792726454291169416) (lf 1108007568553853078) (lf 3424597)) (node (lf 7674638256168252833928) (lf 1387139475112755220) (lf 12986944727638820388896) (lf 1105987)) (node (lf 84628054252200188107210760) (lf 140200686117051) (lf 7986798679) (lf 12886310976)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 3277083) (lf 14362001475))) (node (node (lf 22541666230281) (lf 846771849111306380) (lf 14564384969) (lf 3375457)) (node (lf 29138736029701) (lf 93696104730989123407757334) (lf 1108016365787996358) (lf 2080775)) (node (lf 120409073868947) (lf 1441187619047669808) (lf 1908953) (lf 12080242740)) (node (lf 29139809902627) (lf 14832738501) (lf 3506473) (lf 126457259802696))) (node (node (lf 7379454313395251101828) (lf 16040452263) (lf 14832853147) (lf 3441009)) (node (lf 117108525703317) (lf 1531963) (lf 15638012073) (lf 15302066200)) (node (lf 4228112411) (lf 1613893) (lf 3227907) (lf 123157516910646)) (node (lf 99517413499013) (lf 6510223377) (lf 3359035) (lf 15302557780)))) (node (node (node (lf 873787397950718084) (lf 8486322024707362447494) (lf 1098997070629994644) (lf 3424585)) (node (lf 1140957193) (lf 3959857203) (lf 53332690001951) (lf 10200743943)) (node (lf 118208171548823) (lf 35738356244535) (lf 811059) (lf 13087604776)) (node (lf 35736342732817) (lf 7896134315035445444742) (lf 3178773) (lf 116561118134336))) (node (node (lf 73735) (lf 1044931881915941000) (lf 48934106603545) (lf 3359063)) (node (lf 82814444134824463330082835) (lf 134152566636692) (lf 134155989721284) (lf 1105999)) (node (lf 119307280507017) (lf 105015911309487) (lf 2089207) (lf 14228488276)) (node (lf 123705863905425) (lf 181425459019842) (lf 3178785) (lf 1867843))) (node (node (lf 79791760533807327459983364) (lf 3288719399) (lf 119311307448473) (lf 3490145)) (node (lf 46732801187861) (lf 135252682399894) (lf 1108016365720617126) (lf 98966247473176)) (node (lf 10478164982626875818004) (lf 1441187618644951072) (lf 25502367836) (lf 123157382692916)) (node (lf 95119098552483) (lf 1695823) (lf 3375413) (lf 14362001487))) (node (node (lf 95118293082253) (lf 3288719401) (lf 6510321755) (lf 3359091)) (node (lf 99516339626117) (lf 105015911211163) (lf 7449927727) (lf 11544002588)) (node (lf 6375858207) (lf 117111747322053) (lf 3326211) (lf 105565599039546)) (node (lf 1368103) (lf 1008921229322190992) (lf 3350935) (lf 15302574166)))) (node (node (node (lf 2483101701) (lf 22542605918217) (lf 103367511432038939215151126) (lf 3162443)) (node (lf 5435957257) (lf 3691405347) (lf 140202699579551) (lf 1409031)) (node (lf 7896026205551422750854) (lf 35738356211743) (lf 2015476) (lf 117659019165736)) (node (lf 53328528744465) (lf 44535120437257) (lf 3375385) (lf 126456722931776))) (node (node (lf 1122439) (lf 102816082665643) (lf 53332287332425) (lf 3490135)) (node (lf 84672462880915) (lf 34638307680295) (lf 134155788124324) (lf 14362001415)) (node (lf 972861642219094152) (lf 140200551866527) (lf 17114783975) (lf 15436447846)) (node (lf 2885984291) (lf 1925325) (lf 3227941) (lf 2080835))) (node (node (lf 110510650499205) (lf 7449468967) (lf 15101272217) (lf 3342691)) (node (lf 86321931657363) (lf 31339772813337) (lf 57731273269289) (lf 10201096216)) (node (lf 6936696433977169445004) (lf 12953559201) (lf 1148553160883421374) (lf 102266795671606)) (node (lf 125905692565667) (lf 909391) (lf 3506485) (lf 1867855))) (node (node (lf 385041) (lf 3288670225) (lf 53332555767837) (lf 3252619)) (node (lf 7822230220957683957892) (lf 103366643761306) (lf 1144045712696787118) (lf 13087506460)) (node (lf 12819095707) (lf 117111478853765) (lf 3482023) (lf 12482895930)) (node (lf 56628540153895) (lf 6107619411) (lf 3473729) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202616d82e30dad 0xb2a208c37d0821 0x125c18f841f0a32 0x13dc263480b8216) (w 0x10ec21044c78406 0x24a406c533020e 0x17620d4c1b30352 0x15f42ed41b38d16)) (q (w 0x15bc33f8622901f 0x18b2408c005076e 0x160c30148138d16 0x205614a82a88c07) (w 0x142b7c5710add 0x15b4342858c8ae3 0x17f240bc005010e 0x1a542f148198d02))) (q (q (w 0x198240ec5f91037 0x14dc28f481f8d2a 0x208e34586889043 0x209e2ab88258bf6) (w 0x18ca414c2970551 0x203c346482b8b02 0x20be0e48218905b 0x15e604385790b25)) (q (w 0xa7416645938c22 0xae607c82b89063 0x1642c586830b09 0x19dc28d4585810e) (w 0x20d624185569067 0x177a41bc0e30829 0x1a5434348399056 0x19de28d85570cee)))) (q (q (q (w 0x176441dc68b0b41 0x178241ec12d0bb3 0x111c21345e18b06 0x210610784d2907f) (w 0xd5a2f3c6810bcd 0xbb41aa48438326 0x211e27684b8908b 0xad22f6c5830bd9)) (q (w 0x1a2c328484981d2 0x12ac426c6891097 0x214622c8550909f 0xd5a32bc6590cad) (w 0x121c20a4825904a 0xb2a42ac45310a7 0x1a143104857903a 0x216604383b70b1a))) (q (q (w 0x171a42dc6950cd5 0x1aac00b485d9036 0x1f54049477b8ef6 0x1eb400b485f8d7a) (w 0x218618582b28f5b 0x4fa2e9c6850ba5 0x17ea22bc45701c6 0x13ac2a848638366)) (q (w 0x212e425862c90cb 0x16aa433c0e10569 0xe5426945ab8d0a 0x21ae2a0842a90d3) (w 0x194a436c3f90815 0xf2c1c4486f8afa 0xaca1e5c3b1075e 0xa1c049487183b2))))) (q (q (q (q (w 0x16d62c185b4850f 0x21ce1f083e30761 0x24a43ac33105a5 0x21de133817b82f6) (w 0x21d243cc6590d21 0xcb404948758416 0x21ee32884ae865b 0x21f61b5836d075d)) (q (w 0xec41d7837707ed 0x220610382d890ff 0x149c441c37d0979 0x21fe43f83ca910b) (w 0x221e29c853b0735 0x1034444c5110aad 0x22362aa85569117 0xebc1d8837907ed))) (q (q (w 0x14842a8488f90e6 0xd5c43182ae9123 0x225643183569127 0x154244bc1db0465) (w 0x3bc09f48998a7a 0x227641c840a9137 0x24a44dc4591135 0x216c330489f8416)) (q (w 0x216e23e84ae8cc3 0xb5a2bdc57b10f5 0x14f416b487b8676 0xcae195832c9143) (w 0xcb60a4833905f9 0x24a19cc24105fd 0xb5a451c33d067e 0x7ac15b48a58a86)))) (q (q (q (w 0x16ce2c085b2914f 0xbca19bc33705f5 0xeda454c29d062e 0x52c05f46218c42) (w 0x22ae1be84b6817f 0x24a19bc23f066d 0x155a196c337065a 0x18cc44548ad8a26)) (q (w 0x177c2be85810d1a 0x1a04317457d8bb6 0x1034317c68d0b03 0xab428985190aae) (w 0x102a206c47d0afa 0x34c22182a90a32 0xe8c04f83a08c67 0x22be340868c9117))) (q (q (w 0x10b2458c297054d 0x187c1db48b3872a 0x1a0c303456b8ad6 0x1a1a30fc3730c3e) (w 0x73415348b59036 0x15a43418596916f 0x17ca2cbc00501b6 0xc9c2f9c5910cd2)) (q (w 0x7040ea48b9810e 0xc0415941c1852a 0x22ee19482fc83ab 0xaba31bc6950c6d) (w 0x137c11348bd81a6 0x7fc16448bf83fe 0x139426948c18a62 0xb62461c545072a)))))) (q (q (q (q (q (w 0xfac1d248c58232 0x7b425c48c789c2 0x232e40c85a29193 0x54a466c6590b4d) (w 0xc84164415382fa 0x1f412848cf83f6 0xedc2b9862491a3 0x189610382d48ae7)) (q (w 0xb5a469c0d30815 0x15409848d58232 0x79c25c48d78886 0x236e228855091b3) (w 0x4aa0a9c0bd02a5 0x4aa46ec4410342 0x11842a844a5894a 0x10b2470c4ef11bf))) (q (q (w 0x20ec31648e38232 0x169241dc1310c5b 0xd42472c5cd0ce6 0x188c1db48e78326) (w 0x23a61f584ae8c47 0xe9c1aa88190c2d 0x172a475c3eb0342 0x7ac15948199032)) (q (w 0x172e34085ca91db 0xb5240cc8190455 0x15fc2e648ef841e 0x173603e824e8aff) (w 0x23c62fe85e71181 0x1e822c6c58d010d 0x160c2d448f385d2 0x168e34085a28b07)))) (q (q (q (w 0x23a22d3c8790b4d 0xa1404945a9888a 0x52417c4879851a 0x41c29982ca85f3) (w 0x23de276880491eb 0x102247cc62f0811 0xba415748fb8a32 0x414081881691fb)) (q (w 0x14a629488ec91ff 0x1022476c5110811 0x12cc408490188fa 0x132c10088109207) (w 0x80626d83711206 0x241628e83070565 0x155a483c52b082d 0x5ea317c9010c5e))) (q (q (w 0x5ee16c82d704da 0xa54136c0d30551 0x1a542f182cc9213 0x242e29c88068bc7) (w 0x4a2486c81d06a1 0xeda094c2a90bb2 0x12042ab45d98c4e 0x12e2487c5550c4f)) (q (w 0x20e420449118a42 0xada489c2a91073 0x15ec34449158a4a 0x201c29887748af7) (w 0x41c14a81288d13 0x18ee437863a8253 0xeca437c53f0a3d 0x245e23084ef00d6))))) (q (q (q (q (w 0x1e722c3c67f0b0d 0x156c16a49198a42 0x182a48dc20f09a2 0x15a4002460b8cfe) (w 0x6b40b2491d8d06 0x125420e491f80ee 0x147442043ff87fe 0x82412081ca9083)) (q (w 0x124c215420983ae 0x22bc2ab49218202 0x12322edc2a90bb6 0x1342246c491077a) (w 0x1082106c20d09f6 0x1444203449187f2 0xd0c04948af8aae 0xa3c14343438682))) (q (q (w 0xccc1988092850f 0x3fe01680fe851f 0xb5c16a8115113d 0xf9c1f184d48663) (w 0x227e1fc84088667 0x12ea491c1130855 0x404166492586de 0xe261b58388924f)) (q (w 0x2302494c46f05f9 0x19a42c8492b852a 0xc942f980868b23 0x17ce13b827f064b) (w 0x7dc0ff88c30e7d 0xede30f83b68cd3 0x12ea30fc0d70bb5 0x1a0c2db492d83ce)))) (q (q (q (w 0x13d426b458b8b16 0x162e2c5808689af 0xbea2dbc1f70469 0x24c6184892f8486) (w 0x155a214c1190851 0xf4c12648f991f2 0x23ee47d82a89267 0x92249ac493084d)) (q (w 0x15bc2d642f785ee 0x3642b7c145000a 0x24de12082fa8b5b 0x16f2419c6951065) (w 0x140e985690d06 0x2ae05588768ad3 0x157a2dec6950bdd 0x15b400245ef8926))) (q (q (w 0xa640e885708adb 0x150c2af46838536 0x187e241861e90ef 0x107a2c8c591010d) (w 0x133a49cc3f9020e 0x155a49dc545072a 0xdb41cc493d91da 0xe5e1b683968733)) (q (w 0x12821cdc36d0735 0xf9c27f44a187ca 0xe1e1b5838689ff 0x84a10cc0430431) (w 0xf9c27e42138086 0x856021821489fb 0x20ba10bc043042d 0x10408f482f84d6))))))) (q (q (q (q (q (q (w 0x476020811c823f 0x1b21f0c3e107ed 0xfc037406d807e 0xdae1b5838480df) (w 0x221a1c2c52b1091 0xcec43b43f786da 0x21de29188509093 0x43a086c0390219)) (q (w 0xf641f8410f8072 0xe3e01e838e87e3 0xe4a1c8c03d0721 0xdc02b4393807a) (w 0x16601b805880af 0x12621bac36306e9 0xf7424d449987ba 0xdce1b183728937))) (q (q (w 0x81225ac3690969 0x14fc10642058076 0x131e29884c6841b 0x1612443c4371271) (w 0x21f41e54585806e 0x240e1b489028797 0x4a2405c5331015 0xe447f412985be)) (q (w 0x17ce13e85f291ff 0x1243ec87d10fd 0x15d400245778aee 0x21e2c78086800b) (w 0x11b205bc595016d 0x197c25a446d8c86 0x12d632e84b48aeb 0x146a2c7c6790a35)))) (q (q (q (w 0x19f429a451b8cf6 0x2de34a80b68a6b 0x198a2cac6730c31 0x19cc33846198ce6) (w 0x186e32c861a8c87 0x11b231fc6590c7d 0x1a2c2f8446d8cb2 0x163e345858e8be3)) (q (w 0x174230bc6810c2d 0x1a142c445d18c0a 0x181634286088b13 0x18822b6c6850ad9) (w 0x19fc30746098d0a 0x166633f85988c1f 0x16fa2cdc67f0b35 0x19fc2e245bf8cfe))) (q (q (w 0x14d633f85348b8b 0x16c2002c64b0009 0x17dc2e145b18bee 0x17d62fb85f48b87) (w 0x5a2bbc5f70aed 0xdb400b43bb8776 0xf161e2801686db 0x5a2fbc7a9002d)) (q (w 0x1c5c00b46218f4a 0x19663e080168c97 0x5a32ec7b9002d 0x1ef400b465f8dfe) (w 0x19c63d880168cc7 0x5a339c74b002d 0x1b8400b46798f1e 0x5e3da80168cf7))))) (q (q (q (q (w 0xf22009c0130791 0x541e4400b8016 0xe3e1b2838e802b 0xe4a1c8c3650721) (w 0xf6c1c7436586ca 0xe461ed8390871f 0x17da1b2c3db06c9 0xf8c1cc43938d72)) (q (w 0xe5e1f183968733 0x20ba1cdc3e30735 0xf8c1fb43c98086 0xdb6022836c87ef) (w 0x192a2fbc6b30c41 0x1b4432c46218d3a 0x1966364865c8c97 0x198a32ec69b0cbd))) (q (q (w 0x1b04338465f8d9a 0x19c635e87ac8cc7 0x19e2339c6a30ce5 0x1a6433d46798d5a) (w 0x5e36280168cf7 0xcb233ec533110d 0xc24494432d8612 0x1a06447887c8cff)) (q (w 0xf12100c5310401 0xa54164414f829e 0x1a2e14a82ca8d0b 0xa3419582f90125) (w 0xbea146c303050a 0x53c17e42f98676 0xa6414d8570829f 0x104629384108533)))) (q (q (q (w 0x179234ac5270a3d 0x1a2c154869b8366 0x2ec17e46ad852a 0x1ace0a582fc8177) (w 0x151c17d82410429 0xd8235cc2d305ae 0x45435c46bd8512 0x1af41b0828510f2)) (q (w 0x72a142c3290606 0xd8612081d7040e 0x193227cc4f909e5 0x9e442c46b98af2) (w 0x5f405e811e8dc3 0x1c5e46581308dff 0x1fe23a5c4e30971 0xd923c7c5390a76))) (q (q (w 0x242a1b2c3db0b26 0x7e447f45938a6e 0xdbc1f483b28f4b 0x18ac327840f095e) (w 0x1e960fd87a4881f 0x19723d4c9210955 0x1dea32ec0150026 0x12ba3d6c0150026)) (q (w 0xfac46b83a7080a 0x1016220805509c2 0x175411d47b18342 0x39415a45d5800a) (w 0x9f427088ea8f6b 0x174430e47b980aa 0x1f061fe84088f7b 0x2de1fe8103016d)))))) (q (q (q (q (q (w 0x4c4095804f11fd 0x1a6c155410385ca 0x1eb600587ac905f 0x102243cc30d0569) (w 0x2334415867d094a 0x11042eb85df0c6e 0xe82252c10707f2 0x12dc267836f0716)) (q (w 0x1654321850509ea 0x21fe23a85d890fb 0x84c443c1c70971 0xe5446184cf04de) (w 0x134c13784fe9187 0xbb43d848eb899e 0x195c2fe86170b46 0x14f43ba47b18c02))) (q (q (w 0x33423f840891ff 0x18dc2cf490b8882 0xd52494c41f1243 0xbb413e81a10f62) (w 0x6840c987049273 0x2e605c811c927f 0xb6406081010259 0x8a40e681f7056e)) (q (w 0x225441449418456 0x23fe29b88fe9287 0x102232ec00b0cb9 0x224223ac3fb08ea) (w 0x12f24a2c4eb089e 0x2526205894786de 0xd5a4a5c53d0a3d 0x9f417681a10f62)))) (q (q (q (w 0x135e0fb84d68f63 0x20ca4a6c4f509a1 0x20a2419c36706d2 0x1194204494f81a6) (w 0x5d4095446587f6 0xc641a74175831a 0x1394461495184ea 0x9411545458a8a)) (q (w 0xf7425648c38092 0xf7c282495387b2 0x12cc265495587b2 0x39407b867a92af) (w 0x89400f822892b3 0x13c0ce813092b7 0x39407b877a92bb 0x257e14c86228ef7))) (q (q (w 0x8a24b0c27d0e5d 0x6f41144963840a 0x67404349658456 0xb243d282ca92cf) (w 0x25a60ce89428f4b 0x1f7c3db86c710b1 0x25b6461837292d7 0xd9e1b38363080d)) (q (w 0x25be1ec83dd0951 0x22920b6c16d05e5 0x4140974335866a 0x23441b548a5831e) (w 0x25ce0ce835692e3 0x25d636187b310b1 0x16344bbc1cf0ad9 0x21860f8886092f3))))) (q (q (q (q (w 0x132a4bdc2c10451 0xa74467497d8a2a 0x59e0b382f2919f 0x8924bfc5551069) (w 0xd4212dc25f04b6 0xb320b3c31b02ce 0x25d212fc1f9024a 0xc8404349758fb6)) (q (w 0x20942ab43218646 0xc8e2aa81a104fa 0xc8a4c0c4411201 0x216a4c1c2ed08fa) (w 0x261622183eb032a 0x11041f7819f10b5 0x261e21b889e833f 0x25fe4bf884d1309))) (q (q (w 0x261617282ed0ec1 0x21b2421c27d1085 0x148428f486d886e 0x251629d89449313) (w 0x13ec10981c70e95 0x14e429084d3099e 0x18fe31f85ea89f7 0x1484275845b1131)) (q (w 0x263627184fa9317 0xbcc0a285b10bb1 0x2d617980b50b63 0x102c4c7c62d0259) (w 0x133c13782129323 0x22324c9c53909a6 0xc441594995905a 0x266629281f1132f)))) (q (q (q (w 0x16324cdc5610f19 0x266c3c3499d863a 0x26862b1878c933f 0xa842b649a38eee) (w 0x152447149a5853e 0x269e30c85e891c7 0x121c4d4c0ef0829 0x195c3d4812a890f)) (q (w 0x16242c647a9919a 0x55c0ac816f00e2 0x5be44e82aa82af 0x18ca44ec1d112f1) (w 0xaca319c1b31026 0x147a4bcc1e3060a 0x18fc33e49ab8a46 0x840b7463f91ea))) (q (q (w 0x7c38b4021803e 0x5be067889306ae 0x1c5e2b6860d071d 0x17fa41fc53b107d) (w 0x61c0a145ff8c86 0x26be2778550935b 0xc7c4d8c19106a1 0x26cc40e86849367)) (q (w 0x1e324dac2db063e 0x20641ab49b78a6e 0x7fc269878a9033 0x207c26549b983ee) (w 0x26f62ff83569377 0x4ba3dcc4450f71 0x15424dfc22b11ca 0x65409549c1936e)))))))) (q (q (q (q (q (q (q (w 0x107c490812a9387 0x27161c687849243 0x64c204862d0255 0x1ab606986ac938f) (w 0xb324e4c82b0bd5 0x204c31c469b8d36 0x1dee0f0877a9397 0x2112262c6610989)) (q (w 0x138428246618342 0x2074345484587d6 0x131428249cd86aa 0x273e018836a898b) (w 0x1e9628c850b0f49 0x1d2a4e8c3ef10b1 0x207c30949d383ce 0x1e24496872c93ab))) (q (q (w 0x141413e871306de 0x212e425840693af 0x273e3a589cf096d 0x276632d860306ad) (w 0x1e224edc3eb0959 0x61c0a049dd8e96 0x108c256810113bf 0x125c1f68858895b)) (q (w 0x16541ff8423074a 0x4bc2cf85a50c6e 0x1de43bf82ed0342 0xe3421c852f0d52) (w 0x237a4f0c05509be 0x14f446a48df8a4a 0x1054239855691ab 0x27964d5878293c7)))) (q (q (q (w 0x46416b855d10d5 0x105407786fa90d7 0x277a4f3c4730902 0xe942578101008e) (w 0x18dc30b86570842 0x155c343868d0d22 0x18ee31d841c93bf 0x27a626d838d0749)) (q (w 0x136c1c684f70989 0x27b6276878893d7 0x1e2a4f7c44f135d 0x138426d871313a6) (w 0x9c41a249d38e5a 0x13a426a43458ab6 0x2136426855689ab 0x27c61a888cb025d))) (q (q (w 0x18ba427c84f0aad 0xaa2317c3f908fa 0x1542341c2af0d06 0x7344ee49f388aa) (w 0x27d627789f293bb 0x27de26e84f70a09 0x1e2243cc8790df5 0x252e4a589f98a42)) (q (w 0x155c13685111071 0x23ea41cc0d3115a 0x1a4c34685e10b02 0xa6241cc0d31072) (w 0x33e47e82a7019e 0x216247dc4730829 0x12a247ec497092a 0x14c47e863b8c76))))) (q (q (q (q (w 0xe341f588c709ee 0x27f6411863893f7 0x1e1a4ffc5650f0d 0x11643c6856113ce) (w 0x11f44cf4a018a46 0x27ea500ca010f06 0x132c26286650c36 0xe3426f850f0a22)) (q (w 0x26ea332c3eb0872 0x155c4ef86870a2a 0x1dfc1f5827d0cca 0x10e429986a90ef2) (w 0x28043c685610f0e 0x1d7c0ff84df071a 0x19964d087771296 0x101c08483711205))) (q (q (w 0x160421083ff0996 0x1a1c3468637103e 0xfe421c838d0a66 0x9ec0d183569377) (w 0x230418e885913bf 0x199c30185ed1366 0x22b428785530996 0x11643c189bb0aae)) (q (w 0x1e342b087870cca 0x26843bb82e11402 0x1dfc0ff84df071a 0x1d7c29986a90ef2) (w 0x138c44846659296 0x221c4c949fb8a72 0x14e429084e309a6 0x10641cb8789110f)))) (q (q (q (w 0x252c1ce821b0d56 0x1e0a332c6650f16 0x249a4c9c47d13ce 0x11c2c68141134a) (w 0x256c4fb81870346 0x190c1ab89b30452 0x1a3c40d86030ba2 0x7fc29886870d26)) (q (w 0x2162493c27d05c2 0xd5c4d9831d0346 0x14c42c49e7869e 0xb34263822902e6) (w 0x206c40f85cb0592 0x154c4f385f90bfa 0x249c45685570a1e 0x1de43bf82e104fa))) (q (q (w 0x14c44c984d90d52 0x1d7c271878b03fe 0x11442a883eb1296 0x1e1c33287850a76) (w 0x1b6c3c489a31336 0x87415344c793f2 0x11dc311421d8592 0x170c2ec46658aae)) (q (w 0x155a2e1c1bd03a6 0x170c23b89278aa6 0x8c3c685610f0e 0x1de43bf82a70552) (w 0xa542fd88230366 0x15422e1c94b0ebe 0x148c22c899393da 0x280636d89f98f06)))))) (q (q (q (q (q (w 0x155c0d1855310b1 0x280421f847d10b6 0x14dc2b0878707d6 0x26843bb831d0f1a) (w 0x170c34282cd02e6 0x1c4c35487790efe 0x208c2fc881b098e 0xa5430086570bf6)) (q (w 0x1e222e1c94b0ebe 0x1e143c5845113f6 0x252c3af85330a62 0x11444e283a09403) (w 0x15441b7878b0862 0x13b44e984bb0e96 0xfac292878903d6 0x271629b85610f0e))) (q (q (w 0x28042e187450f1a 0x131c38985fd0c2e 0x13b444845c38db6 0x1e240f184b893a7) (w 0x78c4cb4a018e5a 0xd440cd872d0df6 0x194c47e84a89407 0x1e0c30b878508fa)) (q (w 0x21dc4e2843108a2 0x1aa43bc877f0aa2 0x27b41f585250a6e 0x1d7c18e81a3140b) (w 0xa045024a079296 0x280c18e8a0706ae 0x14943c6894b0ebe 0x28162b187769407)))) (q (q (q (w 0x1e342b087871406 0xe8405882009407 0x16541ff84210552 0x18c431b881f0bc2) (w 0xfac14a862b0c6a 0x136c1fc8533087e 0x27f42ab4a07871a 0x279a4fec55307fe)) (q (w 0x207c33589d70a02 0x101c06489fd0402 0x136c1c68a071202 0xfac35487790efe) (w 0x1d7c299843f08fa 0x23f2280c3f91296 0x12a442d831d0346 0x160440d86530d0a))) (q (q (w 0x12dc1b784070c56 0x14043c584d303ee 0x1e141cb853307f2 0x148427689d308a2) (w 0x1dfc23e843f0f12 0x1d7c35586a90ef2 0xfac29b839d1296 0x158c3bb85610f0e)) (q (w 0x134e501878d0e8a 0x27e2280c9d30f11 0x170c3c6853709a6 0x134e36d84c70e26) (w 0x170e31e85951389 0x143c26589d51389 0x124415e89bb0aae 0x1ddc16d87450b86))))) (q (q (q (q (w 0x11f426d878d0ac6 0x1d7c29886a90efe 0x1e141c684391296 0x11644db89d2857b) (w 0xaf63c482bd0f06 0x13b415e853b11b5 0x1d1215ec7890a42 0x158c3bb82db1402)) (q (w 0x13a43c485210f1a 0x252c3af82bd0f16 0x131c38984d3133e 0x14dc28042bd8db6) (w 0x1df436d84610f1a 0x3bc20944c7857a 0x12043c186fb06fa 0x279a269c47308fa))) (q (q (w 0x170e2fe868d124e 0xa9c46dc1cd0971 0xa542e1880f1203 0x1e1c3a284d304fa) (w 0x1484275856111be 0x1aa43bc877f0f12 0x1b6c15e877d08c2 0x1d7c4d0877705c2)) (q (w 0x14dc26387131296 0x17b410e834e857b 0xa5417086030bc2 0xaf615e878c843b) (w 0x1e22263c5610f0d 0x68426344d389d6 0x1b6e15e83570b87 0x8a43c685cb0bfa)))) (q (q (q (w 0x7fc269877d00aa 0x1d7c172827d09b2 0x4ba269c2bd1296 0xb942c185d112f6) (w 0x1e2c271878892f7 0x3442b644d389a6 0x163409689bb818a 0x8a44b2819d0582)) (q (w 0xb942c185d112f6 0x51a4e2c31f063a 0x2dc20484670906 0xe2c27d40b787fa) (w 0x15b446187890746 0x167c2d2857f016e 0xafc3c589bb025a 0x86c0ff81f90582))) (q (q (w 0x18743c6831f05ca 0xaf402a89c50c6a 0x1de4354894b0ebe 0x235a05bc5ab0efe) (w 0x252c3af82e50b86 0x10142634147857a 0x252c3af82e50246 0x170c0974123857a)) (q (w 0x173c46681470246 0x134c17280b70452 0x271432d861d0f1a 0x252c3af82bd00aa) (w 0x2de3bf87790d52 0x2dc2c6819f098d 0xc7c3c689c50cb6 0x1aa43bc877f063a))))))) (q (q (q (q (q (q (w 0xaf402a894b0ebe 0x8a442e82ce816f 0x267a091c1071372 0x2de15e80b71272) (w 0x1aac3c283970245 0x1543c68537073a 0xaf43af82e509a6 0x30409841239296)) (q (w 0xdbc2fe84170b46 0x1e1c0d087b90cc2 0x48c0a3c4470ac2 0x252c3af82e50f1a) (w 0x1e0c29182bd00aa 0x51c3c64123816e 0xb9409185330f0a 0xaf402a894b0ebe))) (q (q (w 0x48e05b87830a46 0x1e0c29184d30aa1 0x51e3c68537016e 0x27844df89dd0f15) (w 0x1e1c3c281a1020e 0xc740a38453088e 0x2dc3c185230246 0x1544a5875f05ca)) (q (w 0x11144cf40b7857a 0x124205bc2bd016e 0x48e2988107071a 0x2de13e84e1016d) (w 0x16320a3c5190841 0x26e416742bf934a 0x41c29984d305ca 0x14dc4a5875f057a)))) (q (q (q (w 0x9f433043a38f1a 0x206c2fc85610f0e 0xe8e15e878d0746 0x1016220847d0955) (w 0x101227dc53b1355 0x195c27d8783126a 0x68413e83550c02 0x1d7c17285610f0e)) (q (w 0xaf405b877d089e 0x252c1d187850a76 0xe8e0d0840486ab 0x27ca1aac3550f19) (w 0x1df426984fb8a46 0x1aac1aa83f7016e 0x1ea44c387848adb 0x19842fd86011026))) (q (q (w 0xb940d0844108fa 0xfdc15e894b0ebe 0x15b43c186ab06aa 0x173e17287a48b87) (w 0x7fc355c4dd0451 0xe541d9878b008e 0x2034203878506de 0xfa42e180d10b9e)) (q (w 0x172c32b819f10b6 0x180440d86371026 0x19842fc85fb0bfa 0x1de43bf81a108fa) (w 0xaf44a5875f05ca 0xe2c05b877d09a6 0x9f42b6878306aa 0x15b43c182bd0882))))) (q (q (q (q (w 0x1e141fc880c8b87 0x170c2fc844f0c6e 0x1e342b087870cc2 0xaf44a5875f04fa) (w 0xd541c580b70efa 0x26021aac56d0f06 0x26944dd80491076 0x11041728519053e)) (q (w 0x25b423484068adb 0x181413e85030c12 0x15fc2f288130b1a 0x195c25783a30bd2) (w 0x684220847d0bd6 0x1dfc2f58657033e 0xc7417286a90ef2 0x1e342b08787063e))) (q (q (w 0x252c05b875f06aa 0x113c4594503857a 0x404083878b0f0a 0x160c4bd812f09ba) (w 0x9ec027819f0cb6 0x11040d0853705ca 0xd543c685610f0e 0x252c05b877d0ebe)) (q (w 0x199c26545c3857a 0x1e2c26e84b312f6 0x40416089bb1166 0x1aa43bc812f0262) (w 0xaf44a5875f05ca 0xdca2e7c44f0a6e 0x11a423a840701a2 0x204c32983a30936)))) (q (q (q (w 0x11f422085a10b46 0x97c4dd44698c9a 0x13744ab425f85ca 0xb0440f88b30f16) (w 0x2374081840f0202 0x173c023804904be 0x1e141c7844f08d2 0x11f4220853705ca)) (q (w 0x16342b686050a06 0x1e342b087870342 0xaf426980b70efa 0x170c2bc86110ef2) (w 0x1d7c1aa831f063a 0x9f4354877f1296 0x12444e589868207 0x7fc0fc83911376))) (q (q (w 0x40c1728107059a 0x15b4281847d0882 0x15843c381a10b1a 0x1de415e80b70f1a) (w 0xc742e185790c22 0x252c3af8355063e 0x216a081c6a90efe 0xebc1f4836f1096)) (q (w 0x11a409780470762 0x1e143c5844f072a 0x142c2998531058a 0x16342bc86050206) (w 0x1dfc220847d0b86 0xc7c18e82e50d52 0x1e342b087870342 0x2dc3be875f06aa)))))) (q (q (q (q (q (w 0x279415e894b09a6 0x132a05bc78d0a6e 0x17b430c82cd0a2e 0x40e29886410c7a) (w 0x145416689a70995 0xe3408184210a32 0x97e2988107087a 0xc3415a877b0565)) (q (w 0x2de05b89a28583 0x21e2162c9c90599 0x205a1aac0c1019a 0x268a0fcc1fb03f2) (w 0x206c47a840f863e 0x11a64a5875f057a 0x103e4a5840f0ebd 0x11d615e843b133d))) (q (q (w 0x18fc3c1852310a9 0x6240b587870df6 0x4b409780c1031e 0x11a42cf840f08ea) (w 0x252c3af82bd020a 0x125c494812e82d7 0xaf4082899f031e 0x1d7c0b585190a66)) (q (w 0x26dc4fa41899296 0x10f421b877d0f06 0xa543a285250312 0xaf44a5875f02d6) (w 0x264a0b5c0b70e26 0x14ec05b87130a46 0x2dc28087128313 0x103e0b587850a76)))) (q (q (q (w 0x11f415e818f11d1 0x63c09785a30ca6 0x252c3af82bd020a 0x113c3be84470f06) (w 0x103c218816b0f0a 0x1b820b5c99b0f0e 0x1254370418f8502 0x168c329828113b6)) (q (w 0x1de43bf8107025e 0x5ac4a5875f0d52 0x5ae15e84450342 0x1e140c4c4470311) (w 0x26dc4fa877d02d6 0x268c29180b70e26 0x4a2207c783133e 0x22b4166412981a6))) (q (q (w 0x8c43c381f708fa 0x14cc27789af08b6 0x252c3af82bd020e 0x11a605b87130a4a) (w 0x11a43be816b098d 0x208c094874503c6 0x167c2d085371036 0x1c4c1a6812f0f1a)) (q (w 0x1d7c0838273016e 0x103c15e84371296 0x64c4f841298e5a 0x14940f189970df6) (w 0x1cb409486ad0e8a 0x41c29980b70e26 0xaf421b894b0ebe 0x20f41364129881e))))) (q (q (q (q (w 0x10dc083829501a6 0x14941aa82bc82d7 0xaf44c089fe86ab 0xd544c7835507f2) (w 0x4a43bb816b0e8a 0x252c3af8107086e 0x1e22094c40f057a 0xaf40ca86fb0582)) (q (w 0x22244c0416b8a4a 0x16844098823032b 0x1e1c23e816b0262 0x27bc3be84430aca) (w 0x14ec05b87130a4a 0xaf420781290f0a 0x204c23e819482d7 0x112c4c941959046))) (q (q (w 0x149415e81950f0e 0xb0629d80b70e26 0x168409881a1133d 0x110c0b587770582) (w 0x1c4c29289ef0efa 0x4a43c2853b016e 0x1e22094c2bd081e 0x149409480c1114e)) (q (w 0x20e2094c0b70e26 0x1d140b5c47d0882 0x267c20782bd0252 0xb06324849a8253) (w 0x22942ab85530ae6 0x208c220847d080a 0x195c2fe85a30bf6 0xd560d083570c02)))) (q (q (q (w 0x1e0c22385231381 0x1ddc3c3841906aa 0x1d7c15e81291342 0x27b43bf87791296) (w 0x4ba1aac0b70e26 0xd543c281070876 0x6841ab85fd0b46 0xaf44a5875f0f0e)) (q (w 0x266c4d087770252 0xd560d083568253 0x103e05b89ed0e25 0x148c20785370aa1) (w 0x23d415080dc881f 0x21642cc831d139a 0x12bc24a84810c46 0x14cc0d083eb13b6))) (q (q (w 0x144025812b020e 0x1e143be81071016 0x103c218844708aa 0x1aa43bc877f0802) (w 0x206c094894b0ebe 0x17f42d185f90c6e 0x68436d86010cae 0x1462b08787057a)) (q (w 0xc7418f839f0b09 0x1444165809f080e 0x12bc06881250a0e 0x11f40ca8557115a) (w 0x68402887830882 0x208c32b85610f0e 0x17ec300881b1026 0x1d7c3bf86db0bf2))))))))) (q (q (q (q (q (q (q (q (w 0x4a405b82bd1296 0x27b42db82cc80a3 0x1d7c23e85570a0e 0x11c05b87131296) (w 0x27e15e8129024a 0x3762ab85530dc1 0xc7c06e84770dc1 0x141c22389e281bb)) (q (w 0x37447a82cb0f0a 0x1dfc04f87830a46 0x252c3af86a90ef2 0x494060809d04e6) (w 0x105204fc2bd0252 0x1762092c523088e 0x23a43bc877f08ee 0xd4418e85790b0a))) (q (q (w 0x1a4430186571366 0x1aa43bf809f0d26 0x27405b894b0ebe 0xaf409381a100a2) (w 0xd4200ec129003a 0x206c41185f901ba 0x6243c1409f8bca 0x23d42fd8785032a)) (q (w 0x6844a5875f06a2 0x12c0384127857a 0x13bc240877d02b2 0x78c4cb82370df6) (w 0xaa43a285250e5a 0x1a4c2c485e10b6a 0xc7418f80dd0b1a 0x11c389801d024e)))) (q (q (q (w 0xaf40d0809f04e6 0x2dc0288129013a 0x1de4354894b0ebe 0x27b411b401d8efe) (w 0xa543a2872d03c6 0x1c4c4a5875f003a 0x9cc0948047016e 0x1e3450284c700a2)) (q (w 0x12e2238550803b 0xaf400e82e31345 0x22aa00ec94b0ebe 0x31c15440518a4e) (w 0x27e18e808680e3 0x21a05bc5c5010d 0x12bc25580a302ee 0x5e409f40a384b2))) (q (q (w 0x2a40a141278286 0x5e623d89268253 0x112421641898c46 0x147a15ec1190a92) (w 0xb9c1a7439f8a82 0x212c254440f84fa 0x11d6380865c88d3 0x213a23dc2e906a1)) (q (w 0x32c37444c78902 0x1a3448744d381ae 0x134e26982ad101e 0x1d4c36b897f0e99) (w 0x140414b84d28a03 0x29412686f70e76 0x13fc11a84f100d2 0xd142b2835906b6))))) (q (q (q (q (w 0x24c29285231236 0x210402282d90302 0x13a426882710666 0xbbc107851f05aa) (w 0xbfc05e8150814b 0xc4c27f83c709e2 0xdb408d839685df 0x8c411a802700d2)) (q (w 0xca4177828b0412 0x24c48d80a51296 0xccc02282d90302 0x210416a84d104e2) (w 0x147c274820f0a4a 0x8c4054823280d3 0x2ac07f8142814b 0x1941cb823508c2))) (q (q (w 0x73403481110232 0x9c40c08093014a 0x134416c82d5008a 0x147c29185251082) (w 0x1a6274820f0666 0x203c415868d1279 0xb743b040ff8bbe 0xb6c388418185ce)) (q (w 0x1b72118c1810e2a 0x1b4a177c2e705d6 0xbbe177871505d2 0x1c9a189c47d0aad) (w 0x22d42ab43338ac6 0x4721a2c29d1182 0x95440b411d82fa 0x68c1a682f1037e)))) (q (q (q (w 0x13bc035823682fb 0x1bb42b086f2837f 0xd66404874284ab 0xf1e3a382df0db9) (w 0x101a269c5651001 0xc2c3a044f188fa 0xd62280c2b309ff 0xf1c3b0435985d2)) (q (w 0x148c4fa435986b2 0x140e060862e878f 0x1b6228cc8f30eb9 0xb7c3ae45279012) (w 0xcbc3f4832a8a83 0x15b61718774865f 0x20022c4c5630e81 0x15b43d0459f8ac6))) (q (q (w 0x16de29b88048adb 0x23fa2e1c4ef00a1 0x79c3a045418a82 0x18162b188068b9f) (w 0xada308c5631009 0x140e21985250a06 0x21b231ec1e90561 0x120c47c465386de)) (q (w 0x1494410465d819a 0x3de07b863c8cc3 0x7660ec81e90c95 0xf1c29b85c31009) (w 0x14a6294880483d3 0x19722e1c5250565 0x30415b463d87f2 0x1b5449686ee8cbb)))))) (q (q (q (q (q (w 0x1aa629b891a8ccf 0x1e7236bc1ed046d 0x47236dc75905d2 0x25f421040bd817a) (w 0x1b860f28236823b 0x27a202ec28b00ba 0x1b6a37dc617008e 0x19842b188210a42)) (q (w 0x10402182d88cc3 0x10541e783868db7 0x208c4574701882e 0x79c48847139026) (w 0x1d4e33086d50dde 0x1d4c3afc4ed0ddd 0xa411746618cc2 0xd6429386dc8ea7))) (q (q (w 0xfb40d184ae86b3 0x12e291804a87db 0x12a217c11b085d 0x19842b6404b8a76) (w 0x29403682328a4f 0xe5e022839680db 0x15b647583bf139d 0x25223bbc5e10cb5)) (q (w 0xca416a45158a2a 0xf540ad81508ef3 0x91c12282fd015e 0x1d40048031004e) (w 0x916176884282b7 0x1ed443880f70c95 0x128c2b340f78a4a 0x14742e784b8848f)))) (q (q (q (w 0x121a2e7c4ed0a6e 0x4c32544878a3a 0x214a3bdc7e9002a 0x97a3bec51d01ce) (w 0x143c2ab425f89be 0xdf4037477f8996 0x4f420b813f014e 0x40408386f301c6)) (q (w 0x14ec3fd88ff0a3a 0x137c3bf47838a6e 0xdf423987d1071a 0x14b428e8417082a) (w 0x7fc229853b0ff6 0x23fc29b8539100e 0x1dfc06082a88eff 0x17a40d988230c32))) (q (q (w 0x14b414a82cd0bca 0x14dc29c880703fe 0x1d023bfc8ff05c2 0x3a415b87a583e2) (w 0x14743c1877f0eba 0x14dc393864b08a6 0x114c2b287a088a7 0x14dc40285cf0a6e)) (q (w 0x12e40ef874088a7 0x1dfe29b854b0a3a 0x1ea627681db0971 0x114e229877f0b6d) (w 0x192a12fc1ff04bd 0x1d041c282b303ba 0xd121c2c5370a3a 0x15540f1872705c2))))) (q (q (q (q (w 0x232c09545b7862e 0x41c21d82e311ce 0xadc06080f50de6 0x1e340cd83170b6e) (w 0x147418583050f42 0x1fec29c880711fe 0xc2e24085370a76 0x11643e8825f0de5)) (q (w 0xc2c3a045b788aa 0x14dc38584531002 0xc5c1a2430b870a 0x243434243458aaa) (w 0x73c13d8816870b 0xa9c1ab80d5018e 0x206c0d985f90552 0x3544bb477f8bca))) (q (q (w 0x17623dcc2a9054e 0x1ee4407868d02f2 0x20423dcc5790b1a 0xa9c0bc80d5039e) (w 0x17ec0d988230552 0x4243dc827b06ae 0xe1418e877f059a 0x1efc296819b136a)) (q (w 0x7fc14a87e70d9e 0x201c29d87fb05ba 0x1dfe29b88ff0a72 0x222c08085e30c25) (w 0xe3421c84df027e 0xdbc1be87d100de 0x30406584170de6 0x14b428e82a9100a)))) (q (q (q (w 0xb742db81ff052a 0x14e4403853b0ff6 0xc2c3ae872711fe 0x14dc38584531002) (w 0xdf440245e3812a 0x147420b813f00de 0x1bcc08080950b6e 0x175c40d82cd020e)) (q (w 0x14e440381ff0bc6 0x1fec16e852d052a 0x1d7439388ff0a76 0x1aaa3dcc5370616) (w 0x3040ac8099012e 0x17742d9857f0f72 0x7fc0cc85e30bbe 0x23fc29c880705ba))) (q (q (w 0xc2c3ae87270902 0x14dc38584531002 0x42c4468324812f 0x206c3468685059a) (w 0x1f9c36785d7101e 0x25f204cc2dd052a 0x40c2f484210c32 0x6d40374103859a)) (q (w 0x40c080813d027e 0x1f441c6843909be 0x32c20b86f306fa 0x147415488050182) (w 0x16dc0ff82950a5a 0x201c29d87fb05ba 0x1dfc3d088ff0a72 0x2004185875d0e4e))))))) (q (q (q (q (q (q (w 0x32e29b870b08a6 0x1dec20b83770e01 0x192c0a780e30f06 0xc0c17d82410486) (w 0x41c37986d10a3a 0x14dc47f853b0ff6 0x264467878c81c7 0x1fec2db874101c6)) (q (w 0x1dfc3d084810a76 0x25c38584531002 0x1a1418a8295059a 0x14b406585d71036) (w 0xb7429c880703fe 0x14dc185875d0e4e 0x6cc153409791fe 0x136c1d040998b92))) (q (q (w 0x10ec4e140cb87d6 0x173c40240e3820e 0x25e29b8097029f 0x23a20a7c537029d) (w 0x147425c41998872 0xc9628e82b68617 0x40a1bbc5370e81 0xe3426f84390f06)) (q (w 0x105c400837d0fa2 0xa5416e85b70efa 0x7c4325875d01ce 0x1fec296851d03be) (w 0x1c9c0ff80970a76 0x14e440388ff029e 0xbfa073c3770a6e 0x39c40243778486)))) (q (q (q (w 0x3e415b40e78a6e 0xade07380970a3a 0x108628e84eb1105 0x226c09e80a700dd) (w 0x200421c81030202 0x137c37980ef090e 0x10843e8838d04be 0x1d7414a82dd0b6e)) (q (w 0x7fc0738805056e 0x14b404b814f0e4e 0x1fec29c880711fe 0x97a037c5370a76) (w 0x3cc3ae86f305ba 0x1534393841701f6 0x108425e87d109da 0x14e440388ff0a3a))) (q (q (w 0xe0c29b853b0ff6 0xb742db409780de 0xb4393875d082e 0xe0c04b81ed03ea) (w 0x14e440388ff0a3a 0x1bc29b853b0ff6 0x47a037c537100a 0x7ac4024097824e)) (q (w 0x2014430874081cf 0x1d7429b87a10a3a 0x53c39382dd05c2 0x201207dc53711fe) (w 0x4f20fac5370616 0x1e9440242b7830e 0x26b20fac53703ea 0x152c0fa430b808e))))) (q (q (q (q (w 0x4f40d8870a83eb 0x12da0d8c0c101ae 0x804065438386de 0x18dc40f861b07fe) (w 0xaa2210c5d70bbe 0x50406081010d36 0x22da229c2950286 0x20142e484bd0366)) (q (w 0x114c02383a90452 0x1bcc296851d0962 0x23fc0ff829501f6 0x1d7429c880709ba) (w 0x15943d0827d03ea 0xea629b814f0e4e 0xd5c08080c1056d 0x6cc2fe82cd0552))) (q (q (w 0x171c2e485cb1036 0xea41d880470452 0x14b42b287a104fa 0x3ec37986d107ee) (w 0x7fc0fa875d052a 0x53c39384dd11fe 0x152c29b8539100e 0x5040da888e856f)) (q (w 0x89c13e80470f42 0x40440288db044a 0x14742f285c9059a 0x1bcc36883f70a5a) (w 0x7d43ae829501f6 0x1c9c26e88ff03fe 0xadc29c8807029e 0x13c21d4c5370a96)))) (q (q (q (w 0x14740e684bd06de 0x14ec3fd843307f2 0xa9c29b806f0fe6 0xea40d98813100a) (w 0x3ec15b88010a96 0x23fc0fa875d052a 0x1ef41d242b78a6e 0x108415543a9917e)) (q (w 0xea4023813f0182 0x40c084810107d6 0x13740ff8295071a 0x15c419043a9886a) (w 0x17cc259827f009a 0x23042658225044e 0x177440d881f0afe 0x13626e81ff0bae))) (q (q (w 0x200402681b10555 0x1f9c36787bf0752 0x40c084810b0202 0x13740ff8295071a) (w 0x6c41544321886a 0xe3408181010de6 0x7fc0fa875d052a 0x10d407d814f0e4e)) (q (w 0x1fec03787f30fa2 0x14dc29c88070a76 0x12fa1d4c52d11fe 0x73428e80cb06de) (w 0x80443f84068197 0x18dc40f881307fe 0x14b406586130c2a 0x32e21a838d07f2)))))) (q (q (q (q (q (w 0x20ac20e84650931 0xea42eb85df0c6e 0x1f9c06588010362 0x15dc085810107f2) (w 0x4240e785710c8e 0x7fc14a838d0206 0x1b3c3df843509ba 0x3ec3e8832103a2)) (q (w 0x1fec03787f30de6 0x23fc29c88070a76 0x1c9c0fa875d0a5a 0xadc4028537029e) (w 0x15dc06541b18a6e 0x1efc0e781d1100a 0x1bc3f987e70d9e 0x40c084845f1002))) (q (q (w 0x1bcc23087d1071a 0x7fc0fa875d052a 0x53c39384dd01f6 0x14b429c88070862) (w 0x23fc29b853b0ff6 0x32c02682a68197 0xe34081810b0212 0x6c421884610fa2)) (q (w 0x1f9c36787bf0a5a 0x3ec379853b0ff6 0x7fc0fa875d052a 0x53c39384dd11fe) (w 0x13629b8539100e 0x194a065c895054d 0x20142f284bd1026 0x14b428e81ff059a)))) (q (q (q (w 0x1fec0838539100e 0xb7c14a81cd0a76 0x1bc3f980d311fe 0x161207dc04d0a6e) (w 0x4ac10181770136 0x23d4166867d0246 0x18d440d86370b06 0x2644469801f0c56)) (q (w 0xa5421b810707f2 0x201200fc0d305be 0x3ec00f836f097a 0x201c3f3852d0a3a) (w 0x73429d87fb0a72 0x14dc03787f311fe 0x23dc393401f809a 0x1f44275880481f7))) (q (q (w 0xb7c00f80fb04be 0x1fec29c880711fe 0x7e02685370a76 0x1d7207dc483138d) (w 0x73429b801f0cba 0xb1420541038a3a 0xacc183878d053a 0x10dc08383f90a5a)) (q (w 0x7c3ae806f0fe6 0x147425e836f03fe 0xb9440281cd0a96 0x201c29d87fb009a) (w 0x40c29b88ff0a72 0x206c418878c8213 0x102c3d0862b03aa 0x41c1fc852d01f6))))) (q (q (q (q (w 0x1fcc29d87fb086e 0x7fc00f875d00de 0x1341728539100e 0x201425e836f11fe) (w 0x40c0e6854b0a3a 0x40e29b81090e16 0x204c2c785151009 0xc5c2aa88f50bca)) (q (w 0x1c2c482878d053a 0x41c1fc852d01f6 0x73419280c10a96 0x10dc00f875d0a3a) (w 0x23fc29d87fb009a 0x42629b806f0fe6 0x1d7428e81cd0a01 0x42200fc537003e))) (q (q (w 0x1c9c00f87a10a4e 0x48429e85370206 0xc443a0401f809a 0xacc06080fb0e16) (w 0x41c1fc851d064a 0x1fcc29d87fb086e 0x134171853700de 0x17b428d410391fe)) (q (w 0x33407d410991ea 0x14dc073810281f7 0x26c010858481cf 0x4ac09681750406) (w 0x2334166867d0246 0x175c2ef881b0c6e 0x1d7414a80d30556 0x1f9c296872701ce)))) (q (q (q (w 0x41c1fc8539100e 0x1fcc29d87fb086e 0xb8c00f853700de 0xb32010c8ff009a) (w 0x39e14a80d3105e 0x200422d854b075d 0x4b446e836f008e 0x17ac40988cd10da)) (q (w 0x41c36883f70bca 0x1f4403787f3086e 0x134171802104be 0x14e4403853b0ff6) (w 0xafa081c53711fe 0x4b44ae810b8092 0x13c085412385c6 0x13c26e8226809f))) (q (q (w 0xc7c09185a50afe 0x40c16682cf063a 0x10dc3f386cf0f7e 0x14e4403802103fe) (w 0x1fec083801f05c6 0x1bc3f9804d0a76 0x40e29b852d11fe 0x67409788e50445)) (q (w 0xc7c2c6804f04f6 0xb3416789a5063a 0x9f4112404f85c6 0x13c2f4857f09ba) (w 0x1efc296810301a2 0x10dc08387e70d9e 0x7fc00f806f0fe6 0x1fec02682e30042)))))))) (q (q (q (q (q (q (q (w 0x23fc29c88070a76 0xc3438540218a6e 0x147406080cd056a 0x1e84026806f0fe6) (w 0x17ca027c5370042 0x19f4112829d02ee 0x18dc2e882cd059e 0x41c31586351036)) (q (w 0x242c269410385ca 0x40c1fc80210f42 0x14e440381ff09ba 0x1bc3f9804d003e) (w 0x1b3c3f3853b0ff6 0x40e29688ff0a6e 0x1ed432581e11009 0xad401681030e16))) (q (q (w 0x39c3ae84ff0566 0x14b428e81ff05ca 0x23fc0838539100e 0x1fcc29d87fb009a) (w 0x843d0801f00de 0xc3407b40e78a6e 0x38c316890a81ef 0x3dc38585651002)) (q (w 0x129426940e387f2 0x1d72081c2950556 0x13447f810301c6 0x1bc3f9853b0ff6) (w 0x1e840738727003e 0x14a200fc5370042 0x13400f854109fe 0x39c39380210f42)))) (q (q (q (w 0x13c3ae401f8a6e 0x1fcc026801f01a6 0x85200fc53700de 0x2c3bd40218392) (w 0x68c043404d8fd2 0x13e1a783570632 0x58c03d814b0c95 0xe62037c30902ca)) (q (w 0x1141cd40e3808a 0x40e3c087ac81cf 0x2562085c5210e95 0x149444c40ed81da) (w 0x4b62a4842e8247 0x135201ec03d06c9 0x484293414f8a72 0x72613b89f68363))) (q (q (w 0x22ca0bdc6db02f5 0x10cc31741d58a7e 0x7d6439868083c3 0x27aa0b7c2e902dd) (w 0xec0fc42018a5e 0x80e1ee88fc83f3 0x147a10ac3d913a1 0xb841a242278a8e)) (q (w 0x28e4a980a284bf 0x204213bc5210ad9 0x151c03442ab87be 0xace174894e80d3) (w 0x9da15bc2df0d59 0x53423842778a72 0xfe42198912857f 0x2532162c47f01ae))))) (q (q (q (q (w 0xfd41ea42e583ee 0xc862c581a4861b 0xc960e881cf0ae1 0x120c1fc843511f1) (w 0xd9623b8858868b 0x43e2c8859d021d 0x147a1ccc14d05f9 0xea6292839b803e)) (q (w 0x1f021eac07b04a1 0x53419c43f5818a 0x35414c43398612 0x208c45682a887ef) (w 0x15843b7440b8366 0x15843cd44218eea 0x1584361442f8f42 0x15843a044538d9e))) (q (q (w 0x1144230839688cb 0x121e29c898888e3 0xe6a252c4e10f99 0x9c427944b18a46) (w 0xbfc0bf832d068e 0x1dc00a832b1146 0x3c19c830900fa 0x9f439042718482)) (q (w 0xce613e870e8657 0x24da0efc1df049d 0x592138c30904e2 0x23121a3c0c108e6) (w 0xc5449b44b38a7a 0x145c28482c88973 0x135629e877889a7 0x6043a382e10e85)))) (q (q (q (w 0xa36146824c8303 0x3c120830904e2 0x77c17c880489e3 0xc24120827105f3) (w 0x77c104872289e7 0x13fe184824104e2 0x90413881df0f39 0x103a280c4f10612)) (q (w 0xa9c40785fd0972 0x77c2808771052a 0x8c4184824104e2 0x13fc278820909e6) (w 0x8240e6824e8413 0x826184824104e2 0x1d64402852510dd 0xc24120827103be))) (q (q (w 0x16e40d242098412 0xb3c28682c68973 0xabc1a388ac858f 0x17ec0d98823054e) (w 0xc54055879d081e 0x77c49b81810eb2 0xc24007824104e2 0xc241208271049a)) (q (w 0x99c10b81ca8303 0x73410d824905f6 0xc2412082710302 0x72c13282168303) (w 0x9c40c081dd0492 0x1c8c10d83090482 0xc24138824103be 0x6040eb824e8303)))))) (q (q (q (q (q (w 0xa34184824104e2 0xc24007824104e2 0xc24138824105f2 0x75e0b9812a8303) (w 0x24ea0c0c2090301 0xb6c15341df89ce 0x14e42674209852a 0x92642487e8842f)) (q (w 0x85a126c3150abd 0x40a10bc3e307ce 0xee41f385550492 0x40e1e083c307ca) (w 0xe4a132c2dd1255 0xf520eec1dd03de 0x7fc16341e583ca 0xf941f3824c83df))) (q (q (w 0x85e2718216849b 0x99e33280c30649 0x1f82138c451084d 0x3c4158428d842e) (w 0xac62b187e881e3 0x1b9c23a84370c79 0x38407287d50fb2 0xad40ee80e9025a)) (q (w 0xf941dc85c30206 0x14941f183c10786 0x70400285c081cb 0x8944ad829f0542) (w 0x17f440d85cb1182 0x1fa4126834f0bf2 0x85c3f284dd03fe 0x3943b482e10fc2)))) (q (q (q (w 0x9f400f87a70d6a 0x39639a82b10f2a 0x1f62074c28d0fc9 0x22843ea81190a06) (w 0xd4c373831501ea 0x1da43018915048a 0x66c487825f0d26 0xc440f884750902)) (q (w 0x9f41e083c30772 0x1f9407282b10f2a 0x1cd42aa87e1051a 0x4b62b087e881eb) (w 0x1e0407a81c18fba 0x3d4182873481eb 0x9243b440e581ca 0x203c4588209003a))) (q (q (w 0x1d4417383e507ce 0x66c0e040f581ca 0x11d407a85fd06ae 0x9f41dc83c10786) (w 0x3d6072875105ce 0x31c0eec3250c45 0x17ec411840b02f2 0x1f74240819b06ae)) (q (w 0xb9c07a87e90ac2 0x1e9c35a83d704fa 0xee41e083c308ea 0x10a207ac0e50ea2) (w 0x7c61f183e508a2 0x3d4124c2b10f29 0x5c405985b081eb 0xbcc1ff8829095a))))) (q (q (q (q (w 0x16f431b81b30cae 0x103c2fc85fb0c02 0x3d40aa87a707ae 0x1f8410b87e50a5e) (w 0x3943a882e7052e 0xf941f3855e81eb 0x3d437d85fc84bf 0xe3412f8315081e)) (q (w 0x1f943e283eb0872 0x1f8410b889109d6 0x1e543ee87810206 0x1fa42b185611092) (w 0x3943a883e507ce 0x209c20740f58a7a 0x158c3ca810308fa 0x1fa412680e50ea2))) (q (q (w 0x116422f87d50fba 0x1e0207ac53d01ea 0x158c42487950646 0x1d4417583e507ce) (w 0x4b43ee87e901ca 0x276a081c0f50dce 0x9f4175821793b2 0xc94067425f8342)) (q (w 0x17ec06186230366 0x9f40d083551286 0x21243ca878108ee 0x40c0e087e90ac6) (w 0x1f6407a86e705d6 0x1ad41eb83e507ce 0x3d607287510f4e 0x1fa42b0816b0fb9)))) (q (q (q (w 0x7c43ea86e705d6 0xf8c1f280f5107e 0x103a07ac0e50ea2 0x934081c265103a) (w 0x1d441a48567003e 0x4b407a876901ca 0x812072c0e90492 0xfdc15740b7816e)) (q (w 0x3d629582b881d3 0xbd2096c27d069d 0x154c31141c18476 0x205a102c66503e3) (w 0xe3420e423b837a 0x148446c87348493 0x1f84072871b09da 0x1a4c2f0890081cb))) (q (q (w 0x99608382b6849b 0xd5a146c1af0d79 0x214214fc1a30502 0x104a150c4e90a72) (w 0x143406542af86fa 0x1fe409287f08197 0x143404c822a8563 0x8ae27388688133)) (q (w 0x200a15ac35d05ad 0x1b215cc72513a6 0x14b428f406d9192 0x7cc1c084ba859f) (w 0xdec1f983b285f3 0x14cc3cc405f80be 0x14c43cf43118ec2 0x3940d443238ec2))))))) (q (q (q (q (q (w 0x24e07280928353 0x5ea196c0e50659 0x394198417b81ca 0xd1e07288a28663) (w 0x2aa1a1c0e50685 0x39414740ab81ca 0xa160728284851f 0x4a00ac0e50029)) (q (w 0x394005401381ca 0xa1e07282868017 0x189a072c0e50301 0x99c15441818a0e) (w 0x32c2fd81b31046 0x1f4c35d87ab06aa 0x14340d0816b04fa 0x5ac38e42678a0e))) (q (q (w 0x14bc3b6426784ce 0x1ce4297873e86a7 0x1dcc29987f886bb 0xd4e298835286f7) (w 0xe063fb852f1005 0xe4e3ff852f0fe9 0xece392852f0e3d 0xee63b885330fed)) (q (w 0xf063b285330f91 0xf0e3e7852f0f91 0xf56381852f0e11 0xf5e3cc852f0f3d) (w 0x1dc21a9c35306f5 0x1c421bdc8030a62 0x14c43f843e38a62 0x14bc3f543e58ed6)))) (q (q (q (w 0x14c43b743e78fe2 0x14d404343f38ffe 0xffe29887ce87ef 0x167a20ec52f0ff5) (w 0x107440344278aca 0x20142b087fc88eb 0x12b6213842e88ef 0xb3c25dc5211009)) (q (w 0x24641338476899f 0x148c29084cf0ac6 0x14cc3b54267859e 0xccc17744f18fd6) (w 0x13ce48c82ce8667 0xcca27fc563099d 0x99e090826705d6 0xb3c29185210fdd))) (q (q (w 0xb3c29087fc8667 0x14040b583328a03 0x1462199c4cf0ac2 0x48415183330cc2) (w 0x10b2133c4ff04ce 0x1c92151c041008a 0x1394028433387c6 0x11cc06085da87c7)) (q (w 0x2c32f44e5882e 0x1406009801509ff 0x4c0058015002d 0x141c42688e88a07) (w 0x24c24f842a8a37 0x118423882768857 0x2514071842c893f 0xcb2293c4510232))))) (q (q (q (q (w 0x13bc0714529923e 0x274c402453589d2 0x14fe13386ee8a73 0x8922a0c27d1089) (w 0xe0c203454b89c2 0x73c24a82aa8a9b 0x195c15385410952 0x1a3c34885e10c86)) (q (w 0x155c06c80c90d26 0x1edc3f7847d03c2 0x141c28687f70d8e 0x11dc3e6872307d6) (w 0x15960d681428557 0x84408a80670125 0x61c16a82d70286 0x180c2078357062a))) (q (q (w 0x7842ab80c10d26 0x1ff43fb87ef08fa 0x14b436d850704fa 0x5f60c8817c8adb) (w 0x15b6230856d0e45 0x24a2b2c0670ac9 0xb5416b8211022a 0x1bd2108c6db0686)) (q (w 0x78406b80c10aca 0xb9c38f87210e3a 0x84428384610ada 0x1f1a108c52d0a7e) (w 0x1f222b6c7eb0872 0x15b62b68433087e 0x1c8a155c2ab0ffa 0x148c10882ab05ce)))) (q (q (w 0x84626782cf0a42 0x13ca155c52d1311 0x5a41b242118422 0xa7c1ab855704c2) (w 0x1a34167c541081e 0x177440786430bfa 0x13ce13e82e70a0e 0x11c0a18187042d)) (q (w 0x10e41d083a70836 0x11b4348421787d6 0x247433284950166 0x181c30584730ad6) (w 0x141c1b783750826 0xdd606084010a16 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(14,1523770),(15,247),(16,1035923583283822759),(30,3763523139640452431888),(37,15571017941),(38,139653681987788),(39,65803276402610448316462843953429069830),(40,127558718496969),(43,9740205143287027277828),(44,9740205152083120300036),(46,1044930232648343685),(47,8560262140434175893637),(52,127005875314844),(54,604184865318312821247228280984),(55,628940037776913479627451900052),(56,11363446580124630360083),(67,14610172612439680614406),(73,95668115996806),(75,534854781217937638013594124424),(76,294661163487504539211285168136),(79,980472087565864149586362368006),(81,8032705742153564118512365650313222),(82,1044928033423917201),(85,105015240040582),(90,427414925405244433001402833116496214065175),(91,2068998914540794743476858210353158),(92,963857191877664917),(93,855787295843983507),(94,117658147291287),(95,842259452048605331),(101,35967941462495519601623072),(103,8052879203663587305158078852440070),(110,63140297386653653977865409110961422342),(113,15436677319),(114,102815948365981),(115,15436792007),(116,8052879203663255250252853686804486),(118,815240603533221912),(120,846776246755074181),(122,959370086870974621),(123,1144020420372275357),(125,217903139613452532104625856534),(127,1391662868298637332),(129,3800322047248498597929),(132,20273120502715742820949517564985622553),(133,15504023716),(134,10256777031044749778962),(135,1744480360882367976155257424183302),(142,59489889687644719326815724927050891286),(143,963870386419851410),(145,127557845835957),(146,120960709206164),(147,972864940955304072),(148,7969790664947769966737),(150,1441187619047669801),(163,103367511405016790554009622),(167,1071983718196125862),(169,119859250946199),(171,386576056526321564460539846610543106375684),(173,296760788041313190439944448717391366594693),(179,792376530320781444725915140127),(181,436895896857649177),(182,94905178124557991190716439),(183,26598766346968594762637317),(186,693275137234948523123475161108),(188,25502113821),(189,1107986124452839568),(190,234973840262091569683185329389895085664624758602383364),(192,208915196026909),(196,1783634364883025949),(199,27203708930677967943876614),(202,1878054376631902228),(204,12986944727638753222688),(207,1585320400852819985),(212,1013405584475791494),(216,864791195355127833),(217,3416373),(223,905320293467455641),(224,777516414146051396364189057050),(228,1657381293090267177),(234,9408879927867479761046),(235,693273020692386448246155976724),(236,1144013822497169554),(238,222852783560059865803132125190),(239,130857387614409),(240,549492486692315156),(242,6936768500368307101829),(244,14295834793),(247,93695551328666912121233430),(248,217711557328962),(250,574471886044213639015920894084),(252,1582191373794258791636246970105860),(256,31133455808772301266485295),(257,29319956398878216853520390),(258,1783634366158192706),(260,1387144423049437220),(262,1148545463831879849),(264,571996005891815361529911369781),(265,819750800968704162),(266,29319771904415881993895942),(267,29963192254042352817875449193872555575492020207664),(268,1035927981531652258),(270,130870573697653067947089961),(275,16376455351),(277,1108012516356202662),(280,864791195288018997),(285,12961311711839042777250506621497425924),(290,1441187617638162457),(291,17047224417),(292,846786653983331405525146026057),(294,115159187374362410541817906),(298,10201333784),(301,89464606297072073175277604),(303,240188780625080472599399833625),(306,35666521794940442994188313),(307,7986389017),(310,11363577186163293044761),(312,1108007568553853081),(315,76775349875236576058474694),(322,58337570702943275355152518),(323,869292046204256390),(326,58337681405925716353327257),(327,869299743725060230),(332,14647012061241271173124),(335,1441205211435040785),(336,1099005316966981785),(337,135254427492487),(341,1876087),(343,8449599696438547783828),(344,8486493147195121516628),(345,11363577191111498047513),(346,1107991623487463574),(347,35666447904377508301316118),(348,1108011966666686504),(350,968391031162069145),(351,999920078253678749),(352,1801492083791020062),(354,29319661241960341157855261),(355,11437260579666835849238),(359,284383376665044388211256384020702748515725175662387206),(370,1108013067185020967),(375,864783497632882741),(379,472949921420412164803229081740),(380,1044961021390069893),(389,972861642083934217),(390,8302025737800416108684),(392,963875885588340800),(393,208915397353557),(400,1947304454500553425822304321011718),(401,1035933479626268736),(402,119988322805682997972582406),(405,1008898681950707761),(406,6899906537417474179206),(407,869299743993495686),(408,74355948493299354684227718),(409,1035927981128605736),(410,140200686051478),(411,846779546565206189),(412,810740296265924657),(417,1148522920622030982),(418,4501397413886855192596),(419,1148522920890466438),(425,126458199982199),(426,11806353092075854364697),(428,864791196094103609),(430,126458199900279),(432,842273747243442339),(434,240188478024659151823619358726),(435,1531274456747122755),(437,954875284611965060),(438,109412279795844),(441,178125716103172),(442,2408770421792157985314049625173399355992883204),(443,1058449279075852442),(445,126459139506295),(448,126459139768439),(449,134155989721157),(450,292173496603566979559526285344),(451,1026932878649892996),(452,1026937276964839556),(455,179226167279687),(456,179227241021511),(457,1035951073959796832),(459,14362935495),(460,986392784616775837),(461,244),(463,17114759383),(465,12986944728738130567193),(468,181),(473,1035945573314650152),(475,3320765253625703841796),(476,125358688354423),(477,923326993851793540),(480,963880283634851912),(481,1035945575462133832),(482,986377388634980484),(483,135254226051241),(484,126456052408487),(485,574473094970082794893887996036),(490,1035945572509343772),(491,1035945574925262912),(496,123159329734800),(497,127008962683081),(498,1035944474742546516),(499,1035945576267440212),(502,106389051208817216156344337),(504,1513262256791027728),(505,1035951071812313184),(506,12544200349672429264915),(507,2413859308597346055035498929455110),(511,1035937873444536375),(514,12986944728738130296857),(517,1878051625906905108),(518,3579051193654931914772),(519,1441187619047645225),(520,1031445275444158665),(526,139652338999399),(528,12214599734),(531,1581152),(532,8191327264457341984921),(533,631423776943412049322787864710),(535,12885688384),(553,786439),(555,7859218283048077516936),(562,1843372),(564,240188780772721990180549558340),(568,14564253849),(570,139653413519479),(571,1867872),(573,11806208975238309609497),(579,1892581),(582,123160135106716),(584,103367511405016791560798230),(588,1576312652513886238),(589,1576312102422495262),(591,76775349875236576394117273),(592,1008928926708973726),(594,125357748199465),(598,786496),(600,213),(601,118209782268057),(602,222108194725922),(604,119687198065345722786709520),(605,2081013),(610,292187098568775839153142677552),(611,4501442454831937880093),(615,2080887),(617,11437427216151650689062),(618,106115422937254),(619,1108012515214614567),(626,4949455178078225176462611362258994),(632,963886880704618580),(633,51343845184119154508058164100254212102),(636,140203505017002),(637,135255501217993),(638,131407344877742),(639,70730646931626592939688038),(640,1053968771273293926),(641,1053965472738410592),(650,6896623450106886094795237938077716),(652,1144019870548434969),(653,4390761989290169278496),(659,9076834038087905894553),(660,4462595634782173150775706433781894),(666,15637995689),(668,139654487277737),(671,125354527088693),(672,13577299087540454170665),(674,73752998423696959128125608),(677,89463204128345290686382116),(678,841872979749375704410402496594),(690,7969898749689559416977),(692,19948751929819157265170436),(693,213861052039234),(694,963886881912397913),(695,1825580282690812405835944039596036),(697,220458121805890),(698,224307217981474),(699,15089733908562725355524),(700,15089787958356128956422),(701,14056855883913974382624),(702,1391662868097171476),(703,3481897),(704,3449173),(705,3547417),(707,3252489),(708,1581228),(710,14462598659850004201478),(712,14794640053176776130566),(713,2023526),(714,3481929),(715,1703885825068828578298268649308164),(716,3252501),(717,3252503),(719,15033966688),(721,3449113),(723,3121433),(724,12986944727637813362713),(725,3219739),(726,122515776477763327340115357399514867712006),(730,3547421),(734,3383611),(735,3252517),(738,3252519),(741,3449129),(742,7564011842070027468957),(744,3547433),(745,3219755),(746,19948973317769639544012804),(748,224306412503106),(752,3547445),(755,3449143),(759,1148553160883159135),(760,3416379),(762,3350847),(763,900808995714924616),(767,3023169),(769,3547457),(770,15436619878),(772,216060075294786),(773,3252549),(775,3252551),(776,1867969),(779,3449161),(783,4501388390743339843613),(784,756693807639068712),(785,217709342736450),(786,1107989974220087459),(793,126033652970117782038814745),(795,3383639),(797,2393564522011669832017055712936006),(799,232759024658453856363122933785),(801,3481969),(805,139648849559684),(811,3514721),(812,125355198398596),(815,1035916984536039526),(816,140199075184697),(817,963859390498111574),(819,1044942877032120344),(820,69218936178207302151905319),(824,954852191243370580),(825,810737003167514676),(827,4501537032623404761138),(828,864780198695960640),(829,729666712316706840),(830,12617996332616766644249),(831,8154447273364171366557),(833,983017480915924713164960333830),(834,93696104730989123407880230),(836,139653413257335),(837,93696104730989123407880214),(842,16510656725),(852,1148545463831945385),(853,89464310932989713259479048),(857,855787295844049043),(860,12949965645805820968966),(862,7121298999746791547040),(875,8560320671284265549957),(877,16510279815),(880,8560081978854747472005),(895,117659959255191),(896,73752887684684622135984260),(905,1878051628054650948),(907,212947450041573385342862540804),(937,7268809891495854506117),(943,128104447279128),(955,2892085),(967,16576725078),(980,134155787903139),(984,3579051196404516331545),(992,12544200349672429223955),(1031,3449141),(1032,27203708930660923433074692),(1033,3416405),(1034,1387139475247112212),(1036,257511175282179366483094929416),(1037,3383607),(1039,3383655),(1040,2089204),(1041,3416445),(1042,1715907195914551328),(1043,21542944860),(1044,1387141124581662740),(1046,3121461),(1049,1860053724232704050),(1050,208915397255197),(1051,9003002018649833939091),(1052,3394597273062768812057),(1055,122060220833990),(1058,13577299087540454031401),(1059,134155787903140),(1067,97020650734929353638297622),(1068,27203708930667521308229638),(1069,12986944725439595806752),(1071,954858789118541908),(1073,2629941),(1074,1108019664121430217),(1075,1098981675319369875),(1077,9408947481861890171033),(1078,12544177830023884120084),(1080,1098981675319500963),(1082,869295345141883030),(1083,135255501217945),(1085,1148553157460549782),(1086,578520902475948191343979784545131028881456),(1088,1107986124989816982),(1090,1044961021927170212),(1091,1040457421293011112),(1094,25502122043),(1095,574473397496703618129044045960),(1096,135255501349080),(1097,19647110842791150504640532),(1099,8560320667435773747336),(1100,134155989614775),(1102,12961311729172319095035640455412973574),(1103,12544200349672563974164),(1104,12752183446),(1108,11585104753182225391642),(1110,25502122035),(1112,1387141124581662756),(1116,193137688850243785514731831302),(1117,869298094726373530),(1118,11363577186163292930073),(1123,99135496273106796059893768),(1126,3514649),(1128,7564011843719496237213),(1130,118210252169369),(1131,693272114366956623696335413268),(1133,134155989721125),(1134,693275741587177865995402526740),(1135,1108013065172328601),(1136,1108019662241996953),(1137,972895730301067417),(1140,12986944727638820331552),(1142,12544339963460102823956),(1143,1108012514678333609),(1144,97020097332607142351749161),(1146,93694961032856553415655449),(1147,17047560361),(1148,4501419933535065227284),(1149,1098997070629601373),(1153,31133492715770144364740612),(1155,972894630655205524),(1156,11363577186163427287065),(1159,208913719320605),(1161,227807566732857310913233305620),(1162,12148048020),(1163,936859236566376601),(1168,19608019702233996458672799008914849812),(1169,9076798002144061104275),(1170,127558718095429),(1174,1044961020786090153),(1175,1058450378654703789),(1176,1058450378587480221),(1177,8154384221869138354346),(1182,14021056770476006350868),(1183,1008892082800304153),(1184,27040902729827892490211995585688770869606115123208),(1186,15369691337),(1187,1099005867796496453),(1192,11806208973589243617321),(1193,1585320401054588960),(1194,202317119479856),(1199,27203708930671371008131076),(1200,105564659392553),(1201,402943173672859391873706630938115130540040),(1202,89464347826477860678557704),(1203,980472087565787576298069237766),(1204,160950038829212804942890434577),(1205,1026870196150976528),(1207,1585320401323098191),(1208,4300366071536401666507631748161668),(1209,11806208971939439124497),(1210,8264573740067217195024),(1211,973040820109872077192202076164),(1212,1098981125563719849),(1217,3579051192006067167257),(1218,864791187838803993),(1221,125909182521527),(1222,9408879935013164335272),(1226,20737392699),(1228,125906229502109),(1230,970568567251581107387169374214),(1236,9003002018649833971865),(1237,2015445),(1240,11806353092076257083423),(1241,11806353092075854422047),(1246,1661864000386105376),(1257,135255299915945),(1260,1589806406348177440),(1263,11806353092075854307345),(1267,53171087447980972688297322540794511366),(1268,99135717634043377827258376),(1277,15504023768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2305115,get4 s2305115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2305115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c411866f059d 0x85c30e86150c2e 0x11cc4d4421786ea 0x8c0648976859f) (w 0xdd628682a9054e 0x14fc1d3c45110d5 0x84429682ab08db 0x14bc3784211899e)) (q (w 0x73449245718dd6 0x17842c082a7080e 0x11f42ab86930d1a 0x21dc2a883e70862) (w 0x142c283850d0a5a 0x1484133857105ce 0x155c16783d48b0b 0x141c407868d0302))) (q (q (w 0xb3e1c982670ae2 0x8a22c5c52111f5 0x150426183570616 0x1a3c30185d10c86) (w 0x1fe42c585570d26 0x85a185c50704fa 0x14bc36587bb0fc6 0x304283827d05ce)) (q (w 0x3040e881cf0616 0x143416782a9054e 0xf0c26c852105ce 0x99c2b8858509d6) (w 0x106c01e42178726 0x98411483a50986 0x103c2a084a9008e 0x185c32186570286)))) (q (q (q (w 0x6440d186030ba2 0x1a343478691030e 0x155c28d80c10d26 0xf9c2b6847d11f2) (w 0xb9c2858507042e 0xf0c1f5827d09b2 0x99c2b8858509d6 0xe4c2c2854f0726)) (q (w 0xf61d983d70702 0x1434208837d09c9 0x13dc26442178a0e 0x18342c6838f04ba) (w 0xd5c14f837502d2 0x207c30185e1081e 0x11f42ab86870d26 0x141c1ce82170dd2))) (q (q (w 0x1b7c37284190a12 0x137413e82670d2e 0xc2e0e4858c859f 0x1a3c0c881a30c86) (w 0x10fc1ba85570a36 0x13cc34a86e908fa 0x14b416786e307d6 0x1b7c37285210a0e)) (q (w 0xb3e13386f10d2e 0x178432183750615 0x6440d186930d1e 0x11f41f5851b0aae) (w 0x111c22786e90dc6 0x1b9428382cf0862 0x99c37886970dbe 0x99c36982ef0dda))))) (q (q (q (q (w 0xf42968527007a 0xbbe22888e2859f 0xf429682cf08d9 0xb3c1d386dc859f) (w 0x99c2968211007a 0xf62678561099e 0xe02108c4e90d51 0xb3e108852d13a6)) (q (w 0x1ce0f680730065 0x197a185c207112d 0x1cc18586630a5e 0x1ce032813b0222) (w 0xd0e36d83430661 0xf54203836f00e6 0x30406b81870b02 0x155c47c851b0d1a))) (q (q (w 0xf0c1f3847d0702 0x10c423084590a9e 0x142c283852d059e 0x8441c982670ae2) (w 0xdbc33340738ac2 0x14b44e98431080e 0x155c34685810a16 0x141c02586e908fa)) (q (w 0x9543af82670dde 0x14b41d3807304ce 0xf6267803d00e6 0x1502039c3090a51) (w 0x15fc321822509ae 0x143429682a70bba 0x692108c27d05ce 0x164442c85bb02f2)))) (q (q (q (w 0x894207825d02d2 0x14c2bf85fd0d1a 0x26406585dd101e 0xb9c133850d054e) (w 0x27ec29f41a584fa 0x71c08586ee84ab 0xfb42c641c784ce 0x178432b89b306ea)) (q (w 0x155c34986910c06 0x71c109825308fa 0x1b9436982310a0e 0x10c436e86970dbe) (w 0x111c374844b0dda 0x1bc412a844f0dc6 0x1b6429986eb0a62 0x13d42a041c784ce))) (q (q (w 0x1a3c271864309a2 0x71c23e85570dde 0x113c37686e90dc6 0x1bac12a844b088e) (w 0x1b6429885330de2 0x141c29686d30dba 0x14cc38f41c784ce 0xf8c1dc42138e22)) (q (w 0xc9404f425586a6 0x1f5c3d7876d0322 0x103c21983570d7e 0xdbc203827d053e) (w 0x7341dc8521097a 0x160415482a70192 0x1a4c34686030bc2 0x954278847d0aae)))))) (q (q (q (q (q (w 0x142c283850d09ce 0x84204fc3530622 0x13841dc810b039a 0x8c404f83c1072e) (w 0x27e10983530622 0x84621085330fe9 0xe7a04fc09f0ac2 0x15640ef42138a42)) (q (w 0x26720efc395107e 0xb1c14f89b306ea 0x1a4c40d86030bc2 0x1fbc23e85570d0e) (w 0x141c0ea810103be 0x1edc36387df08a2 0x84c0fb87710e46 0x71c118821308ee))) (q (q (w 0x1e74267803d013e 0x27c296822b0426 0x13220efc4cf007a 0x137404384f703fa) (w 0x1d8c3b38773064a 0x1f8c44e41fd8d4a 0x14c418e86cb0f76 0x1d8c38b81fc8457)) (q (w 0x3640e7822b0d4a 0xaa415381910192 0x178414f840f06ae 0x1a1c349881f0c06) (w 0x85c1f2847d0aae 0x14842b083f304fa 0x106428485070a1a 0x141c18941fd873a)))) (q (q (q (w 0xccc0fe837a842f 0x114411881df0646 0x133c01e81c7013e 0x894172854083bf) (w 0x9f4270857f0c86 0x155c18e836483fb 0x68c2fe868d069e 0xa9c065880f0322)) (q (w 0x1f0c46d85070a1a 0x9f43b286b10f46 0x7f42ee42558a42 0x236c286852d054e) (w 0x7f6271852104aa 0x1f2c27088db0349 0x7f422987db0f66 0x6962b0852109c6))) (q (q (w 0xd3c12d82c307ed 0x17f4112884512aa 0x14c0c8857f0c86 0x32c2ee880f006e) (w 0x9f428682a70132 0x26612184f8806f 0x2c00980150cb1 0x66c41281808017)) (q (w 0x279c2398826802b 0x141c231849d057e 0xa4c0d681288197 0x2c2e688d1047e) (w 0x114404c83090196 0x2663db86c70fbe 0xbcc10b80b30b2d 0x17e42fd85bd1046))))) (q (q (q (q (w 0x26400e8317081e 0xaa406080150e0e 0x1f7c36387b709e6 0x7440e7873d0ee2) (w 0x141c2868037039a 0x130420c81c704ce 0x6943e684a504fa 0xf40ef8231013e)) (q (w 0x8c40d28477099e 0x56267803d03be 0x27c00a82130e45 0x153200ac4cf007a) (w 0x26628580378c62 0x120409280ef0df9 0x9342ab40cb88e6 0x1484283850d0196))) (q (q (w 0x88415340cb89c6 0x1a4c2ca85e1118e 0x10fc2ab809910fa 0x26343cb838b08fa) (w 0x138c21783eb0196 0x141c286852d0a42 0x138411881c7013e 0x543ce87150f22)) (q (w 0x560ef84cf007a 0x227204cc3ff0ec9 0x255411582610d4a 0x103c15383670a0a) (w 0x190c0c881a30192 0x23e430185e10b02 0x1a4c346868f0a36 0xf9410b847d087e)))) (q (q (q (w 0x15841f983eb0d2a 0x142c283850d0a5a 0x2641bd84e104fa 0x77c00a83230666) (w 0x5601e84cf0462 0x26636c85330dd5 0x26423089d30771 0x153204fc52d04ce)) (q (w 0x85c23e868d0b02 0x15b41dc85210a16 0x13c404f85610422 0x13a4133809910ee) (w 0x9e41a740998a5a 0x194049409f863a 0x32e09e8143022e 0x8dc03281350855))) (q (q (w 0x32c0c3835704e6 0xaa415380c1039a 0xa8c28686030bc2 0x85c3f740cb8a5a) (w 0x834065869308ee 0x1144025877105b6 0x26427482ab0a7e 0x26600a803d099e)) (q (w 0xc4422889fb0f39 0xf413380990dba 0x1b6429886f08133 0x11444e9837a8197) (w 0x99c065852d06a6 0x5601e80150132 0xe8201ec49d057d 0x1a5424f40998c2a))))))) (q (q (q (q (q (q (w 0x27ec271852d0de6 0x158c40282670ac6 0x105c01487008197 0x52094c143022f) (w 0x19c0a040cb8196 0x38c16b82b5051e 0x114408c842d008a 0x32c37984750d12)) (q (w 0x54133852d0ac6 0x6d40d58092802b 0x11c060813a80cf 0xee01d80b68197) (w 0x198a05ac16d0169 0x9da05bc0df01d6 0x3a4153413589c6 0x5b602b822281d3))) (q (q (w 0x21a074c32501d1 0x227a0c0c18b032e 0x131a0d2c47f01ae 0x69c0af41ab8336) (w 0x861358020836b 0x7820e3c2fb05aa 0x77e06b82c50a26 0x7f603281ad0275)) (q (w 0x83607580df002d 0x5ea108c27b010d 0x46409f813d014e 0xa6c03840a78a92) (w 0x5240da407181d2 0x6d601f813e81d3 0x3ce22b80f306d9 0x3860708111027d)))) (q (q (q (w 0xe1a109c9511139 0x35c40a402b8056 0x8861e7836a842f 0x4a111c3fd1225) (w 0x542009c14b06ee 0x10fc474415182fe 0x8ae06487c082ff 0xbfa028c4eb00a1)) (q (w 0x88a0a8c2fb02a2 0x203c10442238192 0x93607286728463 0x17841ab80710421) (w 0x95c11d42118c06 0xd3c1a886850142 0xdf448340a185b6 0x764078864a8477))) (q (q (w 0x282078c87110ce 0x286011868b0162 0xa9a058c4590829 0xa6c11141d98532) (w 0x95627788988447 0x102c154847912bd 0x12409842578366 0x96e1cc85028093)) (q (w 0x1220d8c1b10e21 0xe4087404981a2 0x9760ce858c821f 0x19da130c54711dd) (w 0x11e42ab426787f6 0xfe421a824884d7 0x9ee22f89fa84ef 0x2242149c3890759))))) (q (q (q (q (w 0x169c09542a389d6 0x18cc1b882568557 0x9414c42b581a6 0x168c2e58940804b) (w 0xafe4b289628533 0xb0e20788631179 0x132a162c18d12cd 0xaac41a42c789a6)) (q (w 0x972155c193019a 0x116c12a418d831a 0x14ec225855084ab 0x14840f5806c84bb) (w 0x164097406d89da 0x65c1ab405981a2 0x32414d82a8825f 0x8be032822e832f))) (q (q (w 0x1ea2015c3d10055 0x148c150429b8a42 0xb3e2a1887a8543 0x5aa172c0150d09) (w 0xc24009416b85d2 0x9de29782768027 0xada0d8c9850361 0x14f415c42b7802a)) (q (w 0x99629982648573 0x147a037c0e500dd 0x5410e43118a56 0x33e17480ce843b) (w 0x422189c0150709 0x22c0ad41098a66 0x28615280a082b7 0x692152c5430685)))) (q (q (q (w 0xb6c18941a58866 0x97e222825e8627 0x8420adc3bd02b5 0x46c05f421185ce) (w 0x46e359865e817f 0xc8e17682e90e1d 0x1c2199c45f0acd 0x10f43fa434390c6)) (q (w 0x51c47a4353888a 0xc940618682828f 0xb8c0d840c3819e 0x18dc0a340cf8692) (w 0x30a0a3c1071036 0x10ec3e440c385d2 0x6c61a987cb06a6 0x3d2171c2f702bd))) (q (q (w 0xfec47c40f5860e 0x3142bb42f788f2 0x12622188d70092 0x1bda062c9fb01c5) (w 0x1ca2182c307060a 0xc1618286f90612 0x1cfc07280130cbd 0x34003867a8027)) (q (w 0xd4e072865e860f 0x9aa012c0251179 0xd9c2b9426b8aa6 0xd96411826b1026) (w 0x10121b3c4650e75 0x1cea1b5c1950ca2 0x144407d43758ac2 0x6c0ab40fb8556)))))) (q (q (q (q (q (w 0x16d40988159013a 0x23b431a801b8b06 0xe424180cd106a 0x6c349409d81f6) (w 0xe424180cd013a 0x23b441a401b81f6 0xd5c2fd88131046 0x6e24180cd0036)) (q (w 0xe642c818f12e5 0x17ea04ec0d305ee 0x4c60b7835704ae 0x55e069819d0502) (w 0x5660b481731241 0x21b2098c0d30261 0x17842c0826d004a 0x9606986930d1a))) (q (q (w 0x1dba0b7c5530071 0x1b82136c74302d6 0x394359867300c6 0x1d3437c830509de) (w 0x9cc19c87290036 0x180c32b835502fe 0x11f42ab86930d22 0x1d3c3ab81a10882)) (q (w 0xd240908359062a 0x1584136831d003a 0x25cc4ba40638752 0x17f4346826b031e) (w 0x1f6c3d986c3101e 0xd64031816b1212 0xc7c18e83490242 0x18e1d4856104da)))) (q (q (q (w 0x12bc32d860302dd 0x684220847d042a 0x1d3c35087490eae 0x17f40b742158aa6) (w 0x1f6c3d986c3101e 0x18c10a816b1212 0xc741a4812106b2 0xea42b0826d063e)) (q (w 0x63c4b4885880c7 0xd24090835904d6 0x34c35287630ece 0x1d0c159880f0d1a) (w 0x18c18c831b062e 0x24bc27e40638752 0x1ca41828261066e 0xc5412c801b0672))) (q (q (w 0x204200dc3a90e9e 0x1984191416f84d6 0x75e0b481d6842b 0xe617485fd0071) (w 0x203c159426d84d6 0x9da01cc8b90072 0x562155c2b50c72 0x55c01c415982ee)) (q (w 0xe6174883908f2 0x1ca418281e50499 0xd5405f82730672 0x30406686030df2) (w 0x6841d1836b0cb6 0xd9413582c0817f 0x6c1ab85fb1046 0x2fc24981770abe))))) (q (q (q (q (w 0x1d3c0318543062a 0x1d5c23e84410342 0x741d485610eaa 0x161c02c88dc8037) (w 0xfd4051817f021e 0x160432b8355053e 0x1a3434886030b06 0xc6c4c185570d26)) (q (w 0xaec00d85550632 0x684350874f00c6 0x15843ab847d0882 0xea409082150752) (w 0x1ff427182f88037 0x23435984fd002e 0x1cec19680e50612 0x743628315077e))) (q (q (w 0x20e4241870500c6 0x1662b0816b05d2 0x7418a893106e9 0xba441c84830e0a) (w 0x2362b0801b02d6 0xb43fe8521097d 0x4c40c38165005e 0x16840eb88b904b2)) (q (w 0x1acc00b801904ae 0xcb403c80e50612 0x34c15d83150e76 0x55c031801d0d8a) (w 0x11cc36187b30fb6 0xba441c84830e0a 0x662b0801b02d6 0x23400c803d0a05)))) (q (q (q (w 0x20e423984830e0a 0x740b587f505d2 0x12da00cc5610036 0x1ff429084eb06f2) (w 0x5ac00c84430f96 0x1ff201ec5610036 0x1e62a1872113a6 0x2362fd81d104ad)) (q (w 0x28e13e83571126 0x24fc184893104b5 0xf403c873b0146 0xc5400e80190862) (w 0x1ecc3ed80d305d2 0x18c00d816b0d86 0x1a3413640198ac2 0xacc01ec80f003b))) (q (q (w 0x6403cc3190636 0x5ac3ed87b30d86 0xbf200cc5610036 0x40405e80fb060a) (w 0x150c090866105ae 0x9ac06883b68037 0x17ec41181950e26 0xce438783550f62)) (q (w 0x1d243a7801b0646 0x18c18a874508fa 0x1d5c00c84370832 0xdca00dc3a90ac2) (w 0x5fc0cf80870c16 0x1a442c08657080e 0x7842ab80d10d1a 0x6c2aa83190636)))))))) (q (q (q (q (q (q (q (w 0x1a843ab81a108fa 0xfe42b083a90e9e 0x157a00dc019086e 0xe6428184a100b2) (w 0x24c419683090116 0x20e424187050e76 0x10642a183150f0e 0x6421b816b0d8a)) (q (w 0x1584031801b05d2 0x203c2fe809c80b3 0x1642aa83190566 0x1f6c3d986c302b2) (w 0x54174816b01a6 0x641fc84370036 0xf448440198ac2 0x1b3c3ba831d063e))) (q (q (w 0xd243df85190fce 0x6e00c83a90eba 0x13201ec01f0a71 0x1acc07e802f061a) (w 0xcb403780770732 0x1d040c389310612 0x1c2c01e87270146 0x6c41c84730906)) (q (w 0x1f9c36784010242 0x112c06987bf0da2 0xc541a485190f1a 0xea43ae816b1002) (w 0x112c01e40598032 0x13402f864a807b 0x24c419683990d66 0x13ac38580e50612)))) (q (q (q (w 0x28c40287410326 0x1f4400d803d0e4e 0x1fec22580590886 0x1efc36887e70d9e) (w 0x1e340b5880101a6 0xea43ae83490a32 0x1ae200dc019062a 0x19f40958499033a)) (q (w 0x177c23c8637119a 0x242408389130bae 0x1f9c367831d052a 0xfe421b815902d6) (w 0x541a4851901a6 0xf61d480190eba 0x1bc04580b905ad 0x1c2c0d48741065a))) (q (q (w 0xe4239848304a6 0x56401e87751072 0x6c20c83f9086e 0x1b443f386cf0242) (w 0x200406980150f7e 0x14643c6801f02d6 0xc541d4875d0692 0x1d743df80790032)) (q (w 0xea400c86cf0fce 0x6e27a85ee8033 0x63a01cc3ef095d 0x1824322403d84d6) (w 0xbcc23581710932 0x17941ee83690be2 0xa74165863f0212 0x14cc2aa83f9020e))))) (q (q (q (q (w 0xf401282c4809b 0x14cc0a3402584f2 0x1ff40b5875880b3 0xea41cd85610a42) (w 0x7ec0c6804880bf 0x18e47b825c8093 0x1544b280490451 0x1efc3f386cf09c2)) (q (w 0x7fc163404984fa 0x1dd4403868909ba 0x1bc2a2880480df 0x183402487d1071e) (w 0x172c13586090bb2 0x206c40f88230b46 0x4b42fc85fb0bfa 0x643ba80630e4e))) (q (q (w 0x106402f87bf0fce 0x110c02a829880c7 0x1f444c5880480df 0x4b42fe806f00f3) (w 0x136447b872704fa 0x7c00c80630246 0x72031c05f0896 0x1efc3f386cf013e)) (q (w 0x6415b810500be 0x1dd4484880f0bfa 0x226200ec05f0eba 0x7402f844b11ee) (w 0x234161401d80c6 0x1f9c3678019025a 0x1c9c069805f0f7e 0x18c3ae801d0117)))) (q (q (q (w 0x25e43a0401d80be 0x17c00c804d0f1a 0x1c2c4cc8740809b 0x17c00c83510326) (w 0x204c28a84ca80c7 0x18c2fc85fb103e 0x13b40fb89150182 0x136c090806d03d6)) (q (w 0xe34402805f0fa2 0x95440384750fa2 0x128c0268775044e 0x17c00e87fb086e) (w 0x1240f78390809b 0x10dc00c810700b2 0x1ba024c60d1036 0x1243ba807909c2))) (q (q (w 0x172c13586090bb2 0x17ec2fe88230b46 0x1f9c00c812d0bf2 0x743fd801f0f7e) (w 0x17c026872704fa 0xd3c0ba80248093 0xad42fd85a108f6 0x95440387d10556)) (q (w 0x1efc3f386cf044e 0x9943ba80d3086e 0x743fd80490eba 0x1d74045805f0032) (w 0x159a00cc05f0092 0x12ec00c805f0692 0xea428c401980be 0x6602f80190692)))))) (q (q (q (q (q (w 0x7639e801f0d29 0xe6a012c0190e6e 0x20b441440498a42 0x150c188404d911a) (w 0x17e205865080b3 0x1fbc29081e7108d 0x12c400c871d004a 0x18e24088e8804b)) (q (w 0x1b62af85610941 0x4fa037c0410369 0xf1c3804079812e 0x14ec4e9408b88b2) (w 0x13b4496408d88a2 0x2760cd8356812f 0xd3c1a8818b031d 0x22b416440a382f2))) (q (q (w 0x17e42fd881b1046 0x208c49e40b9825a 0x7c46f40bd9026 0x2663898098817f) (w 0xb3a066c133059d 0x9fc11440d18232 0x63c097405380a6 0x432069c17910b2)) (q (w 0x3ee16682c902e6 0xaf444080f3027d 0x1ac22485490232 0x3f60cb816e81e7) (w 0x4160e680470465 0x24c4359839909fd 0x42607283090676 0x1bc2086c4eb1109)))) (q (q (q (w 0x2244401410f804a 0x1c94277810f08c2 0x11644e9410f803e 0x7f41524123803e) (w 0x1584403412b8222 0x4c64a38406825f 0x279a057c027015d 0xd1c1cc413384d6)) (q (w 0x1ec03b807d0026 0x51e39f83090d9a 0x10520abc9df0425 0xcbc08d41598892) (w 0x1b5a08dc07700f6 0x18143cf416b80c2 0x5c63b982db02df 0xbac40386610e49))) (q (q (w 0x5ce37883a90eb6 0x940bac27d06a9 0x1bc400c816e82ef 0xbda0c5c4b10fe2) (w 0xa143b9418d8aa6 0x1a0c17382dd0f3e 0x12bc0c3818d0c46 0x1b2c05e80ff0ca2)) (q (w 0x10fc3f187bb0d9a 0x1d6c23e83eb0e7e 0x3ac1a9418d8752 0x3040c6418f81be) (w 0x1fe41778772831b 0x155402681e105ba 0x11f4060818d0f16 0x1f3c07183a90eb6))))) (q (q (q (q (w 0x1fe43c78270831b 0x12a424980e303c2 0x10fc1f580bd0ca2 0x1dca0c9c47d0f9e) (w 0x200c16d89d3019a 0x201c00f85630f3e 0x14442aa89130f16 0x11f406081930a26)) (q (w 0x1f3c21f83a90eb6 0x200a066c18d0e4a 0x158c3cf418d928a 0x6360c687f8832b) (w 0x67640382e70329 0x6341d4875b03be 0x1c943f880cd0e12 0x67c0c7873e833f))) (q (q (w 0x15540f0818c833f 0x334060819f0f16 0x234401418d8fe2 0x7c4e983ca833f) (w 0x67c07383af005e 0x11840c684ef00d6 0x12c43f8818b019a 0x27613e809c805f)) (q (w 0xac2031c19b00c5 0x62e017843f0872 0x1cfc0a3830902c9 0x10cc4a287f8831b) (w 0x1f3c01782af0fe2 0x62e40184310316 0xb6c3b982e70571 0x67e1d4875b0f3e)))) (q (q (q (w 0x8cc02e82d10661 0x13b418581e70cbe 0x7c36688030e7e 0x1dcc08882e70e4a) (w 0x6a61d4875b05b6 0x1e2c0c3857b1119 0xbc0d482cf0276 0x1dcc25185670316)) (q (w 0xea43ad879f05b6 0x67c23087cf07d6 0x194152419f88fa 0x1c943b9819f0353) (w 0x159c3cf82e705b6 0x67e1d4875b0946 0x65c153831b02ad 0xa5c30185e1081e))) (q (q (w 0x75e23e888c836b 0x1b2c0f2c1b50d26 0xea43ad87e30f76 0x1cfa0f5c79f033e) (w 0x77c38481ef80e6 0x7ac3c580d10ff2 0x1c940cf802f0d9a 0x1d6c25185670352)) (q (w 0xa8c40141df8752 0x7ee3e781eb88c2 0x1e2a0fec9d911d1 0x66c384807303ca) (w 0x7ac3e7873f03fa 0x1eec36686cb04fa 0x7c0c5802f0fc6 0x1d6c3cf847d033e))))))) (q (q (q (q (q (q (w 0x7bc3c541e58752 0x7ae01786cd03ae 0xdbc40180970e7d 0x1a342c0840703df) (w 0x11443fc83f903d6 0x61c0cd81430e12 0x67c0c5802f03fa 0x1c943cf847d03be)) (q (w 0x3640be41df83ca 0x155402688b110b6 0x16f42f08657052e 0x1a1c34986910f16) (w 0x1b3436581eb00e6 0x88c01787e30f76 0x1e7c0cf818b08fa 0x1cfc1f583a90eb6))) (q (q (w 0x17c031407383be 0x62c039870901ae 0x1d6c3cf847d033e 0x17e00f81fb0752) (w 0x1ce06b80ff042d 0x4ca0efc0ff1029 0x17f434689b3007a 0x3f40de82e4807b)) (q (w 0x203c10485e701ba 0x5fa06ec281007a 0x195c4d980a1069a 0x37434986910c06) (w 0x5413e810f0f9e 0x8242f380d908fa 0x1eec3f1803d101e 0x3761d4875b0d96)))) (q (q (q (w 0xc5c0c3818d0f15 0x1b2c4d980a106ae 0x1d6c00a87e30f76 0x1c92050c02f0752) (w 0x200c39f81cf012e 0x208c389836f01fa 0x82406e80a10bf6 0x36401e880f0bce)) (q (w 0x11f4039870903be 0x159c0cf805f0ee6 0x1f8c3dd86cb0f3e 0xea43ad818b0946) (w 0x8417d405f8c0a 0x8626a83290606 0x17c3f885230161 0x30c102402f805e))) (q (q (w 0x5dc2fd81b31046 0x1eec365879f004a 0xbc0b986f10fc6 0x46a017c3a90eb6) (w 0xba02fc0e50d9a 0x7c42ab402f8c0a 0x17ec0d988230186 0x1eec365802502ee)) (q (w 0x11cc1d4875b0fc6 0x1ce302879f005e 0xa340c7805f05c5 0x17e1448303035e) (w 0x1af41e4822f065d 0x8fc23780671176 0x17c12583d3091e 0xbc25186cd04a2))))) (q (q (q (q (w 0x200a02fc2890606 0x1bc402f80a183ce 0x42410c405f80e6 0x8cc1e7848d0506) (w 0x25c14d8123046e 0x200c01784a309da 0x1cc37884a30ace 0x25a02fc05f0142)) (q (w 0x1ac40181230442 0x1cc378802f00c2 0x7c448405f80be 0x17e02f873e8143) (w 0x14843fc83f90261 0x1bc421f808d09da 0x734346858100e6 0x223434985e11162))) (q (q (w 0x17c3c5802f08e6 0x2c640183a90eb6 0x200c03981230de1 0x1594073888e81bb) (w 0x234276806b08c2 0x1fc424680b10f9e 0x134060880301ba 0xea43ad805f0f16)) (q (w 0x1bc401784730946 0x6d40b7405f80e6 0x1f8c3dd86cb0fe2 0xbc239888d0d26) (w 0x1d6c3c5805f0e4a 0xec11440b18752 0x11c13e829f12a2 0x125c2b181430f3e)))) (q (q (q (w 0x12bc2548807030e 0xaf41f587f90872 0x43426c80e30f9e 0x14f4058887708b2) (w 0x1cc37887e30ee6 0x180c02680c11006 0x73434886570ba2 0x1a4c2f082a7039e)) (q (w 0xa5c0178473111a 0x1c941d4875b0f16 0xc5c207403b80be 0xec4038195008f) (w 0x1e2c44686930c06 0xbc23983a90eb6 0x62201dc05f0e4a 0x17ec0d9882300e2))) (q (q (w 0x7cc1274073813a 0x51c00983090486 0x122424285010e7e 0x128c2b3803b005e) (w 0x1c22009c6051006 0x1eec365801300e6 0x1e7c1d4875b0fc6 0x4e02f87250c0a)) (q (w 0x17642ba855304cd 0xa9c0e781d10aee 0x1b2c01e880f032e 0x11cc00a87e30f76) (w 0x1e7c3ad8295005e 0x1fc402f87250c0a 0x1c22009c3a90026 0xcec0e380730612)))))) (q (q (q (q (q (w 0x1cfc010879f0ace 0xec00987730a7a 0x1eec365805f0e4a 0x128c1d4875b0fc6) (w 0xea43ad819d0027 0x17404940218572 0x45442c873f04a6 0x334095813b0cbe)) (q (w 0x1b3436586250a9e 0x123429e87e30f76 0x4c17387250352 0xea43ad84a30ace) (w 0x216c0c8818707da 0x18143cf84590fe2 0x1f3c1f584a9092a 0xbc239843108c2))) (q (q (w 0xee01084510ff2 0xbc417981c50add 0x19dc2de80d90192 0x22342aa86870326) (w 0xec19d878b052e 0x12a41a58191092a 0x11cc3dd86cb10b6 0x1f3c1f584310026)) (q (w 0x11443fc83f908c2 0x116424681550fe2 0x159c3cf802f0042 0x1d6c30280150946) (w 0x7bc389403b8752 0xb9c392803b0ca2 0xea43ad86050f3e 0x10c4009802f08e6)))) (q (q (q (w 0x5c401084590fe2 0x5cc1d4875b0026 0x4bc3ff40138026 0x1c431140138026) (w 0x1a4c2fd81790366 0x1a9a010c21d081e 0x1584325402f8db6 0xba01dc007001a)) (q (w 0xc1a017c6a70a7a 0x17e33884610032 0x2e2039c5630da1 0xb842af831508fa) (w 0x128433c801f0c96 0x1c0068017011e 0xbc3608533001e 0x221c00984fd03fe))) (q (q (w 0x114422f86710d92 0xaec048804508b2 0x86c1df83bd005e 0x2c60078007001a) (w 0x40c18a842d00d9 0xef404780450082 0x13f400f864b005e 0x1a8c0098091077e)) (q (w 0x3400380730cf2 0x221c364406d801e 0x86c01782bb008a 0x1b603980b100da) (w 0x50403780ed0371 0x1a64058806d0ac2 0x23c044803f0082 0x1c00680730c96))))) (q (q (q (q (w 0x12c442f406d801e 0x1cc33c806d0032 0x23c007800d000e 0xea036c0890122) (w 0x115402f403b801e 0x3c003800d03ea 0x17e0448045007e 0x1a8c16d82310079)) (q (w 0x19c414881cd03c6 0xd443b82350466 0x10c01f86af0d6e 0x7c01780910112) (w 0x3c00680070cf2 0x10c27686c88087 0x1cc33c80250d32 0x10e34e803b002e))) (q (q (w 0x3c003800d00da 0x1be2b1864a80db 0x39a058c4c101c5 0x13a400940b98982) (w 0x3762718012819b 0x4a071c20f0025 0x42c00940e790fa 0x3f64fd801281db)) (q (w 0x4a081c14f0025 0x1a4009410983aa 0x42e150801280d3 0x4a086c4c106b9) (w 0x9ec009410f826a 0x48e13080128237 0x10b2009c4870025 0x7c022804108a2)))) (q (q (q (w 0xf842758292825f 0x6433d846100be 0xfc0078007001a 0x217c01d806d008a) (w 0x1160448091011e 0x34022806f0cf1 0x19ea022c00f000e 0x1c33c8019025e)) (q (w 0x7f202fc00f001a 0x160401e406d830e 0x1adc01a80c10812 0x19e421f802f0d5e) (w 0x1c01d801708fa 0x4ea01ac00f001a 0x198c1fc803500da 0x19ec23e827d00be))) (q (q (w 0x1cc33c82e10032 0x217c02285f7087e 0x23c044803f0082 0xec00b802f0122) (w 0x1c007800d0c42 0x86c021402f8962 0x34003800f005e 0xcc2006c093000f)) (q (w 0x1c055400f800e 0xd6003828e805f 0xf1201dc0070775 0x1c143403d800e) (w 0x1e0038066807f 0x4412080e502a1 0x18dc40f811c8023 0x10e213879a8083))))))))) (q (q (q (q (q (q (q (q (w 0x178410880710301 0x34c1a18622808b 0xc74022869302f2 0xaf2010c021063e) (w 0x92022c0f30162 0x64256405f8436 0x60c228811e80cf 0x43a036c1430276)) (q (w 0x42c07e847108c2 0x35c241891280df 0x22620c80b880e7 0xbba033c0670fd9) (w 0x2192047c451018a 0x93a048c52108c2 0x79c3fe40938486 0x148442340ab8e76))) (q (q (w 0xb3a055c0ab0ffa 0x144c1a240b98222 0x1ce1fc80d700e6 0x13b429e84591121) (w 0xa2c141800c818b 0x1d5c173804281e7 0x10e05587210752 0xc5c2fc85bd0169)) (q (w 0x215c14b8555008e 0xa5c00a8047062e 0x22c40cb8324821f 0x26c13b82be823b) (w 0x25441ab85790932 0x18dc2bf85fd02ce 0x175c2ee880f0b7a 0x18242e28645023a)))) (q (q (q (w 0xa5c2aa86230bb2 0x1f2c04784e10fea 0x1b0c087876f0122 0x1c843fe87db0f66) (w 0x1bb425685370156 0xa5c2aa861f00ce 0x10c3f683a90eae 0x11ac13b87f48137)) (q (w 0x24417a87cb011e 0x73c00285d5096a 0x11c4a888b10ede 0x16f431b86030bc2) (w 0x1a1c34980d90192 0x9ac1fd804d0cee 0x543d986c308f2 0x14dc05587210ffa))) (q (q (w 0x155403386ed095a 0x1fb41d48757052e 0x12b4195809b0086 0x12e2002c8010156) (w 0x10d41128073064a 0x2443e584e100a6 0xd5c0cb81690ffa 0x180c2f085d1081e)) (q (w 0x10c39087b30d86 0xea43ab80ab0656 0xb540fb80d10fea 0x167c3cd80190dda) (w 0x143c3833b0fda 0xe42023c8010a6e 0x107c21a83f10392 0xc9c24c807f084a))))) (q (q (q (q (w 0x152a029c3f902d2 0x2440cb87cb064a 0x17f43fe81b30b96 0x1c84361840f0bf6) (w 0x7dc055832b0086 0xcec00c86ed05aa 0x200429b80050f0e 0x11c349826b0c46)) (q (w 0x167c3cd83a90eae 0x19e3d987db0fda 0x1a0c19280d903b1 0x17ec0d9819700e7) (w 0x18a4033805306ae 0x15ac30785f50c92 0x9ac31185d90ae6 0x11c32086750d26))) (q (q (w 0x34416787f50202 0x1f6c3d986c30ede 0x143c380430e42 0x1bb4055832b1002) (w 0x1d5c00a87ed0032 0x11e2cf879b0752 0x65c104826b03b9 0x1732029c1b31046)) (q (w 0x3433f8503047e 0x7cc07481650126 0x25400b87fd00f6 0xc7c0c383210d66) (w 0x103c1ab809f062a 0xc2410680530bf6 0x11c010870501ca 0xcac37683a90eae)))) (q (q (q (w 0x1e1c2cf879b0032 0x1ecc36187ed000a 0x2ac390873b0fb6 0x1f9a002c4b10086) (w 0x158c3f340178ac2 0x10e27687de8043 0x9f40ba85ff12a9 0x843c9802509ba)) (q (w 0x11e3728017000a 0x19e13e89bd12a9 0x14dc02380910fbd 0x5c002407f8fce) (w 0x11f41fc863a8127 0x1f4c04ac7d7000a 0x10c422c845108be 0x26e1ee83db07b2))) (q (q (w 0xa9c253821f0749 0x208c30b8557099a 0x145c287881f0bc2 0x19ac33a866d0cde) (w 0x19c0028955098a 0xf6c1ec856104fa 0x1fc3e184df07be 0x1f9c00a85630f26)) (q (w 0x1fe04d80a080cf 0x1fa050c0210f25 0x19c38c87df09da 0x274a023c015008e) (w 0xb9c00f87190136 0x11c00a80210f26 0x1c6433087e680cf 0x11c03386e505d6)))))) (q (q (q (q (q (w 0x10c404a40478fbe 0x1f7c4e9808d0236 0xf6400a810b0fa6 0x11c2c983dd07b6) (w 0x1fe00c80a080cf 0x193c4a981a10141 0x25600b80050c6e 0x41c3b380e305b1)) (q (w 0x6c404a84230202 0xf6c27d804b0fae 0x5c066859307ba 0x12c03f87d28097) (w 0x11c00a80670dca 0x26c07e87de8097 0x1f7a023c047002a 0x1e4c12f87c300a2))) (q (q (w 0x14025871907ba 0x11c372807f0fa6 0x1200bc021002e 0x117c00240218ac2) (w 0x12e22e8004808f 0x12033c44d0009 0x128c2504005836e 0x286251848a812b)) (q (w 0x85a055c52f0491 0xbb40ba40cd85b6 0x276173809c81a3 0x1b92072c4eb0fbd) (w 0x1f4c072807f017e 0x2fe00b874f0962 0x1b9400f809b0aa1 0x149425887d300fe)))) (q (q (q (w 0x25aa03fc0170e9e 0x1fc28584690706 0xf64049847d087e 0x214041808107ba) (w 0x149425887d3076a 0x2fc3e180170e9e 0x158c2a08792802f 0x1c6432a86430fce)) (q (w 0x11f421f804312de 0x2fc3e180170126 0x5e25887d307be 0x10e36a80190e5d) (w 0x21a03fc0171205 0x5c3114081802e 0x21600b858c8107 0x15e2043c0170b21))) (q (q (w 0x5c42c4093802e 0x2d600b80b48137 0x5f205fc01703f1 0x5c02740e5802e) (w 0x28e00b80a2809f 0x55a069c01701a5 0x5c02940e9802e 0x5e00b820480a7)) (q (w 0x3f61fc84350811 0xca083c27d0049 0x20dc03c403380b6 0x23c4096405b82b2) (w 0x1e614e831705c2 0xd3a085c31b1361 0x277c0408275063a 0x11c4e9410f9366))))) (q (q (q (q (w 0x5ac4b84047803e 0x79c1878289012e 0x7c04884ed0e82 0x3f408080ca812f) (w 0x185c2c0849113d2 0xe34343868d0c6e 0xccc20080968197 0x41204bc01f13a6)) (q (w 0x132c4f482ad03ee 0x207c2ca85130a1e 0x18ac31880ff03c2 0x25c38581a501ae) (w 0x1bc1f584db071a 0x15b43fd84ed002a 0x2443e88401011a 0x32c4874097803e))) (q (q (w 0xd7c20e878d0e16 0x91c037830101ee 0x2342b687fb07d6 0x7c04887d10802) (w 0x148404b875d01e2 0x2012037c04708fa 0x40409f40978092 0x3c62a782368197)) (q (w 0x228408a8137007e 0xd6c03280f0807f 0x14e201fc03f006a 0xfe2b1803f0a7a) (w 0x12e035804b0281 0xcd43f9806f1009 0x19401a82d280df 0x1ba01ac03f045a)))) (q (q (q (w 0x1c01a814108b2 0x76c325400790ea 0xfc2b1861103da 0x1ce2003c0070222) (w 0xd615284ed00ba 0x150c19d86250cc6 0x1fea01fc7fb0172 0x2dc0954035806a)) (q (w 0x1a4432b80630e06 0x11c3f5843103ae 0xd433180c513a6 0x1fec2a180070f32) (w 0x1e3e4803f0f0a 0x76c15284ed0149 0x1e3fd8007040e 0x1c3fd85430121))) (q (q (w 0xd646a80078fee 0x1603280050281 0xfe0c280b10851 0x140bd800d0096) (w 0x19c259820b01c6 0xd400385490232 0x38c01f800c800b 0x1ac03284b30416)) (q (w 0xd400381190282 0xb429a8236807f 0xbc00380a70272 0x1c4718035007e) (w 0x1d7420687f2805b 0x245c2ae81cd06de 0xd40178005037e 0x1140bd80ad0182))))))) (q (q (q (q (q (q (w 0x38425980e30162 0x248c01f80a70272 0xb408c888106da 0x1c47180070a92) (w 0x1e0038451000b 0x1cf2016c0310ea5 0xe0c04c40138026 0x11f41c683eb09b6)) (q (w 0x24439b87330ada 0x1ce4290836710ee 0x1cf400f8013011a 0xbe2c4872e8027) (w 0x4e00984ed0e79 0x68c03f82010135 0x26411181fd06e2 0x10fc1f5847d05ce))) (q (q (w 0x1ca2018c961071a 0x1a7c39780310752 0x1b54009870d0e62 0xe3431d8495092e) (w 0x10fc1f5847d07f2 0xb52018c01d0e6e 0x66c0bf403584de 0x211400d84a8807f)) (q (w 0x5b200dc43f07d6 0x88c06c8325017e 0x1aaa022c58703be 0x404000810900ae) (w 0x1ce433482cd01f6 0x1ccc23080450866 0xc542c3859b0036 0x103c14f810f1366)))) (q (q (q (w 0x17942e486510cda 0x5414a80530bf6 0xb8439e83a90e52 0x1cdc23e87310d3e) (w 0x4c386827d003a 0x7c1a482470daa 0x1b54048873c8003 0x37407380368037)) (q (w 0xdc0868030806f 0x1cf4047873907f2 0x1ccc270843f07d6 0x7439b847d0036) (w 0xd24009870d04fa 0x1b54000872b003e 0x4290873c8003 0x5a000c367005e))) (q (q (w 0x16439480138186 0x3442fd81b31046 0x91c02f87370e1a 0x1a7c2c4872f0086) (w 0xd9c00081210e62 0x6cc4118012802f 0x41c01283550bf6 0xd9c398869f0e5e)) (q (w 0x5c395800105be 0x1cf2009c7290b12 0x195c2d4873300a2 0x68424082450c02) (w 0x484021873706ce 0x158c397805f0e1a 0x8ea00dc0010e82 0x73440c401d88aa))))) (q (q (q (q (w 0x1cb403c80ec804b 0x138402a802501ea 0x684395801d0e66 0x5c067810706ce) (w 0x3e4397805f0e1a 0x1cdc009801b0dee 0x4843a085630086 0x20a000c73d0002)) (q (w 0xe2009c17900e2 0xcf417d40178346 0xec01e80a08037 0x9600c86ee803b) (w 0x2aa017c9951161 0x12ac288864f0c6e 0xc6240819b0356 0x42c02782790101))) (q (q (w 0x208c0094037853e 0xe611f80008027 0x201dc0c90b59 0xa2c000403d8612) (w 0x11612880008087 0x2023c07d0001 0x904000404b849e 0x14603d8000809f)) (q (w 0x2029c2430001 0x1d40004055847a 0x16603b800080af 0x202ec3370001) (w 0x24cc000405f925e 0x1961b0800080c7 0x2033c15b0001 0x44000406f81e6)))) (q (q (q (w 0x1fbc012879c8003 0x9629088208023 0x180c2f080e91161 0x75c02686930192) (w 0x11f433b407188fa 0x1d614b80150aaa 0x1de38380250e15 0x65c13580730105)) (q (w 0x74c00180da80e7 0x1e6049864c8007 0x1ca009c1b30025 0xc7c05140739046) (w 0x17f4346809f01a6 0x1f6077807680f7 0x25a03fc6ff05fd 0x8404b40818ac6))) (q (q (w 0x1061c680408043 0x1da041c48500ed 0x2241d8408d82ca 0x13bc002806900d6) (w 0x2743b8872308c2 0x1d62002c155019a 0x216c1f480050752 0x2f407f85fb0ca2)) (q (w 0x66c00887ef0902 0xa5c41940058f3a 0x6a008c0150aaa 0x4c2fd401b8072) (w 0x1fba009c2e7013a 0x1da012c097004a 0x5c03c403d807a 0xfec1fc84030936)))))) (q (q (q (q (q (w 0x1e6074878880d3 0x9200dc01b012d 0x6600f80191356 0x11fc10b8777007d) (w 0x1ce0d98072807f 0x16642df80230005 0x178401b82a9054e 0xe14b80190c06)) (q (w 0x70c18c806900e9 0x3640728569069e 0xa5c026802f00e2 0x1a1c00885bd0aaa) (w 0xfac25486930c06 0x1a342c0843f0456 0x1a4432b817f0322 0x782011c47d03ae))) (q (q (w 0x191411c849b0076 0x5142d785ab010e 0xd2c17982f108d6 0x5c11581910046) (w 0xfac21f817f0952 0x16f423e8555052e 0x1a342c086870022 0x460eb86910cae)) (q (w 0x203c2be836300f5 0x5e24180d7019a 0x22a416584670169 0x5418b8555005e) (w 0x175c2de881b052a 0x14bc02040238412 0xc621c8030806f 0x25a01dc5230115)))) (q (q (q (w 0xcec04b40418a86 0x1d62ad809680d3 0x25a043c341012d 0xcf404b4089867e) (w 0x23e2af80968117 0x1da048c14b00ed 0x57403b40938292 0x2660a68076812f)) (q (w 0x1da04dc48900ed 0x37c03b4047808e 0x27e0d68076813b 0x1da051c0eb00ed) (w 0x16403b405180a2 0x2960d3807680b3 0x1da053c16300ed 0x57c03b40ab82c2))) (q (q (w 0x3c043800c80ef 0x7c47040ad8a3a 0x48c03a81028163 0x26417f407581c6) (w 0x601e804f0002 0x1c02041c0830829 0x2bc02240098012 0x2b2022c057079a)) (q (w 0x15e0a18127013e 0x2b601e809305f9 0x2be020806905ad 0x232028c0510cb1) (w 0x17ea023c09b008e 0x142039c12d00e6 0xf4053808d0122 0x2ec051865880a3))))) (q (q (q (q (w 0x114027801c8137 0x26404880a100c6 0x7602c808d00ee 0x72022c0810f39) (w 0x1cc00687230086 0x1b1c18a80890116 0xea43ac80210f6e 0x10e01e8045004a)) (q (w 0x50c09d84510dfd 0x16400e80770152 0xe4031404f807a 0x26404980a1001a) (w 0xf417e4039807a 0x12c013806c80b3 0x341348263011e 0xf400f804f0072))) (q (q (w 0x16404b80930122 0x340338032804f 0xf34013805d05f6 0x25c0508659079e) (w 0x16404c80910126 0x64377804300a2 0x401e8021008a 0x28c04e8658804f)) (q (w 0x643778001004e 0x1c43914027808a 0x180c0a1816700d6 0x1a4c06084610b7a) (w 0x75c02687cd0d0e 0x1e2414b85550022 0x1b1c012847d004e 0x6437780210f6e)))) (q (q (q (w 0x9e1d48759008a 0x105c08b837f0cb1 0x1a402f40338226 0x4f40a1803300fe) (w 0x11c000800b00a6 0x1f42918083007a 0x64377802708b2 0x174c0e04001808a)) (q (w 0x25440e780850166 0xc0b3829f00f2 0x1a1c34985bd0c06 0x11cc446804d005e) (w 0x11401087b70d8e 0xea43ac82970802 0xaa001c7890aaa 0xc20980ab0756))) (q (q (w 0x21dc09e814302a6 0x148c22c80830002 0x64377802700fa 0x6a000c01f008a) (w 0x27c052800d007a 0x11400c86ef0002 0x9cc0df87228017 0x180c0b3835700e2)) (q (w 0x1a1c34981cd0b7a 0x440eb802f0f9a 0x843db86c708fa 0x61c02280190dde) (w 0xea43ac82970002 0x6e00587890aaa 0x19640fb80550395 0x8c0148313039a)))))))) (q (q (q (q (w 0x1edc3b8805b062e 0x1bbc03e8413106e 0xea43ac80450032 0x21c01a808e8047) (w 0xc09280950046 0x1f429184590106 0x2c3c4801b0fde 0x61c04f80a5001a)) (q (w 0x1bbc010801f0002 0x72000c0450032 0x26c007806f013e 0xf40328069015a) (w 0x1c8c00c86ef0042 0x1d6416d877105ce 0x1141d48001003e 0x2c403580568007))) (q (q (w 0x7843e680c108c2 0xc3c485550022 0x1c01086c7004a 0x6437782db0ee2) (w 0x43ac82e70e46 0x105a001c0450752 0x1bc105803b005a 0x4a404f80a5001a)) (q (w 0x1f4291845903d2 0x1c8c3b8801f0006 0x1bbc00082e705b6 0xea43ac80450032) (w 0x4040fb80368003 0x10403480af05aa 0x1e7436380128007 0x1d6400080210e46)))) (q (q (q (w 0x2e04087b70752 0x196416680610195 0x2c00a81bb037a 0x15a41d48759052a) (w 0x30406380d50012 0x2054104852308b2 0xfc40785e70fde 0x43db86c700f6)) (q (w 0x1bbc005821b0042 0x1f341d487590032 0x9e410180308013 0xe5c0fe80750502) (w 0x1dc400384190872 0x12043db86c70012 0x6437780010336 0x8400587cd0f3a))) (q (q (w 0xc44687888013 0x194403a882309b6 0x10e40cc83970c9e 0xb6c3b880070832) (w 0x66c24087cd0012 0x1bbc00580010042 0xea43ac879d0032 0x1dc416d80168007)) (q (w 0x35c0028433000e 0x7c00183c70fde 0x2c01080010d8e 0x1d643ce80190dde) (w 0x2480810752 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h30 h54 h56 h58 h62 h63 h89 h92 h105 h113 h124 h125 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
  have u53 := (R u62 (R u56 (R u54 Z2755 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2764 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2767 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2768 54) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305115 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4152 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,Z2117,Z3618⟩,⟨(R u7 Z306 7),(R u56 Z1202 56),(R u62 Z2345 62),Z3861⟩,⟨Z493,Z1527,(R u56 (R u54 Z2863 54) 56),Z3970⟩,⟨(R u71 Z748 71),Z1757,Z3337,Z4055⟩⟩,⟨⟨(R u1 Z39 1),Z982,Z2194,Z3663⟩,⟨(R u7 Z342 7),(R u57 Z1251 57),Z2430,Z3903⟩,⟨Z546,Z1564,(R u124 (R u121 Z2974 121) 124),Z3992⟩,⟨Z777,Z1839,Z3433,(R Z4078 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1054,Z2236,Z3724⟩,⟨Z440,Z1358,Z2594,Z3924⟩,⟨(R Z597 u92 92),Z1597,(R u121 Z3037 121),(R (R Z4016 u22 22) u63 63)⟩,⟨(R u1 Z819 1),(R u101 Z1895 101),Z3495,(R Z4102 u63 63)⟩⟩,⟨⟨Z181,(R u7 Z1149 7),(R u124 Z2269 124),Z3784⟩,⟨Z469,Z1399,(R u56 Z2666 56),Z3947⟩,⟨Z700,(R Z1653 u92 92),(R u128 (R u124 Z3296 124) 128),Z4035⟩,⟨Z899,(R u101 (R u71 Z1988 71) 101),Z3570,(R Z4121 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z947,(R Z2140 u58 58),Z3633⟩,⟨(R u71 Z319 71),Z1219,Z2373,Z3874⟩,⟨Z509,Z1534,(R u57 Z2920 57),Z3975⟩,⟨Z759,Z1763,Z3373,(R Z4059 u50 50)⟩⟩,⟨⟨(R u65 Z65 65),Z995,(R Z2218 u105 105),Z3689⟩,⟨(R u71 Z366 71),(R (R Z1311 u30 30) u58 58),(R Z2456 u64 64),Z3907⟩,⟨Z567,Z1580,(R u121 Z2981 121),(R Z3999 u22 22)⟩,⟨Z788,Z1857,Z3439,Z4084⟩⟩,⟨⟨Z155,Z1123,Z2253,Z3754⟩,⟨Z450,Z1363,Z2617,(R Z3928 u50 50)⟩,⟨Z628,Z1606,(R u121 Z3041 121),Z4020⟩,⟨(R u65 Z849 65),(R u101 (R Z1904 u69 69) 101),Z3509,Z4106⟩⟩,⟨⟨Z186,(R u71 Z1165 71),(R u37 Z2287 37),Z3823⟩,⟨Z476,Z1406,(R u124 Z2682 124),Z3951⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),Z3317,Z4040⟩,⟨Z904,Z2011,Z3577,(R Z4131 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z961,(R Z2164 u105 105),Z3651⟩,⟨(R u71 Z328 71),(R Z1232 u120 120),(R Z2381 u126 126),Z3878⟩,⟨Z522,Z1543,(R u57 Z2924 57),Z3982⟩,⟨Z768,Z1788,Z3386,Z4067⟩⟩,⟨⟨(R u65 Z71 65),(R Z1018 u92 92),Z2223,Z3712⟩,⟨(R u1 Z389 1),(R (R Z1335 u89 89) u92 92),(R u128 Z2481 128),Z3915⟩,⟨Z572,Z1584,(R u57 Z3014 57),(R Z4003 u22 22)⟩,⟨Z797,Z1869,Z3449,Z4088⟩⟩,⟨⟨Z159,(R Z1128 u118 118),(R u124 Z2259 124),Z3759⟩,⟨Z455,Z1384,(R Z2642 u113 113),(R Z3938 u63 63)⟩,⟨(R Z647 u69 69),(R (R Z1629 u30 30) u64 64),(R u124 (R Z3102 u92 92) 124),Z4024⟩,⟨Z878,(R u101 Z1938 101),Z3515,(R Z4113 u63 63)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),(R u71 Z1175 71),(R (R Z2325 u105 105) u125 125),Z3829⟩,⟨Z480,(R Z1469 u30 30),(R u101 Z2742 101),Z3955⟩,⟨(R u7 Z720 7),Z1727,Z3322,(R Z4044 u50 50)⟩,⟨Z908,(R Z2033 u38 38),Z3591,Z4135⟩⟩⟩,⟨⟨⟨Z35,Z969,Z2170,Z3656⟩,⟨(R u7 Z337 7),(R u57 Z1244 57),(R Z2406 u63 63),Z3896⟩,⟨Z529,Z1555,(R u57 Z2928 57),Z3988⟩,⟨Z773,Z1814,Z3415,Z4071⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1034,Z2228,Z3718⟩,⟨(R u65 Z415 65),(R Z1339 u89 89),(R (R Z2589 u113 113) u118 118),Z3920⟩,⟨Z583,Z1591,(R u124 (R u121 Z3027 121) 124),(R Z4009 u22 22)⟩,⟨Z808,(R u101 Z1889 101),Z3471,(R Z4092 u50 50)⟩⟩,⟨⟨Z164,(R u7 Z1137 7),(R u124 Z2265 124),Z3763⟩,⟨Z460,(R (R Z1391 u89 89) u92 92),Z2647,Z3943⟩,⟨(R Z678 u30 30),(R u128 Z1636 128),(R u128 Z3245 128),(R Z4028 u50 50)⟩,⟨Z892,(R u37 (R u7 Z1962 7) 37),Z3564,Z4117⟩⟩,⟨⟨Z289,(R u56 Z1191 56),(R u62 Z2335 62),Z3835⟩,⟨Z485,(R Z1494 u89 89),Z2843,Z3962⟩,⟨(R u71 Z736 71),Z1750,Z3328,Z4051⟩,⟨Z919,(R u57 Z2067 57),Z3614,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4153 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,Z935,Z2124,Z3619⟩,⟨(R u7 Z315 7),Z1209,(R u62 Z2348 62),Z3866⟩,⟨Z496,Z1528,(R u56 (R u54 Z2871 54) 56),Z3972⟩,⟨(R u71 Z749 71),Z1758,Z3339,Z4056⟩⟩,⟨⟨(R u1 Z43 1),Z991,Z2195,Z3665⟩,⟨(R u7 Z344 7),Z1288,Z2435,Z3904⟩,⟨Z547,Z1565,(R u124 (R u121 Z2975 121) 124),(R Z3993 u50 50)⟩,⟨Z778,Z1842,Z3434,Z4079⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1058,Z2238,Z3739⟩,⟨Z443,Z1359,Z2612,Z3925⟩,⟨(R Z598 u92 92),Z1598,(R u121 Z3038 121),Z4017⟩,⟨(R u1 Z821 1),(R u101 Z1896 101),Z3496,Z4103⟩⟩,⟨⟨Z183,(R u71 Z1158 71),Z2276,Z3789⟩,⟨Z470,Z1400,(R u124 Z2675 124),Z3948⟩,⟨Z701,(R u37 (R u1 Z1666 1) 37),(R u128 (R u124 Z3297 124) 128),Z4036⟩,⟨Z901,(R u101 (R u71 Z1997 71) 101),Z3572,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z948,(R Z2141 u58 58),Z3635⟩,⟨(R u71 Z320 71),Z1220,(R Z2376 u126 126),Z3875⟩,⟨Z512,Z1537,(R u57 Z2921 57),(R Z3979 u63 63)⟩,⟨Z761,Z1765,Z3382,Z4060⟩⟩,⟨⟨(R u65 Z68 65),Z996,(R Z2219 u105 105),Z3707⟩,⟨(R u71 Z368 71),(R Z1312 u58 58),(R Z2458 u64 64),Z3908⟩,⟨Z569,Z1581,(R u121 Z2982 121),(R Z4000 u22 22)⟩,⟨Z790,Z1860,Z3443,Z4085⟩⟩,⟨⟨Z156,(R Z1124 u118 118),(R u124 Z2255 124),Z3756⟩,⟨Z452,Z1364,Z2618,Z3929⟩,⟨Z631,Z1612,(R u128 (R u124 Z3083 124) 128),Z4021⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1932 101),Z3510,Z4107⟩⟩,⟨⟨Z187,(R u71 Z1167 71),(R u37 Z2291 37),Z3826⟩,⟨Z477,Z1408,(R u124 Z2687 124),Z3952⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),Z3318,Z4041⟩,⟨Z905,(R u56 Z2028 56),Z3578,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z964,(R Z2165 u105 105),Z3652⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1233 u120 120),Z2382,Z3879⟩,⟨Z523,(R Z1552 u126 126),(R u57 Z2925 57),Z3983⟩,⟨Z770,Z1791,Z3390,Z4068⟩⟩,⟨⟨Z87,(R Z1020 u92 92),Z2224,Z3713⟩,⟨(R u1 Z392 1),(R (R Z1336 u89 89) u92 92),(R u57 Z2503 57),Z3916⟩,⟨Z576,Z1585,(R u57 Z3015 57),(R Z4005 u22 22)⟩,⟨Z799,Z1870,Z3456,Z4089⟩⟩,⟨⟨Z160,Z1129,(R u124 Z2261 124),Z3760⟩,⟨Z456,(R (R Z1388 u89 89) u92 92),(R Z2644 u113 113),Z3940⟩,⟨(R Z651 u69 69),(R (R Z1630 u30 30) u64 64),(R u62 (R u57 Z3111 57) 62),Z4025⟩,⟨(R (R Z887 u22 22) u50 50),(R u101 Z1940 101),Z3519,Z4114⟩⟩,⟨⟨Z284,Z1182,Z2329,Z3830⟩,⟨Z481,(R Z1470 u30 30),(R (R (R Z2748 u113 113) u118 118) u125 125),(R Z3959 u63 63)⟩,⟨(R u7 Z722 7),(R (R Z1735 u38 38) u50 50),Z3324,Z4045⟩,⟨Z909,Z2050,Z3610,(R Z4139 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z970,Z2187,Z3658⟩,⟨(R u7 Z339 7),(R u57 Z1245 57),(R Z2408 u63 63),Z3898⟩,⟨Z535,Z1556,(R (R u57 Z2929 57) u58 58),Z3989⟩,⟨Z774,Z1817,Z3425,Z4072⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1046 u5 5) u22 22) u53 53),Z2230,Z3719⟩,⟨(R u65 Z418 65),Z1341,(R (R Z2590 u113 113) u118 118),Z3921⟩,⟨(R Z593 u92 92),Z1592,(R u124 (R u121 Z3028 121) 124),(R Z4010 u22 22)⟩,⟨Z811,(R u101 Z1890 101),Z3472,Z4093⟩⟩,⟨⟨Z178,(R u7 Z1139 7),(R u124 Z2266 124),Z3764⟩,⟨Z462,Z1395,(R u56 Z2653 56),Z3944⟩,⟨Z682,(R u128 Z1641 128),(R u128 Z3246 128),Z4029⟩,⟨Z894,(R u37 (R u7 Z1971 7) 37),Z3566,Z4118⟩⟩,⟨⟨Z290,Z1199,(R u62 Z2339 62),Z3841⟩,⟨Z486,(R (R Z1495 u89 89) u125 125),Z2850,Z3964⟩,⟨(R u71 Z739 71),Z1751,Z3331,Z4052⟩,⟨Z922,(R u57 Z2070 57),Z3615,(R Z4146 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4157 u50 50) u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,Z2135,Z3620⟩,⟨(R u7 Z316 7),Z1210,Z2362,Z3868⟩,⟨Z499,Z1531,(R (R u56 Z2884 56) u64 64),Z3973⟩,⟨(R u71 Z751 71),Z1760,Z3351,Z4057⟩⟩,⟨⟨(R u1 Z45 1),Z992,Z2196,Z3666⟩,⟨(R u71 Z361 71),Z1302,Z2439,Z3905⟩,⟨Z548,(R Z1577 u63 63),(R u124 (R u121 Z2976 121) 124),Z3994⟩,⟨Z780,Z1843,Z3436,Z4080⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1103,Z2241,Z3752⟩,⟨Z444,Z1360,Z2615,Z3926⟩,⟨(R Z621 u5 5),Z1603,(R u121 Z3039 121),Z4018⟩,⟨(R u1 Z830 1),(R u101 Z1898 101),Z3501,Z4104⟩⟩,⟨⟨Z184,(R u71 Z1161 71),(R u37 Z2278 37),Z3791⟩,⟨Z472,Z1402,Z2676,Z3949⟩,⟨Z704,(R u37 (R u1 Z1672 1) 37),(R u128 (R u124 Z3309 124) 128),Z4038⟩,⟨Z902,(R u101 (R u71 Z1999 71) 101),Z3574,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z950,(R Z2142 u58 58),Z3644⟩,⟨(R u71 Z321 71),Z1222,(R Z2378 u126 126),Z3876⟩,⟨Z515,Z1538,(R u57 Z2922 57),(R Z3980 u22 22)⟩,⟨Z764,Z1773,Z3384,(R Z4064 u63 63)⟩⟩,⟨⟨(R u65 Z69 65),Z999,(R Z2220 u105 105),Z3708⟩,⟨(R u71 Z369 71),(R (R Z1313 u30 30) u58 58),(R Z2460 u64 64),Z3910⟩,⟨Z570,Z1582,Z2999,(R Z4001 u22 22)⟩,⟨Z795,Z1866,Z3445,Z4086⟩⟩,⟨⟨Z157,(R Z1126 u118 118),Z2256,Z3757⟩,⟨Z453,Z1365,Z2619,Z3930⟩,⟨Z635,Z1614,(R u124 Z3086 124),Z4022⟩,⟨Z864,(R u101 Z1933 101),Z3512,(R Z4108 u50 50)⟩⟩,⟨⟨Z189,(R u71 Z1172 71),Z2299,Z3827⟩,⟨Z478,Z1411,(R u124 Z2688 124),Z3953⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),Z3319,Z4042⟩,⟨Z906,Z2029,Z3579,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z966,(R Z2166 u105 105),Z3653⟩,⟨Z334,(R u57 Z1239 57),Z2383,Z3881⟩,⟨Z525,Z1553,(R u57 Z2926 57),Z3984⟩,⟨Z771,Z1799,Z3401,Z4069⟩⟩,⟨⟨Z88,(R Z1021 u92 92),Z2225,Z3715⟩,⟨(R u1 Z398 1),(R (R Z1337 u89 89) u92 92),(R (R Z2511 u50 50) u53 53),Z3918⟩,⟨Z577,Z1586,(R (R Z3024 u60 60) u63 63),(R Z4007 u22 22)⟩,⟨Z801,(R u37 Z1879 37),Z3458,Z4090⟩⟩,⟨⟨Z161,(R u7 Z1132 7),(R u124 Z2263 124),Z3761⟩,⟨Z457,(R (R Z1389 u89 89) u92 92),Z2645,(R Z3941 u22 22)⟩,⟨Z652,(R Z1631 u64 64),(R u62 (R u57 Z3112 57) 62),Z4026⟩,⟨(R (R Z889 u22 22) u50 50),(R Z1957 u118 118),Z3524,Z4115⟩⟩,⟨⟨Z285,Z1187,Z2330,Z3832⟩,⟨Z482,(R Z1472 u30 30),Z2806,Z3960⟩,⟨(R u7 Z723 7),(R (R Z1737 u38 38) u50 50),Z3325,(R Z4049 u63 63)⟩,⟨Z910,Z2052,Z3612,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z971,Z2191,Z3660⟩,⟨(R u7 Z340 7),(R u57 Z1248 57),Z2420,Z3900⟩,⟨Z541,Z1558,(R u121 Z2930 121),Z3990⟩,⟨Z775,Z1818,Z3427,(R Z4073 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1050,Z2232,Z3721⟩,⟨(R u65 Z424 65),Z1349,(R Z2591 u113 113),Z3922⟩,⟨(R Z595 u92 92),Z1594,(R u124 (R u121 Z3029 121) 124),(R (R Z4011 u22 22) u50 50)⟩,⟨(R u1 Z814 1),(R u101 Z1891 101),Z3488,Z4094⟩⟩,⟨⟨Z179,(R u7 Z1146 7),Z2267,Z3773⟩,⟨Z465,Z1396,(R u56 Z2654 56),Z3945⟩,⟨Z687,(R u128 Z1642 128),(R u128 Z3247 128),(R Z4033 u63 63)⟩,⟨Z895,(R u37 (R u7 Z1973 7) 37),Z3568,Z4119⟩⟩,⟨⟨Z293,(R u56 Z1200 56),(R u62 Z2341 62),Z3853⟩,⟨Z490,(R (R Z1496 u89 89) u125 125),(R Z2855 u120 120),Z3965⟩,⟨(R u71 Z742 71),Z1752,Z3333,Z4053⟩,⟨Z924,(R u57 Z2074 57),Z3616,(R Z4147 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4161 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R Z2138 u58 58),Z3632⟩,⟨(R u7 (R Z317 u5 5) 7),Z1213,Z2368,Z3873⟩,⟨Z503,Z1532,(R u57 Z2919 57),(R Z3974 u50 50)⟩,⟨Z758,Z1761,Z3353,Z4058⟩⟩,⟨⟨(R u65 Z64 65),Z994,(R Z2217 u105 105),Z3670⟩,⟨(R u71 Z365 71),(R (R Z1310 u30 30) u58 58),Z2448,Z3906⟩,⟨Z561,(R Z1579 u63 63),(R u121 Z2980 121),(R Z3998 u63 63)⟩,⟨Z785,Z1844,Z3437,Z4082⟩⟩,⟨⟨Z141,Z1107,(R u124 Z2252 124),Z3753⟩,⟨Z446,Z1362,Z2616,(R Z3927 u50 50)⟩,⟨(R Z623 u5 5),Z1604,(R u121 Z3040 121),Z4019⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),Z3508,Z4105⟩⟩,⟨⟨Z185,(R u71 Z1163 71),(R u37 Z2285 37),Z3792⟩,⟨Z473,Z1405,(R u124 Z2681 124),Z3950⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1677 1) 37),(R u128 (R (R Z3314 u120 120) u126 126) 128),Z4039⟩,⟨Z903,(R u101 (R u71 Z2000 71) 101),Z3575,(R Z4130 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z952,(R Z2143 u58 58),Z3645⟩,⟨(R u71 Z327 71),Z1225,(R Z2379 u126 126),Z3877⟩,⟨Z519,Z1540,(R u57 Z2923 57),Z3981⟩,⟨Z765,Z1787,Z3385,Z4066⟩⟩,⟨⟨(R u65 Z70 65),(R Z1017 u92 92),(R Z2222 u105 105),Z3710⟩,⟨Z386,(R (R Z1314 u30 30) u58 58),(R Z2461 u64 64),Z3913⟩,⟨Z571,Z1583,(R u57 Z3013 57),(R Z4002 u22 22)⟩,⟨Z796,Z1868,Z3446,Z4087⟩⟩,⟨⟨Z158,(R Z1127 u118 118),(R u124 Z2257 124),Z3758⟩,⟨Z454,Z1366,(R Z2641 u113 113),(R Z3937 u63 63)⟩,⟨Z644,(R (R Z1628 u30 30) u64 64),(R u128 (R u124 Z3095 124) 128),Z4023⟩,⟨Z866,(R u101 Z1936 101),Z3514,Z4109⟩⟩,⟨⟨Z190,(R u71 Z1174 71),(R u101 Z2311 101),Z3828⟩,⟨Z479,Z1447,(R u124 Z2693 124),(R Z3954 u50 50)⟩,⟨(R u7 Z719 7),Z1712,Z3321,Z4043⟩,⟨Z907,(R u56 Z2031 56),Z3589,(R Z4134 u50 50)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z968,(R Z2167 u105 105),Z3654⟩,⟨(R u7 Z335 7),(R u57 Z1242 57),Z2389,Z3895⟩,⟨Z526,Z1554,(R u57 Z2927 57),Z3986⟩,⟨Z772,Z1813,Z3412,Z4070⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1022 u92 92),Z2227,Z3716⟩,⟨Z410,(R (R Z1338 u89 89) u92 92),(R (R Z2588 u113 113) u118 118),Z3919⟩,⟨Z581,Z1590,(R u124 (R u121 Z3026 121) 124),(R Z4008 u22 22)⟩,⟨Z802,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z3469,(R Z4091 u50 50)⟩⟩,⟨⟨Z163,(R u7 Z1135 7),Z2264,Z3762⟩,⟨Z459,(R (R Z1390 u89 89) u92 92),(R Z2646 u113 113),Z3942⟩,⟨(R Z675 u30 30),(R (R Z1632 u30 30) u64 64),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z4027⟩,⟨Z891,Z1958,Z3563,Z4116⟩⟩,⟨⟨Z287,(R u56 Z1189 56),(R u62 Z2332 62),Z3833⟩,⟨Z483,Z1487,(R u56 Z2813 56),(R Z3961 u22 22)⟩,⟨(R u7 Z725 7),Z1749,Z3327,Z4050⟩,⟨Z917,(R Z2061 u120 120),Z3613,(R Z4141 u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z973,Z2193,Z3661⟩,⟨(R u7 Z341 7),(R u57 Z1250 57),Z2427,(R Z3901 u22 22)⟩,⟨Z545,Z1559,(R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u125 125),Z3991⟩,⟨Z776,Z1831,Z3432,Z4074⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1051,Z2234,Z3722⟩,⟨(R (R Z436 u89 89) u105 105),Z1352,(R (R Z2592 u113 113) u118 118),Z3923⟩,⟨(R Z596 u92 92),Z1595,(R u121 Z3036 121),(R Z4012 u22 22)⟩,⟨(R u1 Z817 1),(R u101 Z1892 101),Z3491,(R Z4101 u63 63)⟩⟩,⟨⟨Z180,(R u7 Z1148 7),(R u124 Z2268 124),Z3774⟩,⟨Z467,Z1397,Z2657,Z3946⟩,⟨Z699,(R u128 Z1648 128),(R Z3263 u125 125),Z4034⟩,⟨Z897,(R u37 (R u7 Z1974 7) 37),Z3569,(R Z4120 u50 50)⟩⟩,⟨⟨(R u7 Z305 7),(R u56 Z1201 56),Z2342,Z3854⟩,⟨Z491,(R (R Z1498 u89 89) u125 125),(R Z2856 u120 120),Z3967⟩,⟨(R u71 Z745 71),Z1753,Z3335,Z4054⟩,⟨Z926,(R u57 Z2076 57),Z3617,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
