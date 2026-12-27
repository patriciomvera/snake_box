import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 15033417824) (lf 53330676293657) (lf 53330676293657)) (lf 864795044384964764) (lf 106993846205060452603936802)) (node (node (lf 95118293082253) (lf 13422878792) (lf 95118293082253) (lf 95118293082253)) (lf 125906229436549) (lf 112713432342661) (lf 69826438324327)) (node (node (lf 83418980732527781374738436) (lf 116559507521576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 90673421238059478307602444) (lf 8707854109071898083468) (lf 3285391)) (node (node (lf 972865490711134344) (lf 1032250) (lf 972865490711134344) (lf 972865490711134344)) (lf 3959873587) (lf 119311441764505) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (lf 123705863905425) (lf 69823216672815) (lf 61029808365639)) (node (node (lf 1433735) (lf 1106046) (lf 1433735) (lf 1433735)) (lf 100617059377319) (lf 127008023060679) (lf 1153054011731837136)) (node (node (lf 117110136283269) (lf 116559775957036) (lf 117110136283269) (lf 117110136283269)) (lf 7449468971) (lf 101553901283135817486237712) (lf 3244303)) (node (node (lf 51131384602653) (lf 14228676692) (lf 51131384602653) (lf 51131384602653)) (lf 12617949332) (lf 1810525) (lf 3195197))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (lf 11208532131) (lf 1441187619047604256) (lf 7584145481)) (node (node (lf 11879456905) (lf 125354526933016) (lf 11879456905) (lf 11879456905)) (lf 10920688686960707141640) (lf 7969930299079227113608) (lf 8523800663)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446959) (lf 5839151123) (lf 3522841)) (node (node (lf 2214846487) (lf 123158724870216) (lf 2214846487) (lf 2214846487)) (lf 12282282134) (lf 121510330736797) (lf 3211591))) (node (node (node (lf 110511187370117) (lf 10470088732) (lf 110511187370117) (lf 110511187370117)) (lf 88253503491431971867082756) (lf 565315) (lf 7449960491)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (lf 10994736881380318601250) (lf 6241787981) (lf 1720444884563640414)) (node (node (lf 1261025489527685140) (lf 125356540198966) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 97318390276241) (lf 118761551593620) (lf 3309861)) (node (node (lf 14966579351) (lf 1032271) (lf 14966579351) (lf 14966579351)) (lf 35738221912093) (lf 1843297) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3293535) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 131956831289446) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356244511) (lf 7315693637)) (node (node (lf 112711552966797) (lf 14228185172) (lf 112711552966797) (lf 112711552966797)) (lf 8412526040113556504708) (lf 125908377247941) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 126455112319016) (lf 99516339626131) (lf 99516339626131)) (lf 103915460010125) (lf 909391) (lf 3350935)) (node (node (lf 32437539397651) (lf 12885549120) (lf 32437539397651) (lf 32437539397651)) (lf 3959840787) (lf 123709622493385) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 8264866511433774596240) (lf 106115691372719) (lf 131407143297191)) (node (node (lf 2214731789) (lf 98966247473176) (lf 2214731789) (lf 2214731789)) (lf 127005875298467) (lf 1646665) (lf 1153054011731607728)) (node (node (lf 7822230220957683957892) (lf 126455380754476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702695) (lf 123709085556881) (lf 3490065)) (node (node (lf 85837127663781805736230924) (lf 15033983072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 34638307680279) (lf 53332555767885) (lf 3277119))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 1351717) (lf 141300197744817) (lf 925797)) (node (node (lf 14027202705) (lf 92369446043676) (lf 14027202705) (lf 14027202705)) (lf 792726454291169416) (lf 972891882211803272) (lf 3080310)) (node (node (lf 118208171548823) (lf 131953475846196) (lf 118208171548823) (lf 118208171548823)) (lf 35737416572945) (lf 51132995510293) (lf 3277083)) (node (node (lf 6375596059) (lf 13422805064) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 53332690034775) (lf 3490121))) (node (node (node (lf 110512261177481) (lf 11543830572) (lf 110512261177481) (lf 110512261177481)) (lf 125905424130211) (lf 1614019) (lf 132507057823949)) (node (node (lf 46731190509587) (lf 131951865233436) (lf 46731190509587) (lf 46731190509587)) (lf 1417261) (lf 7315628109) (lf 14093884494345342271550)) (node (node (lf 88520954929301) (lf 12885426234) (lf 88520954929301) (lf 88520954929301)) (lf 132503030833297) (lf 12618104422856248672326) (lf 3326247)) (node (node (lf 53328528793629) (lf 125358553464916) (lf 53328528793629) (lf 53328528793629)) (lf 11658617006051033448476) (lf 1585320401457348640) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 69823350956087) (lf 15839568036)) (node (node (lf 918828892453707908) (lf 15033491552) (lf 918828892453707908) (lf 918828892453707908)) (lf 30239724216359) (lf 7822338331541218279556) (lf 7584211053)) (node (node (lf 99516339658901) (lf 100067101294636) (lf 99516339658901) (lf 99516339658901)) (lf 8707709974640019669132) (lf 1958095) (lf 3547567)) (node (node (lf 87421711769747) (lf 123158187999296) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674136125476) (lf 1008925627905638600) (lf 3473719))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (lf 8265006124671490523280) (lf 105565935485086) (lf 15503769766)) (node (node (lf 3288473609) (lf 10201096216) (lf 3288473609) (lf 3288473609)) (lf 8486322024707295297670) (lf 44535120437257) (lf 811091)) (node (node (lf 30238650343447) (lf 12080070708) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 132505178546321) (lf 3227927)) (node (node (lf 6936696433977169445004) (lf 15436636262) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11437512784544503578646) (lf 12839366271999406604316) (lf 3408193))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 29140078338083) (lf 141300197630113) (lf 827433)) (node (node (lf 1812111379) (lf 10469457948) (lf 1812111379) (lf 1812111379)) (lf 96768366002312) (lf 876611) (lf 1941725)) (node (node (lf 118209782210711) (lf 12214362166) (lf 118209782210711) (lf 118209782210711)) (lf 91882494582086001678942224) (lf 12544200348022960848916) (lf 3522847)) (node (node (lf 10805829787) (lf 15033172047) (lf 10805829787) (lf 10805829787)) (lf 35738222026805) (lf 69825498701855) (lf 3260747))) (node (node (node (lf 7379454313395251101828) (lf 12214919222) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 99517413531813) (lf 55531042054213) (lf 15906676941)) (node (node (lf 46731190542357) (lf 100066832859176) (lf 46731190542357) (lf 46731190542357)) (lf 26941055082509) (lf 14832771277) (lf 141303419248833)) (node (node (lf 119307817394327) (lf 647226) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607889) (lf 122060287959238) (lf 3309867)) (node (node (lf 18143888220177) (lf 123159664394326) (lf 18143888220177) (lf 18143888220177)) (lf 12953559221) (lf 123709622460577) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3162467) (lf 1597603) (lf 1597603)) (lf 123705863938201) (lf 34638576148511) (lf 1892455)) (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (lf 88858040197222780681601030) (lf 1630279) (lf 13577312605488510795824)) (node (node (lf 117110136316053) (lf 13087637548) (lf 117110136316053) (lf 117110136316053)) (lf 4228259887) (lf 53331750395921) (lf 3326217)) (node (node (lf 18143888236565) (lf 12885934144) (lf 18143888236565) (lf 18143888236565)) (lf 1387141674136010772) (lf 6376104027) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 3422855203) (lf 35738356162593) (lf 843877)) (node (node (lf 5436219409) (lf 13892780056) (lf 5436219409) (lf 5436219409)) (lf 2751782921) (lf 119311039013063) (lf 974951)) (node (node (lf 47832447049751) (lf 109963242962996) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 5839167571) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 1597566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015642742935) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (lf 55528894308389) (lf 9445602264933595480224) (lf 7583899689)) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (lf 32438613270563) (lf 1679555) (lf 17248788669)) (node (node (lf 7896026205551422750854) (lf 13893025846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751783081) (lf 121510330671253) (lf 3359011)) (node (node (lf 10671579287) (lf 15435874383) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 105785658223678075989245982) (lf 3178833))) (node (node (node (lf 24740957888517) (lf 12886007872) (lf 24740957888517) (lf 24740957888517)) (lf 125906229469349) (lf 55531042021381) (lf 1957999)) (node (node (lf 29139004465157) (lf 13087604776) (lf 29139004465157) (lf 29139004465157)) (lf 90673421238059478307651620) (lf 13758931085) (lf 3195139)) (node (node (lf 720660063086346376) (lf 15033172026) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691421747) (lf 999917878962077846) (lf 3244337)) (node (node (lf 53328528777233) (lf 14362329174) (lf 53328528777233) (lf 53328528777233)) (lf 103915996946589) (lf 9445746397715736690848) (lf 3195229))))) (node (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 126459138850916) (lf 53330676293649) (lf 53330676293649)) (lf 1564735) (lf 1876069)) (node (node (lf 112710479126669) (lf 1105999) (lf 112710479126669) (lf 112710479126669)) (lf 6641602578041397330052) (lf 125908377215173) (lf 69826438324271)) (node (node (lf 86321931657363) (lf 117659019165736) (lf 86321931657363) (lf 86321931657363)) (lf 103915728511141) (lf 663631) (lf 3293443)) (node (node (lf 972865490711117960) (lf 12885450816) (lf 972865490711117960) (lf 972865490711117960)) (lf 3691405347) (lf 123709622509769) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 69823216672799) (lf 61029808365607)) (node (node (lf 1433759) (lf 85772107743256) (lf 1433759) (lf 1433759)) (lf 127005338443943) (lf 7896134315035445444742) (lf 1153054011731837104)) (node (node (lf 6641530511650192507012) (lf 117659287601196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468967) (lf 123709085556937) (lf 3260687)) (node (node (lf 51131384569877) (lf 14362001475) (lf 51131384569877) (lf 51131384569877)) (lf 12148048020) (lf 53332555817045) (lf 3244349))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (lf 11476967587) (lf 1441187618913386528) (lf 7584145449)) (node (node (lf 14026940553) (lf 126454038577176) (lf 14026940553) (lf 14026940553)) (lf 97318121824421) (lf 936859236700815496) (lf 8523800631)) (node (node (lf 100615582834835) (lf 123157382692916) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 102157552558725185994768402) (lf 3162395)) (node (node (lf 4228128799) (lf 125357748158536) (lf 4228128799) (lf 4228128799)) (lf 104465886920854) (lf 14832803997) (lf 3227975))) (node (node (node (lf 110512261111941) (lf 11274616839) (lf 110512261111941) (lf 110512261111941)) (lf 88255274378863047984037892) (lf 581699) (lf 1941613)) (node (node (lf 29138736029715) (lf 123155772080156) (lf 29138736029715) (lf 29138736029715)) (lf 96218878664867) (lf 6241755205) (lf 1720444884563640382)) (node (node (lf 1261021641035644936) (lf 126456051843126) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 132503030833321) (lf 120960574849172) (lf 3211559)) (node (node (lf 14966841503) (lf 1695870) (lf 14966841503) (lf 14966841503)) (lf 33538661785629) (lf 53332690051153) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 15436071014) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956091) (lf 6778560549)) (node (node (lf 774704907479523460) (lf 14362001415) (lf 774704907479523460) (lf 774704907479523460)) (lf 8412526040113757855876) (lf 117111747289221) (lf 131957436039342)) (node (node (lf 117108525670547) (lf 131952670539816) (lf 117108525670547) (lf 117108525670547)) (lf 6936768500368374268044) (lf 1712335) (lf 3416479)) (node (node (lf 50031738724379) (lf 13893107776) (lf 50031738724379) (lf 50031738724379)) (lf 1482805) (lf 123709622493337) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (lf 8265006124671624773784) (lf 106115691372703) (lf 15973802182)) (node (node (lf 3288473613) (lf 100065759117336) (lf 3288473613) (lf 3288473613)) (lf 127005875364007) (lf 44535120453701) (lf 1153054011597390000)) (node (node (lf 1237015) (lf 131952938975276) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 132505178579089) (lf 3358995)) (node (node (lf 103914654638229) (lf 15301640259) (lf 103914654638229) (lf 103914654638229)) (lf 34638307581975) (lf 53332555767837) (lf 3326271))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 24741763391523) (lf 141300197744801) (lf 7584129097)) (node (node (lf 7674638256168252833928) (lf 94568469331996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96768366002340) (lf 630851) (lf 2105581)) (node (node (lf 118209782161559) (lf 12080627764) (lf 118209782161559) (lf 118209782161559)) (lf 62126769446953) (lf 1531274456545771588) (lf 3391773)) (node (node (lf 4228112407) (lf 14227767375) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 69825498701915) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 12080021511) (lf 110512261243017) (lf 110512261243017)) (lf 99517413499043) (lf 1630403) (lf 132507057823917)) (node (node (lf 46732801122323) (lf 10470015004) (lf 46732801122323) (lf 46732801122323)) (lf 26941055131685) (lf 7315496973) (lf 17248952545)) (node (node (lf 84122774184073) (lf 548922) (lf 84122774184073) (lf 84122774184073)) (lf 106114751733905) (lf 12618104422856248672278) (lf 3522857)) (node (node (lf 35736342749209) (lf 126458065109076) (lf 35736342749209) (lf 35736342749209)) (lf 11658630518499183001628) (lf 1585320401457250336) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (lf 123708011454623) (lf 69823350956079) (lf 15369535652)) (node (node (lf 253969) (lf 15301640199) (lf 253969) (lf 253969)) (lf 56628540153895) (lf 8412634141899923931268) (lf 7584211025)) (node (node (lf 117108525703317) (lf 11543199788) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488437388) (lf 1712209) (lf 3383707)) (node (node (lf 10604478619) (lf 125357211287616) (lf 10604478619) (lf 10604478619)) (lf 1387141674136125460) (lf 1008925627905638552) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (lf 1335331) (lf 105015575691422) (lf 130857387475110)) (node (node (lf 5435957257) (lf 13087473688) (lf 5435957257) (lf 5435957257)) (lf 1384489) (lf 5436416009) (lf 679987)) (node (node (lf 47830836387863) (lf 105565196386356) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 132506252353681) (lf 3277079)) (node (node (lf 8117288054694580748428) (lf 16107044931) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11437512780695877238806) (lf 12839352759550854397980) (lf 3440961))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 22541666164741) (lf 22541666164741)) (lf 55528894275619) (lf 869299194305052832) (lf 6778593321)) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (lf 96768365985928) (lf 876635) (lf 1941693)) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318524526761) (lf 1531274456545656852) (lf 3178785)) (node (node (lf 10805829783) (lf 15034081376) (lf 10805829783) (lf 10805829783)) (lf 35738222026797) (lf 69825364451415) (lf 3293515))) (node (node (node (lf 1155085) (lf 475143) (lf 1155085) (lf 1155085)) (lf 95119098552453) (lf 46734143692805) (lf 15906676909)) (node (node (lf 29138736029701) (lf 11274764328) (lf 29138736029701) (lf 29138736029701)) (lf 59927477755949) (lf 15906513101) (lf 141303352131776)) (node (node (lf 119307280507017) (lf 1695802) (lf 119307280507017) (lf 119307280507017)) (lf 7084346957107568115856) (lf 999917878962077846) (lf 3457325)) (node (node (lf 35736342732825) (lf 125358687682646) (lf 35736342732825) (lf 35736342732825)) (lf 106115557073053) (lf 9445746397716005191888) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3195235) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893777) (lf 69823216705591) (lf 7449927779)) (node (node (lf 1302673) (lf 16107044871) (lf 1302673) (lf 1302673)) (lf 88859811084653856798556166) (lf 56630687899719) (lf 141303419363505)) (node (node (lf 99516339626117) (lf 109962706092076) (lf 99516339626117) (lf 99516339626117)) (lf 7449485359) (lf 62128917192777) (lf 3244301)) (node (node (lf 51129505521691) (lf 13422362691) (lf 51129505521691) (lf 51129505521691)) (lf 103915996881045) (lf 6241869851) (lf 3440955))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (lf 6644080675) (lf 1441187619047702576) (lf 6913040457)) (node (node (lf 82209907429036952849055752) (lf 116558433779736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26940786647049) (lf 119310502125705) (lf 974935)) (node (node (lf 84022336846697872777953286) (lf 12080242740) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1450033) (lf 6107603027) (lf 3408153)) (node (node (lf 8117414157133615890572) (lf 13422420040) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 104465886920854) (lf 15101305037) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 10200743943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 29140078338053) (lf 1153027620231053472) (lf 598057)) (node (node (lf 10403094675) (lf 10469629980) (lf 10403094675) (lf 10403094675)) (lf 58827831877675) (lf 13826097346) (lf 15906611389)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (lf 132503030849705) (lf 120960776315076) (lf 3391779)) (node (node (lf 12819095707) (lf 15436734566) (lf 12819095707) (lf 12819095707)) (lf 33539064438813) (lf 123710025162911) (lf 3211601))) (node (node (node (lf 42334217805837) (lf 1105987) (lf 42334217805837) (lf 42334217805837)) (lf 125905424130181) (lf 97926681079912863791333380) (lf 69826572574827)) (node (node (lf 46731190509573) (lf 109962437656616) (lf 46731190509573) (lf 46731190509573)) (lf 90673421184014633310388236) (lf 15906611405) (lf 3227907)) (node (node (lf 7969714099905612644488) (lf 15301640250) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959857203) (lf 122060220711062) (lf 3260721)) (node (node (lf 53330676293661) (lf 125359358771296) (lf 53330676293661) (lf 53330676293661)) (lf 12685058221) (lf 9445746396616225063072) (lf 3244381))))) (node (node (node (node (node (lf 548899) (lf 3244383) (lf 548899) (lf 548899)) (node (lf 87045020344130017658339344) (lf 131956697071716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244535) (lf 6778806341)) (node (node (lf 112711552868493) (lf 1695879) (lf 112711552868493) (lf 112711552868493)) (lf 8412526040113757855906) (lf 117111478853765) (lf 69826438291503)) (node (node (lf 99516071190675) (lf 123156577386536) (lf 99516071190675) (lf 99516071190675)) (lf 97318390243469) (lf 647239) (lf 3318163)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 3691405331) (lf 123709622509721) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 96111964126363120197550110) (lf 61029808136231)) (node (node (lf 927837191354318982) (lf 92369177608216) (lf 927837191354318982) (lf 927837191354318982)) (lf 127005875314855) (lf 8486430125394151096454) (lf 1085498367919390896)) (node (node (lf 7822122132367603810436) (lf 123156845821996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449600047) (lf 132505178579145) (lf 3293455)) (node (node (lf 85835946946058649289785356) (lf 14362894422) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 103366241058964) (lf 53332555816989) (lf 3277117))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (lf 11476983971) (lf 106115691421873) (lf 843849)) (node (node (lf 11879587985) (lf 131951596797976) (lf 11879587985) (lf 11879587985)) (lf 92919941079177) (lf 972888033719779464) (lf 7986798647)) (node (node (lf 118207768879251) (lf 125356405981236) (lf 118207768879251) (lf 118207768879251)) (lf 35737416605713) (lf 1744981) (lf 3195163)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (lf 104465886920854) (lf 14832738461) (lf 3260743))) (node (node (node (lf 92919001391241) (lf 11275395112) (lf 92919001391241) (lf 92919001391241)) (lf 95119098552483) (lf 680003) (lf 59930162339885)) (node (node (lf 46730922074131) (lf 125354795368476) (lf 46730922074131) (lf 46730922074131)) (lf 11678351531) (lf 7315497029) (lf 1720444884563509310)) (node (node (lf 1261025489527685128) (lf 131953610063926) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106114751766673) (lf 990910679573102740) (lf 3227943)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 11658630518499585720348) (lf 53332690051105) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 16107159664) (lf 106113677910173) (lf 106113677910173)) (lf 35738356211759) (lf 13134568224772871192612)) (node (node (lf 918820095555379332) (lf 14362402902) (lf 918820095555379332) (lf 918820095555379332)) (lf 1368103) (lf 125907840311429) (lf 131407076245678)) (node (node (lf 117110136283283) (lf 11275321384) (lf 117110136283283) (lf 117110136283283)) (lf 8707709976289488486564) (lf 1695943) (lf 3449251)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834789) (lf 119311307448473) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (lf 8265006124671624773776) (lf 105565935550638) (lf 15973802150)) (node (node (lf 5435957261) (lf 10201022488) (lf 5435957261) (lf 5435957261)) (lf 6715398561535624495238) (lf 40136939708425) (lf 974931)) (node (node (lf 30238247673875) (lf 11543756844) (lf 30238247673875) (lf 30238247673875)) (lf 16040468655) (lf 132506252353737) (lf 3178773)) (node (node (lf 121508719763613) (lf 15302418532) (lf 121508719763613) (lf 121508719763613)) (lf 11437260579116744491030) (lf 53332555702301) (lf 3350935))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (lf 29139809902627) (lf 106115557105825) (lf 7584129065)) (node (node (lf 1204243) (lf 98966515908636) (lf 1204243) (lf 1204243)) (lf 792726454291169416) (lf 876621) (lf 2105565)) (node (node (lf 100615985488019) (lf 12214288438) (lf 100615985488019) (lf 100615985488019)) (lf 62125695639569) (lf 1531274456545771540) (lf 3440925)) (node (node (lf 6375596055) (lf 14228774996) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 69825498701911) (lf 3195211))) (node (node (node (lf 6198790635083801870468) (lf 12080701492) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 125905692565667) (lf 1613893) (lf 16175177933)) (node (node (lf 15944596496389) (lf 94569274638376) (lf 15944596496389) (lf 15944596496389)) (lf 33538393350187) (lf 100344827939109294114897932) (lf 17248952513)) (node (node (lf 119307280507029) (lf 1597498) (lf 119307280507029) (lf 119307280507029)) (lf 132504104607913) (lf 12618104419007622332438) (lf 3195179)) (node (node (lf 53328528793625) (lf 131955623329876) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138605) (lf 1585320401323032608) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 69823350956063) (lf 129757741613220)) (node (node (lf 385055) (lf 15301927012) (lf 385055) (lf 385055)) (lf 56628540137507) (lf 8412670170696942895236) (lf 7584210993)) (node (node (lf 99516071190661) (lf 105564659515436) (lf 99516071190661) (lf 99516071190661)) (lf 3288719403) (lf 53331750395977) (lf 3178761)) (node (node (lf 10604470418) (lf 126456722931776) (lf 10604470418) (lf 10604470418)) (lf 1387137825643986964) (lf 1008925627905540248) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (lf 2617548835) (lf 1581121) (lf 130857387475110)) (node (node (lf 3288604689) (lf 109961363914776) (lf 3288604689) (lf 3288604689)) (lf 2751782949) (lf 12101424440460528091144) (lf 1666396739890462770)) (node (node (lf 47832447000599) (lf 12080144436) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 8855378520966094717072) (lf 3293463)) (node (node (lf 8117414157133615939732) (lf 16107724912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11437512784544503480342) (lf 123709890928845) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 22541666230281) (lf 22541666230281)) (lf 29140078370853) (lf 1153027620231151792) (lf 925769)) (node (node (lf 3422740499) (lf 10469531676) (lf 3422740499) (lf 3422740499)) (lf 1400875) (lf 12175328519692063703106) (lf 1810621)) (node (node (lf 7895918115861830975622) (lf 109963377180726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783085) (lf 121510599237829) (lf 3244321)) (node (node (lf 12819112095) (lf 15301640271) (lf 12819112095) (lf 12819112095)) (lf 35738222026781) (lf 69825364418591) (lf 3342667))) (node (node (node (lf 15944059559941) (lf 1105978) (lf 15944059559941) (lf 15944059559941)) (lf 125905692598437) (lf 55531042086981) (lf 130307497500845)) (node (node (lf 46730922074117) (lf 105564391079976) (lf 46730922074117) (lf 46730922074117)) (lf 59927477723173) (lf 14832738501) (lf 3162371)) (node (node (lf 88520954912905) (lf 14227767354) (lf 88520954912905) (lf 88520954912905)) (lf 8855234388183685070992) (lf 122060287959190) (lf 3522861)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (lf 12953559213) (lf 9445746397716005191840) (lf 3359067)))) (node (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (lf 123708011454621) (lf 69823216705583) (lf 7449927751)) (node (node (lf 1433745) (lf 16107233392) (lf 1433745) (lf 1433745)) (lf 100616656707747) (lf 98531217785703672605851654) (lf 141303419347121)) (node (node (lf 117108525670533) (lf 11543371820) (lf 117108525670533) (lf 117108525670533)) (lf 3154468903) (lf 53331750363153) (lf 3162383)) (node (node (lf 33537319477269) (lf 13423370312) (lf 33537319477269) (lf 33537319477269)) (lf 103366241058964) (lf 6376087579) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2886000675) (lf 1441187619047702560) (lf 6913040425)) (node (node (lf 10805715085) (lf 117657945423896) (lf 10805715085) (lf 10805715085)) (lf 3288670245) (lf 119310502109321) (lf 974903)) (node (node (lf 84023517438318590189256710) (lf 13893009460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416622125) (lf 5704933395) (lf 3424537)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (lf 12752183462) (lf 15101304989) (lf 3195205))) (node (node (node (lf 92918464454789) (lf 10201653272) (lf 92918464454789) (lf 92918464454789)) (lf 55528894341157) (lf 1153027620096835744) (lf 7449976939)) (node (node (lf 10403111059) (lf 13892812828) (lf 10403111059) (lf 10403111059)) (lf 10994736874783114616866) (lf 1679437) (lf 140753327849660)) (node (node (lf 18143619768341) (lf 117659958689846) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607919) (lf 990910679573102740) (lf 3457315)) (node (node (lf 14966579355) (lf 16107044943) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 123160269275294) (lf 3342673))) (node (node (node (lf 9887797112474236461060) (lf 1597575) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 99517413499013) (lf 117111747322053) (lf 69826572574823)) (node (node (lf 46732801187861) (lf 11274936360) (lf 46732801187861) (lf 46732801187861)) (lf 90673421238059478307651596) (lf 14832738445) (lf 3252619)) (node (node (lf 972865490711134356) (lf 15435874362) (lf 972865490711134356) (lf 972865490711134356)) (lf 3557187619) (lf 123709622509781) (lf 3309873)) (node (node (lf 35736342700049) (lf 126458870415456) (lf 35736342700049) (lf 35736342700049)) (lf 12685058205) (lf 6913040483) (lf 3277149))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277151) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87046200935750735069642768) (lf 15301853284) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244527) (lf 55531981545509)) (node (node (lf 95118293049477) (lf 14227767303) (lf 95118293049477) (lf 95118293049477)) (lf 8412490009117514285188) (lf 125907571875973) (lf 110620845065368920025317422)) (node (node (lf 117108257235091) (lf 125355600674856) (lf 117108257235091) (lf 117108257235091)) (lf 103915728511117) (lf 778319) (lf 3326211)) (node (node (lf 32437673631771) (lf 109964048269376) (lf 32437673631771) (lf 32437673631771)) (lf 3959840803) (lf 119311441666201) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (lf 7084274890716363292816) (lf 96114251522628260181950494) (lf 108203214782563297027211302)) (node (node (lf 1187857) (lf 94568200896536) (lf 1187857) (lf 1187857)) (lf 100617059360931) (lf 8486466157489704943750) (lf 9445818464107209818288)) (node (node (lf 7822230218758660702340) (lf 125355869110316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702699) (lf 132506252353741) (lf 3326223)) (node (node (lf 85837127663781805736280084) (lf 15033172035) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1499191) (lf 51133398294557) (lf 3326269))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (lf 93469629776035) (lf 141300197744829) (lf 843817)) (node (node (lf 14027071633) (lf 10201579544) (lf 14027071633) (lf 14027071633)) (lf 97318121824393) (lf 972891882211819656) (lf 7986667575)) (node (node (lf 100615985504407) (lf 126455917625396) (lf 100615985504407) (lf 100615985504407)) (lf 62126769446957) (lf 51132995624981) (lf 3244315)) (node (node (lf 2080595991) (lf 131954818023496) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 1826911) (lf 3342663))) (node (node (node (lf 110511187435657) (lf 11543085063) (lf 110511187435657) (lf 110511187435657)) (lf 99517145063587) (lf 811075) (lf 16175177957)) (node (node (lf 29139004465171) (lf 126454307012636) (lf 29139004465171) (lf 29139004465171)) (lf 11678343330) (lf 5167947789) (lf 1720444884026638398)) (node (node (lf 1261025489527668744) (lf 12214845494) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 132504104607917) (lf 1761367) (lf 3309863)) (node (node (lf 35736342749213) (lf 123159530176596) (lf 35736342749213) (lf 35736342749213)) (lf 11658630518499585654812) (lf 1585320401457348688) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (lf 106113677910169) (lf 35738356211743) (lf 15839568068)) (node (node (lf 918828891648401540) (lf 15033171975) (lf 918828891648401540) (lf 918828891648401540)) (lf 30239321546787) (lf 125908377182341) (lf 1974385)) (node (node (lf 86321931657349) (lf 98967589650476) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488486540) (lf 1827023) (lf 3514795)) (node (node (lf 10404369013426501148690) (lf 117660629778496) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661720085) (lf 123709622395033) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624741008) (lf 105565935550622) (lf 130857387475110)) (node (node (lf 2214731785) (lf 105563317338136) (lf 2214731785) (lf 2214731785)) (lf 8486285992611741450374) (lf 5436416071) (lf 974899)) (node (node (lf 47830433718291) (lf 100067638165556) (lf 47830433718291) (lf 47830433718291)) (lf 12819226795) (lf 123709085524113) (lf 3211543)) (node (node (lf 103914386137229) (lf 15435874371) (lf 103914386137229) (lf 103914386137229)) (lf 11437512784544503578662) (lf 51132995575837) (lf 3375425))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (lf 55528088969251) (lf 141300197728433) (lf 827465)) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (lf 92919873962120) (lf 745539) (lf 2105533)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 62126769446929) (lf 1531270608053633044) (lf 3522845)) (node (node (lf 86441664369572614550798358) (lf 14362001487) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 53332690001951) (lf 3244363))) (node (node (node (lf 7379382255801213173892) (lf 12214255623) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125906229436579) (lf 46734412161093) (lf 16175177901)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 33538393350181) (lf 14027432133) (lf 17248821441)) (node (node (lf 88520954929289) (lf 13422362682) (lf 88520954929289) (lf 88520954929289)) (lf 132503030800529) (lf 12618104422856248573974) (lf 3244331)) (node (node (lf 53330676293663) (lf 14228111444) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 141302345441489) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 106113677893785) (lf 34638576148527) (lf 129757741613220)) (node (node (lf 9961593105864873607174) (lf 15435874311) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 56628540203047) (lf 8412670172895966150788) (lf 62129856716849)) (node (node (lf 117108257235077) (lf 11543273516) (lf 117108257235077) (lf 117108257235077)) (lf 3288719399) (lf 62128917192781) (lf 3211529)) (node (node (lf 1286173) (lf 131954281152576) (lf 1286173) (lf 1286173)) (lf 11363464594523139899412) (lf 1008925627771322520) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (lf 2885984291) (lf 35738356260897) (lf 7584145509)) (node (node (lf 5436088337) (lf 10201194520) (lf 5436088337) (lf 5436088337)) (lf 26940786663433) (lf 119310502125765) (lf 1040503)) (node (node (lf 47832446984211) (lf 13087703092) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 8855446076609906966672) (lf 3326231)) (node (node (lf 8117414157133615939724) (lf 1032259) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 93696104730988573316399126) (lf 15101305045) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (lf 29139809902597) (lf 1153027620231151776) (lf 925737)) (node (node (lf 82814444134824463330082835) (lf 13087506460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32438747504683) (lf 1695949) (lf 17248919773)) (node (node (lf 7896026205551489900678) (lf 12214460470) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 132503030849709) (lf 119311307415701) (lf 3277089)) (node (node (lf 14966595743) (lf 15302516836) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 105784551419033653416149022) (lf 3457357))) (node (node (node (lf 24740957921293) (lf 12885426183) (lf 24740957921293) (lf 24740957921293)) (lf 99517145063557) (lf 46734412128261) (lf 15906480301)) (node (node (lf 46732801155093) (lf 11274838056) (lf 46732801155093) (lf 46732801155093)) (lf 90671650296583557193433100) (lf 15906480325) (lf 3187075)) (node (node (lf 119307280490633) (lf 14362001466) (lf 119307280490633) (lf 119307280490633)) (lf 8855301943827497287824) (lf 118761685827734) (lf 3178801)) (node (node (lf 35736342732817) (lf 131955757547606) (lf 35736342732817) (lf 35736342732817)) (lf 12953559197) (lf 9445746397716005126304) (lf 3178845)))) (node (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (lf 106113677861009) (lf 69823216705567) (lf 7449927719)) (node (node (lf 1302663) (lf 1032199) (lf 1302663) (lf 1302663)) (lf 127004935774371) (lf 98531217821735768159698950) (lf 141303419117745)) (node (node (lf 117110136348821) (lf 13892943916) (lf 117110136348821) (lf 117110136348821)) (lf 4228243499) (lf 62128917192721) (lf 3211535)) (node (node (lf 51129505521677) (lf 14227767363) (lf 51129505521677) (lf 51129505521677)) (lf 12617949348) (lf 12765570287955625000986) (lf 3178813))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (lf 87650737709102135901454371) (lf 11806208975238779502624) (lf 925799)) (node (node (lf 10805715081) (lf 123155503644696) (lf 10805715081) (lf 10805715081)) (lf 3288670217) (lf 972891882211819716) (lf 8523800679)) (node (node (lf 84023517546408279781031942) (lf 116560312827956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416622121) (lf 6107619411) (lf 3490073)) (node (node (lf 2214846491) (lf 117661166649416) (lf 2214846491) (lf 2214846491)) (lf 12752183446) (lf 14832804045) (lf 3227973))) (node (node (node (lf 92919001325701) (lf 10469212167) (lf 92919001325701) (lf 92919001325701)) (lf 55528894275589) (lf 1597507) (lf 7449960547)) (node (node (lf 84672462880915) (lf 116558702215196) (lf 84672462880915) (lf 84672462880915)) (lf 10994736881380318609451) (lf 5436448837) (lf 69826438225983)) (node (node (lf 10330320810210796666888) (lf 123157516910646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751766697) (lf 120960776315028) (lf 3178789)) (node (node (lf 12819095703) (lf 16107823216) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 122609909481630) (lf 3227987))) (node (node (node (lf 86321394720901) (lf 13422362631) (lf 86321394720901) (lf 86321394720901)) (lf 125906229502117) (lf 125907840344261) (lf 69826572574767)) (node (node (lf 46732801122309) (lf 13892911144) (lf 46732801122309) (lf 46732801122309)) (lf 90673421238057828838834188) (lf 15906480269) (lf 3260675)) (node (node (lf 972861642219094152) (lf 16107044922) (lf 972861642219094152) (lf 972861642219094152)) (lf 3557187603) (lf 119311441764553) (lf 3375413)) (node (node (lf 53328528744465) (lf 131956428636256) (lf 53328528744465) (lf 53328528744465)) (lf 12684992669) (lf 7181475939) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18425fbc481006214025fac6b90d7a282c5d8896697e70a741de4bf1891218523e8c3d308751c0626a87010fa12fbe0958b3a97db02241894beb8522105c1d74be988fa15fc2ad4be783b206525f2c8450e7f205c39f4be387ae2f861bd8a5697bf2f2413d82cf0c22184c27b802f0921298e1088a6297bb052c1e04bdb94561b725ecc6c505260eba5ebca2707252f56021804507652a761bc83dd15392f4e11884f509b52f465da8a2707211fae07b8398851721443f54285850a00341454bcf843e0dac22d4427812e109c3d4c72310521ea25e6c27b059d2f2e0eb872d818a0292080c00702021bd4424872c979309ec2478612978f199c4724bc58d6e1b225e1c14701492f060f2843c977f09a430848dd91ba235c26d4bbd86b602925ddc4a114f12ee608b8560976f018424284c4976b2ed43644bb3945e2eca5dac6b711d52ece23e855a8f970dc41ae80a48def1bdc3e584d49763052c59d4baf86f60f441c84bad90961be2118c6dd0cda136a115c22b013608c25d5c0b1015e11025d4c1dd0bb92e9e29c856a974b1abc3724ba38d92193c35b8a06974327b437589e6973f085c10c8990973b0cd419682d08fcb21043f24b9b8d86106c1d84b2784462c9a5ccc6810dc12e5e19982d0972b12842bd4b938f9a13525c8c11f169d2e3e13c83a2971b04445c5c3fd07412e264a683d712212e1e14e82ce970b1ab43644b839326199c4cb4b8187ae25a25bfc9930c92265a5bec41b13312dee208898096f308640bd4b778d5e1b2259fc58d167d1c2638487d496eb17343724b7382220e825b8c403077d2dbe1e888f296db04241d04b6b87fa0e841cf810914412da644889a907fa173a5b3c5230bf52d962de821916c714b42c785fa96c31aec3644b5f8d7a1b225aec3dd07a2244a5adc3d111a12d66168824105a52d5e15080a496ab0d6c1684b5386c609d41694b5182262d3e2e1855e969b09a41674b4b8d6e24325a4c3fb04d60e925a3c26b15911d2e426874a968b0fec5a1c66f0db92bae1b18aea96830a941674b3996721e0259fc58f0b0e279c57b89f08f8b1ccc41487c4967b19244e14b3b894215da59cc70b0f62110a59bc639128d2cd65798442966718fc4a44b3187f6246a597c5ab03512cb61388ac89657199c3084b298f021c2c41e86c8964f1bbc22e4b2594d60e52591c3d912d12c8614e82c8963f0de41ca4b1d8c6e271a58dc01b163311a423584c4962f18e44f54b1587b225e2589c37b12f12c461bc83ae961f0a845834b0d86562c2e0ea80a496130a741e04b0788520eea582c64912912c0e1ac82a105a11d3e388874e8ee720c43b94b0186b20292410c84d10412bfe16982d104820a222e7c5cf15fb099c1cf473587e20e7a382c7050e692bee26384c509de125a57cc27f15a52bde29c854e95eb14b437886aa95e71ecc578c70d107e1b22577c4a1098d2bb6241861695d719bc3554ae9894218c2573c58d03012b96397874590961d1254dca9b0fc52b8e2d0855e95c304141d04adf95be0d7c1b1899695bf24541b6892a95bb0d7c13882c895b728943d84ad98b1a041c0bf4ad78906184a56ac5ab0aa51db6425876c95a719cc3084ad1890609d43094acf88fe1852566c3ed073d2b2e516883c95930fec1cf4ac784e2249a4d0c9a100352b1629684c6958724e413c89c2958322244e680a492db25b443a801a957f0fc455ec279073d2aee241860e9573264c11189fa8acb04642b24ab78dde17ea55ac1a90e9a1c343f2855295670db43514ab1823216340bf4aaf84f20b3a556c36d0d512aae543880e955313d436e4aa788361b9239cc3b102c21e2c4288738954b025c26a871f10961f32551c3bd0782077c0aa4a41887a29041d84aa18b72157a54fc5b70abd2a762088a43948610ea40ac81710292a6e4268810953313ec26d4a7d821a0e82536c3cf073d213e536884e8f6f1edc53e86e4952f046454ac3f107412a4e2db858b0abd1e56388879495230f7c547c1fb08792a3633982750c212a2e46c8a898b5607ec2f44a8790a2213a542c39f074204345104a83908220fa540c5cd0bd129fe1a181f3088529f6388885894f721543c7c8410f1d29e6152863094ef15ac53ac8550fdf21043f74a738cce29c6244860e94df08042204a6d90a21eba535c7110f1129a63c0884d0e75299e525878694cb041c2af4a6384420292530c8330d69297e1b6820f08b5297604b805b0e3a212438a4a5b823e0e9252cc08106251c9e04b87090e4d295e12a839094ab09741c84a53842608940524a518cd609fc3084a4f81c20e82526c2010879292e38787e694930dec1c94a4786260c3c12182e6948b0fc422a482390a2208a521c3af14831ebc51fc8510f1528f600d82af01b20f0251dc00b002a0a1a51cc43d146f20fc42087b2834f06a40d380790312061c51ac007012e1be4425871e8dfb001c37dc6fd0df528ce1bc839294631c443db4a2f8b7e136a516c84d0fc528ae2dd84da9453001c26a86fb10721f3a3c1c70d0f05289e41e8a25909a1e023bbc71d10921dda511c271073d288613382770035287e15282d08b9f0e7c1d08277020a006a207c5c509b504e609c85cf081e28762b586b30761286e28b8a198b5a17b250bc5a50b9217a250aca13140618fc5024a138c9218e45044a1187a61014507c3470875) (ReplayFast.packedGroup 6 0x260262ac5c30ac5314e07b816698a304c40968a348f031e043f18395189f1acc2a64c4d8256312e2e3857a98930a745514bdb826a1b1c1d84a8586ca0d5405247778eee025a517c1f50bd91cf6420873c8e8328bc50045cf94e2281c4dc88a1081e27bc3a082310d9e2a142e74a2f8dde26623a0c94b14e2281c4c080e104621d041e88c4513311d064c0837b13c626e420789ef145e136c5eb8bdb0d7627245f489f88e231c443a0471f8e3e025a3c5ca6902cd1c4e3c587130f5e10f2621c4ef0d5508c64f189b9081e27bc51784db14e2281c621894b0ca21924327890d141a2724336823108fa14941fe83fb0ac614045fb86ab06de022a621c9e31372103c4f784db189211f46214c49871629c450389e31372103c4f78a2f09b6158c32886490c9e243450689c90cda08c4292850115d61aac0d7836d080129c64f189b9081e27bc26d867114e1311e08c83a09767103c4f7858d1765310e5ed89c8986b0ff4609c11f07412f6e20789ef1372278c26d864f17b612245034bdb9372278c26d86550c9e2834503866d0c1d2dae35e8bd696cf196c4e44a4583ba0652188c0890621103e61a89c91372278c26d840f1872281a207c40f0b9f1944486440f9372278c26d840f148a173c5034a458ce230ca515c9b911422daa510c67717d920fe3c587130e1b20ec36442e5864e0b922e7ca21133230d44e4840f1372278c26d89810c7219246098a0b141a19b42928a45125a0f4c62185cf140228ac3758bdb0d560ff419d88eb16ce2cd22e7ca2113322604522892d07a626e44f184db186a2724292866d1826103c45086c9107e1c343d9843b087a0cec10086ab118e1b3c2e74c43880610144b38c3b854a0ef2609c6bb182627e25b3c1e503e62d9c4634bdb8dd62f6a522cc35139226e44f184db0a4a19b4207854511420fec1388aeb06c6173c1d286cd17da0c343528bf70662049400a82e69443103c61d890d07e22af45038a2106da310a510c40f187624341f8839f14422af450389b9188a31044f184db187a117452281d508660cdc31686a9142931061618c40988b1bb4621c649141931061f8845d148a075419984329443103c1f88c3b121a0e844dc88a1073e288406c8abd140e0f041528639141528f600a80d9147a0f0419983be987730ec61fc651140d30f627984f10db930ee61a89c91372278c26d8c398ce220ca61bc27f074930d64dc89e309b6193c5038671081e30cc32d890c986709e43084c318dba13d43074c2f8a3617b2616c249073d30ae24c8630984f0f546134c298d7a259a3e7c7cf09a9309e0f9843c984b052c2bb4c2381ee3086100816097cf03745f34c1981fa3002607c405087530062d58bfb88e2154a5fac34708852b3e202843c8e1f10ec385c4030779181602c8166881f252c4dc89e309b62604387840f181e2fd44cc83f70c0a20f4385878117f630641248c01159e281a60cc37b07220e541eb80e101ee24b44638c158112302610b81ba9803092412e8259125a2434044835f06252fee4c0837b1372278c60084da8c0b26e44f18c15141a18144fc86c90cae304c4864bf59372278c26d8c09181e26e44f1870f129618144fc84db17ea1e04385883d183224343288bfa983f1ae45054c198d92304e35c86bd14162eec4b34bf593020f444dc89e3081e18144fc837b09b62ebc1c9824901c203dc463858717ea304c49683ff01120c4c0dd833b1819303e4e48c0f0c8a282a60bc14b077d303e4e489b913c61c3c207894b183e303c60c899898031b2c33886771802281c52a892c982309241ca4c0f8d9226041e889b913c6103c1bd84db107620f4389870b0f2e1e045d78393049203846078c17182224b260bc3ff182d307e4e486bd12ce18144fc89b913c6136c450864f0cb6281c48686710c220a94134827b003630760a783c0983703dc2a74c1987ee305432a8a0c982b1bb4118470f929623ac4c083d901fa0dec3878bd68fcf0a945ee470f8d72282c30289f90d5a03f44c083d906f626e44f184db07261e043c3870b0e1e20f43f3854d0a9e16ac2368a01182a19c43074c15940e2e8c32489c9141a14942c184a1097d2ff61bd8bd697f7281c419c47f0c1d18164c0837b0c0a23ac1ec80fd17f5181630286cb13020dec60a80e10a721aec364883b107a1c4c38588330f021f8c35a839515ee09242368bfc982b181436686cf0d961aec4c0837b1372278c26d8c1507a20f5c4cc892d011206ec22882170626231c12480f716520e5260ac6050d9a1b3c36586bb13020dec4dc89e309b61b2441d883d0e261c2c3cb878107223054124892d182f02240dc8311030a0b541e546058d7626041bd89b913c6136c600860501c203f407b88eb118e103c6058999181e1b741ff892d0d9220f43858781182b0e44609c249182309743088a06981f26e44f1840f09b619b436984ff0cee28340dd892d068e30360f28b3498170fdc10b86dd09fe06ea302c9b913c6136c3028c098cda19c45068c078c92281a302c9811372278c26d8c0106f61812602c52518070db4355416f82de0b225b3c58f16cd181629c86bb07261dfc3c387130e1e20cc3f386b515ee1814236860f140d30064f189b9079e0f641eb88eb125a103c5ffc6770db92ff63038615140d2fee35d8bd797ae1b225d9c9b913c62ecc26d4bf98ce2)) (q (ReplayFast.packedGroup 6 0x5c4b649a5992217a2420c01910812616148898493430b5c51a499d8fc2203c2a985ed08da144c2644985851e2f7a4a9c4730aa515b63c987c90ad924de47c88cb07a6234248cc6130c2213dc24848f987aa0f8448948d785b20f1a459c6c3075d22264fd86511209056647e88f7146903760ec80dd02b122164d389d1111e28d2440c35f08a521f61bc8849072628943c6486180ce14c4065485186fa0dfc37e484d89f613dc2b1405d80ba032a425c8c904b22392424c3790761210600b882e907311a42b14837802e206a41ac011147920c63638cda8037227400d4829912220a240fc85d103d2076438881c903721e440d481990da2062417c8891341205e446881690172264405480990c22022400c89510011fe645087f88feb21943fa47f190d21fc23d6c8810f59136e44284da88d7013c235445f90f6117a253c50d094d128e28684a2894b1434252449f8a0a127a24ec5050939127e231849e893b118c24e44db90fa136a00cc01909b5003e00784da802f005c26d401b936a006a414c9a90035207e459801a903b254c00d481b930a006a40cc9370035205e4d2801a901726c400d480991ae006a400c9ad00351fe64dc801a8feb23e400d47f19232006a3d6c99d003511ae235801a88bf117c00d44d989b2006a234c46900351c1e3d687068f571eb43d547a78f5a1e9a3b4c7ad0ed11cde3d687368e331eb438c44d59016135204bc80b012d001e40580068fbf202c404472b90521caa37fc8290dfd180641c86008a8720e42a1476590721d92398c8390e611f0e41c87c28e53212c39447d790962e4a37cc84b0df11f4e42587f88f7b212c3de47a190961e823a8c8490ea11c76424871c8e8721243a147b9909220020e7c7b9039d1dae3dc876a8eeb1ee43ba46b590821ad23acc84d0eb11c8642687208f3321343cc40bb902e02ea3e4c8170fe11d7640b87c889db20c4276472590621c923adc831105d167e428859e847f214411f40d790a2035a35ac8370d691d6641a86b48c032074300475190321802395c81f0c011ca640d86008b3f1fd42cf45438fbe150a276c7d709d913563e984d4847f1d6411f47258eba08fa390c75b047d073e3a881ce81af1cac06b40bb8e5202ea04bc725012d1c7638e80968e071c8404b40078e06001a37fc6ff000d1c1e3838006834f0f6c0d34a99992e2a6251ec01714792f7e0218c5097a7003c5ef4a9d8d862a7209cc6c702711f3628487cc963311a45e94afb96322bea52ec04114b92f2e2e28c0a976f16345db4b9b87022e6a557c06b155d0a6602282988277010c09d429b808a0a6a2a1c4650a85180623386008a43140c290447b88c211ea343c5090d0d176628385d88baf141c2eb405b8082016a24fc047093d1276023849c827f010c09f413d808604f2287c50f17951246234849080e30124038406d809201b2037c04900dd14d628585348a6f142c29b4155809605520acc04b02b1054e025815282af012c0ab42af809a0aba156c04d05590ac602682b08bbb143c2ee449388d2124a24ac46909291a2e288868a8bbf143c2ef44a788d6129a251c46b09451a36288868c894b11ac2524ba98a1e2ea266fc97d0c8a25ba66ec4a10c55336e29c81350ad51c8e391809699b304f45d6c007175a1cba3d4c7a908491be637c800699af1e64426885299ab03840da4cd38ca2334632b8a04999f211c1e4879d8f721e72384c4d50e121da2666c77f0f2f21443cb4b0d818a2c3206dc1b701b606ea530c14f077d1bd600382630dea21243af46fb90a229821b4c36906ae0292217c18d000e1bec3a3442d885e028c21647cd89aa1a1c3e6884b1049332e543883a8ef71dec41487569993171c2b847e382a20efa3c4c847107a1ee442687890fc6313e6278392998f13ec27e830e998b050c0944c93829615ca533c97319251e0627884fb0d4d1ab607b8781109a20f436486af0d5a299c1ca4cc3894226523a9c753012d12ae2f384ab0ad118d633c8634840b025c10287538e3a21243a94cc18cf21a8a65fc09d013610ca2bcc4a10af132f6028817a8f531ea404b472390521c8a614c6b7185132ee12c8926994725e44c085cd12ed2a666518a98892f11a424b4cb980a2131a565c53915961b2265bc1450ae932d629c854c99671444286863296af0efc1de814716ad2a6654c86aa9963050c0818178995f18fc32a89c4995b19e43714c1f8d6e307a655c06b030132a627a84f1097d329e21584290149329612e8255120d3286650865b0c8a2422651c46908d612fa650c8fb0c8e271264fc36b160132760a5818099370a2c41d4aef80d62bba64cc0650195325e288850b0d51325629c856c979b018c5e64c9390ea0292648c12b191f171c2ba4c8d84f61842645c36f191301a416845c98a7e17242b44c87810208540dd4c8590921bd400347bf90721efa641c0f701fa0812640c13502c531fe152806b05a12b2e565854a98fb282c362896698f70d7c22a4c798726299e533854c98ef13f40464c758abe27ba639c2e9080131c6364883d109a1f8c07e8c4f17ad31be1f8839c8fab1f5426a4c6d851a0f12635c16714d20e4a634c37b07a20e4a633c40f13dd31961bc83b298c715fc5a74c6187b20e4a62fc57f0abd2c2e1e083bf06662c2a62eca390d91316e15083bc98b3100c1e24c57880a) (ReplayFast.packedGroup 6 0x1adc364883b150e211c388834d1afa34fc39187330e3e1d1438e879f03ea20f45168d4d19fa1e5c51f838b1b121ac429c853d031a2f6409f816300a61be41e58d8b11a60ff432882b913261c8406d82d91229362e37683f11b1623a25eccd7d08362f646744d8b8df208cc1cf83a1006e042400d4d899a9a33f45438d7d0a9a1bec2d485e50fae197c37045a7870e0e2437c459f8a76062c2d385990b3d360e2cc85d699fb1194230854e80e701cc207475183d6102421e42099a7e1c7439187bb0e6611ec0008053027e058a05dc33f080e10ea039c6b70d9220ec4238845147e2a1c5188d7d0ea2082407080f701e203d44978935119a106c5cd89b91b0e057449986ef0dda0fdc4a18949037601cc05d42098d6e1b2441e8a2d108e29ac388883b150e34fc1a6820900aa33e40b1816703fa33f420d812d0dca16646c189330dde250a6c1ca3f06f60e546bd824d04ae2f6c37c88030bad33f64a786ef12bd082635b86c910762a1c4238711069a34fc6be883d145a28c43cb8a3f0412102c6138d830fa21b94371838117362f641d78599025a0a441478cfd0e3e19ec3a28d77831a33a21a6cd810eaa0582104c6b70d92211c388883b107a28b45358d771a7e2a1c6be8a3f06f60e4c1ca8d7b07b2093412b8259137208244a786ed12ca35cc1a686050e551d4635b86c9108e29ac51883a70ea2102c61387d11afe233448783ff1b0603840dd808919dd360e35b86c9108e28c42058d8710762a1c37287111b0a360a6c3c34903fa11026c2c1eb039a05826c1c6b70d9220f4516883b108e29ac6bf893510d61c4451885fd12861bac6ba45998a7616642a645fd881610d45438d7d0f2e17841008d2918421bcc302816708821a3c029833f0e461ccc09f8003071214f4069872b0df617f46744d7f81ee31a26b6c5cd027d1d463a88d769a9714ec2d185cb0b3d0f2e1c3824b046e0fac1e54751874e1adc364883d145a211c5358711107603dc1bd8393072a0f64126825704b235ec69f8d6d0412024c02a81631a96196c3a84d4b8a7214f45d6cbad027d1d4635b86c9107a28b441d86fb0a9a153c271847b0f761efc3fd85b109a6191c3a842099a7e35ec5438d7d0f2e082430281610eaa1cac20e8d730dca1b8c3428ce90b3a35fa3aac1cd1a951cae38e871f0f761be429e854d0a9e138c23d42099af62a1c6be8d81041235bc3aa8757083a1bf4371853d0d0a1a0c39586fa9b03070c0e286e49adf1d4c1044d6d8d6e1b24423871101ee34fc41d837b1af629ac1ca825904ae09341c983d9150e35f441e8a2d0f2e35e46a68cf91ada18140b08d6f083a35cc371868519d235fe069842e9adb03dc35b86c9108e1c4467c883b150e35e469f837b14d60e5412c8257049a09241c983d9079e2f8c6be883d145a35b46bd865b1add35f628485070dc135ee23284670df50d366a6871f0df214f42a685a90bca1f5c33d86e0817701541a6851f01752b4e56989929af317446a54d7792661bb46bac657129135ce20e8d718cfe1b8a6b6c41d1ada1bb448a899301b6234a6b7c71f0f7a1be429e854d0a9e16a423d4d6d8dca1b8c28385e50aa6153423684610a7a35bc30a86731256219c6b64d6f940a224c6b6c67f1469358647f8d609abf0ff447f81bb169202240438d5e9ad71b8c14686349ad309f41ce4d6781ee34f61e88d3c9acb102c3724d638cce183a6b0c00f0032357e00b87f49abb102c6824d5b87ea350a6acc42b0f95355e33e86bf0dc135560ec81b69aa735140b04d518bd61a5c3734d4f825605826a6c53b0b4615326a5c41f0dc9352619b868a9083003c4204d478816309a6a2c12b0781350e22e845708562a126a0c9fd1a8227d2676c98b19d934f6634840b1a79350629c8d1c9977095465d4d3f808601040b14b3998d20f4459c4d3d95b610f20a8c1510aed34ee2b486e11a73126433c862a934b26940b040db931619cc3078611007609b440d80170112036a69bc49d0ad134d62e8813e9a67104c20a87029a6319b44d44d2f8dba34b63368d229a5719c46774d2988162dd2677c93d19dd349e095816282ab03640aa4d25840207cc4714d2392b2006400780171039348632c896e82a3054468fc5dd0ae1347607885ab0a99346e1df83c106660aba68cc3cf0741345e1d083fd11cd344e3158d130c6134562508ae90c56344e19a868a9a230fdc0dd4d0f8dc229d42b44d0d8b46342e2d487d49a130c0c6214d078a3a145467d4b758d822dd2682c6bf0cfa1b8a681c7d10876229c1e783d5159209ac13e83a11146042440f4d018e061f0c24e49a9801e26a25c9c28d172533fe1fa8b4299fb025c39187710e920b740c683cc99f7172c2e88aa499f301540ff816681af14f409680d699ef247c495866d1817003c6054cf5802e2002679c53d0a9933c649e86dd0cda33be00c8017001e2062676c019002e003c40d4ce199ba265241bc6dd0cee262c6708019106d26b64b989ac99d703dc1c94cd5830a3352674c6e3079a0c84330809710561a1a673c26b073d26b667089ac99cb145c5524ce3800e1dc416e4ce18dba19dc0074cdb85b628a2628cca30dc9302e00b80190fe12e4e37186790c592b96069818d15ca04f251ec07306011f461a187d09373106c3618381173626141d749b5803226c600b881e935b1b7433b89a98032))) (q (q (ReplayFast.packedGroup 6 0x239c084880a9b8b14f42a74dc395d225ba6e0cccb0dc907360e081cd0bd106fe20481bf087936fe3b688250d0d36f608d8109105d0e261c4853d0eb106fe0df83c89b770c6c3e64db98c0e1bea5f5c38117d510661c08131083135c63eb8d7b1ae22a926dbc33f082610ea6dac2a90c592b3613f8acc930b26142294db388361b8a6d8c41b079936be34186e29b5b0d240fe84429b57238c1fc89249b5319ec3714da791c6042408d88289b432e6c4964d678a06141c2f34d5f88ca11842a54d5997aa21ba302c60502ce154c029847a9697000c4798901114a35646af88ef01ee0dec6b3890b1b4223d467f88ed07ae2d2a6b3c00311e622944808d591abe23bc1bd80f70c92241c48686b717ae0f3c1eb86dd0ce623b26afcd5f121624345e28847146229ac6d34d5f8c92241c57c88ed1abe23d41f886dd0ce235826afc34707a624342058bc5146e10ea6accd5911ea1bbc376890d120a242c35b86550c7e1b2447d890910760a2c543890d1a2a240c5ba85cd174e100c20d812b077e23c26acc8ff1abe1bac482890d0402102c5e28d67108e23bc5188d470882356421e4d5f9abe23bc6d0c0f706f60f445a5cb4b17ad357e485843510c623f448686b708162f14379883b108e20f42f08a87146228b46b986e50dc6309c34a88c90882368421d81fd07a60bec47680e11abd369e6d388f519fe23b46d288ef07ae36226d2c3f11b49369e6bf88ef121a351c46483fd1b4b1b743368d609ab3232419d83cf07a623b46af866f0212046c3fe87f494b32e54484498594b2329a275c45d1ab2115a17cc3af130a0ec217bc1fd0e0501f617c82f709d601f26d1ca371789368620481eb088127361c083c8883310641d84003800627326cfc5c70dc9364e3368840939b194432d865713d226f44f68667106621064e688408007000c328865b0cae230445a88c51aef1d0c4dac66d10651d0e45c800f1369000e001874312e626a46bb86d30ca2196c4bd883312dd35de36e866d1aed1d0e32b840f0d6e1b244238a3114d6194432d8d9d079e36243a18d93128a24e44198cee8e871d0c1f88d471326261c5c1883319d9367636e8cf59b2a33d26cdcced0cda265a6ccc05503e2059a6cbc66f0cee1e7a6cac6670ce21e7e4ef8019001e1e7a67aca0513ae19b400c800f19e9364e4a4866712890d36337834c9b231aec5d34d8f9256199c4934bc7978e23a26c6c721121d20de41b89149b1704ac1df4d8986f633aa53fc2590729000e0018a7e9af7108c210871e94ff29fc6bd4d878ba21b926bdc9690dda35de32b897e9a6f042408d896c94ff22b44b8896b10e626045e2883b108e20f45438a310e2229ac5168a7f126203dc3fb865712fe1bac4bc820102ce18140298d37082610546998851072a093412c872a9a6f059c02987f708820cfc15d839510a22e946c287029a170df41bf82571a6d29fe4568981178a211c5188d0b079e0fec1fe891314fe2342685c8ad1302293c6854c6d880631b269bc6fd1a65342e5e288470e2225cc32b897f0dd625e4100860512de19444bd8667106626a23fbc05503fa059a001c0030fee22bc3768657118926d645c89b49a0719cc30a4bd983f217b24d8c24107791fde46386b70816195c46286eb117e1b2441d88470f2e28c45358721114e26e445183ff0fee03840dd81b5010e02240c289b111522a3e1bd83d1079126c645c8b4913611fde37588bf1372228c1ff866f18d222a4681833b0fed26e61ea8a8e8fef22e43fe80730fee06ea3fec26b17da00623fbc3a5006602244d840738212046c40f400380e6000c078840f0d6e1b244238a310e86293a3cfc01700351d16492827f13f51d0e1e584e70e43102c3e8470184920e922fec31b0dc5169e6bd838112a116662d185e88083010c020816489cf0fc41fe88d2800701cc001840e89cb28343758a0089c7138426f855287970fec1fe88ca869b19cc50242098a06141c2f540038d6e1b2441d8847107a1e5c5438a310e2228b46be8d3f069a33f4001840b0dca1b8c6c38c270b32195c10482fb0d0a1a0c1e585d710061d143eb83eb0d6614f46bb43eb8a9a138c2a743cb99fa14e457b854d09c61c043fe85b085f7166438e87230fee201c2eb853915ee153427185b08413102c6c38cfd150e0d3469f8d7d147e08042fe816700a626e2001c6b70d92211c388800319f2195c10442b98df21d8a001c6570006082606d89910dd6265a06dc6ef0dda27fa001c6b70d9220f45168cfd10762a1c4238711069a34fc6be8845102a1e5c51f8d4d01b618140b0816700a626e4001841d0dc62dd4190868304120f343598387071215343838d0a8413353467e80d3027e1cbc3a287d7031a16a456a84df0bd9000e67e8a871afa1c7c2d38a871afa1c0c3e187230e6635341458003027e14e42e685690df61b84310849c80071c7c67e80030a7a1cac2a786fb08ea17fc3eb40db8d6e1b2441e8a2d1a9a33f441d8a87108e1c441a68d3f1afa1dd43cb838b03ea036c20e86e50dc6179434283210d060c6c2a9854d0d6614f467483c7031a1d1c3a487430e021e7c23b84e709ca0fac37e824b05f5036e35b86c9107a28b46a68cfd10762a1c4238711069a34fc6be828b0e3e1c0c3e180db0d660e041c383890a9a153c37c85a90bca11cc23c87d704121b843408d3681b7) (ReplayFast.packedGroup 6 0x28c45bd843c8e77109c12c88f31cf20974489864912fe14b4735415f884e0964479863912fa09241ef80ef03e6166c221833b0e76057c5eb473b8d5e1af4635894d00a20a94166459b8f621ecc5128a8316ee0e4a0afc42704b223cc12e863912fa0f7c0f9843d08860c6419d840301de097c124887312d60de41bf8851129a1d1c3bc82a5078a0b34095805102be1cec3a5859b0c920d42213ce7d144a20f43c187b30f0e1cfc73c83df10e625c47418e87115a07cc21e8443178a1b240b0878b06321af40e580b1084d3a1e31c897d17622ca2742c14703012ec62c686bb0d7a25dc5d8894c9d0719244bf863912fa19444798e7d144a20f473c897310ea038407788ad0b1a01ac73f8b5f12993a060c181d302fd39fe15282d1030605fc0e98bbc9cf725cc43a83791cf6253415282d1161a060a73ece7907be25cc43a839107320de4077894d115a194431c864911e625f44bf82a500d60f0416881471779166e04981f7015606940d4859b031d39ee1bc8c3b129939e6327896e9cef211c3644e7580d60b4a738c65111e539be59483909cd71bac5754e6784a6097c42886f91cc3039c1c94dcf84a61bf26e1c21b1ce91b5e36b8d378d6e26024d4c6571b860a9447946d78dae34dc4bd86490c9e18e432888f312fe25cc698897d12de25fc1e78973135214946e78dcb12622d741b180890d4a1a245234dcf879e234449b83df144624c269bc6d70d9220f45168d3711e6195c32d897f12de199c4198df89a6f373c4bf8d3712622a345ae4d378c7e25f432a896f079e09e457c861315ae24dc2368975074a038469b8af7053e2ba44bb4dcf9b9e24c4717c2791655373e5ae8c4184ea2caa36bc3cf12e625a46e788f30dae25f431f86391881373e4b986570ca231064bf897b0dda37fa36bc9690d9220ec51f83cf0dae0a3415182a5129a31044988b110806373c4bd8e2f04ea0b0c489845307c62344106821b14cd38be6fa86109b9f25a41e7864912fe1bb41b6845498830e7c152827912f619244bf86ed18811b5e4b486c9108e1c441e786d712620e7c13c8dcf12f61bb4708c64912fd373e13c8dfb12f619241d0897f01c204141b688ad05a211740288e669b970e7c1338e2e8daf25a4364883d145a211c535883b05160f3c737891307c623447088dcf0dda25fc32a86491b8625bc4bd897715ae1844735861312ea19c436b846d05960b3c57b80c108a203846e54e11851625cc43a82491b9e1bbc3768979130225fc32a86491b8625bc4bd8977194609a413d896d1cc20b441ac836b08a211240528e71129a2c7c70880e1115a05040bc4e71829a0f0a730c97310ea01ac03488ad1c22253465383bc9c2304d47304dcf9ce238444b7897b0c9225fc1b68e771b9e1aa43448c8b14cd373e4b988750a5a14c405286890c5e373c24c84a112ea25dc6518e229cef083422e4e6f92d225cc73b827512f61924327897f12de1bb47378aea9cef25a41af82ca9b8719546e14e75841a0292739c1b5036213f40474e7192e6193c32a897b1bfe25fa737c525135139b610b845c9cd71954309848712dd39a605980af0bd5399e0f281669ccb0de41c84e6386760b42730c6c3147e0a2c543856b0ade377c35984990cf20ecc14686250c5e25f272fc49b0add0a46148828f1469397612486129cb71b9455585e89cb3039407a86f89caf044c2ae4e55950e377a729c203088539460f281788f1703bc0f9878b0731393e38f87030df2214407183929c9b19fc33d8aa49c9700ac01b82ce9c930cdc2184df79bee2042723c0cf027512ae40a84ab0a953916070855e9c8712742e44e4184fa25b271fc12b03ca060271ec2a9078938ee28d85ea9c7315dc2b881e101b2054a71bc6970dc538d600f81669c671e3c42a8b749c6304544b64e2f87fa34dc1d04a77877a0f04201812b14ee1b9a716c2a5078138ae08c855e9c531a542204e2784f224c254dca9b0a95389633e8dde9c4714e42b44e2188260d042204e1f81aa04ea70ec5610abe16fc2494e1b822e1584017817e9c3312145dc4ce58a3e339270bc6ab0d420cb43464e019c021eba70ac4990add376631882411bb126b64d689129bef28b42a64dcf92e634c46fb4b019c26373c653820d16021152709c21b06d61172708ce0f1bea1b72707c9730b8a26a2706c3f1149d1fb629c854d0ad228b43f64e0b81ee21f2704c9730b7626a2703c61112f537de6fb86dc9c0b09bc1cf4df792e637da701c1f502c138065438b749bff199c58c860e9bfb25cc6fa89a90b761b726fdc27704ce25b26fcc973135137d64b98df49bef16fc4d44df58ce226a26f9c1ef087937c629285009bdf097c1ca479397b61e4c4184bbd86de2ef26f6c37908220ec26f5c0370249269639f8815134937a60e981529bcf14b42644c618ab6157c01c84928b6b16d429385fa81db014c0768166978703bc6304133994e0ef41df82ab178504be099812f146937961c183850df1378e1f9845c9bc311b43074ddf8d8217343704d3b8d820a2c5438d3a9bbb154c6a6846f1549376e1f783a09bb318c4315833505591e4e3e487929baf0a043f84dc791ce046c6e34dd5919e046c40e4dd3829e2cea6e8c3f902120e9253dc41b07022dd453d8bda9b9f329c22b4d4b8316352a6e6cccb0d91372e04781ba9b93270425089f09b8f)) (q (ReplayFast.packedGroup 6 0x135c31f850c9df303f46344e0b87ba283a6abc34f088510e60f784388e0f1c1c3e34881842e22024f1c277123d277e09a8e0a84c3001c3b08260834708d451a419d834606742f449db836200a403849d3842e114a07cc0f90731262e23b8cfa92e72a1c6ab493d8a7217346fb491f822a0e7247fc4030dc922e61f8845c8a2307945a5450d8a1a276a285ce590e3d135e47f89df0a16144435286a10dda247c3758f0313a6278c4c5833b09ae25cc2058ef907aa0f4446e893d1e362dcc45c4f1b978a28dc5374f0393c6262c19d84d7079e37e477cc40b1ca72bcc21d4ddb880a26e26cbc0b9154936561e98df8996734cc1a28e52992f080c3934aad84e63be254ec3811e05290e08f8dda93af0fc41cf8deb0741247e35b89e291ff23fc6ca865113ad23fe6cb88ff0d96247a4acc1190745247e4ef850b0a22247c556898a923f277c6598cf5123e278c521893d051a18e44ed82a5192e256419d8a9c9487325c52182c314d9290e64b833b13c61adc14689730816290c4ac82a50c72276a521c3811485143628685110c5522ce1bc8411116532ce65989db0c7233d278cc177005601b276ecedd14053c5e669890a9e2b251432888ee9e27072c0b046af93d203dc46043b583ca11021d6c11107390dde1da86af07590c2e185824706520dda788c2a907793c3e4808f0d8ca227a2785cc910dc93c266af80eb0df12fc64a4834b11dd19d6136867517e1192e3478f090c96241a593c677003119361358b268c7b3c2c31e8a030c86281231ec63d0c9a2822785c907121618dc4844f099e12193432c89c29e13281432989c69e0f11f42e0855a9e0b0f444bc4f03883622ca780c5bf1a4503e607c88509dff03946794efd99962dd277bc25b10a12c9659288469a5f1bb477b8d2e9df71bb422e4ef9810e0c4a192c6e5064a1b8277bc5c51a453bd60ed81949de71044205894c9de31c8c399813e9d233af41de8247065e10c2726c257049a1bf23a9c753040d37b63618dec98f316ac07e853918f1377603281789ae31b0c6b84acb8d762b2a06bc0e501ad1cae67e872a9ae335f46b845518aa2377217dc50705f5341e2838d0699cb142472645038a06339250ec6c714390a460228290825f010c09747fd87f21ff2687c6c11a1d33ee2838cfa8c2f09ec30b4e8f80223a3a5e9c00d12310566431815896173adc5854bcd979a2f4a624c01318912f0e1bd8bc29b4b1bb46d240d7870a035a41ac00b106936f63618e9099ef365c67b4d8f823e36f2039c11100e50d361a68d8e99ff1bb467f4c0b923e302a253c04f094d129602784a49dc3278c0078ee09ddf163c6f34eed87e237fa775c0d903013ba608a8ee784ee0e8a772c4830ac11c4e3898b109dc705f42b0817f017e120c0384ee193c6006400b87f89dbf190449c4edd8c82270a29ac4ef0a691a6605b80b50d3126161f989848c2f121c03184f30c2d3b6e1b58e8a9db316fc6774ed7823a042c40c4ed58b7e3582769c40316e93b46025804f0aed3b3658182a106b23b3401682ca95473adc5514ecf8c62128e02784a29d9b02740378b028183030403782ce9d970fdc2e286dc98f70fd463d4ec988aa115c1ac8dc29d8f09dc1cf4c49802a3122762c4930ac53b0e0a7857a9d83147410185ec9d7f14742f54ebd8782077c1de4ebb83c615ea75cc68d0d513a86472811b1d413ade025804d07813ad6165802d05a13ace06c856280c7018c24384c29d6319e47254a778cf229da724c2a50c5a0ef41e081df1c9129de3608a769d5f1afc20986850dc53ab60318eab84f60b4a279c4f30a6d37de0fd85ab1bed3aa60fd88a29d4f099c13b87f89d4b046c74f4ea388362dd2750c801021223926eac8cf07fa375274fc277073937564678b6d073e0e841338dd4892f13dc24b4e9d931a0d1c4904e9b932a0d1c4944e998836341274bc6c31af6361c38f4df79bee17a274ac5ab1cb53a3e6538e8e9d270fe41ce4e8f9d1e0292748c38108360eda747c14d077d3a361a388a68aa3119423085509d1701a41694439840610e41e38237062a28d2744c66716321852743c1130b1a157254fc57d153d3a0e15483c09cfb05f40158180805f00bc24b40c1859603041674e7b81fa03bc45d4e4b854a18b26a7c27b04d211ac3184d3781de0e4a54dca9b0bcd34c61a5843a998b1adc5d8cbc5082237025bdc6ed15591cb60e8872c8c6712843194b7787b60f22593c3f914b516962d285cb0bd121d60a183c082bf1b5c69b815e8f170dac1ac8ca7014a0f0e0a383c28ef3052c2c0857682bf1de4738815f12d2065c4b988750c9e18e4324896f12fa25fc376836d15ea25341bc8b27115a01ac3c582d10efe0a341518a3f1622100c5e78a5f01492c9e0778bd695eb0db41528a1f191601ac653845b0786074c114478b86da01ac1698a1f049239944a647799ce2057c4b489730c9e19244b7897f06da34c457a473b87ea0d7c593415f82be18e44be415f9ce2057c4ba80fd07be1cec45681f31a6e2f5c2cd86c906f210f4423894d08061c441528d4f07891cee73c873b0d761af44bb8bbb12991cee73c806b02be25d407e83df032e0e2c21389790b1e2f5c1bc8e7b129a0a941e08e4b1989109e1ef85ab18e1057e73c83df084e092412c88f30c7225f40af88ad00d62ec439d897903f61b245a0894d108e) (q (ReplayFast.packedGroup 6 0x23bc4a0893f0b9a14e4364883b108e21141458a87146220547e98d91093a1f043e387371766387c0f78203086e36dc6804e1f8bd213842d187d697672a1c6ef8b750cbe105470f86fa8f8b0bac7ca8bb30d92211c5358a3110761e5c2c689db0d92211c5188df310760a2c2c384a90c320e9c0ad8f6b120617347e98d91093a1f147ea4df3882a37ca7eace47027603545eb4f6b8b0e1b2441d828b1f9e211c5358a31095218646db8f6b166a10f478d8349082a25dc6808fd29ed73f3c0f782031a023f4c4e789a312ee1c0c5d78f6b18d13f4e2e68e229a0314146804f9585d62ecc1e8858d12ea0f443648845102a20ec543828b0b0e12a430c83a702b625dc4b5897119463e527e8ca8716ea268a7e7c043008e32544454fcb87ba2a1c1458923122e24742e68f958a7236442b4849d0f821f1c39b84370bd213842d187d71bbe2dd432f84150df60dfc09d4b67881624c207cc0f907210bae1758b671f9528de51b89b896cf1b2441d88470f2e2a1c5188a6b1f422d9c48688f31f8a23225b3cb671ece276c2c08fcd03f63c6c32b815f12fe3e544bd4fcd91c234a44684fc5881626e27d0cf67084e23ac46488d510be236c7d088d09f7f1c0c699833f088110de21b8b7493b73efc48042eb85d6276c1e783ff1f961b2441d88470f2e2a1c5188a6b1b1a3f144864d8d9b1a3efc2c08fc317c63ef27e1c9231a52244a4edc2eb1f86276c4f74fc39f863f2e4778fc98cb624e27e3ca871a513f0e17586c910762a1c7e18fc5920223cc2c08d2912053f0e364884714d628c441d879705d63ee47df89db8226170c7d389db1f832f9c0da4fbf9396267c443897506f6102c78d8baf18d20f2421d82571f1d3ee61e886d69f67044c7d242eb85d63eca7d0c37b08163c6c784cbaf18d210ec12b8fa085d71b244238a6b079e0ffc175894b121a36364968be313010bae364884714620bac4778d8d12610bae364884714d628c441d87971e1223cc476837b08162ebc1e382eb08753c26364884714d63ee43648847146236dc41e8a2d14d620ec5438f091f7b196c4b74f0988163c6c5d787d11af231a46be86e50406093443385e51e113eee10185e504ae0934784cf090e3d3ee612b80ff07313ece2a2859102963ecc0708103021e3a0c5fec81912da3d8c5fe4fb796ba24c41e9890e9ec73d8c40c4fb583de17a27d9c5450b22052c4ed4b6f96de23ba7d8cd630cce124401d861093b73e9c1e083bf02f20aac218809b03b6276a038c3a3086200b604d81d502f200b40384faf820a04540b68e83105129d62e68b7514ea2e9a7d6c58d1f57128c53c4fa9864a1f343704adb95b62eba255c53910a6215c51687c9095510e678d843b18d22ebc07580ff08713e9e0b88f9c9f4b040c087882e9f47102c427c9b9109e34a27cfc2551f3d3e8607584389f3f2ebc56d87209f3b08545854f9b87be0e627ccc14f01be2ea47614f2d829e3cb406f4f97854a099c7484f959e92358a7c9c02d0076130a79fc0151e7d3e4612e89249c37052c2c087791c3611aa7c7c0d108713e362df87428107020c0dd4bb9854a0eea247c48f17713e2e1b886aa8f170a943c582d09f1317742bd4f87843e083c0524f8580ce060a7c1c58116a13e0643f899b1376270c6e78702881b10341a0843a9eff08540524f7d801e005c00c88009ef72ef450f4e578b86395a5a6c2a90c6101fe14e8b4c807b09ec03f803c9ef302741164f7780ce029263ecc7d0d7f1afc36189629eeb231c36188aa9ee72c340bc4f7180be39f40bf8b0d006e0b22636c43b18da0b027b7c5b71edb3d242ad4635851a126431a4f6b81d639327b4c24906760b2a7afcf5f1ecf0f7c5ad4f6593320f444c04f6387a225b27b0c98d07a225d27afc96907b2234a580c3f716013d7635c86bb13e912de2af84b70ac53d6e2df8bd09eb32cf47abca051eab193c4e34b3d8caa2cf27a9cabb0ce23d427a7c2a101491b3635b86cd18cd3c1e2bf8f068d9b1adc7a78a070d7627e411886cd1dc22fa432789c89ea3003c00b8019102d3d3e35b8a7097a3005c00780191051212e4258bd09e9b196c32889c29e97003c1414f49891e12247a3c4db1e8b005c00c84689e87005c00c800f10153d0606c81229e7f0aa45514f3d890a157279dc0190f593ce624485629e6f196c32b89c69e6b19b429286a09e6712942b84f31809601341dd4f2f8396059265dc3191c9d32962df8cec98d701646354c9f994a32ec4764c75881e173c3668c7489af135c64f4eed89ae3bb2593c4d7164d261626b89848e5b135c396478b89ae1e2a764c4d71d913a2626b8e889d1f135c7474b0189ae2c0257ac4d715e939fe26b8e7e9b87135c6e14d4389ae350a6ffc4d71bfd04ce26b8132977b135c5de47fd89ae1ff2275c4d709d5356e26b8d5a801f135c007401789ae005a542c4d71509006626b8018994f135c6534b0d89ae2c325abc4d716ad0da626b83689617135c58547cb89ae1f2a58cc4d71631298e26b8a6294a7135c52940a589ae02920a8c4a502a106c60ca81b09e5b2ea42ba4c1194d63042795c481097d3ca62ad80390abd3c9e19d82d29e4b353c5e680c08c9712a43254f2388960efa790c46d1ac53c7e0278b1a89c317a427085ea9e3b170c2df88dc9e37102c2864e5d88da3972781c471183514361e8843c89af) (ReplayFast.packedGroup 6 0x3f9641d8a87051636446b289769ca30384728459b8b3610ea6e0ccb31b821f227a7cf311e9e0eea6e0c58700d615141e0829d1b823f941df84031d753eee407828b150e15a430e86e69d7717345b84dc19f4e05e40708103021e2ff2659c02d0f9232cc6e086451d753e863718eaf0d0233ea75dc939084e23626e0c947084e239a659c5450b22052c65980e10206043c1e0829d17f932ce2a28591094a1f9a62cc97d08162dc66e086c88fcf052c75b83bf07823e9c199817900ca3aec05247c9805a32cc0168fbb0fce2414016864713f91cde4238a310f92041408a8829168e1cda3f3c02d18b21f9c7d089008fcf31645b88b8d119207ec2d58ff1120617342f4880f150e1f9a7f8c02d1fe13a560fd8e9498b300b462c8fa11fe7191c4f54feb9fd62ed262ccb71005a2e34364883b108e0a2c5438a311fe6159c2e68d9118b23f0e1e783fb1f863f340fd8e1e98b304ac29c85cd171a0e841cf80e1020a04546fb88091dfa090462c4ff38d92211c5188b8d1fe223847e289769fe3161c6504fed91c2205c1f08b471245145628a85e6989f28945168c4e9fcf0c942f485e71b0202dc1024fd7887610f41a487529f83118c23289a30b9a15a25b8c02d16e23eee47a8647132936365f1896896e33f5c0168cb3005a3f9c0168b7119673fb44864b7196e2052c7f08bc516e2052c0958cb307fe36345b8817102da170c7e04d8d90760a2c0168fbb081625dc6518d9112e932ce5e2883b150e00b41d3815b1b1a32cc7e14b7196e23f5a7f7c197017725e41bd83d11e3602ec0df8753081602d421d4b7196e224340168fed8c8e282a7f3cfa11fcd3fae41d8a871f99126e473849b11b13fa602180470add3f9e364883b0f2e211c5188a6b1a913f964a088e1084e27925b8c02d16e23e862c68ca09b1b211c5358a3110762a1c3cb858d0a8a3edc7e18d8d0e4224c25b8cfa116e23f8647989031a52332e6658bc496e300b45b88fbb8d9220ec5438b750d9220f4516884714d628c441d8a871282222c4e789e513ea25dc5d78d791e3631a43728eaf1f7532ce3648847146220ec1458721126225f44b88ca312ee21cc4ba8d91178a211c518883b150e0f746f98fd50e661cc46598fe09fc70d142214fe19be61b9c21e868504061c8a7bbc0491eed3f2e3988d329f430f0401683bf0666161c2528ebb086135266a48faf081624c47d089749f5f07ec4dc843d1f5b3d7c4984d49919a3e8446f44bb87ba03561a1843a805b3adc01682a507820ef475e81731ef635243164071866e18b2016c0d500e223d43288993005a050c0b683a304de0a0440d402d87820efc74182ab08623dcc1df81d507820aac74183a1074600b40bc83fb0976018425e82871ac61a2c3154fab9da60efa7b9c105022a206a038c071140224145e28a0101aa3ebc4238a310f9130ae13e88288f930e841fd8737886e2492038c0710e6e0354615890d13f22d844238a3111d607ec3e4816d07420f3c1fd8e1f12591f261df8e8308061f22615cbc500e21cdc61580d49d7f17346c84c2b908e28c441d8a871a3205b41d083cf07f63f0c7e681fb1856387e1a184429a33211c518883b150e0efc74184031f9a07ec3e44c2b92061f9e69488f28f931f1c68c843c80e303540a583c105563a0c2c3814b0f9201c41df47c9820a04543d6865b0fe900b601683a28f8f041408a8809137225b239bcb8d01a910de3908978884b16ac07e8cb481ab10944c8899901aa0a943f3898f0e6e215c3e48ecf0b1a26346158fd2884b10944a18a010d9220ec4238797146229ac21b88e31ebe25e41bd840b1e3631a40cc83c8886f109436488471462035421b870f1f560a940a58c1d17723a0c2018829087a043c02f8e50884b035421287c7129623340fd893108161f9c4a085cd1cb616ac7d6893e8f8f3d7c3e3470b8e1610f26a2c15f12f5109606a82a5084a252c3f38e1f0fce2504152893f1262102c6a28a749c8f043c40c4e1f8b1a3b3a53fc64f12891eae41d8a870e6d109606a86c9108e28c421287aa8f8f1b244238a310f571c3c15287e71d9d1cde152870b16e91c3e152806b05a20cec387442587a2260406a83d1084a1cdc7d68f608e6f1b24422881510760a9430c83a702b615142c884a900d63f2c168835306c218c40278ebd01491096152814b183a2ee47418fb712da09cc004810f00be3dcc16442eb83f23afa09dc65b11e9035617588f501aa26342c68fde81ab0bac4c8899911ea24cc3648845102a20ec543828b107a260c4c48619074e056c06a8a7f0952161c4c785cd1fa6364424e87c10f8e387c39b87ab1bbe2dd4192865f039610941c4813a94ff0bac3decfdf11e90fae6bc896881ab26444cc86c9107a28b44238a6b10760a2c30c83a702b63f7c2548587131e173429c8fd31b2212740e087c10f8e1ef439b8e4702760fac57b800101aa29fc23d4fdf8cb6261a175c2eb1faf250c50089d1134e223c48286c9108e28c45358f051b6e3f5c47180e71fb23f6c59a843d1fbb0d246994fdb83ce07dc3814fd99c9a03e2073c37f01ce2f5a7ebca010d92211c51889051b6e20ec3cb888f13a2056c0cb897906f6102c78d81bf1f2b10ec05a87529ed731a44bc4bb3881625e23e2cf1b12f110de782894285d718641d3815b05d612a42c3858d0f8a21ac49a893b1296))))) (q (q (q (ReplayFast.packedGroup 6 0x31b61ee876b146231b2153c2a70c8e241276fc83b108e1e5c5188a6b01763b761ef8edd1cc33f641bf8e609dbb36dc7ed843d1fba110a153c2a70c8e23d250bc4e1142e2a9272fc3d51f59323e1a189129733199c55d47c987be2e62153cedd1cbe00b40a58577191e041408a83c1077e11ac15387c90861323e6478ede9e1323847f6881703f62d1c70f89229dbf191c4774edd805a397c74ac14b02fe05f405f8b0a949325a47af8a489cbf191c7f049db908e29ac518883b0f2e3d844ed4df787c2387a5ccc1fb0b9a2d8459a883b108e21145438a31102a37cc21e85eb09c2285c5cc4cbd817217aa636c34304aa143463681e51979323e364884714d60384634864711e52e1e1e8837b146229ac3ce8f0908791e6e64786e48b33172c2cc46b58d6a1e6a213c84714d625ec44989ab13aa109a3e4c1e30ae914361ee8e1e884f3dfc63440ab95b63c6a016c0ab005a1f24505842712963704035850d020a04547538b870ff114363e480ab084e252c28681431d4e0e8a286c7c9015600b45058dc100d605e4055842712962e344424427815600b4505842713de16346e044278156266450086c9108e29ac518802d0f9237dc2538a0b0a8a109c2c888eb0a1a0384634898086c30994164835306c20292286c99900d614340a381431cbe1fe45f984031d2a24b41ee843b06762d6274ac29d04ca0b241a984309cbf051c03588a1007a281c72f86371419397e0a3806b177a0b4416983b91f2614c45ab450d842a05e40f2820b1e9e2604201850c9bef282c2c38dc18c8a27226cbc103101531660c880de967f3b7c4a44885877e1f160ea8f79086119061ea83d111991756320801a88733b74502416d85420b22055c7c9087202ac2ea814302da06941d145d5815610e43e485d5020a045458488288bab10e401687c9015627f41d182790ba718e44fd41a584ce09dc414418f95e227f2055c4391322223c4d389d1005a27f43e489430d9220ec423883d05162a1c5188a6b0e9e28b43e2812b029627c4578858d13ce36442e985d518b2238c1ef80fd01ce31a45eb8399167e0df40138eaf0dfa22143a38fdb031e110c05581a498b326443648847146220ec543888f13a2056c0cb897908160f4478d8eaf1f29185e21e843b016a0cf43a9403d890e00f430b8bbd1d591f16364884714d627f455587c48fdf043c3f747c58d92211c5188af100d61f12578c64513812aae0708f6a8fdf040c41447c582f212be0f287c488731f2421c84af0fde050c0b683a3101f099c13b881a8fdf12bc016899508721f2462c898f11fe01ac3f78105022a206c14e8267059d1fbe2c6898d00d617340bc81e50fde234c2d585e915e2204a3f7c06b1d2912be21c87c9005a12bc095814b028605b4555858d171a312c3f78c3307451fbe2e68d9105161fbc407885515123f32625cbc7074530ce1338277105d2f1e1338277102d2aae1c58c4a895f10e43e4802d095e365c2c6806b178e27ac4fa85cd12fa3a546948aab11cd2f1e3e4806b095e2f1c2e6863913e609e403f83a3020a045440b4bc780d6163431f86391d2a37045e38c3313da38bc4f44c339bee2aae5558a88978f2f1c61988e49bef14e47e68d291bee25ec0708b8e9b83397c4bb8dc1101d3a560888f9d02f1397e4f28a8911c1365e21c84af07161f2401685910232312e1d182790c3b18744e28a8b8c9e280a30ec6450c722b0a257c7c9005a16042c383bf094a12bc62584030c3a1fb64f587e78c8a26f230ec61d1d2a239a30ec6e510ae20543228a8a895f04443f34439805a10e425785c70b9a263c0a58587094a15ea257c439005a26543e484af0296050c0a381731b2e21e42a285910c7e18e44cb8993177a01fc756881a895f10e4499802d132a12bc4698c591b2e263c2d580fd0a721fb42a687e1150e18746ef44af887200b44ca84af1b2f26342c688fe895f10e401689950f92151462c859100d618fc31c8997132601fc25782a116a912be43c85051036040c2574c59805a26542c388ff8c8a261a282c05f021e12be10a81790416029221cc439005a23fc095814b1fea316224dc49b138a27d447381fb0d9220ec422828b102a15bc25785ea89373fc4364883b108e21141458a87146220547e08e5f1fd215ac2b7853f0a0a126c37286e11d5e07ec1ef84150d022cd42f584e11b2d397e4df88e103f60f7c1758df3087a104c7d24c5998b217347c74c5998b21b2441d828b150e1b94205896f1cbe25da47fc43911fe161c7fac58d13ca1b2441d8a871a5225d25ccc41301722e6455248ff91fe17342e3802d094a15ec7c7c9f50c8a26fa7bfc02307a20dec205883b108e1e5c51883c91e363e3c21d48ff805a316421c802d11fe3dfc364884714623fac7d7840b19bd3e9627082091116238439385a50dc21a043ea4f7f8b0224fc46f81fb0d92211c5188f1b12e923fe01684a508721f247bf85910226170c10a8ff11f4a1b2406f883b03222a1c47f8f4e9fe3191449c4fa582260854364883b108e2a1c5188fa502f207941058f1b1e9e3b4c4bb4fa58092017c5848838842b019410a81789eff16045848fa50fcd37065438d649967082c7bf4439996637042c3812b08713f966c88c9b99361b2221cc6c91076211c3cb828b146229ac7e08fcf1fca141c2e6894112ee102c1bd83d10871) (ReplayFast.packedGroup 6 0x2a6c2d58b8d11cd1eae3228b1c8ebf18e44fa40e784f20e8c08a80e70bab0a7474844af884a0d841698b5904ee09e4405863910011096082814302fd0d865de836f028e2c2c74240e78f5a17544054071961605f201ec20b005a10944a1803d178a22445dc8071054a26444238a3101ce3d7c3878ece81cf0a9444887ab095e051c3f78f7b17e60d844ff84031c162492038c2a51122017c03283c10286051c41480a500e22fca01ec425128600f447189fd1322224444789a713a2082c159802d178a20ec4238a8714d6039c4f3875f094e19144e087c50286051c44289ff1aba25e23e2c06b155605fa3afc14b1d2a2c240838e1a81cf2f1441e8a2d108e29ac518883b150e0f7c07380fd17ae0e64359837d1d5e153c0138c8510a21d7c7ed8b35087a34cc31c834504c500f6016820b084a27f44a1899111221f1478287e1007a27ea3f0c99100d61eac0a38bc5108e29ac44887e101c21fbc1cc829d06c23e423f0c99100d62f144238a31095f12bc0c147c5884a2bc23d5c17f030203840f28d3d12f1126e56c811708d51096105802d093621e449987ab054a2ee44c785cd1d9e01ac3e288d3084a26346a781430fc11f1643c87c51a761f860a38d191ef62dfa3d5c20b005a26543d584a7166d10962d584250fc21f9414588131b2238fc2f44d4f80d62c240bf8ad9022e206a59bc645130e21e4769863913251f1669d8b0902fe043c40d47ab805a309459b87c50949126e3d5849a9a330a946a78b408f5700b41058e0f17721eac76e4cdf80e202924e7c9cf1c791eae10587ab178929de2e68539054a29dc3164bb9854a052c6128c1d17722c247b8846a966f3a540818d18910b01ac5de8bb711091ede035848309891e6e50184c500fe121c405449b89362cdc24d8cdf0f3618e444b89af13b2239c3db8c6d02bd22165ac8b1a8f37082c66f814b005a1e6c03588850301337e105879b00d6126c0168d3b1a322d4459b806b1a762f1441d828b150e34e42e68d2912ea36440958b0902fe043c4b6479b893600b42528c250f351f260168b508f372cdc5e2883b150e34e46948cde8937082c707802d0f36126c3e284a71da6251450189d5112626ac47287c913e53b4e035807f098e13142438b1b028606040638b0a8f8b00b4035814b03021f1460b449b805a12946128edd0b9a126c5b0812b10760efc5438ed29dbb34e44a04e3d98da25da3cdc20b1c1e00b43cd806b1a7600f44a289d5112626ac68c89f316c231b44bd4d1982963a546128b09021e11aa01ec06b1a7601fc58d8d19021e129c740803c9c1f027c05084311e6134ee0a1810302fd34e64e7888b134625dc6368bc49a333a54612810f02063c7a5c1c64513851e6e01684a5184a3e3c5b0883b1f8e337a39bc615001e1242153c67719d9082e105890513220a9c39b8bc4854f082c5e289431322241444789a713a2056c76f420b854e00b43cd88f5132a082c5a7898f17062634651c11917fb32942af4b838a722e3446985ab17fa1f842a5865108da195c4c98b830c1d2ff62e6828b150e15ac0958faa969f052c74a85771d062b4e0828a49822a11aa105c79b11ea00b4499820b0d92211c535896917c624541bd8b511ebe0e44124825915a5082e3cd893311ea0a9c4c686c9108e29ac10588d301fa2922105c933131a1b244238a6b12d22f8c48a883b150e211440a828b132a082c4c785cd0a7215a469c8dde84170ffc016814b0aea171c372820b0806043c0818e3d1035082e0168f2d0296065c43b898902b63f9c37285a1080638f440d8087037606e41058194927b28c45358edc8f370a9c0168b4f01c21e6c4848ca3020a044408a811917fa2324480893d1205328e3cd8b8791de218c47b88fd1a762f123cdcb4f054e00b43cd81050222045408c8bc51076211c1458a8714622e1c5fe8f091a321734694812b174e25d25fec14b0aee3a0c2354b8791ce3f144be479b978a1e6c5a780e1054e056c41d8847150e28c45358ca318d22e1c4b8887312d6044c76e8fea8f6f2d844fa479b969e0a9c016814b0f36044c08b81070aee11ac2ba85c717fa35245da87b71f5d35264238e0f14623eba5fec40308163c444be479b82962d3c07082a7005a2f1441d88470f2e2a1c5188a6b13b63524087810317fa3d4c71e84030f353d4e7bc8946969f00b45a78f531d2a240c2e68b8d11e6232420581fb1cb616842d5855f12013d4e3648b4f11de218c47b88fd1a7723cc636c84714d631b25d4c65b16c226fc3288f52969f1b24016883b108e2a1c5188b4f1d2a2e347e183a0969f211c5358a31169e065c0fd8e5f1f5e110c6f98db708160d244b8887312d624c47308702969f383c41d8a871752328c153802d02b62d3c5c34ca3926234a44a04b8790760a2c4ed8fcf1f82211c5188a87074e34ec6f98db71ed6328c2058d7d170d328e7e78971194625dc3918ba70e663f527b5c34904062cd269dc84713b63de41e88ca312ee14e469d883a975300b45a88ba89c1f211c53588cd11a2235442f88db18db31a47bf8bae97532ea44edc9db127d2ea641d814b150e00b45d4893108161e6a5d4c84714d628c441d87971a9200b40a58a8718da3dac1ff85750b8e2ea42ee86e50416102c70781b49ed7244c433891d122e3daa7bcc897135e27644be8f6b88162e1a7a9cf5313e5)) (q (ReplayFast.packedGroup 6 0x15e60168ef3178a211c51889b91299035606a8feb01aa23242bc865111c915e606a88c90c8e239c0168b211895035606a8579159615e444280d50e162ec42e6865113e51c2e5e288471462104441d8a8707fa04446a785cd074a09fc49187d112ed15e644280d50af21b2441d841101761c2c4838bb10b8e18e448483770f352286101834508811e6e32788fa8e171b2441d879707fa04443cd81110822051406f870b114223ca57dcafb007613126a7c4110dc933267f98cc91e1d34567858b9a86ef2a1c51f837699932c843f6c65b137915e65e2883b150e28fc06a8885082202ec3f68f4d198a171c664837789420ddc2bc4cc98c8e31721bbc12b06ed31763288a02970f09f440548ff84fa20023f6c3fd005a2f144238a310c8e044420888ff164225f43e887ec91ff0ff45e28847146204442088c370cb623fa59bc26f0502202a4edc4110d9220ec5438b7513c9221606a888508222cda442cb8701aa104405d86c91076211c3238a3f150e276c4428f5317df12845f783779ad60dda442c0d51e9a1044364883b147e191c62e89eb110a24fa62ec6c90c8e211c0168c5d16423d4a62ec6c90c8e196c41d8a3f082224e444289c481ab00b45e2883b150e03543decd291299035601688cf1de603520f4c0b30bd90356016895d11e202ec0f480d50f7a258c2508cc916e12c862508d151bb22caa3dec02d178a211c51887bd0c72258206ac02d01a91ef61fe8111186e24443e8894c83d300b459040bb817616340f48bb9120907a605d858d0f7a02ec2c0802d03d223c4565ca4912051f861ef8c5c83d300b43f080bb83d22644482802d12be104405d88e3111e269c4e886c9108e28c449e89431122249457c888894ef0d240fb844091230d0c1f0843a83d302ec44888f5005a253c54d802d131a1b244228815107a28b441d8a87147e234c2d5894f130626247ef8587131e173429c8acb0bd22e942a6802503f207a453b4891817600b444888c911e210445e28847146226e44794c9781fa28ca5eac1ef192d224605d8bd5149202ec5ea8411112227944708bc50b5607ec41d8847108a195c5438a31102a27dc22085ed06760d0c2898923197b19bc65686a49123161c5ea84110d9220ec423883d108a28fc5188a2d102a32f40fd82090cae11041a4833f19be196c4cd89bd0b562a242f685d10e4e1c7c3ee852109c603ec07482911121337e021804506ed32f62c38c4a98eb04545a388089897196c46c4bd5805a256c4678bc5108a205454485cd12ba161c06a4bb98cb627023f0c5810b1a035452487e097273d242b147e18cb626fa01ac0350925035632d895481771f844c8802d12be24143648847146220ec3cb8411111e27440cb815b01aa02ec4a140d5832e044406a83a096ff056c4c8888f0d92211c41d89d114621e5c7f74b4f9c662f523f0cb8d0fc22e1c47a47e1805a2d3c4a78a9b0fc12d3e0168ef30fc32e343f086c910762a1c7ef858716ea263a3f0c7e10b0e2cda383c70709392cde4e68edc910b20ec54388848fc31f840168bc5107628fc5438b210cb6221449c4001908a2054000488597262c423f0cca10b0e27343f089f480033b040e6871f0e062214398800102792c864978b1d90de25444ab8bc515e331b44a64ad997262a7206ac3cf01aa36aa555c0b519792a6e20d896894ef0ebc1d88137052129262e68cc4939b3bf45e248ff92de1f4448d48a1830a2732448cde5075d221641e8a2d1abe20ec51f86f91bca14f41d880cf0a991fbe1e989748fdb30dc49447e19942161c32389028f370e94140826f0fe91c2e1e78c3711da10261e988f280e3017c70e403d9c3a00ec2b0402d807a00b4038840901ce252c4cc8a0111421e6c47581fb07be1f841528bb913f22d844238a310e151f8601e8999005a01c420480e712961e6c47583df140207ec3f0806b0fda27e42538b61166a211c19d8a6b0fde0384083811707321fe41248b208fdf01ac0c18e81045a031c26347ed80d6126e0a587791d2a2c2424d47e19b82282a3e4c023046a0402204c071007a00b448684090232196c32889c91dca281a204c03d129600f4486899908121e6c4754409940227844db889f03f60f7c3648b351ed6211c19f8a3114d610f47308703081226023e2cc7504611e6e3e48071807a01c44f7420b84ba0e62038c40f007b00b4105803d00e2039e3d5842506c101c60388991041600f4016898d01ce2d3c53b898e81cf01c4105899501ce01ac47f4071807a082c016879b009201943d58071054a2d5c75e8cde8f5701ac02f8119074609e470e407184161e6c032803d005a1eac082814300e11eae016820b0f3601ac2528c25007a1eac3e285d313f91f16035806500be01243e287ed16ae100c3f0880b161204ac53a47e18a7217347dd864515122e3446c47c580be205c584816b18951eae035805f04f224623cdc03d041600b4212836101ce29e45a0826704ee11aa3afc9fb0c9227fa1b0c11902fe0e8c774804b04ce11a42b0418f884a131457d8aaf00fe121c026846881cf039c016820b007a1094707818f094e3b4c1b08a148a371e6c257c649141110e631f89ec86c33b4c1b08afb04ee0b4a0c7c14b1d2a30945848a4881cf063c016820b094a3094707803d084a12bc07384390ebe17343d589eb138a282429c84710a36) (ReplayFast.packedGroup 6 0xa2c5168815174e15342f4812b1ca107362c38987084e161c13c8b8f020a04545e9881a804b00940d38411000e02ec5e2884714620e145248941039a09c41fd8b470f8e0e721c2c02501762cb42c380071272009405d8a8d14fd00960d38007017600942088bc5108e28c45248941124607345d888e0839b0ff40888b6d178e0e72012c1a7000e161c000c567082202ec0ad8bc5108e28c40008385039a1d840128afd073e09dc1d0810510122ec43f84761978a20f4516883b147e10445cd83b10c6a0f3c51c81fb11a118d677486b315fa0e8407081050a9a16ac4044385971a0e0e53f893880032f1441e8a2d108e28c441d8a3f0ace104405d815b000207341c28abd004b0f3c51c838300490e1613c8b9b07621acc1d180e10a9a16ac46841cd921e2ec446640018ace104405d815b0c6a000401281cd079e28e41c1c5e519890736308839f1a5500962088bc510762a1c3a58a3f19be211440a883d145a357c0e687610e9a0ebc3598383070a152c2a6802501291d864228815108e28c41018ec108820d1448d474d8e961d842a6874d15111d863a580cf027a1d36399872306461b8a000c60308222f1441d8a870e9628fc66f884714621e5c2b3815b04f22b0c713890f07020f4c60783c7198a28e419e82d90bca000231acbc5107628fc05d8b9b1c4e2dfc4984007800e2634443899f13962f14080cc6d12e9001e08081a7000e1b2441d828b0e9a18d44c7474d8176161c23889868dff03ac6e240958dfe1be4399813d012a024c74b4471951a109e3278992800f001c0d38263949234e2003c587034e104408080bb178a20ec51f8a8719be2a343a5874d04c6001c4cd8c6d12dd001e5e2883b147e22cc41e8a2d05d20acc3b0800701d614f42a78471084d1d8632789aa84c7097c2134007846a10445e2883b147e337c003864f0ec2098a3a6cbc5108e29ac7328baf0dad1d2e28485070dcd04060d3837902b61d2c4c68887133e248420883dd178a2f5c41d8847147e28c45358ded17623994067825104b604023a5c1a701761d2c3a68aef131e1b2441d828b0c6b3f4c54d85cd150e28fc58886e70c6a18944ca4aef95360fae364883b147e0de442485670d92211c535883b150e21dc4c1815b17022f5c1c880ff01d6094437f873307d604f23a6c3dd178a104441d8847147e28c453588b3087639941468f688e972454349c91d10ce245c5e28c6d1225069e016894f12b602ec6288b1d125e069c5968910834f3bcc6ea81fb0b56253472d85cd12ba17442e383d50d2625840d3843f0f6a20542f6864f0c72144c4aa8aef12c5069e65b8c2b0b5607ec4ab895110de0cf41a383450e3a1f64774881d074608cc07081a70e9a1d2c3f2881115aa2fec2f684750a411a4e7798dd503f625341ea8279189610fc3d787b5150e205437185ed0d2630da58ec02d1639314601680bb18a2244458e8b2d125d3146016894f01762c744978dd503f616ac7798e5b0b9a25742c3895518a23246327896098a337541f081fb04f2314421f87b5102a30bc61b4c5184f2312e1a38c379656259251cca39178930ae133827710392ec60fd8ba987c210f25bfc3fd073d2c7658e894e969f2144128839095530fec5a4839d14fa30aa3a2c731027910de4718da716da30ac1ce40bb817610dc4a1874511111ef66488cc48e8b180c15a89250e8a0fec52886730c2a2f443798aa8886f02ec4e889a7111e24144c88bc516fe211c49e88e2856b24146d184371321035651f8a871e16212205dc0d5056a02ec3de8ca312651ef606a8b4f056a02ec016894f06f22ff4389c0e11ebe2f5a15ac2b501aa02ec38984110f7a240c5a888c9109e23ca5c3c5030d0e1f3441685190e4d1ef63898411056a035405d8ba91076211c5438a3116a23fac4dc8c508e270ad4016895d16c220ec54387bc856b035415a80bb0e2623bc08c8ed50abd1c4e01680d5056a02ec32387131e9a19445018b3b0942052468f47138c8e196c3898947164224e2389c1191e92158215ac2b50e2610445a7848f1fd52d3e05d8b5101a91c4e01687129097170c5c9471390de25444ab895d15e22d8215ac0d5005a02ec5a882b511e22324208848f83f61f8215ac02d169e104424781fb07be1c4c21e87b1144a0ad4732448f805a035405d8b51169e0de42478f671095123e05d80d5091e00b45a88b4f06f210441c58b8703f60f7c21e87af0f6228fc5128ded072604ac0708ee2970f10446a48bb4969f191c32d896312aa194459089608c6b28fc1458a870c692d0e67286e2959735442204a898a7214f409e49db81d633ca442c3ff16851e6e5a38b8715911df61fe83ff121d18d65888fd30c6a1b9a1bbcb4f1115035605d802d01aa253c47a8a9b005a1b2441d8a87129e1b942e385cd131e191c1bb45798ca2264a1bbc99506ee3f7a06ac02d01aa07ec2bc88fd10c623c448084110b561b2441d8847108a2a1c5188815088210f454485ed07c217442fe870b8172025c71b877d06a115e606a8579005a1c2c66489da8e1702ec06a857908222f1441d8845102a2a242e385cd0c8e1c2c3288a031e9a0ddc4f9470b81aa15e420881fb178a211c518843d079e20f4516870b0f3630dc13f80e115aa11b4681479b81aa15e45e281fb0822211c51889b91bee244a385c0d50af210440cb8d491789))) (q (q (ReplayFast.packedGroup 6 0x280209cc001034627bc7b2802d12ce266462b8a0116a20de44f089b7113e16043648bd713f220ec4238a3f051628c453588490272399409b80230175068e000840e817710ec21e8b11016a0c5c0d1409594e2281a003cc67000300b4000895f017602544a1897907022da44c8800702322aa449b8411059a1eac0c1817f03ca04ac52042cd92f210442c0858d0946270432289fd0d9220ec51f8a871ad62a7204ac02d0002257c4c88007017602542c6806b12f20f441b089fb0c9218e44ff89fd076e238c1f5837706c60b344148f5b14c90b36132829f05990fae2c68e18876f16345a8437793f60e2c208888f13a20acc492825d1cca1dfc3c18a3f0f6622cc21d843d051a0cec18b834503ce0b3438182890eca08cc14d436180d6163424184c915ae183c6b1827b04d213cc41480c71eb6041c759817a812b000400380bb1382193c32a89fb13fe2f243338d63177e122400b8828800f00044f38991005a257c20880bb000e250c4bc809500d62da447183d50d9220ec4238a3f14622a7421d828d1cc502564af897907021044364883b107a28fc5438095153a1b8c2b38539051a19e425187590c4618bc4fe42eb887a070430b4263820a0e8a0d3cae11051066e3bf87830f2e1ecc0df8616812b257c3648847146220ec5438797147e104444789d102b60e0454e8b9b0dc61d541918b8d11c60f5421e83c91fb606243a24007800226444f3802d12be1b2441d8a3f0822223c4e8815b06f221244598f050d92211c518843b087a2f5c18b80b5038203f43a940018176000404a80070f8e0f3c08c802d129e139c1fd8969122a106c1c08bfd10ee260c4c485810b1a263c4c385cd16ea216442b879d102a2ddc1e382eb030e062c16b82db142e2a940cd8514812b001c4998007005a02544c7894f15363aea04ac02d000e253c000858116a20de43898007000216045fe400784c6000405d809506c200b40038377076e069c7f5841103f628e21b0c3eb08e232dc3d5836088e3075c2ee43eb82321eac0c143b78232375477981fb076e25742e68ae31cb50ede08c855f0b4237540fd8ef31cb6171c65b8c2b12b1098e0168001000e02541bb892f08220edc46681fb04c610f44a087af147e2a1c1f5893917de251c31c8945090634ac30743eb8c9e19544a289491ac6122467743b7800202545a84377879e311c5a88e5f11990b660cb8e5e834f044c5c54095800202ec00385810b1a00b404a8a49034d098e2088e010879069e4a089bf0c9e19544f98e2f13ed0256497895d12aa17346ea894d03f634a442b88151c7625947178c90800f069c04a8007000200b45a8837908221b245eb883b108e28fc5438a3114d622cc6f68d590e9637cc548843d0876399406788d504060c5c11a80231469069e04a800116a23d7a04ac15b000215140038581012a10441bc83770d922f5c41d8847147e3f445188a6b116637b45488e65019e1f2204ac3d1149225da03dc71f0e06399c07c4007805a255c4a8886f15e21b22000c0bb034e00044c68411000e07341fe88df12ea00966d189b8800f272c4cf8887127e04043644001800e069c05d8001004a24cc3e384e70b5625a420d807b0b9a29d45ba8e5b025612ac0f28cab130d01ee3e389690702106c1fd891509ce16ac1e7898f012a098c4c3806b05b20a3403d83b7025606040bf81e501c2267203dc263130e16ac43b898313121e343c8878f0f3221545bb83c71af21b8c0c582d705b619e41f589930c9218e43e68b8700f611d433284ec87d709e46708d051656265a16cc06b155e0b3c4c98afb0c72330a131c64f0caa264c7178996812b0e0420d83cf10ee260c4c4815b147e1e5c5438d4b16ee0f1c6bc86e303120b5c16c82db012a204451682631b7a04f439786f90fae03ec23b8ad484c719e4146861f0c5a265204ac1891af2263c20d85ab10ee260c4c4815b012a36f409e872f0e661f5c391851917b1025637186790dca21e443b898313120acc1468095130e01ac31989951a0a265c16882cf177a0e6c74040958b56341c2f681f9012e1d9c322829a804b00040d3800715361b2441d8a8716ea1b2441d8a3f109204ac58880bb02b6263c131891507d62454364883d145a211c535883b150e0de443b898313122a344c98025012a03ac29e86ff1b722c7a1f5c29508e2265459d898684c70fac4c74001800e069c13180bb0c6a0fec1fe83cf0716104451c876103ca07ec09581811fd601ac000463582b62f1441e8a2d0c6a1d342d58ae115fa2e3476388088e9b10445e2883b150e28fc66f8845102a20f45168847146229243a6463596e618d2131c1a7000e098c52487bd070224c23dec941178a20ec51f84110f7a0ec23a6c3850e161d3250cc5a50dc51d361d7874d07611c2e2e88fb48b4b11042f6831b0e15098e0d385a504c5213e2d486e70e9634343e68bd5159516960d38bc51076104400380d4870b080c22080b90bd9009607f8dee800f069c05d8007004a2634443899f127e10440e683cf07fa0fec46f8975124207ec1c0884f137227943d787b50b0e28fc3cb8a87102a26f454e83c70dca1b8c2d2832305b6187c32a87cd1a0e28620e6cafd15c220bc619891e804b001c05d802512661f1c27385ab039a16444c7806b0b9a0e1436447c795fa2b844f1881a870b14e441d883d108a) (ReplayFast.packedGroup 6 0x8042208349067e166410485430d1e1c2c2f6871d0fb2196c29084cb099a191c5c386048c0f19e4302cccb0dc5168e4d586390d0d15465418bc48a8701045f286c88a773ac4371401d882a10441008bc5108e28c47108845102a20f451687110bd217b477f86550b9a147c6998731027e05940b0801d14b90406220834f02010e3656a81670042145a1b0c055128609345e2883b150e0d8447782010a862d9c4778939128628e429d89450c72251c4e6838d1281150e5b38943040228e453f853b951a3eda1b0c24d00aa250c10086c9108e28c438884f3119a14541b080e102ce2d9c4a186c9108e28c415f8a6e8a2b0f3c70f877c89e71b244228815107a28b442387111462080449d886b01e216ac6cc85530e1617b47df84df0f7e1944302438d995a33721b0c055119a250c12682010d92211c518800106c216846ba838d05660cec1a1890f0cde33bc5a580890372291c0e8809d045d0d86364884714620acc100836117e20e365b3844086c32d9c4228815040217b42898847146220ec5438a6f06760d0c65e890e84a719b436e424d800209344628055115222fc1b0838d05ce229424784f30b56094c45144f381c21b2441e8a2d10762a1c51f854d09921acc29c88c10dc622f432786390cf222d44618633051a0a941d788aa871b00041738001117e22a41c6848f879e0ff47548a38871b0e84454436180020b9c1b082b3000222fc36488471462093402a88a9071a123c2d588a300e638144608653116a18e446189cd117a12845a68dd9073d123e364883d145a231424784c981c23c842a943618002015445482e700020d84247c65111810d8600086c9108e28c41b0838d879e0fec21d8343114d0d86364884714620e9413f88a70e4222b2126c05504990c461fe825395fa01ca126c68f000222fc454885b11621bcc364883b108e2a1c51882e7049a094c2d085a90b461b743a180bb0cee228445342e7881622b2129c6c9108a205441e8a2d108e28c441d8a871152216c4588385049a094c6a6854d0aa614e43718d05017622f433c88c308de337445a425381c2094c12bc6491181094e32b88a9114a09e402b424d879e0fec049ce8d0875015e1d288a880ab015c02a8001012626444c688af01ee21dc4c189890d92211c41e884514d61c44516881512d2106c20e841f1b120f3c1eb8915049a23d4546899304a6097c18886f90e5e1c7c0ff816706c20582126c8af131a264407b887713062624126825719f20b9c38f8eff0df10c9e6c5816080af024c4c68001115e03dc364884714d613ca02ac0930002263445786c9108e29ac02b80931322263400084c900aa0c9c2d588af01ee1b2441e8a2d1a9a211c388883b150e1e5c4cb824910ee260c1e7838d05ce23d44b483d71af21b9448a8adf0bca19bc546830d02ce264c16a801f04a60c4421783cc85cf26444c685ab11a61684124838b04aa14541738914864f0004457899101ee1b2441e8a2d108a2054423871110762a1c3cb8997049221dc4c18c4f0a9a154c77f83cf071a11b401386e50ba20c9c47a851703ea25a41eb891515be19bc546830d13260b5412983cd0dfa1d1c24745178aa617b40b380b309c612c4290805b0e321f72193c2591ac6264a188c3890c0e1bfa173c87919da02241888bed064e0b9c00a800d024e06ec39681b880ab024c000898d115e1b244238a6b00aa015e6c4896880ab024c4c8898d000222bc26486c900aa16a42d080f7107a28b46a688470e2220ec5438a3f0d1e1bcc1e786dd0a2a23d45ba8d05131e265402b828d054a2c444a745158ca209544c986731229015607b883d145a35344228815108e1c4441d8a8710ee260c4c48cb5131e1b943718d050b8e174433f867b132a2e1c2f681ff0aa201544c3816302562e52264c093000222bc4c884c91319015e43b89831a0a1b9437180bb132a179433c863302ce015c4c344f3872a13b61bd896881771b8c05d86e4899303dc43b89830d921ab441d8847107a2a1c5358711145a0e5458f86b306fa0dfc5d28b75183617442f28c5302c200845d644ad8a861bea255c6830f9d014e0298166891f14ec29e818c80ab007c07b854d0aa614ec371867f19ca01542378a5c88e31ddc1a843b78b52145c2f6410188822d0c2e88d50817717446724055803e03dc12c805500b2093439540938002024c45f89e70d92211c5358d7f12f1024e00086c9108e20f43888a2d0176033c7dc83b70126272c08043778162007c72740938b5211c43648845102a20f451688470e2229ac518883b051608046298a4d19d61fac6118b3508220aec049837688e31b2400088b707d731b445643b780021b2441e8a2d019e211c38880bb108a20546b38c6d12ea0004364883d145a033c42387110176211440a8d6718da3ee43c480f711590dde359837d06fe306c01086f9190a1cbc3dd847b096212b42f58fd31a69024e359837d06fe3c0c60d84790df21c5c397805b01260d866b68e688273172c37240cf88ca11844cf8c1b116102ee02188871846216a016c1111d25001e0118849019e02ea000c0010272252c01689671332280400381a307fa23ac4c08405062f2bcc4dc42cd82322e3a0d1cafd15c23a9c48f87f8800f000409c894b121a001c08c865b139216347728c3e827300b40008967133204e44758c57091e)) (q (ReplayFast.packedGroup 6 0x2a7216fcc2d003904fe00e84350002102c12482df115a23cc10086c9165a211c1d1839f122628c43a780e1079e0ff4221813f05e22cba16fc40b049222b410086c9108e0e7c5648a31079e387c489401d886a151400e42bf80863bc2029c0f500a50ade0a78574856b396c283883b108e21145438a31102a168a126c7df0ecd08fe66384fd0f020cc4523401d803a0d841268bc5108e28c411f83fd056a238a11fc01d049a2f144238a31047e0ad66a38978847f00741b0823f056a2bf46d383a0847f00741b08925168e10da02cc27704ce006a00ec36100b2093402a801c8173165c799401d879e0ff409f85ab01e2080400e80b908063bcc36488470e220c9a05cc5ab01e2080405c401d8402150c00e8a38827f0804468840b147102e65d8813f0f6a205410080bb017107a608481e884571d2c2fe41e98236006a09fc7b30f6a1cf440a81e902cd02e62f685990f5e1ec43d98a87145a1cf405c40bb8ba2396a05cc0410e96059c2a984e308c202ea02cc22b049a0d8402c813f0b56102c05c834311a2372c479413f80b2093411582010a86102c09f8345056d04fe10086c9108a20542f485cd0bda082441e8a2d1dfe211c3888413082a10446998731027e30840b280f501720d0c2598a5c8173080415f405986c208ac20580590b4226b4379868f0b56093410085430826105402a86c9108e21143888815041202e411f82df0162059c0708913074a09c447942ed896a191424f42df849a080411582bf88160ade36b8b34847f1c8c23887a507d22cd205cc22b081602e436b8f6a81730934100805500b216ac115840b0a86105420986c9108a205410487230f4a0fa459a88470e2202e415f816681730934100805500b216ac115840b0a86105420986c9108a205410487230f4a0fa459a834b1a661cc442387110822039405c85eb0b9a04fc15f816481731b24422881504121c9c3ee85a90cb6148202cc24d0402150c1158055003b105420882010d92211c41e88450e2228b440a8eff041217a42f685cd003a03c40b08167027e02cc7e5401d84021b2442288150bd217342f6883d145a3bfc4238711082a102c208801d016602e40b28b35027e0fa43d0872e803b08043648845102a17a42e685ed041220f45168eff1abe211c38888430826105420584111a661c8c04b871f0e621e943b8813f07d230840b28b351cb200742388059056e133426f82df0a961acc3588724803b195c00e40598e4e1f7423880590a4102ee25880bb09a108ae176824d040228e436485431076211c4228a8714622054220822b047e0d241f0834711d108fe2cc85ab0b52235408088e88457093410086c9108a20542cc88471462110441d8a870e9620f441087110a8628e4176836104560f84179833d068a0d0c46a88c9047e38bc47286390aa217fc37285d10c9e15222a8c5a919f6213a11fc8c90d1e1b2441d8a87108a20544238a31047e193c71788e48457093410086c9108e28c441d8a870e22150c00082ed04560d841a485a10ae62d2a176c24d05da1bcc1008a390d92150c41d8847107a21145438a311042205422085990bc616842d486dd0b4a198c67b86570202119c48b88f7151a15422f1c2010d92211c518844114720d242d2c34708130f4c4bf43498d92211440a82010bda1c2c4238a31070a1664220883b150e1d2c37186970b4a0c6c32d86c910762a1c3a5883d145a357c26884cd0c8e2e1a176c36106920bb471785a9049a08042a182b314721b2441d8847107a2a1c518871110421d2c22084090ae622841e982f3067a1b942e886e30c1a178c67d460d8cbe25ec2a4c60d0a9211e452e81668ae70804220874b0a860acc34786e50dc6174418d84711756293c0b34409849a080451c836106920bb471782b30d1e0004254859708120f4c2b945e388ce15422b9c64f12f51546230860d1355102610086c9108e28c4220883b150e1d2c422875d0e22150c3728b750dc6171c2e885e3063611c45d5816702ca152409584b50c9e12642b989f285db332c1268349081215446d182010a860acc347823f870a08042208a4d0bd217342f6870b0b321d2c364883b108e20f43888a2d1dfe357c26884cd09be138c2a580f50d661ac4371831b0b4a1c0c5c38a5d05da1cc437e8165047e0a5409f44098aa209341008543069217b42898ec10e161d2c159868f14721b244238a310c9e110419d85fd07a61b8c33c897b0cce1a921a4c24d04020d841a48a390d9220ec4238a8714621c44220862311f62dc42e385d10b9a240c20488a1175618d40b28907025618e452c440990c623f434784090bfb17f42384623849a08041a486c9108e28c4388883b150e28e434780010952165c5b885c70ba2173448184090882218c47e86e3063615d4238812b175605922d1c70b14310d261a485518aa2204a1a4cda30691134629087db0fb21f5c6d7871c8693093410082090a86065c1b08055149a11041a1833f0692188c2d4865b0c66174439187a507d218d466582010a861a3c37182010412174404b882b0ca613442d146538d92211c388883b0f2e20f437182010412174439187490e061cc438f85cd0b3233ec7d0865f071206346748381070e04fc72c81608c6b18d44da8a51181518d6528891a8c67082434785eb0a421f6c3ec87a10e3a0fa46658d788c47) (q (ReplayFast.packedGroup 6 0xf545438a310bc911de23b8552878b2a1c51f81c9038e2e941d84245878a243a049caf30125043e3248a8d12f5024e31a824501260f44329883b150e043c682853b12f9024e3478635048a382c049810f086a10ec19d86328d0731a466a83c88ccb1d2c42f834a876b1d2c433834a848b024c0878245076a19947db83c58c920f121dac10f048a024c00e85e10d1e18d421d833b068e0ed442a8a83176a2e343418a8d121d0ed621d834706821d2c1da8b2d10d60d2e26486e4821f2bcc1228093003a17843478635086a0d2c39b83cf1ebe2d741e882190b7a37e40878089037606dc0818ef48e6f10ec21e8d31069e0d0447e886311e61d4c264837b0dca1a5e66b81be869709140498635069610ec332865716dd19961e78b8d0d2e24da1a5c68f06962fc45c688c8848b2bcc04982450d1e0d2431a843508760cec1a386338c7e19543418a8d0cc90ed621a89131aba3924494424581260d2431a8e53048a1dfc54386950dc50d260cb83cf07aa24dc31982d8848b1a3c1a5834711e623b41228ef917e109161fd83491591024e00e85e10c6a151404988a30b7a1b2445688b710b620ec4238a87146235cc37283b509920f441e98244899310f421d80b509910ed64528b4b06960ed2049c8ad0c6a0f54049830a800f0e3c00345d584d217520c7c06b031d1cce36687e089571bb477642d9886a0b6206ac6cd01a9118623084aa8a1314245c3418f81ce063a2ccc6cd0b311cbe3668c708a8f1bac2a344e38dd6138a395c6cd10f91c963668bd68a0b002428247198d823f4a30ec61d19411c5e36389de808f011c6804713843e3772385c6cd10911c063668b1085e7044417946ff8b6e3d6a358c3f115f900d627c80348d2f2e341d08ae118e91a0e50a8c7f1eb1199619d8e9b18fe246a1e2ca8d1289024e32488c10d92211c5468a3101250c2e32b88a4848b22a459688a6821f0ffc5c684351bf202240db81bb17ce040c08783c5032a3d8c04d8241048a0c2a331c0eb06ff0dfc1c946358822102c31a894c8ca72d8431f8977135225f231ac40b080618d461d863f12f918d6205865711e518ce5a38ac915c23902255c0f909560e4a2f1c6e51b0a178a2ccc1f30fc1009e07b86c9107a28b44238a6b14622f5c3f586b30b32009c2a7462383e603c40b0448f9076211c51f8a3114d637b421e8a33091e39922ccc37d0b31183660e892283fb07f41a784408bff07f459a45e58dc61a5421d45e38dc61b9433f82fa8b4b102c4bf44759076211c5438a3108ea1b92080c1eb0201168e1bc8cea8b33214472782f71aad152e1fd854a849b093414d45758b7a14422b9c017101515463388c0a8a9719cc13f84f30e6d152636e866d0a85151e48d84f30a87005c0078f3a8a3713cc7be4515879e24dc283c8dd09e716ec5ff44e387f619bc115c22b0db913462de83ff0db913260e2875285ef07ac17b449f9462127a25ac3c7096708f414d44ab804e214224fca6b1b5a33ac68587ea891f070400344759b6e10f40e28fd6887f10543a94437977a0fa4212c2a1059505360a68c5887d32ef474580a4870b163c0358ac502fe052c25343618daa2d8a09fc06b0b1e0b4c1678bbd1d02045409f434995c2015a19bc06b0b1e14b456286eb1dde129c1988277092e385a198c06b0b1e0b3c1698329177a298c0a48180864f01940c1431183020a8453142f38206391a177c01d056a2714253858f00d61094562851a856b16140a58e95056a2c2456942df8c32007425382bb0b1e01ac5628a14857718e44e1426187c207dc13042b58b0a3092130c345087d093e08a8808805b09c40164239854a3af41de8e0f0dd63dec5de8eb508620274037852d1c1e0ef475e8bbd014a0cdc354422b8b761d0a09fc87105460a7c5318eeb103900e64648277101100ae01580391bcd015e02b827104ce09dc3f8405791da09f413587f4803b007402b84350a8a01544a18001117e0ff45d983fb124a2bcc4718d25175104060fe871e81cb144422040bb947e2a1c56c4057803a10d42a2805505be250a00ec4350a8a0154000801d00ae22a44358935027e02ec3648847146220ec100822b0202039407a82b504c2151c11c823b0df504fe21a80010a8a015402b88a90d92211c5188201003a092415984f3119a145405d844104560cec5f8890f0cde2fb467740bb886a151402a8b6700af04fc02b8201049e02ec380801c8177007409f8057017608042a180e102031b24423883d146228b41158cfd020108ae1008a4d05de1102080c201108a20542cc884714621104388883b150e059c5d582b50b52040437285d1045502ee02b8201027e02ec127c3cf147102ee00e813f00ae09241d280e11b46080453782bb00e7059c39f88451789015e09f801d049210d42a280550002123c02b8435000204fc03988a501760c4445140bb886a000436488471462216c0fd85ab17620ad2039c435000222b421a8001003a092409f848f074a02ec45180730d92211440a883d145a211c518883b150e03846bc87d10dca1b8c453824f0bca110419d8b270ff9093e1198d4d116e22c442d8249070a154c2a6846d004e14f468186f90dfa230438f8475095502ee364883d145a211c51880e1116e22c442d8ad503f616ac53b80270cae02ec2a688c51f7e14f426486fd049e2302178ca3f046a) (ReplayFast.packedGroup 6 0x281414b824f120e22547248a0306630cdc5c1424f804e281437586b70d92211c518824f11ca2e342de8945110a12ec493424f93aa26ac4498a31127a22444a2892707f62d1c5648ae111fd056611c86b7052e1e24364883b108e2a1c5188a6b0d2e093c32883310c9e05641ee82b50a5a1e044648e6b1195056601381590dce0ad20acc6b7087610f405a86630e96178412e833d07320e4407080ff06fa2e946c084c902b221fc38783848663009c35b83df050210ec21e86630c9e097c12e81f703ce1b9c371831b1f010ad637588d9060a246a140c0fd1f35093e3758847146220ec54385e10ca2093c01588cd0b7a22144878fb710d61d2c35b8616805710d45c688c9056a0a0447384a70c8a00ac46c4281971a3924464424f8ca2211c518883b150e0a2c12788ef10da193c49c858f0a5a01ac1988e6b08ea3bbc268803b0511093e375874b0d6e0d2421d843d03ca193c127858f0a5a367c2fc424f8d6e23ec43f8547056a0cf44df8fdb0f86093c24e8281192a04ac716478f88760d0c373c52d0b1e1bac21d843d067607942fc85c70dce19e439bccf70d4d151e59885468d2f0a5c35b802704721b244238a310e6e252434b890b0c7228243a9870f1eb11d4e1e8897e8d2f29ac34b897e8e6f009c21a8b8d11d21d4c448890b049e1cda3a9c92b07f62b2413e8ae10ea508e63c4823911811dee1ee86178c2e360421e43518f1239ec3c74239804e231421a86390ca2230c11c88a4840f1b8c21d843d063602d46c083510ef6081a3d0c0110012207a14bc40b12ea0a5c7794791804e259435b80fd0c9e255473b852d07be2544437895714d624f41cc88f104ba39ac4884297804e102c201878905ce0a5c4bd897f1262057c4688e790f031bac5b24297852e1e443c0897a8f231adc3648847146220ec1458e090b1e009c4bf852d0dd62e3446886b7168a2d8c2f9891303ca171c6fb8e2311e6126461d802a8f1f009c46283df0c9e22d429688b71162216c535893d0732229412e8e6b114d1e362a786b30e491e2635b84350002007445d47818c72194432789c5187623ea14bc8ad182e25da14ac3af07620a5c14a8bde8efb15fc5c84777890609e430947678c6e27a23b0cf290ab611f47a34753803609ac4954387870e235a3a6c5571ed91d26205825d15b6382a3a2cea516da2bf441747379c922822382cb471b8e0e8229dc6c30a751ad64de8027138d1a5e12c8bae8d0704841d14635837600d42b145e583e603bc69e40bb8d8602ea2f1c6cd00a9175e08e81ba8b4f042c08e88288a772a1c51f8d1489a70484086801a89a32ef45ac447584223a12216c1171e7910360a58e2d09490d3e01d84688663163c0358ac516820cc4253434780c2121c77743058cde1342177c6731e9218520d9c03503650b7e336874280e301ac03842bb8242043440f42818d6e0bbc4844261822a0a041d1418f8c8a0aea015c3850b1e00ac0c7424f8d6e007415a864505bd07f6205847482bb03943d78261087a10ec0f3833d0e4e025c406882d0ece057442c87950f3a12d20aec6e30dca1a1c26986610cbe175c1e385390d6903961c08a3f0f2e2a1c54e83c70dc60c8c33084b50d0e1da441640278126009c07280f70b3207f2072c027048a024c0ad868f0a8a24c435b86c9003a18fc41d8847128e28fc5438a310dc6351c33c88cd03fa16f4072824f02ba2e6c725892e849f009c35b86c9108e28c441d8a871c521b8a072cbf101c9009e12284150826102c49886d701261adc36488470e2203dc69f815b0a8a20f451680cf10762a1c6be8026848b1adc364824f048a0b540fe884714620c121a0c5a712d50c1607082d507420f3c50783ca85ab102c46883fd1b95093e12286b701261b244238a3110762a1c00e865702b6151446488f30b7a102c5a586e303ca38a2122c6b701261b244238a310cae07cc6a388f3165a244c47c8bf483fb1adc04986c9108e1c4469f80930d6e1b244238a3103fa20ec543883d145a1c4400e85e10bc5024e35b8af30cae14ec049801d0bc218d412785bd068e0d0434b821905aa0c145b9824506f2043c1e8842d081a0d3c42c877f0f3a1a0a216c3d10bc90d3e543874b147e337c21d843d069e36043a9430585aa18d400e85e1012614ec43789570d92253441d8a871ae61b9426483d11baa24ba16ac635003a1784049853b0cae093c34b8219068e0d042de8435085a23c438688f307020d1c476886510c623f451f8797150e2a746b986e50dc60a34264867916de04440dd81b51692321c04381850fea0f346e8819105aa0c1234bc6350cae00742f080930a76093c1a388a5114e192454688c086830f3c1ff843b087a2474489886712220d3c1a083810ea61a5c1da434785d20d1c21d83cf07a63edc45688f302222b84329cdfb0739093e21a88db1146217c4678bb511a2232441d8a11150e1b944658d7309920f3c19c827115c22bf4127839c86733d7c4664305860a0ce4052453b8cae18cc579853a8c670f541f0863305b114ee32b853b0c6a10ec21e840d068e194c479810f821e244a329c1e70cae14ec31a83810ca620ec5b0863f0d2a1b8c42c87950f3a2e6c1e484b501a61d9c382813c8ca728fc3cb8a8719be1d2c7ed87651aba12d2319c8f3165a244a25ac381096a2a7229dc0930c6a1b244a6883b108e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31a43bf8783150e1ecc371843b0cf20cec35141e78d6e25c4439896b127a39da0acc19b056603e40ae8027005a1e2421a81e712fe102c11589490d6e009c0ac8af9125508ae21a8789005a05740cd82b303ce009c4bf80f903ef0dec1a441e78cce1bac2968dff0d561a845958303065a0dcc1108360833703e4016815d0d6e009c0cd81e712161b244238a3103ee252413c897f081610ec19d826317a60b4c02f801a83ef1adc364883d145a211c53580fd050239743c641e781f2065c35b802d0f1210d433386eb03ce23cc20586c91076211c5438a310dc610ec33c833b0d4e149c6b041e78dd638bc6b18a8d08022c620cdc0f902ba009c01687890336242c4bf81e7151a24aa0f3c40b00d6009c35b86c903ce211c4a48a3104f23c9c21d41e781fa009c4ee889b0d6e1b24399859b108e20f40fb81e7067a29ac516822b0e05066e2c78197086a199c375852d0d421aac6ff8611065a0c0c2008e2f073621941b98a631f0903e607c819b1e6e03e435b87890bc20bac364883b108e2a1c5188db70622199420588d086231bac2f086b70b7a2214489840b07690bae07c834303361adc72981fd88163ef20cdc0f90d6e009c3c485e10336226c4ee86c903fa25fa0cdc0f905660574013802d0f12178421a86670dd614b43c08dff0d421aac46d885f176a2cac181832d1076211c4658373150e28c470f80a70f1e36dc21f40f98d6e009c01687890bc21b240cd831105d603e2188c19b0d6e1b240ae8027005a1e242f0833101f1066e35b86c9108e28c441d8a87004e00b43c485e103360bac21d874b067a0c4444d834a8623211c518843b067620ec543802d0f121adc33386eb19821b8a175c40308163bcc4bf86670dd623cc6b18c8d0922149c61d8e168337211c518815d004e00b43c485e10b1e0cc421d82eb06760c440cd88e9121601ac03f8d3b1d5a006a198c40b08220c440cd897e862325943c088ce83371e040cd88c8852f20ec5438d7c845703f4230878c8337163c1a3806b158a11d403f804f177a2c6c168814306210576013802d0f1223140ae83cf0cce1bac115415d804e2314016819b02ba22920cdc2e7005a009c46287890dd610d47178d6316322a340cd81970801066e0168789151a229c59582491c5e22a445b885b0bc222b41bd819b175d081e07f825b0731057632d8d77116904fe32489e8805b00ac45d802d11be27a43c4864913da1e0432789bc81f31adc103402d805622ec14b8789005a18cc48089e901f2248432489ed0c9e39ac29689bc81f327a44cf888713961adc09f893f04ba39dc5188a6b087610f407c833d1fb504fe4f4864913da240435b8975027e256c32789bd0b1e01ac2388ac50f5e013c0728619066d04fe48084351dd22c5c7168f97028620ba016cf0d00570a5c3c485e10d6e009c015802d11822584502815d11ca0cc437585bd110a249c09f8496866300b40ae88e5004e281446087890f023d32127c3d312f50576013802d140a00ac4b082970f1205744938331049e25141ef83848663009c50289d51356224c460824f128a0f7c49e8859004e325c3c18f4d0f661e3a127c6eb07f6146a0aec02d005625841f0815d06a225120aec02d0f120a5c460802b12c2093c48383e1004e281444a89d5112617844bd815d0c320cc2127c6b7052e05665798890805b00ac01382970f120564328824f005a0f3c09f84bb0dd6138c18283d10a8e16f44d64547805a1e24127802700560a5c0ac8651027e12ec37584e316b60c1637588cd060a243a271c3cf16e6145225dc3cf11d22dcc247c75312910ad6247890a827f0f3c17483d311e63edc57088d10222194a016c24f027e0a5c015865102b21e242f084bb005a138c5da864f0f020ad2271c6b7004e081e41d8847150e28c4103448f8dd623b418288c8805b009c35b89b311362774474890b125600b44a4848f0d9112ee127813f052e1adc3c485e1092f1b24175c83b147e2a1c66f874b0d6e20ec4238a871462185a127c6510c6604fc14b86510d6e009c17586c91076211c51f8a871462093a175c2eb027e0a5c015865102b21adc3c485e10c9e18e424b8af308e314b42c786eb08e1125e4dd887f12de057601386b707020572238c43b087a0cec0f28a9916c50e1607e8a330efe1e0c51f8a870f66093a175c29700561944013890b027e05643c4864f0d6a0bac4a4835186f20d2607e872485d701ac2c780270d6e1b244238a31087610f419d81e505a6060c082805885bf2e6c4bf424f8e96337c35b843b087a07dc0f385fc827f0a5c015865102b2009c3c4896511e204fc46787810c9e255209fc6b70c0a1e44497802712ca1bac43886790c72193c4b189550a5a01ac09f86a11dde09dc24b4159804e1e242f0885b116e22ac46286510dd6056445185bd110a229c12788a907ba0974732877f0f0628fc3d982eb0e15093e1fe823985be1b720acc7890d6e1b24423815906a222a20acc6b7004e2314364883b09c622b447c863901c900ae35b8027052e1e242f0823902b2224c4ea8a050dd6093c364883b108e2a1c5188349005623944a285bd110a1dec49343498d6e1e2411c8159004e0a5c12786c9108e29ac518883b150e27544d588930692251407e83df05020e4c21d843d03ee079c371831b1fb63bdc2384349886a1e2411c8159004e) (ReplayFast.packedGroup 6 0x162c1d180e7166e1b9e62e89088d4f26545058bc5108e28c43738d16867f265450585e10d6e00744f5870f021a1a9c473833f13ea3e8c4be433f9f320cfc79646a7932a178450586b7003a27ac387810d0d4e24242e18b9318b91c3e50586b7132a17843538909003a27ac35ac6b518b91c1e4238a310dcf351c4be46b592122cdc32b8a090cce2bb465046a7932a282c2f086b7003a27ac61a88e7165a24a44be869788161182332c0150286346a329cee904ce202a0dfc3811076211c51f8797146229ac0df8e65000e0e4a326c11f022227ac05a88c2875b0ff432683ad118519361fe8995016a296c4f5426b84fa09ac40545d79b7e0b72043c0870bad10262048f6d1405102620488990aea15ce32789c4882b044c68842e384ea0fcc1af88990ce62ab45f68985061a370c171857288271a3c657865712122b4450a437783e603bc3668bc50b321c9459a8847082a104c1be8a6b0e220e641bb81668b83170423e8e868c47090414346178afa2a821bfc0e306fd17f603582ce893701ac2c0849a8aef1b341bd86fa828b05142bb45b187920f1c0c38189134103461908023078e0f243718661046e034467145a582d203646f4459b865a0e422bac48508fa3d122a5c5890f89151e1ee820a8a370a9c48a451589b60064007801708d2156a249c6dd0ac6213400784928a23008c1c78e4e89c70f3c271450b8492097456f82d281eb03d44a9450799da171446944e389da0e4225dc0af1add127e4098a8087d7178c4cc41e783ce0fac454441f8b9a15ba0f3c1e7117e2f144568847146220ec543815d081634a44dc88bd0efa228a0f3c8bf02ba0fac454841f07f622b420581e7178a28dc451441f914e0fac45488b5117e057461a88a308c2196c2018411114a30ec45543eb917e22dc458885b07d62f120aec15d1175072620f83c903921b9224bc3eb0d9112463768e8888ef0dec12e83d7072111d635b88c688c3368c5d843f985760e820f3c64d03ce207c0cb88a307f229f202ac6cd00aa08c220ecced194a19c42b1861507c30f8422183e111ea195c4cb865b1732261a190c41d078e0c8437143e193320f8449980e1049211d42308399144a20f45e2447587c224cc0708249122a2f144238a6b17020e62238c5c3164e1b72230c3e1126600dc132881b02163d7a1f0c3e1006e043440d826f0887264c21fc65111e910262be855a87c3043440741378a7236442b481370e0d0ed608e810b10350d1e1a3839e874b18e44bd438584822a8a1b0c1190b16060a1a8c2211f0e00020e1c1c31e5d0d2e1c0840517b50d1e53e8056867f15fc252433784d20b2a12fc25f1b9d0cc629886aa86370c6c4af432d86f20dec4a6431b86f21c92188c06909850c1636686c8816b02d420743038cae19244838af911d90b560e18f1284571dfc145883083fb2ef411541eb8d76326c71141e7823635a20acc0f508ed040635d8fe4816b056435b86c9107a28b44238a6b146220ec5438797003a17840138101060607ac2058d7f0ea21d2c21d843d0dc621ac49a81e7016a0c6c17583870a1507ae4bf88d1126207a43f5891304920974595897a82031adc36488470e220c0c0808d3f10be03845c5410182b21adc3648847146207f418182d50876009c00e883b150e0acc21e80b503d617841828311067a1d2c41e8a2d0f2e04043e982eb065a132c26785b11abd0cb60708e59070e2e2c46843118e960f2c18888670bf90c4637581e90a0d0c1605a86b70d9220ec543883d145a226c47483fd0dc60c6c52782ea8607056435b86c9108e1c4451881f30c4610f40958403077e3bca17dcd3305ee3f8a175c6b705f61b920fec1590d6e1b244238a6b14620074013854505d60ba40fe830303ce35fc46881e912fd0c0e0ac86b70d9220f451688470e2228c40f980f11a8e10f40208cfd126225c424f88f285d7056c1758303119223cc2de840b17822d2a181c30308161c8421e857511950c0e46889130b7a144470f42eb83e6351c2218c8f11e507f60ad83fb03fa102c6a3843d03ca2d2c2de85bb11b9056635b801d004e0564140c3d5079e23e40fec97f0dd613cc6fc41598d6e0074013815911d21bac28a415983fa05641e786b7003a009c15a897f07a624ac14080e1074a09c478b4281804e1adc00e81fd056a25fc1e9892b165a0a0215ac5bd079e1bac36e866d1b2a33da140c6b70d92211c388801d0b7a15140ad8b4b03ca058441e8a2d008228c441d8a870bc2009c17482b50fee07a44bf85a50eaa1b94220833f05f507a62de81e8845701a406541fd85b21adc00e8027086a0ce47db85bd05d2079c1e8897f03d31bac44241e7860a25220cdc6e30dca0c8c17d4159804e1adc00e86c9108e28c40ac87531292066c4858409165a24aa0cdc6b7003a1b244238a3102b2009c0cd83d512fd066e35b801d0d92211c5188159004e15140ad88e90b7a0f3c301897f0006102c1e981e5069a24ac220827f06760e943fe81e882b30f3c33386eb0dba37f42de8d470a2903e60cd81591e6e1adc3648789005a056437581e70a9607f4333819b01f21adc41d8847150e28c421d889106761b8c33c86a70a4e302a0f3c1fd0d6e03e40cd802d0cce1e2437581e70d9220ec4238a8714621b8c21d867906761a9c2938cee83fb066c0ac81fc83cf1adc07e81e70816)) (q (ReplayFast.packedGroup 6 0x226424f8ca7085210ac1a880650922271476d886109a212c62588efa89231244473802b128e09144ca849f12fa0f641bd8899194e0194366842906a20db41ba868f0a160b4c5ac82d1077205e40708037072e202c3c38107149630644f5449f893e2264122899506da01ac5818f870dda116a258c30900660a2224fc57306e91246122899506da226424f8b0316b20b442488ca707721c4c2828d96892309144ca836d0921127e122899506da22640328ca709230fdc4e943ad866e0b4c13d8cb110150dd650183ad06e911ee02f8eaa866f0a7419b43ad848a26540158947075a102647383d912f90dd65018245132a0dd447383ad8cce1bb47658f42872716042af4375940600ac4a3837513d60e162d5872e86eb0dd45cc89c486eb0adc32d8909048a26541b684a9094a00ac4a386cd0cce1a8c4be867906f6282c3648725107603f40778a8713d6230c3718ddf083627d43bc8962856f0914376899485230fd4248426b86f625f2122c02b128e27644d78897060a282c636897c839724a412e8a0281730e4c1be83990d9a08040b08167087a2cd40e580b1003e32ea029c5bf1e8500ae029899512fa09ac4fe80b913d602d4122802b141509164be826b13fa02e45058053132a27ac05a8437048a0f3c50486eb06e902e605c8a031ede16246508caf1c5e282205cc053132a02e44b185b7080a0e0415b811911860a4441d8a3f17b627d42be8408856f014c4ca80b912c610141c08a9f13ea2a4c4618bdb147e20ec148c64f178a152c4e2426b80a6265405c896312fa1af4202831700a626542f080b912c625f435e826b13d60074207426b91ce282c02989950172258c2e183ad0c9a17841c586bd172600044618a7b13ea2e442bf861c838b0274051822882a319c47a140d78312035a0a7c131108e1c4441d828b147e058416a81c51439014e1f882910d1e09ac50182b713d6053c0a88053080602e44b189af112e0e144fe81f50b561244376827f125225f411883db08f50e16148826b14061bc41bac667067e1b72148c29114110ade7028a7d166e0ada148c29105f3195c484429184d62af4501426b82a2014c201829112521c1413589eb05f227f437784f31e850be607881f50b5602e44b186bd13b226bc364883b108e20f44228a3f0e2228b440a81670aa615342f6805100421acc05983af05f20a3456e890885230e141ba8291070b1bb450942918b4205441c280b912c61af40298403135e225c1188f4312fa2f142e283811076239c3cb8a8703ea0f6c190829088f70e0435e8bc510760a4451f8beb01c90e164fe86ef067e0dd636e8f430cda284a19fc5bb1e8509ae53e826b19ce0ade311839c82a3054446142af8ca22422148ce5b0ba2172c41d88450f2e2a1c40a83c70dc617b416d8508818316ac35e80f10d9220ec423883d108a2a1c3888a2d102a059c0b08ad51a9a17a406084b1016604c401084df08f61eec3dc871d0dee17642108dae837b04841ce414f9406239c1cf8b6d166d03062d58a2e80a7014c22b84530182242455e814e81831bb432b8a0880a70e841cf88990182114402988e71b8e3b24106826f0f9618f2029c0c100a62afc0a7c36d1426280a029c197018225f41578f4308a208c41cf83a1006e22644848053029e16ec2798a090dba19c427b8a3b0cb204944e285890ab5014e48488c30172258c35f80c503ca03844ec89af13fa08a405181bd056e033453e89eb0d9220ec4238a3f0e222a740298cf905210ade01b826b024a0dd42df8252855f0e7c44c8ae11f0e2cdc329835d0c7903061d0897d073e00dc22a80c1166e202c13386ed0c7903061d080b9002a29f46e389eb01820f6c49486ed165a2b3431e40c183ca258c1c089af112e1bbc4fe85ab081e1bb463e841b14122f1472d883b108a172c2e88797150e205419083c70dc617b43308502817303041f8839f074200dc05c82af056e29f41c2880a856f0abc46180c107e20e7c1d080371132282c05c89eb056e1ac46e3880b01b22c3c24f833f0dde12be22e84570856135a19fc9f513fa35040fa833e893f27d444c81e514a627f46a0833f8b561f9424f42b793d60abc46180c107e20e8407080b91eba27d448486c9108e20f43888a2d196a168400181e502c204ac41a80c107e20e7c1d080371132275c4058dc304822c1a157c0c107e205461cf8ae1166e194c373414f88aa115c1ae8a528173030454a80c10e6a1a9c6e3833f02a2030444c839b006e202c530814f183a100c2158ca708520abc26b82c514462af450186b508ba02e4065c6ef13f902e660f8a0b032e230c4f585e10b5607d472d85c701720adc76184b90196024427f868d0d4a12ba35acf23018e3ae450a46a7867e05440608015001a04941f78afd1c0a1b9a0a8c0c102a215fc4e283f114fa0e84090880b15fa196c48446238242202a0a8cf430b7e2fa42048150867f03040a583c107e20e84570839f022a1e6c3298b370c4503064ca80c114160cfc4738707178919964238a311a8d0cfe4ca80c1016a30d44f540c18182282c19f89fd132a230c332802d0b1616dc53246658182230c0828b8f0cc910de07c89ea8183282c4ca80c113d602d401580f9166e29b2060c8990d4e048408c880b0d6a099c14e80c10eee280c5098ebd086d1ad635a89088d4f0cfc4fe86a71186) (ReplayFast.packedGroup 6 0x1af4364883b147e0ccc2c5857d0f420284446409986660024008801312da013c40480cb0d7a1b2441d8a3f1da2223404c87a1014304d417140998092012c5bc404f81961af4026886d0d92211c5358a3106f20ccc02480130012012c0088bc307b22174392858b01c205ec0f28223159e206a026c33301961af4050809f013201240098009009600440268ac101f21b244238a31009e21742c5811902f6079410c880912da10141ea843c809f032c35e80f90d9220ec51f804f111a0264050809f0696299a07cc04f111a0264050809f009a2b0419980cb0092004c004801110f2105c41d8a3f01f21e8409a86ef067e08c207cc22306c1013e04c80a1013e013456083330afa3b42026c04d111a032c35e841710762a1c07c80cb00260024008804f12d90a0623782ec809b0a0402683f110f1013614080b510ba032c35e86c9108e28c41e7804d0092004c004804b00220ff41fd880910d225b42028c0f087a224419d81e510ca0b241cd817885031514199801300120044209881b016a03e40498069113a0a0415a8808882f2d7c065441388262174199822301960e9c050809f0dde10cc22b441381961af4009800900221b2409a883b147e03e419fcb9b12d90cce06586bd013e1b2454188550666032c35e80130012004441480cb00260024008896d0ff21734553404f954e171c027804b0af50cce446804f00963e22171cb9b0ff10abe0798dee84d71af400042458b861b7433b84da83ef03bc392415181ee1c9207cc013001200443fc40cb9d6e21c2034c0b501f1014e0ff85ea805700ac0708069048900ae02989fd02a2265437780cb04d627ac034802b128e0b8c4be81f711cd09ae065805313fa09ac0a88995044616dc55b841700a627f42db826b0ab501a602989fd02a22654377806884d7032c02989fd0b1e09ac6508151132a014c4fe86ef019605444ca83cf00a627f4111802b128e11741af892907ae25f2135c02b0196014c4fe858b13d605444ca89470dde25f41bd872501c203f417188e682a30544015894712fa0f44065815b00a627f43758a0b055e28520a8c97d04d60ba4015894707a210d4065815b00a627f40a88333067e271450a87810462100421b85b70db90cfe54583338056251c4be83d10196056c02989fd04620abe7a184370b76162c7b6415186662824015894712fa09ac505874902a2280a135ca0b0056251c1e880cb02b6014c4fe84370b1616dc1358a090dd63d0c2af85b501c2079469e426b819600ac4a383d102b610dc209892883d3078c2ef41cb8d9a2ca2065c0cb1212195c3288ca11412280c4da8f428197032c4ca826b0056251c02989fd0d9a26bc44b81cb0dd60c145058a091076211c3cb8a87146229ac4be837b07a231a45d7840b1c1603420e5c2af060a211c535897d0056251c461805313fa2f0c5d788e7049207a459581ca855f00ac4a386cd14121b24505883b108e25f43cb8a87146229ac157840b1c150abe02989fd0b6e0abc01589470d9a26bc44b837b18d22ebc118840b01a1032e135805313fa032c19f85b7055d105e2778f42867f25f401589471186014c4fe80cb067e0d7c20b84b111cd105e10e8de2867f032c13582b30056251c461805313fa1b344d78899112e24a412280e101de03cc07188e712fa0dec364883b108e28fc535839104a21be43b1861713ea0cfc5808962867f2f6c09a83b3082e0a6a122c02b048a251a135c8c300a627f44f580b5132a1bbc4f580690a95091613587248197014c065406980a627f419f82ae80a701a40298244881315542ac8182848b102403485a10056251c4f5872f048a239a204c02b128e1024122806885c72f2c7a1406985c601a450a43ad842e01ac2c3818282e33e1c0b88b0e85f316343db42e389be0b8c4f58f391e850b8e0348a0905f225f40158947075a230c07b86cd09e6239c364884714d60b8c4b18b1f049215cc1e780b5132a0f5c494835f0ce62fb47a142e38ae60eb446180b5132a00ac4a384f311ce25f41eb82e3125115ce1d6854b918600ac4a386cd0d92211c5358d8912f90eb636685e1000200ac4a386cd09be13cc47386c9107628fc44c82170a9605e41d6812b12c61c2c20183f703b306d422981d909ad152e0348a0900d632ba1d6c217113205e40a384d7075913ce01589470b5613cc494850b87c61cba279c06914122a3417c44df80d2282432b890909be2a3450a44df92fa00ac0708947125212461bd83d70e490dd62c38c9c855f00ac4a383cf0dba3d0c4be867707ae24a2034c37500d20aba199c66d1e850ade3368eca80d325f415b80690056251c1ec83d711ce24a444282458b8a3d0a034c06912c600ac4a382b706f209144ca836d06ea1a3c366849111860ccc1fa897d12522ca423b43338056251c1bc82b30d9a226422a845d12fa3e1c1998a0b01ca1dfc1c88249059512e61fb8e6c892300ac4a38375048a265436686c90e4a211c07780f714d6239c4f58a550b8633fc49440e588360392034c3750ae612444618245132a0db4015894700d20adc22a83cf07ee239c4be84b181de127e1bd872483fb14c404e8eb880d309144ca836d1132329c2148c8b0a620ee40348f231d7101a612289951132329c034842b09a214c476d836d06ea180c01584b103f91246122899506da0dd4301802b0d9a))) (q (q (ReplayFast.packedGroup 6 0x28041bc836d111e269c4e886a30cf2053c4fd8dff079e0fd41fb89790b462494471841b0efe1e1c38b872b0f2e2a1c5258131025a0e1c1e386e90b3e0b6c6c1880510061bf43eb85af02b1053e1b686ab0c9e27042928bd0815f0acc06e843513ce27fc057895f06f203dc3668a0106360c1441d8847147e29ac58f814f12f2106420d824c829f20f451688470e2220ec51f888f13a204d465a814f17b605840b18421034212ea057c9ff01ba279c07b815b086a2c4c50080af0e49037600e88bf03e2241417589ff086a0372175c36d09720bac19f895e890f13ac22a84290d490cfe19f89c10c8a10de21b84a500ca18aa19fc36d00d60cfc58181e70d4a0bd6315845a85d70db425c88e3162a28044f386cd06f2325c4bc841b0efe28fc1d7828d05a201ac4e0864f13f6199c7d882ab9886358a105c3e3041507c600e865713fe0acc0f88888852319b45e841f183e20acc4f3838b0cce25e41bd870507221e1c5258dff07ea0fdc47180fd052218446b1846d00762bdc14189f104820a945dc42918c8a09564e089b517a107c6124825904aa27ec1488924803b00744c880db0cae00744c880db0e82279c36689050e6622fc364884714d607c44af80af1b1225e2057c991117e1b3436488470e2229ac41d8a8701ee0aac0b08163015e36044bc86cd111e27445e18d731add0aae1e786cd0d9220f4516884714d620ec54380f7111e04ac5878979178635cc1eb875511c62494329835f08a6100c31580a705d507c64828733117e1b344f386c9108e1c4453580f7003a264406d874106f22c7c243805102c6314c0988135025a093420d84210c7e03dc36686c9107a28b44238a6b0b462c7c421875b10762a1c44789d105561b846c188070e461a640f882f50cfd0aae33c86550556012a33fc88f134e24941f38a8d0f46097c4fd424d8d9220f4516883b150e28fc31f86e30dca0ebc33f8d83046a0932243c9050e661b34364883b147e00743a0873b051a121a39dc9e7117e03dc36686c9108e29ac58f890504920b3a399c01d1322036c06ec63f01b91cb622483c309ad121e54e897881bb279c32a8649138227ec5468925060a211c53580dd07ae25e206ec99100d610dc4af8379151a325c519839111c603841248b9f07ee0eb40bc86131db603742438e72803b279c366801d140117f605085fc8e1f051c052470787b20e5a382c3d707b2249447186731d962f4237bc2cb048a0292373ca6b08ed0ca622b832903a6031405246bf95c2006a257c36b1931001e00384ae8d6b001c5804171800e05c20ecc00703b10d4600383508aeb001c2ba46a7800e32ca1a7c007069d134600384d087d3001c1f446a5800e3e1a250c007094110de003843689af001c26b468d800e2612344c0070e5919660038ec8867f001c19f42b5800e0ad2329c0071b8519360038d428267001c099463d800e2ef2275c00709d518c60038d5a8c5f001c5424469800e11a2316c0071635136600384d88c57001c6534629800e2c32311c00716ad0da600383688c3b001c3e5450f800e143a052c007014917fe19482ac8b630f6c2d8451187ee170c6ce440787ae1b3420383450bfd101e1bd83d70d9a1b244238a6b0722094451887250ea21444203833d087518660218bac8c2f253c4678d2f12c918562e88d810bd117662bf85708b6f03bc7014573800e16d440f843509b21adc00085730b6e20bc7b180688b6f001c21a85b5103e1adc00084d908d215cc417802d004e01a4301801b19ea0f3c37586150dba09fc2de89368b6b1fe45e28007086a02d4417849f108e28c426c85b7107216d478e45b7800e28c405a84d91b1e20242dacd471bf115ce2f0858b0dfe145224fc819103602d441785731ec6127c4b64573800e03840778f1d10710c46612814b0b0a3e220fec5310621079e30c81fc8057079c01540bb817600aa2acc6191d71155653c802a8a973b3c01544f39a3200aa26fcb210055136e741802a89633e5c01544a79e7e00aa252cc3b005512867bd802a88df2d3401544378f1600aa20bce2d0055104e792802a86c32eec015434b972a00aa19fcaf500550cce30c8e1685db337401542e39a2600aa15ace7f005504ce099802a8563374c01542ab9b9200aa154cdb500550a96574802a85472cec015429f855600aa122c2a300550706314802a83630a7c015417b855200aa07cc4a10055032e344802a81430a94015409f8c320ac204cc62f0055013e316802a809b18c4015404b8c5600aa024c619142900fe30c84a68027186434640118c321292004ca1f0055001e06586bd009a21b4364884714d6004c004801112da013c417800710f2012440483d9192d001e0098009002225b406586bd009a21b4364884714d628c441d8a3f10f6220c01f8f63080a2ebc63480070e16070421e4049813201344368333043a027c00980110012013c41780cb0d7a013443686c9108e29ac024804b0b4605e442e409f843a004c004801112da027c1e783d703621fc404484da8133013c0098009002225b406586bd009a21b4364884714d60ccc070812718d228cc43c83cf07ae1fc437785bd0dba1cec33988650ca22252027c013001200444b680cb0d7a013443686c9108e29ac199804f1012028404c80e118d228cc43c83cf07ae1fc437782448143002400880130196) (ReplayFast.packedGroup 6 0x14a62f085968a4f17842c942298bc208a2116c5e10459148e2f085948a371784379450d8bc214da276c5e10bb900762fc801c89cb17dc00e44cf8bea0072265c5f3003912ee2fd801c8443088400e4225844a0072108c2110039084e109801c8447088c00e449f8afa007224bc585003912262c1801c88e3163c00e44638be20072220c52900391076299801c87d717bc00e43df8a5e00721dac52d00390dde2ed801c86d3149c00e42fb8b760072153c52300390a662dc801c8433086400e42978b7a007212cc6f10039090e2c5801c845f1bac00e421d843a0072104c6ef003902ee2c4801c805700742c4802a80031bac00040b98b7e005a043c9e1052e1b22002c41b0175000600283eb194a02e41e7800507d61b3400088af0716082467685631ebe25a442684f907ae1b740dd81b9122a1bcc0e88369010d082600283eb0412264c07080b9079e1b340008005115e26645e2884714d60fac1c58ced1ebe25a41da83d706f6245428d8395010e11c412c86f306c623d2104cb930e9a107205cc6cd0002007400288af13322f144238a6b07d6260c43b8989003e234c2e180b901c208241c8822f07fe245412e8b93132508be3668001003a00144578999178a211c5358209072202e407083eb131221dc4c1801f11a6170c1c58b931326097412c891511ea33b41538089010e06ec0dc83530d11082600284ec817300142768724803f2f144238a6b06fe211440a871110762a1c36685b7178603bc0fa872502ce0e64519837d003e02e430c85cd16ea39a419287a881730b546c340058d9a007424482010d92211c4228a3114d61c4440a80410412001411788eb136e0f7c07780b8845f00147af8005003a122410086cd0d92211440a8209108e1c445358a3110760a2c6f98a4d166a0dfc18c8411045e23547e085b701de159c0b380b1057d08be00e86cd09121b244238a3104021c440208845102a08240028f1b06ee2342002c489016a007410086cd00020e2c00289ef045e24b411886f3130219bc1e88ee1166a0cec043422f891200144db801d04021b343648845102a082442387110082101c4c04005803a122410086cd0d92211440a8209108e1c440208a311e3600141ee8df3149a2cd418c82fb12d6125a002c0050bc6170c00e86cd0002122436488471462080478d838b05320ffc4d686f30d9637e4044808706760da434d869f0882012c28084031de61f8c23e84a2800b178c2e1801d0d9a122436488471462080478d8197000a0a641ff89ad0de637e453983a4810f02241ff85c314420c3c5238243013a028c11780870376042c24f42998d260072002c2010d9a1b2442288150412211c3888041146220ec41180b507ba14346f98a4d166a0c64208834505f61c7c3b287d3092e118c00284670996133c14c85b30c4e1b7c2f444978d9a08041ee8b35068a1b2442288150412211c388804114d628c405c80f3169e393a244c01d0d9a0004458885b116e125c463448787da0e820b7c6a5054205bc587434785d20fb41a3432781f238e2177c21f064d09ae3538178849b1c4c31583be841f0284645862b0949069610b845a82d3121c107861c81bb0fc41cf83a1006e12ac51d828713ae05a426d401d803a0372072c5750ac5036e07c8144803b036c072801d04d6257a00ec01d1286093407281a501b6050c20b86b90001093600e894301ca056c06d8991074604643c48a0081cb0394126801d128609e406d8991117e02d44f3861309122f42148c57f054507165798c26834f139411840e593fe036c4c888bf056600744a181a715fa099c1e783fd074625e44718d2501c228046a387b30e7a07144af80e51c5e27ea0e2c29d1aa5039635e8d470f5e18e407241a7803a250c06d8991117e02d44f382ef07fa238c4bc88bf1402053e3328bc481b700744a183f10d6212ec6d38197034e053c4ff80db06da22e422a81c503aa029406389ff06da036c14886aa834f00744a18115034d12ee00e8a9512850bbe53e8829034a1a0a0a7c01d12862afc126402b8dfe1d8200ec14f0056007417784bb13fe241432d88891732270225dc2ef0cae2412177c99105de2f447a484f709de27ec32489ff01b6300a177c2ef12490cfe1c385b0863718ac31142ef8dfe25e42b182eb86f60f5c0708724829f0074015899102c627fc0a782ef0499095654e8b9b053604b415c414f803a00ac4c88163029e24144ff8275049b19244fd41f1893600443bc41638dfe33fa02ac37b07b20e42015c01d0056241402a897903e2238c5e881630b4e19d444441638b862e4c44440af81de31aa02ac92514023e7c4bc402b886a1b3402a802b015e24940008163117d07c621a86cd140200042f288be815f31042e9402b9e0a00ac5008bc5108e29ac41d8a870f2e1b34174888f134e25e41bd8baf08160344634402b924a10d4366888f134e27445008001015e00aa0b1c88f134e2744057c40712f1015600e897907a227fc36686c906f6211c535839104921d7c56b86551381007600e8055015e037648280dd029f195c4ff40dd920a196c12a8888815f03744f380f7003a02bc1b6814f12be1ad4471897917861e1c39f81630c7219144fd89c10cce0cdc7568331105218ac62d8e8e82c7028400483c100a2349a0a7c291029d054e0a981df03a611620a7c6cd01ee)) (q (ReplayFast.packedGroup 6 0xfc40e6433984f22abc5e68918865f162c4204283876a131a136c41d08c60bd2134c32f0149077633488408323020c016413b881625d207fc2fb0bb9019e0a582230302019c3158c1681d70ed4043402f876a122407c80870b2a12ec2638ca9005d021e12c8225042615f2042c1dd09d9020e2f785bd14e2020c2ee8087010a09bc134826d01d623d432b8997136a3f7a075cfb700d224fc4ba89011f3e2482043ca71010617742f9848d0c1d021604280830be629c42ee8833130e04ec0418a710d6e25a42f7824904ea09e448a893307ae0dec737408594e2020c2ee84d90bde16f404380850c8e03aa042c0ff127e021447740ff84f209fc479890111da0f4c03440eb8be629c404185dd106616f407580ff079e01a43f640ff8bde09fc53885f3106616f43f6806916da24da075ca710566020c2ee85bd126224fc2478069016a358c1e782d9067205745e284f909ea2c64179883b045e06e40dd8a87000a34a40c8892f128213b47d38cb6810f29c42ee84dd0be617bc2de838b01fe021c159848f050600046b18d091bfd021e1c586b7049203ac1bd840b07a22ebc034877f0f06267c4808797150e1ecc13a83c707921b94371843b0b3a198474e8dba803f021c00f433f810e0cfa060c087018106fe04381be880f021c20345b1810e16c22fdc08714510a56043829485ef021c17b44c9810e132203dc08700f50afe04382be840b021c10245f9810e31b22fac0871c9d04be043812e8be3021c6bd45e1810e2a9226ac08709a916ee04387d48a9f021c39344ef810e1c8a257c0870e3d025e043809688ff021c38e4365810e1c0a18ec08717bd0aae0438a5c81ff29c41c585dd0be617bc2de864701d60f4403488330fcd03ae4ba88f3010b01a413a8fb68107020c32382aa81070aac2fa85f30bf220cc7e485f30bf220cc18e80eb055616f42f782490fda1b34364884714d63ef41bd805517c60e5407080f7010a232c45385c50266085c041408581fe228c099809d010a0d9452340ff8b8a3b2c04485e281d717cc2f7854f055617d42f988331f9217cc419831d055616f42f78a710fda162c19686cd04921b2441d8847147e2a1c1a08a6b1ab20e5407080f701d603f407f847f0bc23b2c0008d2112fd11fe3668d7917c60a3c46789111156171460a428f953a2e6c751828f19b1110604d844109ca12ec24b85de863b17bc2fa82ab05660fd42dd8c390bea0c741554311982e10ac188431d8bde0acc1fa85bb1f920fdc2de85ef04920f3c18e8a25107a2ed461c87ed01fa196c23f837b12dd11fe1e7872487330da425d431d87220e641bd85e0855717d42f985f908fe0aac41980870bde0fd447788f306f609241e785bd12020fdc46480fd072e1e1c525877f0f2e28fc47688f709ba17cc53888fb0b3e12bc11984ef11e2191420d8a9d078e0c7414d82db0e1113be2f788fb0d9e17cc32a860f121613bc3558445136112be257800b002a0a0a155c5f50bf211fc2f988330d9e0aac2f889490caa24e2155c5f306da0aaa2f8c3f507ee0f3c26e85ef049216f453885fb0be226f446c895512de271c07e8b1f0c7e00143bf45f1810e0cb432a864513da25fc4958965113626cc474841b01fa0e542f8877f0fd228fc3cb859f153a0f1c18e82db0e1212d2313c005107517ee2f7827b04d213642fd89c70c8a18662aa80a1183a128a2fdc5fb08521a2c31f86138142013a2fdc63f094917e62f985ef0a9f005c00c84af869e183a23fc5f50bf217cc2de84af127e183c27a847f0dba26f4000865513d912be25785f30c1e13d423f86dd12721bb432a8948895f29c435b86c90be629c42f78275049216f441d884714d6153c07080f701fa183c27c84f508fe13bc36e80010c260dec2fd84af17120e42257c4af1d9a228c32981ba8bf70dec2fd83908c2703842f08c09115917ee1eb80050bb318fc495454f907a28b42f985d90d6637842a745d98bb217ba2fcc5f30bea23bc61885f30002242c419865511f517de07b8b251789162e104858a8beb17bc13782790be6183c255834f002e11fc2fa86551e6e242a2facf3711f517ce30186710cce33d400b8019001e11ac31f82e28be3021c1bd8a6b0f3a0e5c5bb83c7070e096c0c5818919b517be5fc80170032003c2348612895f12bc18d45e3837206ec5f38f228bc325d407e88d08ba7237c67588a2891f123c480865713d9123e0348027091d16f62e98f490c06183c30985bd0ce2199c67a85e104de005c6b0846b0c860b8a2f0c037001e16fc2b145dd99da005c00c800f0ae5174e7a4860f0c261b4413c85631a5603842e945db832e048a2eccc11108d174e3388df50ce6124460545bd8c1e184c33886730b7700647a5416982d213aa2dcc8a7016a24522d7c279158d169e10980a48b2f0f7c112801c8a1f143c265459581f2122425f459384f22af425280a1088a0b2a131c27904c516461da80bb01f215d425f458f81f217622c5c2fb0db916261da86aa8b0b1bfc2af4583898e1314277800e810f278435b80868afb029430e80cb0d5114de238822309750cfe1ed833e818307d406041378d8e04da14ac6c5052912d620d84b4878b1b0c1e24415842e105220fc6c1083d036e2c380da895f087c25745338d8636ca297c6c3154d0d4604e8350885b163421640018dda0002296c5e10b21) (q (ReplayFast.packedGroup 6 0x15f447988ad12d21ac46378ae11c61011e35e86c910762a1c6ef86bd0b9a1234364883b05163fa42b38fc1108a205404b83b3034a1084211841b082202a40568655016e011c2e48204816f17340d286bd0d921234208841b084610841d98097015202b43488695108a20544238775086623cc36b8301021d02b62e6883b05163fa42b38fc1108a2054343882d0a9e02b42f581f90ba902b6416854f104e1f0c284851d1c8502a62468411012e1af43648845102a173441d828b0cf60ea441e865f0eb214e44238a6b0766106c2ea848f163e06741c840978766069424684210846106c20885cd0d7a1b2441d8847108a0a2c5438775102a3fa432b865b015217c423f8097008e1f4c3ec882b1c4617246ef86870b661334330856b0a42179c2f585a10342067c05682ff0106107a056c2bd05f902a635e86c910762a1c6ef86bd0d92211440a85cd1cd2101c32d8651091a20ec14583a9108e1dac3ba8a87034a19e41d582c1015a14fc05440ad851615a437d849d0476197c39487c08153173473484070d7a12340d2867907560b0412486570842106c20880ad099a138428c86870152179c41285a109d21db428182fd04960b82056c5cd1cd2101c35e848d034a19e41d582c10cae159c7e0841b08223ea4330865d07ca02dc05685e90b420bf21d5c28d0756385404c42fd8492140c36b82fc8a07195c328834d0c22107e3288cd3132633fc49343e58a8214e42e68e69080e196c32b86510d7a3fa42b38fc1034a123420d84110bd615bc0fc80a90ff61ffc3e187a7093a107c1d582c1049239341f282fd069a381a102c67b19ca140c27085e70b5a08122d9c65d0d0d15be2f385eb03f216ca2b5c2050b6617a21d9c1a5091a173435e8135178a20ec51f828b150e0ea42b783b309320a346ef86790131069624685cd0d7a069409a86c9107628fc1458a87075215bc1d986251bbd069632381a487531acc1d4856a834b1af438681a50a7212342e686bd05162a1c6c8871907521b2441e87590c42377a2eac8f3115a25a44bf88d106da1bb425c41a5891a106c20884030b9a1af42ea86c9107625cc47988ad12d225fc1b686ed034a23440af85f3810625ea2eac48d0822106c247c93112ea22b42be811914fa123a2e7c06b156115f61f8896889e701ac2c6818289630464090881f115e1ac4452448f91e625a46fd8c6e891b1af475d443987fa2522219c0a9015a17aa203c5cd15551006086812109b106f65a381bc87a7020c47243518412001c2f982130673135c22a431586da0c5412c8454862b09642f941bd94fa202413e81bc859b1b3463242b5876a086423884ba84f3000428d426b80d60ad201ec03d118e09ac13c8435016a27bc1668a07171e048408685d50b690b3631c827904d610d425880a1094a100c2e7803d118e09e41358981145623ac77385b5183a27e435d81c484f3266413c8c6684db0964136426b807a231c20789ef04f226644b3826b07fa260447584051852071213cc3f104d729f457e8ea7037a1fe2126c37502960d4458541a3848a2d520a0c0a11d7a128201ecc6712b23a9c1268a07007a050c31c8416807b09344ac81a30232259c13c89990282272401e824307fa260413588ea828330a413c89591d4e068c08c806b156216340a08a65030606b41a8822d0dfd09e61f881a284d7101451b8ba2849b38bc1318279059a27bc12682610ff22f4c035807e849b26044b3838103460fc44cc840507f624b45068545185228443d78a3f075e0a3419c41dd820a050c126418d88360e0467186fd1b620f1c3a3859d07b206320dfc1cd12ea077413581bf13dd0bde3738846846f0f441bd883b108e1e5c5188a6b078e10ec21e8baf18d20dfc18a823705ee008c37e41bf92ea24fc443899f091e102c0df895b0d9a181c30941bf87a21b340df432f882e050c279426b839a24fc3668887133e100433389ee83bb191c0ee843912ea240433881cd127e1b34443899f065e1f9c13583d3124219ac2c484018d9217e44f743d3839a24fc443899f080d09ae3f388df065e073449f83d10d9a221c4cf88bb00d627bc205826b12b606fe0df86c884d701fc23d82d1105e3ecc150814304d50cbe3f38363124218f419d81cd127e0f441bd86cd110e267c20387250d922cd445d80e1108e07940358a31181e256c0a3817883bb10e40e6893f12ea10d40cb81dd0f6228945d78c690c8e092473d86450c7224044de89e91cea0d8c1e941dd8872073449f89750c8a18e44de89e9065e0cec0ee8f1b13dd0cbe0e6893f07a20cbc21d43d3880237fa0eec1fb03ba1622197c40b13dd0736041813b827622ec118802d131a0734787413b8afa04ec4f78433065e0f4a219c57d13de0fc41e9c3d3131904ee0ad8f0d120210cc4c68201091a24843f789ef178a211c518813b087910ce2be867106da0fc433488b908aa027404d80bf094210ca338c63913d119a61f888b90e8a11540ea822883cf0dbc0f34667886a0f4e07f83d2865f364c1974665839a22ea2f9c62b044a001a2f7c45508ae084c26b457d827e27b227cc0cb086102f6189830d017a09a60ea8268891b0fec04189e9108230f4787864915d627b2231c213044a02921e9c083005a221c4cf89751b261b741e988df07fe0ff44908407127d0f4e35b89750816020c0e2802c839b) (ReplayFast.packedGroup 6 0x24423d881880cb025c0a389450206029403280c9029b12845824103928a025c0a381430296159c066806b00be128c49c88190c8a11ba066c2a1173a0b4431e89490c6e013a064c639128900ee0fe803b07d1018e0ad809700c601fe016894a80c7051c0a1814b0ace0324035832f00fe00fc40c827b00c6040c16740c98ace128c49c86450aa9025e1df80cd05420a7404b817505b2233406485051dae02940a6881882eb025c066829d0542052c2b382d9119a1a9c179817d02f201ac29640978332033405082a100ba10c40ea809700d62b9a066c0cd10ea2c2440c40cd80be05d47db8273019a1414320893082eb017c0cc811702f218a4168414b830a05d42c3840d0295066649f80691295052e0cc8185029615ec0f184ed042907c603488ea82eb0614612818517ba02840f88e9502ea004435c824c83e306640c2814b030201ac0328bdd054202840f880a4842b06640c2814b092e2f7415080a103ba2c2c052816f03e3078c0088c9283bb019411081808333305c0c240c9919a0bcc10a40639d5a0324031418580ba263c4fc81dd128206644f981f1030a06ac25180970aa907c64c783d112ed06660cc88e100ba263c4fc815b0c0600b408981dd128207c432786390c9226fc135820484830dec20586b71076211c3cb8a87146217e43728321099107c602e898f13f2056c301802d03ba25044d1888b0486273c5e241dd83322e34470419980ba263c4fc815b033225040ee802d13e6039c2c6864f137d077602e898f157a2e3c1e781190309066602e898f13f22f144bb816d908e29ac518883b0f2e3c6c0b6819918d1061603489e482db102c54740cd86a605b204bc6b900ba18fc3228639138e261c4e18091012e2d4c48d81850f5a11ec130833b0c7a24e40a383dd019a30340bc40cd822e03320c2c6450c7e271c31c89c3012e2d4c48d805d130e098c49c83dd030a033606689c8830b017432289870c72270c1318939028618fc4e3809703e2041c06f89bf02f207445b0863d108e0b4c5358249175e25ba04bc09100ba261c02f87ad04c6050c49c89c9012e092413a82c512360eec1ee8403019a041c06f818512de0dec1e48ccd175d025e02f80910f5a2724131893900ba261c04b80cd079e000474440978286041c06f83bf00ca025c0ed82cb02070a8405240cd80d226f204bc63d058e3af2048c29d066e3af431e405d85ea017418084d705a1017602e83b9012e0b0c15086a508a61b3c22d405d85421a9414e805d0a8a025c21b82c10302038401b83bf0c560b8400380cd03ba040c1a7846b09b218fc188879f012207f429641dd8c56029c2018097049210dc0ee8275057a18fc376820911d225fc1ec8240857b10dc37682bc83bb10dc3768048819b025c01b829d086e03340ee863f0dda006a066c4370c7e0332170c3bf088e0a8435286310582025c1cd80370586020c57f4241848218fc4bf42418d720dec1cb863f0efe1e1c44d89b311d224ac3cb8a8714960cfc1e383210dca2b5416d898a819b1bb44a4405d96061a9412082e100ba20bc06681dd028624fc160818101c2040c46f82f905de0eea17cc9ef110e10dc35c80970492100c31580a712ea0dec13683d90efe18fc3cb8a8713da0f240c5818701222dd437183210c3612b41b24091892e0242177c097058610dc22d863f0dda27b202ec2e116061a9404b843704f600ec01b803305820bf40a3814b09ae029401f82d100ba0ee45e783eb0a5a07f417742e184822c0c04b843705fe0be401b82c1028e135c05282d107720b845e74241812e09045ac84d7060310ac1e142f985fe0be421b86450f590bfe21b81f1007e0be458186a50b1a2edc742862d09ae2d62177c03f007600dc177876713d90bbe2c6842d05fe0bbc26084f10a190bfe111824303050be60a1810705832c3c352817884db0dec38341af8412116a048c62b06d6025c58786a5058205e401b831504b209b464c8309035e0242160c097058a019431583ba857b18fc5064091812213f405b4171870e16c20b7c06b08e2060204bc171012e001c0b7862b088a0b020b7c3bf057a0a840b8816e857b05c404b8007057a135c22283c282df051c1dc8bcf0149025e04b816e82e73afc104417182e20be415086a502e60bd40c0417382e20be415082fd028e05ac0b942fd8d4a0bbc387817c85f31cb416482f580ca0c6a170c6450dda18fc4e3417389ae0b4a0b8c17106d61124311417182e605c4229862b058301941694173889e0b040b982d28583111c1df42bd859205bc03282f48187157429a80c30305092e01589c684771ecc21d4205810606944f682050d9a3d6405d897f0d92211c53581a513da081437f8e4518d1081636686c91366226c4bf85f9141907a61108211014906ae035849b05f200fc19741a5816a15140c8840e834306ac113401d84420f7c00e419f868a0cf41b2419d816a00b4506413783620a9208ac5df09c9043e05d83b5097502de1b481e909c902b612186ff14c900e61f88ae111921ac44048039022a31ba054c2430b09025e1ac86a4808f06d401881b68047025c1d981a5091a106c20884030b9a159c35e804704921b2441d828b1f823fa41d480a911e622b44b486d712621c9401180ad12fe1954324810f12de25ec1288ad7026e25d2056c6ed06da297c5e786f68153))))) (q (q (q (ReplayFast.packedGroup 6 0xc049805f14c226c43f8803700ce0d8454a812680cf191c033412781060a12033c00314c2024c4d887f111da09ec31c89268007017c214842b003a051c03388a70ace24b448986b70c56029c2018055074e1b2441d8847107a2a1c3888a2d0dc61b946bc81af0b8e000c0f2821b119603c42d581611dfe04ac15f86850695000e02f842908560074093814700ce18ac049845d00060dc42ec40678d4a019a0a3c92d0d6e100c0a34127803a24b435b8403024e051e75d8922824f017c225842b0852024c03381270007017c49686b7080601542a2806301f223b400181470d9220ec54386e50b8e3b0c0c241278c7e02a6376892a80cf3ddc1ba401d80be082402f80670c56007424485970b8e24b435b840316e1019e02f81af00cd007600e883d16c2248a00ec923003a229c049824900aa017c51681270152038465a85a102e60554104845682ab015404980370a8a017c112821d042604940aa8f4f010628ea0b9c0550a8a017c2148463000623b403183150bb1049e5128055079e1fac093805e8153007402f80a9085210ac23181c5125609640b941c580be01542a2863f00c623b400183a1028d02a602f80678152019c49540a984b2115c054845480cf017c1a8865711d9007602f81af0412088c238806708ae10ac31585df003906be02f81af024f0fc4487409380be024c0d78735121d024e09381c500be244c496862b086a245c4338225043e086c45388cb0126243c1ec801e838b017c093842b03b2071402f8127122618ac05384030dda24b435b805500be10d448b8867125618fc39a890f06f61b2441d8847107a21145438a6b145a205437286e31ae635e42e5867919ca0d9427785a9076e1d5c4ed8c83072a393430988ec83b3017c104805f024e10ac0e2c45d000e18744768657125505ce30e845c824f049c0e286cd0d9220ec145805f125a015453083bd077e248c095817302e1071604981af121d049e049890f024e06be1e781af0e4a0dec48941af80be015407e83f71195049e049890f00aa049c46580fd122606ae1bd83d90e49049e04983bd00be243c1df81710356114c02a8545028e049c0d788ec824f114c02e81d909ae049c0188d54835f195c328892b124e1a7430841ab80be1b3436488470e2204ac0d582a1053e191c47641ab8d4a194c23188a70b6e232a0b8c32908a9039e0e980a48153084c30e40938e6a017a048c05f0c9e19142c9892680ab0154487805f12420fc439a80e714fa0614476405592421b3402a86c90122246c496805f0c5610ac21484031076211c5438a6b0caa24ac30e892b0002244c366805f0dc61b9433c85c701522dd449181711256000402f8083035614ac6308581114e2f0c04988ca835724ac000873681531bfc231841d09c9024e35a81c481230244476865711da19441a681aa8123017c315842b0852135c031863f125614c405440638142018a02ac92d00be0e2c4908435122e219c0bf892b000206bc02a805d15be1ad4453845511960f3c00f86ff0176024c0488b0e80ab020c490892d193e2f144238a6b00a906be48d81af03bb196c47641c5993e01520d7c6450949045e2bf81168357196c328891b1576249a0bfc0830c92249a0b5c6370949015660585bf12260dec041805f00aa0e441ca88cb079e03840ba884d0ac63b2c01a85e280bf245402f838b1f6e05fc0b5892082ff017c48989150d9a245c433817f0333020c01589270327193c48d417f8d9217e4496405f80be041e48d80cd8106193c493405f922a243c02f8921019a041a0bac57502e905ee0bd82a4820f248408388ed114e05fc0c9839f074604842da81990c8e129a0ccc57f0daa1d820c9c921020e23b40bf8185830a1944493418584de375a0bfc10d074628ec24181758ac605c62df8c0a820f229c15980e70796244c08383a30b5e015c31c8171094a100c0e241718d721aec050860c820f229c090810d0b6a041c35c81371891041e453810d024216d40738913020e07141e5410788062fca073cafd020e0e82066c90f0b1a039c06688ec80bf243c48a854502e216e448a80b50a8a0e7c570805f005a24b20b8c3cf02d701a44964147921e051c465814d8b8a302a0a3c9210b421cbc0a1c3d91225045e07c82a30ae20784276410794fa04843f841038106249a066c0cd0cb6246a066c1190b1a1944772892680f308641218299099d01de03c8077070205c2064c209117102a637685588127082404985a708b5024e11281ae81233ca47a0855e80ff02842528063885618ac26b8c8880bf098413f826f0fe1009e013815b00fe018c049809100be045c0838819053a0b441b78b3280c702440318147004e05344a24093804e25140488063028e033405240638122018c12181dd16160602048c05f022e041c40c8027128a01ac0b589390c76136a032c7690b75017e03180a8804f0244032805f00c6009c121811702fd009e049893f004e252a049c06500be002c031894916a603240a382111cfa3edc121819880cb0194048c143028e024406489488123252c0a5856702b6024c49f81ab094618fc2aa4065882e18fc4a580631292024440c80650486041c06f817d043208440c94065927e01a41e78064812f01ac238828280cb08bc6ff4063812e050c0a3806300ca06ac0a585670946155459f80c98c7a) (ReplayFast.packedGroup 6 0x19440d4808319a63d345038023076a06e44c98087021e071617d8f7c821f008c12c83b5031a043c27288c11e1e171c09a88310fe61e545cd897a837306a43288083140e008c7a682b3036700ac0168f0e83530a4c14680830ca206a20d7c1170b2106a67a682a513e506662e3841b0dd106562e685391a1d064e29c81350ada2f6a0c6c3b50a6d061600c800f002e11aa0bfc37b07b231e204fcb59013d05e61c0841b078d05ce318800282ab18640508412829b0d9c0014147929e263c011899882870ed42ca413f88ae117465f81df0656029208ec3f50005042e27383f5119a11dc00141078c922392081cbc31a89035e4c98a0513d22394376851080eb1774118406783de080c257405780060044033805707ee261c1fb896907fa24cc2e182eb01c9015e03380110006015c4c3808300e9034e1bd86b70836333c36440ad86460c7203ac9c300ea1bb432489c680eb01d44b780e1023e124449c4057815a015c03385c301ca000c0708cef092237e2066c49112fd02b60338a43015902ce4638023117902b6676805780ce000c23e80ad016600ac02b82791265015e2e180568167170c36e8969109a038408f8491126502b6783802b08fa000c05686ed01663154070811f019a124459940cd8d7226044bf89770d9219f472a883a8167000c056802b08fa170478385c31872158c37680e1023e047408584d9019a25044a58023094e24ba056cf070056170c11880830dba1adc336884d01c2047c08e810b09b21b2441d8a87015a02cc066c4911c2225ea059c9410046377c4978679055102b635b86c910762a1c05689411c4a2522056c49112f618dc4bf409194d6021623b896880cf263403c89ed13de0fdc3768dff039a24fc4f4800300ce2f1203cc083027d019e4238a6b08ee25d202ac9e50046256a008c011010600d632789e880430f5c1bc86cd0d9220ec4238a3f0f2e2a1c5358b9b07920e1c3728d790722034c2ce825b085d005608985c300f2086412180ad148a06cc72b401180220fdc02a401180aa004404184a91eb2170c3768cf1023e01d2008c0550042170c254838b00ce01d437680830abe158c01a81bb037210541068653043611440428be70a4606542bd800b002a004403782890122192c78b4091848a0b2203ac5c30106124a033c0030c9e0bac2f940218042015202bc11f0ac5015604184268043082410e80830042193c7be40218b861b7461e884d09fe13940858a45036d000e08380211246000c488892d0046020c4938067122a08243248651125623b41b68cf70b110086033891500aa243c010814d00ae249c55f80550042243c0a6806700ae249c00189150dda24ac476864309bd015e03389150dda192449540218006244402b8587114e15fc49084890ace12a448b8867119616ac07881f5125a2f1441d8847107a21140608a3f01221c44516881502c2059c68e8ad50bd217b409580210d66171c059834b0ca20aac210829480ab01d402a8143119502a62d580f7178a20f406086ad145a182c56a4055832e015c2bf89210b0e229c03a80670006244448b88670106249c49689130836015202bc1030c7202a4465805700ea0f3c00180cd0286243a066c3270741015e05488cb00ea244c1ec890f079e015a054c0a90199015607b83790d7a2f1441d8847147e1e5c5438a6b07620e54096825f0f460f9c37280550dc5033603389150106249c6058ecb0c9233da054c92d00ce2454054863f1226000c488862716bd01d60e58067122a05fc49586ed00ea243c0018911020619444768adf019a248464b85a3119612e4453407580ce245403a86ed02fe24aa048c1ed0846024203ac0cd028e0554490814d119616ac0fa80f10006244435e891710ce24b44898bc518160e0420d883b108e137472d8a3f0f2e2a1c06b874f075e0f1c37183210352198411e8ce300ea33ea0a6c14d00ce2454041892702aa000c48883f10d7a1b744d686c9125a193c41d802319ee18fc48d8a3f150e248c0b9852f02eb03e462641558106249c0c98083124e055432888ec82e7019c48a83f1000624446d089ac82ab019c48a82090106249c31c864912562b7c1da80871171051e4538067122a0fc402bcae1028e061402b414780ce1cd448a4101890a04842b040cd925a041c0338915000624440668101124e192449581270046045c49141278dda1bfc075810e8203120c2a8860e819b18e40814093893e157a048c131078a17440e7406792260244049893716ba019a049c0031222024c20283810d7a1ebc51f83af150e1e5c0668101125a14cc19083c70cf608f416e876f0eca195c25a4101819a000c4888093080a0e0435e87af147e0ebc5438797125a0e042998321078e198411e85d6819b000c48884050702024c3d78a3f0d7a0ebc543861f0a6624b2061c11909e5024e0018911080a024c6ed88cb0122170c03383d1087a080445380cd0226246c2c6855e80cf15140334093834a0664490402d816a00b2048c1a51241019e066891b1242243c08f817480bf1af40bc812b107e1c2a02aca9d06462e6c0968381055e1af420c8651163e08d40c6868104a9007606184ba800724b4489801d0006246c049824900be017445380550122243a02ac05506f617da00ec00303ba246a001c055003a000c0338923125a17346c5810080cf)) (q (ReplayFast.packedGroup 6 0x1c6138800280b30fcc001404987da000a023c01b1216020c669401d804602a200dc01b11d226cc44d8047086a00740388059129201244b2805d118a007c506404980b225244bf837b00e2006c474804903ee2312024c059129225fc366801d00921b2441d8a0d083612344fb80698b02035202cc0490432011a00ec01d12ca016402389c700ba193c322815514090166254824b00910076024804704420124023801b11d2016407080ef118a088c279822304861bfc104801c80b325fc00d88e907b20e045b54049809225244f6897f00b2006c03f88e88093011c55f8a050c9e271c024805900d223144f6897f07021af4506841b05c6126407c819313ed01c6038897e80ff0e041ec83488093020c024406980d20fc40234059808e2594041805880e3006c47483db07b2000c596894880b33d64024807e808f265c023897f00b2006c4748205129208e41fd80030d2e283202cc997003623a44bf83d500b101a64f18240808f265c00d88e912fe0f54023805993da01a4506404780b2011c4624059932e08140d48948808f28344cb801b11d2053c4bf401b80b2231400d8997040a02d44a4843900e1006e023801b1291011e1fb8081043a082414b86591c26020c22e8a0506be135c32781db03c6271c0db804709ca0a9c047408192fe01644628a0d178a20ec5438a3f086a1adc0cb89b3113602044b2841b153a04e414680e3049203341eb8adf0595038e01189f7178a211c5358b1f01c203dc4f6884b18c63d5a040c37b00b223145068bc5108e29ac35a8083140a11dc071839501c203dc4f685c30102112c31c84a481c7038c21a8059118a28345e2884714d6020c502847715be000c35a871104920e3c0bb86cb0d1905de0f2865302c204ac58740e3886a01644628a0d178a211c5358083140a11dc56f837b0e4a36241c880e113da09242e18081084a194a066c37b0e4a038c079841b178a034c41d83c505e210ba040c43500062b7c1f98453037602043154071847227b202fc949040a265a02cc05902222524102899700ba25941bc805f0d9a038450680230d9227dc41d8847147e29ac1ca824900e2100c380828d019a0b240bb853b12fd033610280cd15bd01c602c80e1022225241028997048a0334001405f80b204444a48205132e0fdc02c8111129208144cb805d042e0824041813f140a05bc7aa4059833a265c10b83f700b2082414b84b908ae06d40ed84d680b306744cb8a0d00ba259402c81971366226c02f897f0043106c010405f833a265c02e89650d7a01c402c83f70d9221143ae883b150e1e5c51f8a0d004627dc1d689c70b0227b41bc821702b6065c4d9889b00062204201805f0e161c0409c805112fe14cc6bc852f06462b941e6823d0cc2341c16e876f0ee21f0c14084d4833b081402cc059129101c60388a05033a2e3c4a4419d840a265c10b817d02561b34506883f040a265c02e82df12c901c6301819d13da09344a485610abe01c420481ad047308e41cf424d833a27b43018205132e085c2798f58848b0fcc440419d8c0606740c1806b1eb1090657e86be833b15143018217033a265a02cc43915c201641ce423994fa0162110c94904331ac41f88a7d09a60164637401b87de2db457e8ea50035085606d80f900d604dc5db862c8423253c0a588f483f3040440041ef914604d447041ed880a2df20d4c2430dfe38aa0c5c08313e506260e6893e830f27a44f98f8311c903ee54e897a816702cc452407780ee0842059c3f10d620fe203bc15d00ee22ec04188c11156021c05981ed03dd01de10a8003115a06a445183db02ba22ac1c088c708361d0c26e808311823dd4043885b116216ac32788b50a4a08645bb817900ee0e1c0c3818b03120b5c16d85fb0bc211e407d81f9156908663cc88530ca21b8c452867916f506a63a181a9118a1bb415b4215810623043a181e70c9223120f3c67707ea1bb41b3823f19fd073e01288ae83330fec001415d833222bc0e7815d118a18fc32a8218839f057418588c482bb020c460815d010623040cc88af0dda0db40e784550c56079c0f741cf833222bc37686b5114622b404188c1039e22ec04383f107ea22a400180fd04ba09b43c38a4b183222d431c820e839f073c10a815c83cf1bb40f3820e842b066445788ad042a0fc41fa88a90006020c4608477144a20f423a86c8843301fc45a4215833222bc10c88a9042a073a10cc2b3152a29f42584215833222bc32488c506da000422a80070c5610ac05f86390941084e3158454810f021c108c8c50353020c12b4199804a231a043c0831182021c0aec6511149021e11788c7042222bc0ae81a9115233fc0018083118222b436684770efe2a1c0f78211115e0db41da86a90cf218e4043820f09ca066445541a987e208e20aec2fb0e85009642d88b102ba084410988ad0816085445481a901062f14012883b108e228c5438a310b86047c5ba843d117a07946318634804b22b42058025042106a6458885b115a0854454821107fa06a4451421582da2f12109c3cf02ba22b41e883d51152304c451421182ba020c01588c103df193c45a416d82da0f4412041ed8e863e345f441dd968e000a0eccb450005073e04188c0835306a446341b98cda17720d4c1fb079e2f144238a3105ce10f205dc0bb0dfe3b12087c2930566) (q (ReplayFast.packedGroup 6 0x1d41b486aa8127074c2d2809302ad00fe01e802f045e17741b486ab007a00bc04180970bba03fc01f822f039a00b405b80870dba0ff409d8369024e045409a80cb0d4104d60f48441033904561b48ee906de0d6c04581430a0211c424a40b7805e05b411786dd07fa00e4078802f12d204ec1b481270d421aac0658143091202dc0ce809b018a045205bc02f131e0da4093822f026a139405b85c7094a253c0f683810f2504d601e86b703ca18a4252894f026a07b41c0873882870da42878398807f08bc0178159005e020c01e802d126608bc07f86dd079e17741b48097024e1a3c0a188f504321aac12e803f067618f43278087130e03dc27187870f0a292c3b9816315ee263c07c848906ee15c20b1c46d0c1228f42804143805e020c01e8651012d049e041818f076a00f4017822f0bba19b419940eb845e0a5c12a4097932600b44f4402f812e00bc0418122805f020c04b802f05f607143288d60805f025c0938f0f045e1a3c0a18cf5120e1b747a683cf07e20ed4075802f031a25142728f7d016e27cc04385c70bbe078411583bf12c1050e04b81271e1e08bc328864f1b4a23ec78a83b501d600bc0c684e51ac202dc48180870b8e177c0f0866d0b160f3c1df822b11e1049e0418123024e3d3447d864f120d048e31c80bb8c8e241a04bc22f0d1e020c04b86450c7233d40d289c2812f08bc04b86ff0106058c21a854500ae0db409381430d561b741b483f1001e005c28a819b024602ea0a1c68f019319b40d98cf4812f1a3c0d381bd0cda33d46c98019001e005c234846b01c6193c3d681430aaa0ed404b8f511a5a130c0438051037e032440c41bf84ba0de407b839514d232020dec36d045e0694355808306d206ee7be81b38c9e150a0d3c36d045e1a3c322863919ea069435583690a8506961b6858881930db406480eb08c6089403781a283371bfc121851482b306fc4c6411f823e00e20a3c15911e6066c0418147120d066e01e81790d2e06620bcc3fd007105661f888f4822303840888c010071051e32788fb0c0606cc01e40dd87e204ec06e84ea807f00fc07e86cd1652082a01fc1cb0c0600f42a2802d02b205e43278987033623d401f83a7028e18e405fc58700d603e42c180be8337180c2a2802d1b1900fe3018545005a253c4cb88f5042201ac2b3819b007e05020cdc6390aa905e601c86030a8a00b44cb8297056a05b6327898682b300043288264826f05dc6b0411382ee3df2085c1b5023a1172083c1130071016602c8038817b05dc2c5404f87ba013a01ec03d034e020c60340958b0e02fa01ec03d0129013e1f18057007100f601e894b009e3114118404f84f208c201ec083007a30fc48640398072041c474403991a2020c4728bb5108e29ac02784350216013c376803911be237478e8252809f02f447588d3009e23345da88d510be2344098c16d081608da06dc6b71ae5013e01c88df009e0f2c0de404f809e232446988d10446036c20588ea81b70d0c06d412f8232043409085b50575013e469810711d2234409788cf094a028420b81df09f2013a097ce2f11ca00e446f86bd080a0e045da883b147e0ec4095864f11b2173c14881ee81b708ec5418bb4817f01ac09b80db0c5902b651f870b02621c0411a86bd150e36a40cd81391ae21b8c2d48159015900e62a28039079e02fc46681f109cd02fe1e9803911a202fc08e82f7176902fe301854511a600b44754039817a0694469810711d223444758245025e233c0bc88cd095623945da883b147e2a7414686510956239437688c900720db475a82d11172115405f806f03aa08a407541798702106c05e88d510be0f5c5da883b108e28fc3cb8a6b153a05e41c38a57040e198c16b82b9096504be0d288d3020e23a412288d1025e06ec46642458dda08e40a680e3047e2372097c1a511a6041c47486ed02d202f42a28083074204ec4eb812f01b2105a083c083020d06ee1eb837b0a8a2ed44238a6b0ba62f8402e88c8817b020c0dd403991920db446886ed00ba00e44668bb5108e29ac23b80e304720474126845d197e09a405e8193019a31da097c6ed086a139c39a8a9502d204ba0ddc63911c905ce08e81730d4a10a40dd8454827709bc041827102760694122800304e719447be426f81c6066404182710276069411881d904de23d42ee8081047d09be001826e84e3020c0ec85bf1efa1944137c24b1ac108ae11585a284db185c1fb88ce84d733d47658f7c82e305c41df412f84ae37aa076c0ed025d027e04f82d084cb006c48542638032098a122c651048a264a074c53d01d21532047c121011e0e72131c017001e16d440f426182320aea0f3c4f709f6156a001c1e70005015e174805680230ba4008423f847e000a0dec1bd000502f605e800284bf121c001425b868e000a0b1c1630005037617480dc84b3339c001425785d228ea12ac8850005093663d800284972cb400142498c9a000a122caf9000509063178002847333fc001422385d224da110c2e905c908765a4800284332bac00141f7860e000a0edc357000506ee1aa8002836f0ffc00141b586be000a0d4c2e9050d022e174808a833b0ba41b94193861e000a044c089000505de33b800282ab0c34001414f8626000a071c66f00050336139800281530994001408f84fa000a040c3630005) (ReplayFast.packedGroup 6 0x3600680030dda0064292866d00ea026c60186ab0d420d7433c802f098601b4352845708061b34302402f8cf2012c00186ed1bfe005424c80f90089001602580030dda37fc00a8005005e018400785250cda01d460186a10cf2013424c8045808a01540ca89f30ca2240a030c0610a4a003a030c0150dda003c336848118061aac35085ff038205a429384be805f000c376804b002a03e400785250cda043c24086a109863e4c60180cb00a2018415282ad0e6a057401781f500e5001600186ed1bfe11ac23484d9100201a417682a50196001415681fd06da025405281530af6078c0eb845880d3012c00180150dda3d440118d2302d2155429384bf098a14c4036404b8dda000c03485bf002a1b440c28017001e006403a804d00960cd40648f01055a008c1b68817052203740a940c98dda0116315804480d3005434786dd0aea19b467a855b030a15fc7a880231a46001632885551ac1000e34780c90dda001400180830dba16fc0dd404f9db233c2001c00301060fc41c140038106013c00181ba809f020c7a680050a8a013c00a86ed01ae097432788fb00d2045478e854880d3266c43f801f116a01742cd815f12aa1dfc011841b00d226fa06bc083000a1514347843501ae241c00a86cd000a020c44989ab003e230402e897b12c2008c20d86c913e601a441d4087820601da01ac12708b9001604180350376020c00286ed039a005435b86ed0cda043c0ac868f0d9220ec423883d108a28fc5438711145a20546af80e90c2a021c03b865b01e207d407a8516810f005437683f10cda05640ad8ae102d22a541cf80e1006e04442a984d9112617cc4b084730d620a3c48340058dda0fc4336810f002a07340ac896f0d6e1b2441d883d108a28b40438169000a2552043c0770a5203c40fa8cb5134a26fa01ac6ed010600541c180350a8626f43368159021e142c001403581060e0c01a86ed01060054347864f19ea3df40438159021e30f428586ed029a1aaa087c115021e1b720acc5a10b56045436e414f810615e2042c3cf1a6e021401c411b8072033628386dc815302a4066881a811302240a741098236042440d4157832e08a20a1c197045904960cb81248253065c094408d832e0232045c197011500e60db8038827f083401c4135835a00e208dc11b007104c610d8038824f085c01c411587ee00e2084c109007102260448038821f171401c409b8dba13d400b800f003211a200fc05b003d00ee04d803a81d7199405840e786de0cc205ac1211dcd015e00d8f16805b00b402b40b180ae263203dc4011099019e121856480b7016c05a85bd00ad016e0588649040a005407380b10d9a1b244238a6b08ee25ac7dc80e701621b34364884714d629541be854701e60804388804106fe28c421e8775166a0d0c1a2825d00f6019c64281c30e2a193c02d40e780f6039c01c80b500ae03ac077c02b1eb1039e01e8039016a015c21a8201178a211c5188f1b0b8606dc13c89ac8163039c2f9407b80f600f42f2897a80f707cc077807b1672057a03dc1f301de3ee436685990e4a1b24201831906f2211c535871102ce0b540b08d3f016201ec09583bf12a101f674c803c808b05c41de404380860114166886e80cf0f74366839106fa214437c871b033e2cd421d820300ce0c7c03e40ff8d6e359202bc057007901e60e38ae480af25d403c83d5007210d47b0893f079e015c3a2890080f3102c03c81911b46293203cc43502b201e45d040fb8afe163c07c82a30b8e04ac2f581650a2632e2073c893135600f406fc131178903762c68214818b278c062839d04ce2b8440040c593c604143588800816f10d455c805d041204fc0b78f58815f12444bd40a387ae25ea008c0ef01ee004401c4097802a3342049c24f068625ec35e8381181e10143d78a3f021e0eba043c3cf012e27a400a83f7070a00e203ac5311f15015e041803f8cae19445028015007a194401f899300ae2f1441d8a3f00ea021c4b0810f01f5021e1598f150cae19443238a050dda09ac06e4075807a01d45e28845102a056c15980571e2a00fc32889930cb6270c3238081148600e40fa808713e6129c54085a1083e2a5439a81210351021e0bd857f056207e2040c9610046045c4f940758566015c78a803d007e19444c98657140a230437683f102d225840878305107628fc07d4057807a2f1401f884714d6195c3288a05132625ec5f180031ef900fe32d86510cae00fc04189c3007a281421a81b9002a025c2ee85750b7e37c44bd8d291f46216401c8a310e42022201fc6510316191c32b86510cb610d4041803d012e270c0d78a0480631af441f8a9c805f03c4077893e802b00f4117802f0d6e049c0dc803f0a8a1bfc01580750dba0da41e780b7067603fc0f280c501ce00540438093022a00c412a8b3500ad00c606281e506761b741e78039044e028c0e880310ac6037c2458469026a076404081431266261c47a832d015d050e35b8b34826b31cc110819d04ce06c412340318aae14040fb803101150456265855f03ae068200ac0ff016e00f401781b9045e00fc37f86dd0056020c121801503d2157c0ed811918e5039e05b80ff018a18a409383bd077e0a7c07340ff807a00bc0dc822f007e1bfc03a836909ca171c350803d0d6e19e46e686e0816f08bc01e802f0372)))) (q (q (ReplayFast.packedGroup 6 0x3d62006c00700162514104803d001a2f1441e8a2d108e1c44535883b147e1bb450289ab112603dc58f897b083600c45cd80ad046a04b467c81ff1c6a1bd2009c17701110036003803d0412008c005894506f21bb450286cd1182061c4bd82090d9220ec5438797147e20f401e8023083600c403e8b9b1af2036c09c8da900f20f3411e82dd0ede1cc430083890279001e003803d0016251403080131356017c449801f118225ec02e896100fe27a4006802313e616040f38f7c800f004c08a802112c2001c098813f0c560ce2008c0111e3a317c4e1402180b600f4030800b128a26ac449802112f5018600686d3002a004c0058945016e0d44460896106f2017c0a880ef13d1004e009890680bf002c4a280a300b7044c00640138026334a02ac63f0caa03744e1400d8016251400689e912f60dec7be85bf0dba0f3c02a8a050e4a03840728b3c80ab3df40028123180a063a026c00b128a03f40d5400d9efa043c005894501fa25ec1bd83d900161c944a2400b8056264c1f8800b001a162c7be400d9efa01540068907009a00ac4c9800b04120fc42f7897b07b600f400a8a0506a2258435e84030d6226ac26e8a9500f603844f48b5f0c7e20ec41e8a3f0f2e2a1c5168a9d070e036c6d4859f00ca0a6a02ac02b1326002c1f880bd1ef9003604b800b80160034025804d8056264c3588ea115290036005802b13262a540158993000a3a8435880ba801700ac4c9800b001a00be376813a801b002c502824b0605002e0058a2d107a0034502804d005e2d7c4b0402f8056264c54a8735005e036431f8416809b012c006c04d0056264c00286ed07e20db445c8a95073e115401781d5020a055c04e80c70ab1002e0158993001a001400580ba809b00ac4c9801382460012005c02b13261bb400283f11356224c1b688b9152a0e7c22a81d501c200bc082810d01b223040ab89e9013a031c2d58cb5018225841e0801300150036015899307e2003402689e8801b00ac4c98e0d001a16ac5c2854c801b2814015899307e226ac4498845102a016c02a89e900be23040fa80f1185e32d44e189f301822584006863f06c1017e015899307e20314025405b8b5627a402ac02b13260fc4026ca7d073e00bc025ccd3120d0116124813f026209041094033824231ba017c27704ce2002015c00f0079009e0c9815500660232012c6cd064207242fa400f801e00941c18027112626ac0254027886a00b402a864900be009c12e802b03f602ac0af402b805a015421a864900be009c12e805b039e3c74083839309463ee435b86c9005e18e4423855514d62ebc738402780023ee435b843501c6009c01c81fb02be3c6c69e80ab0c9e102c1bd87af133621fc3cb8a8701a1009e02286dc804b00b4015802d001e009c012805b178a20ec4238a87146224c42058b751372250478e857f0ab611f46774027801e009c44989ab128a012e06f897a804f00b4013804b0c7219445b081171205012e01680271ce2102c2c68847146226e402640278b1a012c0a580270b9a0c1441d8a8701fe057c026cf1d00c1012e025892f129a21bc4a880de8097012c2c6804d00c3041c2af404d80463bcc15986b70c6607ec21e87af0f6218e451f8797150e0d0451280dd19be25dc4a08baf18d20dec23b80d0809710d4022c5bf0bb9003e0258045001e3d340268055802a3d62026c4610d6e00b40cc8f59002a01343278055120d013618b896e808b011420588f30ca225ea025c04b005901160078ef30806063c252400f805a003c022804d049601540bc846108160e92026c045005a0134040843500c2073c2c68119018601ac02a855f026a3a0436c86db02861924073801a80c33bcc5e288471462080421e83cf00ab2bf453e812f1d3e15ca026c045005a092c252840308c2012e0bc8019823e0e82007c0450032009401686b7178a080441d8847108a0a2c5438711102a003c2b385cd1a522a047e085a10d6e039419288f301c204bc08f81610fee08cc076400f803200945e28847146200b421a800f0aea16fc5f4856312ee351c08f4045805600b200cc02d086a163408c8045009601340bc814703f637dc3d78a870ca200644bd8e9508162dd44f9404d988e00b2025c02d0dfe15d40334045805a163408c821d0202157c05c8572806f18e407d4029829e23d200cc9610126264a00bc0a10595003e1318cec80170b0c3544005807a000e3768003000a020c0058f350da62acc014400b8016000c292800f0016000c29280170006001408a83f1006e002c2928083008a00a44208df919de0064107807f1039011607280170a2a16342ed400b800a1b4c005402f8d9a1b24513859a8017020c3768c03001600a61398d6080171bb40018005023a045401b807518060114355844d019602941f88015005e002c014808b1be2012c26385871695012e25e806d028a0524094817c8053120428080290985002e00581331d1e11bc2938f2b09b100be07c81c1005d011607285750ab63c6426181850a022fdc04540378daa0012017cebd001500361cf8a9504ae00dc092400b8016008c4ad894d02fe24ba005c9e512ba25dc03f8940800b000c376800d000a002c01780170a4a19b479a80750dba300c06584f5098601b40b482ad009900be006800500061bb400b85250cda01d4601802f0d41) (ReplayFast.packedGroup 5 0x30ac019881c802b005400bc68f002100560238015008e00f402b801680373b546d240198dda073200bc051007a015c00d815b007e00ec01e800f016200644a780b500a6129405081411d7a329431e84f90862005c04c809d07c212dc0374019807a003c01d8019003600f40fa8007178a211440a88470e22008c4c780b1006e05b200dc01b00ee00fc01d838b0dda2a5c0c4401b8036014601e800f0885006e01f803b007a03ac00d82b307e21ac405989e314fa09840288469073a008c2b08581178d006e01e800f007e00ec0758019000e073c3e386cf003605b201dc05b007a15140168007087e00f400c803b0566013607881f50b562f14423883d108a1c445168815071900ee01f803d0a8a00b400381cf00761f1c21f403b800e006401f803b0ca2051a01dc03d0a8a00b4003864f130e018403580530076263c0118141129d00ee03580950b0e013407c81a31d0200ec0a14061807a151401680071ee60e6c327898700d60b3c31c81b08033016c01f817900c200640584061807e00f4007817900c2185c02983a1007a042457e88f50cb6261c0bd846f131e12642e681ea80c3014c01e8007178a20ec011898f02da25a45438a3f0a5e05d45cd405f802a004200fc98310ee007c0e7405b807a015e00380558c72000a01fc03f129200f4003800f126618e4002403f807e014c132803d000600f40078007178a024442340538c72001a028cc4700a100d602c81b500690146480805d12b501360358587030606047b9814909a1006e035801b0232030c2c68e811b36039c0a1404b972e027a010c021130d00c60508875015217f2012c1990f8d008605f898e8023001c3248056801b057c498400b87960062003c0070056264a003c00d0016001c104803d128a26ac4498011003e0f644bd4011801a001c3768a05041200f4460805f120e01744b0802313e625ec026805513d1003600580070dda2814104803d086a25144d58893001a2584018802111822f1441d8847108a1e5c5438a6b102a25ec1bd83d709220e44079801104a227cc01285cd0a3e014a018c00d12c2045400386ed140a00f40188bc51076211c543871100be241c0da804b00b6114c0f28131027e02947a782a10256059402882d080bf001c3768cd280b7100c68280628097001c3768f58806300344b080070dda2304010c05d009500360038209007a10d40058945004627cc0068021015e00460ad800b128a038400886ae80430034003803d0412008c00589450d9a1b2441d8a3f150e25ec1eb841b1736034c09c8078801b001c01e8209004627cc00589450dda2f1441d800d13d225ec20d80d50afe)) (q (ReplayFast.packedGroup 4 0x19f429988f2805f00cc478400f8012001c01e8bc510762a1c00a811d125e001400582650cfa14cc006400b8dda013a004c02d001202c402f8015007a00e478e800f106e146c000800b1265009e02f803d0d6e100c3158139004d00260038651000e192402f80150012099478e8238805b017c0038545002e19440044027814e2d0a012c015049500860038639000b0014008401d8092311a009c25f04b20982004c265007a001c004805501610026132803d005a0054004801311ea00bc4774013802a2b7c132801d00b6005456f803d1266073c0cc8071009a004c676401d803a04740718026803b0094499400984ca00f4016800911ea007401e82650dda0054452804d0069007647a80150dda05cc478801d00fe23ca00ec8f5002a1bb401a4009800e193c00e8015007a00b456f82650006002403b804d00b209b4000804480130054132803d039e038c000804d0235000e00a803d001201744aa86ed000600dc1264009800e261c4a7806b0c72002200ec265000e193c01e8b5f107a28b40168021019e014c00283a7007a2d7c41d8a3f0086211c5358379002a001c0e7808501c6000400e80cc804300f4011802d00a600140104035826e043c6b0402784721bb411f8035049a042c10f8269004d00de035804a80671ac41f8895b14fa) (q (ReplayFast.packedGroup 3 0x152a000c00d0012001c00a800b000a05cc32880010c7e0992005c015003a0474005801712910036004805f007a001c010894f0046263c31c864f130e03740144009801a002402f803d001e2c8c00f400f801a002401e8bc5108e29ac043400d805a0054006893f04963c3a006c00d1266001c00a824b087d0036003865100be00540078011001207d401e8007178a211440a88470e22010441d8a87023a1adc12d88ef001609940068a1b1af2009c0b5401191520124009400f805a003c058893f00320042007c015001e24cc0cc81dd14fa023c40d400f800e194401e802d178a20ec543800f005e0014012801b04ca) (ReplayFast.packedGroup 2 0x830056000400a8983005a267c001893508ce119401e8bc5107615dc4b540038092097c53e812104b2117a000c0070c7200b40008005016100060048007002a00341d380010016194447a86450c7e265c56f800280170004004800d074e001c00a865111ea084405080310ace)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h52 h58 h60 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,(R Z4152 u127 127),Z777,Z777⟩,(R Z1547 u93 93),Z2511⟩,⟨⟨Z287,Z3916,Z287,Z287⟩,Z910,Z1751,Z2817⟩,⟨⟨Z462,Z3990,Z462,Z462⟩,Z1102,Z1957,Z3324⟩,⟨⟨(R Z597 u92 92),(R (R Z4064 u93 93) u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1248 57),Z2253,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,Z802,Z1571,Z2606⟩,⟨⟨(R u71 Z328 71),(R Z3938 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,Z948,Z1799,(R Z2906 u116 116)⟩,⟨⟨Z486,Z4008,Z486,Z486⟩,(R u7 Z1145 7),Z2034,Z3385⟩,⟨⟨Z668,Z4086,Z668,Z668⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2329,Z3599⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z840 65),(R (R Z1631 u28 28) u64 64),(R u52 Z2653 52)⟩,⟨⟨(R u71 Z366 71),Z3954,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z991 u28 28),Z1866,(R u57 Z3011 57)⟩,⟨⟨Z520,Z4026,Z520,Z520⟩,Z1191,(R u57 Z2080 57),Z3439⟩,⟨⟨(R u7 Z710 7),Z4107,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2373,Z3644⟩⟩,⟨⟨⟨Z182,Z3898,Z182,Z182⟩,Z885,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37)⟩,⟨⟨Z440,Z3972,Z440,Z440⟩,(R Z1049 u5 5),(R u37 Z1907 37),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4044,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1220,(R (R Z2167 u105 105) u122 122),Z3495⟩,⟨⟨(R u71 Z749 71),(R Z4130 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1514,Z2435,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3755,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z782,Z4158,Z782,Z782⟩,Z1556,(R u52 Z2553 52)⟩,⟨⟨Z293,Z3922,Z293,Z293⟩,Z915,Z1755,Z2839⟩,⟨⟨Z472,Z3994,Z472,Z472⟩,Z1119,(R u37 (R u7 Z1974 7) 37),Z3328⟩,⟨⟨Z605,Z4068,Z605,Z605⟩,(R u57 Z1254 57),Z2260,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,Z806,Z1584,Z2639⟩,⟨⟨(R u7 Z336 7),Z3942,(R u7 Z336 7),(R u7 Z336 7)⟩,Z958,Z1818,(R Z2910 u116 116)⟩,⟨⟨Z491,Z4012,Z491,Z491⟩,(R u71 Z1161 71),Z2052,Z3397⟩,⟨⟨Z678,Z4090,Z678,Z678⟩,Z1353,Z2340,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z864,Z1641,(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨(R u71 Z370 71),Z3960,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1017 u92 92),(R Z1870 u116 116),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z526,Z4030,Z526,Z526⟩,Z1199,Z2135,Z3446⟩,⟨⟨(R u7 Z720 7),(R Z4113 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1470 u61 61),Z2383,Z3658⟩⟩,⟨⟨⟨Z186,Z3902,Z186,Z186⟩,Z894,(R u101 (R u65 Z1692 65) 101),Z2791⟩,⟨⟨Z447,Z3976,Z447,Z447⟩,Z1076,(R u37 Z1913 37),(R Z3237 u61 61)⟩,⟨⟨Z573,(R Z4050 u93 93),Z573,Z573⟩,Z1224,(R Z2191 u44 44),Z3506⟩,⟨⟨Z762,Z4134,Z762,Z762⟩,(R Z1525 u62 62),(R (R Z2458 u44 44) u64 64),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,Z791,Z1560,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z298 u69 69),Z3926,(R Z298 u69 69),(R Z298 u69 69)⟩,Z922,Z1760,(R u52 Z2860 52)⟩,⟨⟨Z478,Z4000,Z478,Z478⟩,Z1127,(R u101 (R u71 Z2000 71) 101),Z3339⟩,⟨⟨Z626,Z4072,Z626,Z626⟩,(R (R Z1310 u28 28) u58 58),(R Z2270 u124 124),Z3577⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,Z810,(R (R Z1603 u93 93) u127 127),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z340 7),Z3946,(R u7 Z340 7),(R u7 Z340 7)⟩,Z969,Z1831,(R u57 Z2926 57)⟩,⟨⟨Z499,(R Z4018 u93 93),Z499,Z499⟩,(R u71 Z1171 71),Z2056,Z3425⟩,⟨⟨Z699,Z4094,Z699,Z699⟩,(R Z1364 u28 28),(R Z2353 u62 62),Z3615⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,Z869,Z1652,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R u1 Z392 1),(R Z3964 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1021 u92 92) u116 116),(R u37 Z1883 37),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨Z538,Z4036,Z538,Z538⟩,Z1205,(R Z2142 u58 58),Z3467⟩,⟨⟨(R u71 Z733 71),Z4118,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1501,Z2392,Z3666⟩⟩,⟨⟨⟨Z190,Z3906,Z190,Z190⟩,Z901,Z1726,(R u126 Z2796 126)⟩,⟨⟨Z453,Z3982,Z453,Z453⟩,Z1088,(R u101 Z1933 101),Z3310⟩,⟨⟨Z579,(R Z4054 u93 93),Z579,Z579⟩,Z1228,(R (R Z2217 u105 105) u123 123),Z3524⟩,⟨⟨Z769,Z4140,Z769,Z769⟩,(R u126 Z1539 126),Z2479,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3765,(R u65 Z33 65),(R u65 Z33 65)⟩,Z797,Z1565,Z2594⟩,⟨⟨(R u71 Z319 71),Z3930,(R u71 Z319 71),(R u71 Z319 71)⟩,Z938,Z1765,(R Z2883 u64 64)⟩,⟨⟨Z482,Z4004,Z482,Z482⟩,(R u7 Z1137 7),Z2026,Z3359⟩,⟨⟨Z653,(R Z4078 u127 127),Z653,Z653⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2278 37),Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z819 1),Z1614,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u7 Z344 7),Z3950,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u52 Z980 52),Z1849,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z512,Z4022,Z512,Z512⟩,Z1177,(R u57 Z2067 57),Z3432⟩,⟨⟨Z703,(R Z4102 u127 127),Z703,Z703⟩,Z1384,Z2368,Z3620⟩⟩,⟨⟨⟨Z161,Z3886,Z161,Z161⟩,Z879,Z1656,(R u52 Z2666 52)⟩,⟨⟨(R u65 Z415 65),Z3968,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1028,(R u101 Z1890 101),(R u126 Z3200 126)⟩,⟨⟨Z545,Z4040,Z545,Z545⟩,Z1213,Z2161,Z3477⟩,⟨⟨(R u71 Z742 71),Z4122,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1506,Z2408,Z3689⟩⟩,⟨⟨⟨Z264,Z3910,Z264,Z264⟩,Z905,Z1732,Z2806⟩,⟨⟨Z457,Z3986,Z457,Z457⟩,Z1098,(R u101 Z1938 101),Z3319⟩,⟨⟨(R Z593 u92 92),(R Z4058 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1239 57),(R Z2221 u123 123),Z3547⟩,⟨⟨Z773,(R Z4146 u127 127),Z773,Z773⟩,Z1543,Z2486,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,Z4153,Z778,Z778⟩,Z1553,Z2541⟩,⟨⟨Z288,Z3919,Z288,Z288⟩,Z911,Z1752,Z2821⟩,⟨⟨Z467,Z3991,Z467,Z467⟩,Z1113,(R u37 (R u7 Z1962 7) 37),Z3325⟩,⟨⟨(R Z598 u92 92),Z4065,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1250 57),Z2254,Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,Z803,Z1572,Z2607⟩,⟨⟨(R u71 Z330 71),Z3939,(R u71 Z330 71),(R u71 Z330 71)⟩,Z950,Z1813,(R Z2907 u116 116)⟩,⟨⟨Z487,Z4009,Z487,Z487⟩,(R u7 Z1148 7),Z2048,Z3386⟩,⟨⟨Z671,Z4087,Z671,Z671⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2330,Z3601⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z843 65),(R (R Z1632 u28 28) u64 64),(R u52 Z2654 52)⟩,⟨⟨(R u71 Z367 71),Z3955,(R u71 Z367 71),(R u71 Z367 71)⟩,Z997,(R Z1867 u116 116),(R u57 Z3012 57)⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,Z1193,Z2086,Z3441⟩,⟨⟨(R u7 Z713 7),Z4108,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1392 u92 92) u123 123),(R u126 Z2374 126),Z3645⟩⟩,⟨⟨⟨Z183,Z3899,Z183,Z183⟩,Z887,(R u37 (R u1 Z1672 1) 37),Z2753⟩,⟨⟨Z443,Z3973,Z443,Z443⟩,Z1050,(R u37 Z1910 37),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4045,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1221,(R (R Z2168 u105 105) u122 122),Z3500⟩,⟨⟨(R u71 Z751 71),(R Z4131 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1517,Z2437,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,(R Z4161 u127 127),Z785,Z785⟩,Z1557,(R u52 Z2557 52)⟩,⟨⟨(R Z294 u69 69),Z3923,(R Z294 u69 69),(R Z294 u69 69)⟩,Z916,Z1756,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z473,Z3995,Z473,Z473⟩,Z1123,(R u101 (R u71 Z1988 71) 101),Z3331⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,Z1288,Z2262,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,Z807,Z1585,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z337 7),Z3943,(R u7 Z337 7),(R u7 Z337 7)⟩,Z961,Z1819,(R Z2911 u116 116)⟩,⟨⟨Z493,Z4013,Z493,Z493⟩,(R u71 Z1163 71),Z2053,Z3401⟩,⟨⟨Z690,Z4091,Z690,Z690⟩,Z1358,Z2342,Z3612⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z865,Z1642,(R u52 Z2659 52)⟩,⟨⟨Z386,Z3961,Z386,Z386⟩,(R (R Z1018 u92 92) u116 116),(R u37 Z1874 37),(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨Z529,(R Z4033 u127 127),Z529,Z529⟩,Z1200,(R (R Z2138 u44 44) u58 58),Z3452⟩,⟨⟨(R u7 Z722 7),Z4114,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1472 u61 61),Z2385,Z3661⟩⟩,⟨⟨⟨Z187,Z3903,Z187,Z187⟩,Z895,(R u101 (R u65 Z1698 65) 101),Z2792⟩,⟨⟨Z450,(R Z3979 u127 127),Z450,Z450⟩,Z1077,(R u37 Z1915 37),(R u126 Z3304 126)⟩,⟨⟨Z574,(R Z4051 u93 93),Z574,Z574⟩,Z1225,(R Z2193 u44 44),Z3515⟩,⟨⟨Z764,Z4135,Z764,Z764⟩,(R Z1526 u62 62),(R (R Z2460 u44 44) u64 64),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,Z794,Z1562,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z304 7),Z3927,(R u7 Z304 7),(R u7 Z304 7)⟩,Z926,Z1761,(R u52 Z2865 52)⟩,⟨⟨Z479,(R Z4001 u93 93),Z479,Z479⟩,Z1128,Z2011,Z3341⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z4073,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,(R (R Z1311 u28 28) u58 58),(R Z2272 u124 124),Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,Z811,(R (R Z1605 u93 93) u127 127),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z341 7),Z3947,(R u7 Z341 7),(R u7 Z341 7)⟩,Z970,(R u52 Z1837 52),(R u57 Z2928 57)⟩,⟨⟨Z500,Z4019,Z500,Z500⟩,(R u71 Z1172 71),Z2057,Z3427⟩,⟨⟨Z700,Z4095,Z700,Z700⟩,(R Z1365 u28 28),(R Z2354 u62 62),Z3616⟩⟩,⟨⟨⟨Z155,Z3882,Z155,Z155⟩,Z873,(R Z1653 u92 92),(R u52 Z2663 52)⟩,⟨⟨(R u1 Z398 1),Z3965,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1022 u92 92) u116 116),(R u37 Z1885 37),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨Z540,Z4037,Z540,Z540⟩,Z1209,(R (R Z2143 u44 44) u58 58),Z3469⟩,⟨⟨(R u71 Z736 71),Z4119,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1502,Z2394,Z3668⟩⟩,⟨⟨⟨Z247,(R Z3907 u93 93),Z247,Z247⟩,Z902,Z1727,(R u126 Z2797 126)⟩,⟨⟨Z454,(R Z3983 u93 93),Z454,Z454⟩,Z1091,(R u101 Z1934 101),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z581,(R Z4055 u93 93),Z581,Z581⟩,Z1229,(R Z2218 u105 105),Z3531⟩,⟨⟨Z770,Z4141,Z770,Z770⟩,Z1540,Z2482,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3767,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z798,Z1566,(R u52 Z2595 52)⟩,⟨⟨(R u71 Z320 71),Z3931,(R u71 Z320 71),(R u71 Z320 71)⟩,Z940,Z1773,Z2894⟩,⟨⟨Z483,Z4005,Z483,Z483⟩,(R u7 Z1139 7),Z2028,Z3375⟩,⟨⟨Z656,Z4079,Z656,Z656⟩,Z1331,(R u37 Z2285 37),Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z821 1),(R (R Z1628 u28 28) u64 64),(R u52 Z2650 52)⟩,⟨⟨Z360,Z3951,Z360,Z360⟩,Z982,Z1853,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z514,Z4023,Z514,Z514⟩,Z1182,(R u57 Z2070 57),Z3433⟩,⟨⟨Z704,Z4103,Z704,Z704⟩,(R (R Z1388 u89 89) u92 92),(R u126 Z2369 126),Z3632⟩⟩,⟨⟨⟨Z164,Z3895,Z164,Z164⟩,Z881,(R Z1657 u92 92),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨(R u65 Z418 65),Z3969,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1032,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 Z3204 126)⟩,⟨⟨Z546,Z4041,Z546,Z546⟩,Z1215,(R (R Z2164 u105 105) u122 122),Z3479⟩,⟨⟨(R u71 Z745 71),Z4123,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1508,Z2415,Z3690⟩⟩,⟨⟨⟨Z267,Z3913,Z267,Z267⟩,Z906,Z1735,Z2808⟩,⟨⟨Z458,Z3987,Z458,Z458⟩,Z1099,(R u101 Z1939 101),Z3321⟩,⟨⟨Z594,(R Z4059 u93 93),Z594,Z594⟩,(R u57 Z1242 57),(R (R Z2222 u105 105) u123 123),Z3548⟩,⟨⟨Z774,Z4147,Z774,Z774⟩,(R u126 Z1544 126),Z2487,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z779,Z4154,Z779,Z779⟩,Z1554,(R u52 Z2544 52)⟩,⟨⟨Z289,Z3920,Z289,Z289⟩,Z912,Z1753,Z2824⟩,⟨⟨Z469,Z3992,Z469,Z469⟩,Z1114,(R u37 (R u7 Z1971 7) 37),Z3326⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,(R u57 Z1251 57),Z2256,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,Z804,Z1574,Z2613⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3940,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z952,Z1814,(R Z2908 u116 116)⟩,⟨⟨Z488,Z4010,Z488,Z488⟩,(R u7 Z1149 7),Z2049,Z3388⟩,⟨⟨Z673,Z4088,Z673,Z673⟩,(R (R Z1339 u89 89) u122 122),Z2333,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z849 65),Z1634,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨(R u71 Z368 71),Z3956,(R u71 Z368 71),(R u71 Z368 71)⟩,Z999,(R Z1868 u116 116),(R u57 Z3014 57)⟩,⟨⟨Z523,Z4028,Z523,Z523⟩,Z1196,Z2117,Z3443⟩,⟨⟨(R u7 Z714 7),Z4109,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1393 u89 89) u123 123),(R u126 Z2375 126),Z3647⟩⟩,⟨⟨⟨Z184,Z3900,Z184,Z184⟩,Z891,(R u37 (R u1 Z1677 1) 37),Z2772⟩,⟨⟨Z444,Z3974,Z444,Z444⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R u37 Z1911 37),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4046,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1222,(R Z2169 u122 122),Z3501⟩,⟨⟨Z758,Z4132,Z758,Z758⟩,(R Z1523 u62 62),Z2439,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,(R Z4164 u127 127),Z787,Z787⟩,Z1558,(R Z2566 u58 58)⟩,⟨⟨(R Z295 u69 69),Z3924,(R Z295 u69 69),(R Z295 u69 69)⟩,Z917,Z1757,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z476,(R Z3998 u127 127),Z476,Z476⟩,Z1124,(R u101 (R u71 Z1997 71) 101),Z3333⟩,⟨⟨(R Z621 u5 5),Z4070,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1293,Z2264,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,Z808,(R (R Z1601 u93 93) u127 127),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z338 7),(R Z3944 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,Z964,Z1822,(R u57 Z2921 57)⟩,⟨⟨Z496,(R Z4016 u127 127),Z496,Z496⟩,(R u71 Z1165 71),Z2054,Z3412⟩,⟨⟨Z694,Z4092,Z694,Z694⟩,(R Z1362 u28 28),Z2344,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z866,Z1646,(R u52 Z2660 52)⟩,⟨⟨Z387,Z3962,Z387,Z387⟩,(R Z1019 u116 116),(R u37 Z1876 37),(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨Z531,(R Z4034 u93 93),Z531,Z531⟩,Z1201,(R (R Z2140 u44 44) u58 58),Z3454⟩,⟨⟨(R u7 Z723 7),Z4115,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1473 u61 61),Z2388,Z3663⟩⟩,⟨⟨⟨Z188,Z3904,Z188,Z188⟩,Z897,Z1712,(R u126 Z2793 126)⟩,⟨⟨Z451,Z3980,Z451,Z451⟩,Z1078,Z1931,(R u126 Z3305 126)⟩,⟨⟨Z576,(R Z4052 u93 93),Z576,Z576⟩,Z1226,(R Z2194 u44 44),Z3519⟩,⟨⟨Z765,Z4136,Z765,Z765⟩,Z1537,(R (R Z2461 u44 44) u64 64),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,Z1563,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z314 7),Z3928,(R u7 Z314 7),(R u7 Z314 7)⟩,Z932,Z1762,(R u52 Z2866 52)⟩,⟨⟨Z480,Z4002,Z480,Z480⟩,(R u7 Z1132 7),Z2022,Z3351⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4074,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R (R Z1312 u28 28) u58 58),(R Z2274 u124 124),Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z814 1),Z1606,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z342 7),Z3948,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u52 Z974 52),(R Z1840 u44 44),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z503,Z4020,Z503,Z503⟩,(R u71 Z1174 71),Z2060,Z3428⟩,⟨⟨Z701,Z4096,Z701,Z701⟩,(R Z1366 u28 28),Z2366,Z3618⟩⟩,⟨⟨⟨Z158,Z3883,Z158,Z158⟩,Z875,(R Z1654 u92 92),(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨(R u1 Z401 1),Z3966,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1023,(R u37 (R Z1888 u5 5) 37),(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨Z541,Z4038,Z541,Z541⟩,Z1210,Z2154,Z3471⟩,⟨⟨(R u71 Z739 71),Z4120,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1503,Z2401,Z3670⟩⟩,⟨⟨⟨Z258,(R Z3908 u93 93),Z258,Z258⟩,Z903,Z1729,Z2798⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,Z1094,(R u101 Z1936 101),Z3317⟩,⟨⟨Z583,(R Z4056 u93 93),Z583,Z583⟩,Z1231,(R (R Z2219 u105 105) u123 123),Z3534⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,(R u126 Z1541 126),Z2484,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,Z800,Z1568,(R u52 Z2600 52)⟩,⟨⟨(R u71 Z321 71),Z3932,(R u71 Z321 71),(R u71 Z321 71)⟩,Z945,Z1788,Z2900⟩,⟨⟨Z484,Z4006,Z484,Z484⟩,(R u7 Z1141 7),Z2029,Z3382⟩,⟨⟨Z664,Z4080,Z664,Z664⟩,(R (R Z1335 u89 89) u92 92),(R u37 Z2291 37),Z3596⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,(R u1 Z823 1),(R (R Z1629 u28 28) u64 64),(R u52 Z2651 52)⟩,⟨⟨(R u71 Z362 71),Z3952,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u52 Z983 52),Z1859,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z515,Z4024,Z515,Z515⟩,Z1184,(R u57 Z2074 57),Z3434⟩,⟨⟨Z705,Z4105,Z705,Z705⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u126 Z2371 126),Z3633⟩⟩,⟨⟨⟨Z179,Z3896,Z179,Z179⟩,Z882,(R Z1658 u92 92),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z424 65),Z3970,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1046 u5 5),Z1905,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z547,Z4042,Z547,Z547⟩,Z1217,(R Z2165 u105 105),Z3483⟩,⟨⟨(R u71 Z746 71),Z4124,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1511,(R (R Z2432 u109 109) u127 127),Z3696⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3914,(R Z269 u5 5),(R Z269 u5 5)⟩,Z907,Z1749,Z2811⟩,⟨⟨Z459,Z3988,Z459,Z459⟩,Z1100,(R u101 Z1940 101),Z3322⟩,⟨⟨(R Z595 u92 92),(R Z4060 u93 93),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1244 57),Z2250,Z3550⟩,⟨⟨Z775,Z4148,Z775,Z775⟩,(R u126 Z1545 126),(R u57 Z2490 57),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3754,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z780,(R Z4157 u127 127),Z780,Z780⟩,Z1555,Z2551⟩,⟨⟨Z290,Z3921,Z290,Z290⟩,Z913,Z1754,Z2829⟩,⟨⟨Z470,Z3993,Z470,Z470⟩,Z1116,(R u37 (R u7 Z1973 7) 37),Z3327⟩,⟨⟨Z602,Z4067,Z602,Z602⟩,(R u57 Z1253 57),Z2258,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,Z805,Z1579,Z2620⟩,⟨⟨Z334,Z3941,Z334,Z334⟩,Z954,Z1817,Z2909⟩,⟨⟨Z490,Z4011,Z490,Z490⟩,(R u71 Z1158 71),Z2051,Z3390⟩,⟨⟨Z675,Z4089,Z675,Z675⟩,Z1341,Z2336,Z3604⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z859 u89 89) u113 113),Z1636,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R u71 Z369 71),(R Z3959 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1002,(R Z1869 u116 116),(R u57 Z3015 57)⟩,⟨⟨Z525,Z4029,Z525,Z525⟩,Z1197,Z2124,Z3445⟩,⟨⟨(R u7 Z716 7),Z4110,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1469 u61 61),Z2382,Z3651⟩⟩,⟨⟨⟨Z185,Z3901,Z185,Z185⟩,Z892,(R u37 (R u1 Z1678 1) 37),(R u126 Z2790 126)⟩,⟨⟨Z446,Z3975,Z446,Z446⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R u37 Z1912 37),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4049 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1223,Z2170,Z3505⟩,⟨⟨Z761,Z4133,Z761,Z761⟩,(R Z1524 u62 62),(R (R Z2456 u44 44) u64 64),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,Z790,Z1559,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z296 u69 69),Z3925,(R Z296 u69 69),(R Z296 u69 69)⟩,Z919,Z1758,Z2859⟩,⟨⟨Z477,Z3999,Z477,Z477⟩,Z1126,(R u101 (R u71 Z1999 71) 101),Z3337⟩,⟨⟨(R Z625 u5 5),Z4071,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1305,Z2267,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,Z809,(R (R Z1602 u93 93) u127 127),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z339 7),Z3945,(R u7 Z339 7),(R u7 Z339 7)⟩,Z966,(R u52 Z1824 52),(R u57 Z2922 57)⟩,⟨⟨Z497,Z4017,Z497,Z497⟩,(R u71 Z1169 71),Z2055,Z3424⟩,⟨⟨Z695,Z4093,Z695,Z695⟩,(R Z1363 u28 28),Z2347,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z868,Z1647,(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨(R u1 Z389 1),Z3963,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1020 u92 92) u116 116),(R u37 Z1882 37),(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨Z535,Z4035,Z535,Z535⟩,Z1202,(R (R Z2141 u44 44) u58 58),Z3458⟩,⟨⟨Z728,Z4116,Z728,Z728⟩,Z1500,Z2389,Z3665⟩⟩,⟨⟨⟨Z189,Z3905,Z189,Z189⟩,Z899,Z1723,(R u126 Z2794 126)⟩,⟨⟨Z452,Z3981,Z452,Z452⟩,Z1087,(R u101 Z1932 101),(R u126 Z3306 126)⟩,⟨⟨Z577,(R Z4053 u93 93),Z577,Z577⟩,Z1227,(R Z2195 u44 44),Z3521⟩,⟨⟨Z768,(R Z4139 u127 127),Z768,Z768⟩,Z1538,Z2478,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,Z1564,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3929,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z935,Z1763,Z2869⟩,⟨⟨Z481,Z4003,Z481,Z481⟩,(R u7 Z1135 7),Z2025,Z3352⟩,⟨⟨Z652,Z4075,Z652,Z652⟩,(R Z1313 u58 58),(R Z2275 u124 124),Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z817 1),Z1609,(R u52 Z2648 52)⟩,⟨⟨(R u7 Z343 7),Z3949,(R u7 Z343 7),(R u7 Z343 7)⟩,Z976,Z1846,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z509,Z4021,Z509,Z509⟩,(R u71 Z1175 71),Z2061,Z3430⟩,⟨⟨Z702,(R Z4101 u127 127),Z702,Z702⟩,Z1367,(R u126 Z2367 126),Z3619⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,Z878,(R Z1655 u92 92),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z410,Z3967,Z410,Z410⟩,Z1025,(R u101 Z1889 101),(R u126 Z3198 126)⟩,⟨⟨Z544,Z4039,Z544,Z544⟩,Z1212,Z2158,Z3472⟩,⟨⟨(R u71 Z740 71),Z4121,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1505,Z2404,Z3675⟩⟩,⟨⟨⟨Z261,Z3909,Z261,Z261⟩,Z904,Z1730,(R u126 Z2799 126)⟩,⟨⟨Z456,Z3985,Z456,Z456⟩,Z1097,(R u101 Z1937 101),Z3318⟩,⟨⟨Z587,(R Z4057 u93 93),Z587,Z587⟩,Z1233,(R (R Z2220 u105 105) u123 123),Z3545⟩,⟨⟨Z772,Z4143,Z772,Z772⟩,(R u126 Z1542 126),Z2485,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,Z801,Z1569,(R u52 Z2601 52)⟩,⟨⟨(R u71 Z327 71),(R Z3937 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,Z947,Z1791,Z2905⟩,⟨⟨Z485,Z4007,Z485,Z485⟩,(R u7 Z1143 7),Z2031,Z3384⟩,⟨⟨Z667,Z4085,Z667,Z667⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2299 u61 61),Z3598⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,Z833,(R Z1630 u64 64),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨(R u71 Z365 71),Z3953,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u52 Z989 52),(R Z1865 u116 116),(R u57 Z3010 57)⟩,⟨⟨Z519,Z4025,Z519,Z519⟩,Z1187,(R u57 Z2076 57),Z3437⟩,⟨⟨(R u7 Z707 7),Z4106,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u126 Z2372 126),Z3635⟩⟩,⟨⟨⟨Z181,Z3897,Z181,Z181⟩,Z884,Z1659,(R u37 Z2712 37)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3971,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1047 u5 5),(R u37 Z1906 37),Z3231⟩,⟨⟨(R Z567 u28 28),Z4043,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1219,(R (R Z2166 u105 105) u122 122),Z3488⟩,⟨⟨(R u71 Z748 71),Z4125,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1512,(R (R Z2434 u109 109) u127 127),Z3701⟩⟩,⟨⟨⟨Z284,Z3915,Z284,Z284⟩,Z908,Z1750,Z2815⟩,⟨⟨Z460,Z3989,Z460,Z460⟩,Z1101,(R u101 Z1941 101),Z3323⟩,⟨⟨(R Z596 u92 92),(R Z4061 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1245 57),Z2251,Z3563⟩,⟨⟨Z776,Z4149,Z776,Z776⟩,(R u126 Z1546 126),(R u57 Z2493 57),Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
