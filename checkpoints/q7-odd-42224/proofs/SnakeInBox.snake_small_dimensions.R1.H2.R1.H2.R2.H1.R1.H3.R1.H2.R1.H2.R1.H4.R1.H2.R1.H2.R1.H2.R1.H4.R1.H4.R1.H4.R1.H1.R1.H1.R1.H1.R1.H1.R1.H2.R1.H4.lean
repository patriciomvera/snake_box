import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2479626 : Store4 := (node (node (node (node (node (lf 1204357) (lf 8707655931444491223180) (lf 4501428942933745877018) (lf 68727664902204)) (node (lf 99516071190675) (lf 101717107875993) (lf 53332488618016) (lf 3211631)) (node (lf 51129505521685) (lf 12953526433) (lf 132506789388457) (lf 139649252048936)) (node (lf 99517413499013) (lf 14832738445) (lf 1144046262788374702) (lf 117661971955796))) (node (node (lf 92918464454789) (lf 62126769446953) (lf 68725718491165) (lf 140754603065566)) (node (lf 7822230220957885309060) (lf 35738222026805) (lf 1876069) (lf 1835104)) (node (lf 14966579355) (lf 125908377182341) (lf 1941613) (lf 105565196386356)) (node (lf 1035923583082487970) (lf 1080987069898653896) (lf 132507057856689) (lf 138553498501216))) (node (node (lf 95118293049477) (lf 132504104607913) (lf 121510330736797) (lf 3285391)) (node (lf 262169) (lf 33538661785629) (lf 131407143297191) (lf 125354526933016)) (node (lf 88521223381137) (lf 110514274869385) (lf 139104127639781) (lf 125356540198966)) (node (lf 128105521160357) (lf 14564368533) (lf 1007667) (lf 128105521160357))) (node (node (lf 11879587985) (lf 12416622757) (lf 140202833862815) (lf 3326269)) (node (lf 7969822190145161576584) (lf 12550856863) (lf 62129454227529) (lf 131951865233436)) (node (lf 29140078370853) (lf 1794253) (lf 9298226494919463764140) (lf 116561118134336)) (node (lf 837765199746654370) (lf 123709622509781) (lf 8523800679) (lf 837765199746654370)))) (node (node (node (lf 9463472261) (lf 11879702695) (lf 122060556427418) (lf 16980484317)) (node (lf 86321931657349) (lf 106115288604825) (lf 141302345474265) (lf 3219847)) (node (lf 121506572181645) (lf 1153027619828400288) (lf 1049465172316979368) (lf 105564659515436)) (node (lf 8412526037914533249156) (lf 53331750395977) (lf 62129856946225) (lf 131955623329876))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 139103322218715) (lf 141304358904033)) (node (lf 118208171548823) (lf 33539064504365) (lf 59930162274341) (lf 2064508)) (node (lf 35736342732825) (lf 1026937276964839556) (lf 59930565189677) (lf 123157382692916)) (node (lf 3221561380) (lf 5839167571) (lf 9445818464107210014928) (lf 138553766936676))) (node (node (lf 918828892453707908) (lf 8855301943827497287824) (lf 9298167940976811344028) (lf 3211553)) (node (lf 119307280507029) (lf 95507501207548606221221916) (lf 130857387475110) (lf 92369446043676)) (node (lf 123705863938193) (lf 128106595147913) (lf 132507057823949) (lf 139650191573046)) (node (lf 8560118005452542083208) (lf 64877494984786) (lf 549504032302579762) (lf 8560118005452542083208))) (node (node (lf 10134659219) (lf 7919296562) (lf 1008928926708973726) (lf 3162443)) (node (lf 102815008792731) (lf 17114259631) (lf 57731139051561) (lf 98967321215016)) (node (lf 1315079681447624741) (lf 6241787981) (lf 69826572574823) (lf 126456722931776)) (node (lf 26941055131685) (lf 123709622509721) (lf 7986798647) (lf 26941055131685)))) (node (node (node (lf 10000375941) (lf 16040452267) (lf 68725718605909) (lf 69827176611950)) (node (lf 117108257235077) (lf 864792845495894168) (lf 8302034753247350751392) (lf 1409068)) (node (lf 990878240020267148) (lf 55531042086981) (lf 7315742819) (lf 123156845821996)) (node (lf 127004935774371) (lf 132505178579145) (lf 508967238012370992) (lf 125358687682646))) (node (node (lf 756688309946753156) (lf 132504104607919) (lf 139103053766813) (lf 141304224686273)) (node (lf 118209782210711) (lf 68723570860077) (lf 486445941139210276) (lf 94568200896536)) (node (lf 1297089471455658008) (lf 15436792007) (lf 68727060930637) (lf 138550545711156)) (node (lf 57177826205732) (lf 51132995624981) (lf 9445818464106941382832) (lf 139653412798566))) (node (node (lf 11678236816) (lf 1482805) (lf 69825498701915) (lf 3244331)) (node (lf 119307280490633) (lf 12953542815) (lf 57731273498697) (lf 102265050841116)) (node (lf 123708011454617) (lf 128107668906121) (lf 132507057627309) (lf 117660227125306)) (node (lf 163831125213227) (lf 122610110881991) (lf 1876181) (lf 163831125213227))) (node (node (lf 1220629) (lf 12416639127) (lf 1843297) (lf 3293515)) (node (lf 120409073885339) (lf 1144019870683611294) (lf 7047028777) (lf 109962437656616)) (node (lf 99517413499043) (lf 14027432133) (lf 132507192090799) (lf 116561655005256)) (node (lf 2213825486369090469900) (lf 119311307448473) (lf 8389615707) (lf 2213825486369090469900)))) (node (node (node (lf 13221666949) (lf 1450033) (lf 68725987057741) (lf 572024230805094494)) (node (lf 117110136348821) (lf 549472143847866394) (lf 9445746396616225063072) (lf 1572928)) (node (lf 1319071) (lf 125907840344261) (lf 16040960235) (lf 138550008840236)) (node (lf 100617059360931) (lf 132506252353737) (lf 132507192107217) (lf 139652339056726))) (node (node (lf 86321394720901) (lf 106114751766673) (lf 139103322218701) (lf 1157564759124345024)) (node (lf 963870386419851410) (lf 68723839311925) (lf 531485236149411938) (lf 105563317338136)) (node (lf 123705863954589) (lf 6979977289) (lf 110016382146554406048989228) (lf 109963377180726)) (node (lf 97318121824393) (lf 50583239802900) (lf 974931) (lf 97318121824393))) (node (node (lf 14026940557) (lf 32988906012692) (lf 140202833862875) (lf 3260721)) (node (lf 6789122479188201341064) (lf 17114341559) (lf 62129454243881) (lf 117658213859356)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 139104127393965) (lf 131953878499386)) (node (lf 102815948431523) (lf 122060287959190) (lf 1040503) (lf 102815948431523))) (node (node (lf 46732801187861) (lf 101717107974313) (lf 53332555735073) (lf 3211615)) (node (lf 981886983952629915) (lf 4362567712) (lf 132506789404873) (lf 125355600674856)) (node (lf 125905692598437) (lf 14832738501) (lf 140203773485287) (lf 126457259802696)) (node (lf 130304007577765) (lf 977398781112287384) (lf 8523833403) (lf 130304007577765))))) (node (node (node (node (lf 1335429) (lf 1062946280693907596) (lf 14967087323) (lf 68727664771132)) (node (lf 117108257235091) (lf 106115288703145) (lf 123710025212121) (lf 3285391)) (node (lf 86322065875085) (lf 17248559289) (lf 128108474212521) (lf 98967589650476)) (node (lf 125905692565637) (lf 15906480269) (lf 1144046262788341934) (lf 123159530176596))) (node (node (lf 110510650499205) (lf 1369155862660481064) (lf 105180088500219139439820828) (lf 141304359002353)) (node (lf 100615582834835) (lf 35738222026797) (lf 59930162520133) (lf 1867876)) (node (lf 1302679) (lf 1026937276964864197) (lf 62129722712165) (lf 109963242962996)) (node (lf 1035927981531660455) (lf 1008921229187940496) (lf 141303419347153) (lf 139653010145376))) (node (node (lf 112711552966797) (lf 132503030800529) (lf 139103053652125) (lf 3350935)) (node (lf 2147688468) (lf 68723570810925) (lf 130857454854342) (lf 131951596797976)) (node (lf 106113677893785) (lf 114912455614601) (lf 130307900350637) (lf 126456051843126)) (node (lf 6789194545579406164104) (lf 121510330671253) (lf 811091) (lf 6789194545579406164104))) (node (node (lf 14027071633) (lf 101167217803412) (lf 140202699612375) (lf 3350935)) (node (lf 7969822190145161560200) (lf 17114292407) (lf 62129454227497) (lf 138548935098396)) (node (lf 55528357437477) (lf 1925325) (lf 9298240007367613317292) (lf 117660629778496)) (node (lf 1053937981860438178) (lf 119311441764553) (lf 8523800663) (lf 1053937981860438178)))) (node (node (node (lf 10000343173) (lf 1450159) (lf 1810525) (lf 140754468831452)) (node (lf 99516339658901) (lf 864792845495992488) (lf 123709890961569) (lf 1245208)) (node (lf 720662262378037388) (lf 1613893) (lf 1080992018976014504) (lf 109962706092076)) (node (lf 8412526040113556504708) (lf 62128917192777) (lf 62129722499121) (lf 138552693194836))) (node (node (lf 110511187435657) (lf 132503030849709) (lf 123709890977949) (lf 141304358904001)) (node (lf 118209782161559) (lf 33539064504349) (lf 486445941139456068) (lf 2080894)) (node (lf 53328528777241) (lf 127008023060679) (lf 68726792478765) (lf 125356405981236)) (node (lf 57177826205732) (lf 6107603027) (lf 9445818464107210014896) (lf 139653278580836))) (node (node (lf 1302673) (lf 3691421747) (lf 9298154428528259072156) (lf 3277089)) (node (lf 119307817394327) (lf 95509714830349899919622172) (lf 1908841) (lf 94568469331996)) (node (lf 123708011454621) (lf 128107132035269) (lf 132507057823917) (lf 105565599039546)) (node (lf 8560118009301034123400) (lf 64877494984786) (lf 2072805) (lf 8560118009301034123400))) (node (node (lf 10403094675) (lf 7919296562) (lf 1144037465621479582) (lf 3195211)) (node (lf 120407194837147) (lf 17114259615) (lf 7584161865) (lf 100066832859176)) (node (lf 95119098552483) (lf 6241755205) (lf 1648379043718709350) (lf 131954281152576)) (node (lf 33538393350181) (lf 119311441666201) (lf 7986667575) (lf 33538393350181)))) (node (node (node (lf 11074117765) (lf 1433767) (lf 68725718605853) (lf 69827176611934)) (node (lf 117110136316053) (lf 864792845361676440) (lf 9445746397716005191840) (lf 1474612)) (node (lf 990879889489035404) (lf 1459212463857270853) (lf 7315742763) (lf 125355869110316)) (node (lf 100617059377319) (lf 132506252353741) (lf 508966138500743216) (lf 126458199326806))) (node (node (lf 900803498022609028) (lf 106114751766697) (lf 123709890928845) (lf 141304224555201)) (node (lf 819742003801809042) (lf 68723570860061) (lf 15906709733) (lf 98966247473176)) (node (lf 1297089473536073756) (lf 1646665) (lf 68727060930605) (lf 139650057355316)) (node (lf 92919941079177) (lf 46734814781461) (lf 9445818463007429755056) (lf 138554572243056))) (node (node (lf 9731940489) (lf 29140480991253) (lf 69825498701911) (lf 3260715)) (node (lf 119309428007061) (lf 17114341563) (lf 57731273498665) (lf 105563585773596)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 139104127590605) (lf 123157785346106)) (node (lf 163834346438699) (lf 122609976533143) (lf 1876149) (lf 163834346438699))) (node (node (lf 29139004497941) (lf 12282290327) (lf 53332690051153) (lf 3342667)) (node (lf 120409073901723) (lf 1144016572148727966) (lf 132506789404901) (lf 116559507521576)) (node (lf 125905692565667) (lf 14832771277) (lf 140203907735783) (lf 117661166649416)) (node (lf 3984766962290204639244) (lf 123709622395033) (lf 8389615675) (lf 3984766962290204639244)))) (node (node (node (lf 13221798021) (lf 35737416605737) (lf 68725987057693) (lf 17249067247)) (node (lf 7822230220957885309074) (lf 549472143847800858) (lf 6913040483) (lf 1638472)) (node (lf 14966595743) (lf 112713432342661) (lf 15906726059) (lf 139649520484396)) (node (lf 127005875298467) (lf 123709085524113) (lf 132507192107185) (lf 125359358771296))) (node (node (lf 95117487743109) (lf 132504104607917) (lf 123709890863261) (lf 1157564759124213952)) (node (lf 1253401) (lf 35738221912093) (lf 531485236149411938) (lf 109961363914776)) (node (lf 106113677910169) (lf 57179973951556) (lf 132507057873125) (lf 116560447045686)) (node (lf 101716168335497) (lf 46734747664404) (lf 974899) (lf 101716168335497))) (node (node (lf 10805715081) (lf 29140413874196) (lf 123710025195679) (lf 3326257)) (node (lf 7969714099905612644488) (lf 17114341551) (lf 7047274569) (lf 123155772080156)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 9298240007368016167116) (lf 138550948364346)) (node (lf 129204227498147) (lf 118761685827734) (lf 974951) (lf 129204227498147))) (node (node (lf 1243022086335823893) (lf 101717107974297) (lf 53332622934096) (lf 3318163)) (node (lf 981886983952621714) (lf 4362469408) (lf 132506789404841) (lf 126455112319016)) (node (lf 99517145063557) (lf 15906480325) (lf 131407411994799) (lf 131954818023496)) (node (lf 130303739076749) (lf 1794139) (lf 2072701) (lf 130303739076749))))) (node (node (node (node (lf 1335443) (lf 1062944631225090188) (lf 14832853147) (lf 563017030879117372)) (node (lf 99516339626131) (lf 106115288703129) (lf 123710025212113) (lf 3252619)) (node (lf 121506572230805) (lf 17248559281) (lf 132506789159081) (lf 100067101294636)) (node (lf 8412526040113757855906) (lf 8707854109071898083468) (lf 1974385) (lf 125358553464916))) (node (node (lf 92919001325701) (lf 1369155863667154988) (lf 105181121531399715726917660) (lf 141304359002337)) (node (lf 118207768879251) (lf 35738222026781) (lf 59930162520101) (lf 1884262)) (node (lf 1826975) (lf 954875284611965060) (lf 68727060930667) (lf 116560312827956)) (node (lf 1035927981531652258) (lf 1080978823225868432) (lf 132507057660081) (lf 126459138850916))) (node (node (lf 918820095555379332) (lf 132504104607889) (lf 9298167940976811344076) (lf 3227925)) (node (lf 84122774184073) (lf 68723570810909) (lf 130857454854310) (lf 138548666662936)) (node (lf 123705863938201) (lf 128107668906183) (lf 139104127639725) (lf 131953610063926)) (node (lf 8560118009301034123428) (lf 990910679573102740) (lf 811059) (lf 8560118009301034123428))) (node (node (lf 14027202705) (lf 1499191) (lf 122610245099679) (lf 3178821)) (node (lf 1269787) (lf 17114292399) (lf 7047258185) (lf 139648446742556)) (node (lf 55528894308389) (lf 1925339) (lf 1957999) (lf 123158187999296)) (node (lf 1053944579064422562) (lf 119311441764505) (lf 8523800631) (lf 1053944579064422562)))) (node (node (node (lf 11074084997) (lf 11745452199) (lf 53332555817045) (lf 2089087)) (node (lf 117108525703317) (lf 864792845495992472) (lf 123709890896033) (lf 1277980)) (node (lf 990879889489084564) (lf 55530505183301) (lf 1925227) (lf 116559775957036)) (node (lf 8412526040113757855876) (lf 1513271052884082760) (lf 508967238281003088) (lf 139652204838996))) (node (node (lf 110512261177481) (lf 106114751783081) (lf 139103053766869) (lf 141304358772929)) (node (lf 100615985488019) (lf 68723570860085) (lf 486445941139456036) (lf 85772107743256)) (node (lf 53330676293661) (lf 14362935495) (lf 68727060930661) (lf 126455917625396)) (node (lf 6979657764) (lf 6107619411) (lf 8892402629997261095088) (lf 131956831289446))) (node (node (lf 1433745) (lf 3959857203) (lf 9298167940976408625308) (lf 3326241)) (node (lf 119307280507017) (lf 12953542839) (lf 62129454243941) (lf 98966515908636)) (node (lf 106113677861009) (lf 114912455598217) (lf 139104396091597) (lf 109963645616186)) (node (lf 8560118009301034107016) (lf 7919558738) (lf 2072789) (lf 8560118009301034107016))) (node (node (lf 10403111059) (lf 966711) (lf 1144037465621446814) (lf 3244363)) (node (lf 102814874558611) (lf 864793395251757214) (lf 7584161833) (lf 102265856147496)) (node (lf 99517145063587) (lf 7315497029) (lf 132507192090855) (lf 138551351017536)) (node (lf 59926672416805) (lf 123709622493385) (lf 8523849851) (lf 59926672416805)))) (node (node (node (lf 13221601413) (lf 16040452263) (lf 68725987057749) (lf 69827176546398)) (node (lf 99516339626117) (lf 1531963) (lf 9445746397716005126304) (lf 1490998)) (node (lf 10805829787) (lf 1459221259950293061) (lf 7449960547) (lf 126455380754476)) (node (lf 127005338443943) (lf 123709085556881) (lf 132507192107241) (lf 131955757547606))) (node (node (lf 900812294115631236) (lf 97318390276241) (lf 139103322218709) (lf 141303419248833)) (node (lf 963857191877664914) (lf 35738221977645) (lf 1062977070777794724) (lf 100065759117336)) (node (lf 88521357631641) (lf 57179973951556) (lf 68726792429645) (lf 102266795671606)) (node (lf 128104447402149) (lf 51132995510293) (lf 1007735) (lf 139654083887216))) (node (node (lf 10805715085) (lf 33538661720085) (lf 1576312652513886294) (lf 3326251)) (node (lf 119309428072601) (lf 12953510063) (lf 7584161895) (lf 109961632350236)) (node (lf 8265006124671624773776) (lf 7969930299079227113608) (lf 139104127590573) (lf 125356808634426)) (node (lf 163834346553387) (lf 122060287959238) (lf 1745077) (lf 163834346553387))) (node (node (lf 46731190542357) (lf 101167352037526) (lf 53332690051105) (lf 3178833)) (node (lf 120409073868947) (lf 1581121) (lf 128108608659657) (lf 117659019165736)) (node (lf 99517413531813) (lf 15906513101) (lf 132507192058031) (lf 123158724870216)) (node (lf 130303739125925) (lf 1008925627905638600) (lf 8523833451) (lf 130303739125925)))) (node (node (node (lf 7231862348606289805445) (lf 62125695672361) (lf 68725718556749) (lf 17249067231)) (node (lf 7822230218758660702340) (lf 12550758555) (lf 7181475939) (lf 1736788)) (node (lf 10671579287) (lf 117111478853765) (lf 16040943787) (lf 100067638165556)) (node (lf 127005875364007) (lf 132505178546321) (lf 132507192074417) (lf 126458870415456))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 139103322218653) (lf 1157563658807279808)) (node (lf 2147688468) (lf 68723839311917) (lf 64878166204514) (lf 116558433779736)) (node (lf 123705863954585) (lf 114912455614661) (lf 139104396091627) (lf 117659958689846)) (node (lf 128104984289445) (lf 50583239688212) (lf 1007715) (lf 128104984289445))) (node (node (lf 11879456905) (lf 270245118056103956) (lf 140202833862871) (lf 3244349)) (node (lf 7969822190145161576596) (lf 17114341535) (lf 7047274537) (lf 125354795368476)) (node (lf 93469629776035) (lf 8560262142083443753096) (lf 9298240007368016167084) (lf 139650460008506)) (node (lf 129205167038635) (lf 999917878962077846) (lf 974935) (lf 129205167038635))) (node (node (lf 1243039678521868309) (lf 106115288719529) (lf 53332622934048) (lf 3244397)) (node (lf 1286173) (lf 35738154827808) (lf 128108608430249) (lf 131952670539816)) (node (lf 125906229469349) (lf 13758931085) (lf 140203773452463) (lf 138551887888456)) (node (lf 792728653582860428) (lf 6376104027) (lf 68726792364093) (lf 792728653582860428))))) (node (node (node (node (lf 10872832132) (lf 1062946280693858444) (lf 14967070875) (lf 68726725247036)) (node (lf 117108525670547) (lf 101716973658265) (lf 123709890961617) (lf 3187075)) (node (lf 121506572230797) (lf 17248559265) (lf 1080992019110461640) (lf 102266124582956)) (node (lf 8412490009117514285188) (lf 1712209) (lf 62129856946257) (lf 126458065109076))) (node (node (lf 110511187370117) (lf 97318524526761) (lf 123709890978005) (lf 141304359002305)) (node (lf 100615985504407) (lf 68723839311931) (lf 59930430971941) (lf 1966192)) (node (lf 1318945) (lf 1026932878649892996) (lf 68726792478821) (lf 117659824472116)) (node (lf 1384489) (lf 1080987069898653840) (lf 141303419314385) (lf 131956697071716))) (node (node (lf 918828891648401540) (lf 7084346957107568115856) (lf 8265136760400524181660) (lf 3326229)) (node (lf 101715094462613) (lf 68723570745373) (lf 127558852591782) (lf 139648178307096)) (node (lf 106113677893777) (lf 119310502125705) (lf 139104396091621) (lf 138550679928886)) (node (lf 8560081976655523119240) (lf 1761367) (lf 679987) (lf 8560081976655523119240))) (node (node (lf 7674638256168252833928) (lf 7919296562) (lf 140202699579551) (lf 3227973)) (node (lf 87421711769747) (lf 17114292383) (lf 7047258153) (lf 94569274638376)) (node (lf 55528894341157) (lf 15705260236) (lf 69826572574827) (lf 125357211287616)) (node (lf 1417261) (lf 123709622509769) (lf 7986798679) (lf 1417261)))) (node (node (node (lf 13221568645) (lf 1433771) (lf 68725987057755) (lf 572024230805094494)) (node (lf 99516071190661) (lf 833265998702641304) (lf 9445746397716005191888) (lf 1376296)) (node (lf 990879889489084556) (lf 55531042054213) (lf 7449976939) (lf 117659287601196)) (node (lf 100616656707747) (lf 1513271053890756684) (lf 508967238281003056) (lf 123159664394326))) (node (node (lf 110512261243017) (lf 132503030849705) (lf 121510733455517) (lf 141304224686305)) (node (lf 118209782145171) (lf 33539064438813) (lf 468429893160960036) (lf 92369177608216)) (node (lf 53330676293657) (lf 15436677319) (lf 62129722662957) (lf 131953475846196)) (node (lf 6979715113) (lf 1744981) (lf 9445818464107209818288) (lf 138553901154406))) (node (node (lf 1433759) (lf 3959873587) (lf 1826911) (lf 3227941)) (node (lf 88520954912905) (lf 12953542831) (lf 7047274597) (lf 100066027552796)) (node (lf 123705863905425) (lf 128107668971721) (lf 139104396091565) (lf 116560715481146)) (node (lf 1400875) (lf 7919616087) (lf 2072757) (lf 1400875))) (node (node (lf 84672462880915) (lf 12416639143) (lf 1144036915530088606) (lf 3260747)) (node (lf 120407060603027) (lf 1144019870952046750) (lf 62129453998121) (lf 105564391079976)) (node (lf 125905424130211) (lf 7315628109) (lf 140203907735787) (lf 139650862661696)) (node (lf 59927477755949) (lf 123709622493337) (lf 8389615723) (lf 59927477755949)))) (node (node (node (lf 11074183301) (lf 1958063) (lf 53332555767837) (lf 69826908110942)) (node (lf 117108525670533) (lf 549472143847866410) (lf 9445746397715736690848) (lf 1523770)) (node (lf 10805829783) (lf 117111747322053) (lf 4501501009324950700074) (lf 131952938975276)) (node (lf 127005875314855) (lf 132505178579089) (lf 141303419363565) (lf 138552827412566))) (node (node (lf 1155085) (lf 132503030833321) (lf 123709890928797) (lf 1157564759124345056)) (node (lf 963870386419859607) (lf 35738221977629) (lf 1892455) (lf 102264782405656)) (node (lf 106113677910173) (lf 6979919940) (lf 68726792429613) (lf 105565330604086)) (node (lf 101716705222823) (lf 50583239802948) (lf 974947) (lf 139654889193596))) (node (node (lf 11879456909) (lf 32988906012708) (lf 123710025195735) (lf 3211569)) (node (lf 119309428007049) (lf 12953510047) (lf 62129454243913) (lf 116558702215196)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 130307497500845) (lf 126456320278586)) (node (lf 102816082665643) (lf 999917878962077846) (lf 138553767657652) (lf 102816082665643))) (node (node (lf 46732801155093) (lf 106115288719541) (lf 53332689952801) (lf 3277149)) (node (lf 981871590655615122) (lf 4362567728) (lf 128108608659625) (lf 123156577386536)) (node (lf 95119098552453) (lf 14027432077) (lf 140203907735727) (lf 125357748158536)) (node (lf 130303739125901) (lf 1008925627905638552) (lf 8523833435) (lf 130303739125901)))) (node (node (node (lf 84122371432581) (lf 62126769446957) (lf 68725718556701) (lf 17114718431)) (node (lf 7822230220957683957892) (lf 12550750362) (lf 7181492323) (lf 1753174)) (node (lf 1302683) (lf 125907571875973) (lf 130857723322538) (lf 102266661453876)) (node (lf 819750800968704162) (lf 132506252353681) (lf 132507057856721) (lf 131956428636256))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 139103053717709) (lf 3187075)) (node (lf 204820) (lf 68723839311901) (lf 131407277777095) (lf 117657945423896)) (node (lf 123708011454623) (lf 128106595147973) (lf 132507057873069) (lf 123157516910646)) (node (lf 101716168319113) (lf 14832836821) (lf 1007699) (lf 101716168319113))) (node (node (lf 14026940553) (lf 32988905898004) (lf 123710025162911) (lf 3277117)) (node (lf 7969822186296669536392) (lf 12550856879) (lf 7584161893) (lf 126454307012636)) (node (lf 1351717) (lf 181426532859980) (lf 8855504637150434525356) (lf 109964048269376)) (node (lf 129205167022243) (lf 122060220711062) (lf 974903) (lf 129205167022243))) (node (node (lf 86321931657363) (lf 106115288719513) (lf 53332622835744) (lf 3309933)) (node (lf 33537319477269) (lf 12953526449) (lf 132506789388489) (lf 138549740404776)) (node (lf 125905424130181) (lf 15906611405) (lf 1080995317913796782) (lf 139651399532616)) (node (lf 1062946280693907620) (lf 6241869907) (lf 68727664902236) (lf 1062946280693907620))))))
set_option maxRecDepth 524288 in
private def p2479626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24424c4c2c30e6e092c4c486d3132301e412c498992f610ec21583670ade092c31487e70ece140429d85a9090a18824bdc96f0586102c4bc89891322264c377850112f626140af830b128212d24c9c5fb075e102c4c98995132e266e4bc868e933324f437649978c560a241208308932b0b4c49e86b69327112409bc147026e0b6c02849918816264420582c3127a181c29b82d30ea92646161876702ce25ea4c7c98b0ed52636361898b8a66181a4c4c40b0586181c4c3c5330d4d261630189838b7e0eda4c0c3a9079925fe29b85330f4d25f61b2844492f7221c12b49798586221c3f5497782c224aa226c5df04d511262268361089125d62dd825892e717b430149718586102c4a9496f88160b0c03b895292db221c12c496b8a3a078a4b4c16b03b207f24b3c1d902b925960ca85750989258e121802d039525862f6861292bf00f44af488f910a223c4afc1410225199e342866692bb065c4adc02f0395256630385ff04aa23924abc5730985033e02d800b019e00ca4aac07912a7248c12c49518be6253e20d8602929b0a0c131494b85721dba4a4c07304b119ce339835e928f01dc12c494582ca250e27181b092831484303493f849a0a8412c483784ea084c41b434787b20d1c1ef493d855a211a49dc2a70f95030e03b80c29273022449bc07f000d24d62e08604926700bc1ac4931882a0ee2497c32b098524b62df83b89257092c467492982ca20fa493c2ad0fa924261878908924b096c491c5c7077124862f58268923f051c41d4229847208a4028491d80e2096248dc21b05f924661858336922f04942374121824203ea48ac12d05f9244e2e184ac92230ea41dc490f80ea23e2486c0af04e9242e2ef87488cdb19b41af4909893612aa483c0ab07b5241618784e10961240e09780bc91d301b4474490180f223fe20b88fa91fb12bc2e183ba905b0c3c41648fb861e0ef247cc12b018523de2ed87b091eb01dc1dd48f3848216ca478c5050b6523be051800691db0a8c17b466f8cee19061af86410cdd23ae106815b03c923a608e80fa91cf1814472c5bd0959238615488e091c7077410248e1849a1faa418c17f10611fe609e87f891bf13bc46ec38b0671236e055827491b317a413347e186120b743f048d789ee071246ac4ad0b7a1802469c4d30355234623088aa831b01dc12f4185830a000c0c648cf8586095a466c37f0a360d9a465c06b080a03da464c52d0c01231e08d806100a123160c18173000d230e2b984c30c42117419648c18ae616c445fc2dd11550c6618c8366917b15bc45dc53d0b5122e62b684c2916f115c1ea48b5814e0142459c12705f122c60af8256915f08bc02848ad832e131a455c24504620142454c53d0d0f15341b3466986be0c5433486870cc918fe31f866906bd229e055884a914b15a422986149147093415082569143126c256489f866213f4196489d8bda180244dc24d055a097230dc5970c36160228ac50f0a2a12aa44cc121080e11aa44bc3a90795225609a8050912701dc30bc2590b8e0eea30ac6170b6a1852448c5bb0b82184a447c03d11092236119887091171794134488984961baa443c5c10c05117e22f8050910b0b7c17080509107084c0e5484585062112440c5690b1921fe19583de90fb075c028487b81da01ba43cc66b06bd21de151875a90eb1cd4154870490e70b94173805090e305ac0e1486f83b20a7a436c0f106cd190e321867290770b3c41d485588a6184a289c29f03e7046442a41f1844e01420eac1f103e6144c0ea486b887a0514434c39907e61262433c2b505421c1a432c2db05ba0142431c1cb02ae0732430c19300a1217e15c86c490bb07640ff485b845e072a42cc2b505721c6242bc23702f2073242ac20f00a1214e0b781c890a308dc2a785b2909f05d411b81cc909b065c0e4484b86560f6a424c5ed0a6e1802423c5f30c05211611981750399210e08c83089083063c13a483f8496096a41ec49b099e12ba41dc2d100a120e610588378232014241ac22d0326072a419c22d00a120c60b78006831707340e58157031520be1ad835906e20ca2416c3a9077520ae2a5823b073218d42d948298656131a413c4170779209611981750506070a411c823046608dc3b548238e12090438b482187e2020c06f481f850e0a24390481d87320d6a40dc399093120660418006902f18943b246538d06194a40ac3f302a20382409c72b09fe1cba408c6ef02a21bda407c285050e1bba406c5cf0baa1e2a405c2410b6115062a0855290131a24335480784ea048c05a4805882e200e096847c900313dc26247ff889e183a2a9c55306cd1ff621d842b06cd1fee20f86028ff3053c02847f789ba1de23fac5e90f7e12ea3f9c40b0bfd1fc601e82068fdf04ec0a680508fdb106c23e47eb82c2095a3f4c03d00cd1f9e16187e582ce095a3f1c15b03491f860a380508fbf16f425d47dd827e054c02847db893612ea3ecc24b04cd1f5e0b282568fab093412c47d3840e080c0ac81e48fa304bc17c47cf873e12520c3c001000a061a21fc24b04b110b6216843f06cd1f36025804d05d91f2e2f986008f93093c13447c7853a080a3e2c149027201423e1c16d02f6001a3e0c4fb032e072a3dfc5c504cd1ef6218844306cd1eee3dd87a509aa1e9a3ddc4df099e1eb23dcc21f05ed) (q (ReplayFast.packedGroup 6 0x102c1998699062a149422588d113a61c5c358807713161ff428683b9077a16fc1d585ff0a5a19a2468c5bb0bbe23444ef814b0d9d274e205898b08161f6435a87fd00ee25b41568735124a274c4f3c2391075274e0ee83b902be07fc2df89e0934b013402582f288971a442fd83af134a112c468c8bf11a2242a225c44b0472102c41d89d293bf0b144c849cd8816262e4e4868c902b0b144b943dd86560f72225c40b127a09442fd83af089620ec4e6444b87e626941cd802b00ce112c01e803b0806125c181881501c601a404f45258af61a6418a83330816262c4ef87050e2e1ac403b883f07720ef42df83ab0bfe12a429286698a6219a24f2c63f0cc9277e20584491076117a224c5fb075e11240268147047200f4084810b080a11141b1837f0f8e1f4a4c5c57b0d22262c34c49dd927a1cd24eac40b08bd262e4c5840b13b9262e2fd83af0892269411c802b007a019c1b98445080a042c2fd83af0212112218ac40b062a277222fc93d0d2d0c56205831508be27944ef85fb075e112411d8251028e00b401e828f061218ac4ea8109021610144c587c693cb1c143588077107e057c1dc83bd0b7e0c2c2ff852109521c4c27f84b493bf0c542fd83af0892102c4ef89dc93c7057c29082068213102c0388109124a0ee40af85bf040e278629085fe93bf08ec0a386ac93bb20ec43289d593a6242e2ec890a88bf0c544ea802b08bd276e0b2871293ab275438289d98bbe1f624eac3150bf60ebc4d2823b08921ab422f49d3927a27363ec873493170dfc222445f817617ec1d7883b08be273427c898a939b102c49e87350eae230e12588d888bf0ebc205893d08bd22fe2ee85df0e79117e43285fb08be230c41d87e98ea61d7422987508d5b0e743f4467d80a200f4085431588160ebc2fd8635073222fc18a86ad0cfa02ec4d283f313a6117c24b802b089e273233ec23b0c6a102c128828f13aa27640a589db0cfa25b24edc2c5055a20ec36849d9847618d418449d78aa216ba4eac1530611274e11d83990c6a102c2fd80bb134a0fcc22f8497089e100c22589cd927a230e4b0883b0eb9112e0338381007a112a356c2510bf60ebc282882b0bad19f603c80770d590c5645f871b0e0a092c2ec85ed073218d42c28333081625cc16286cb02961ff42ff850d062a1c3c1f384970ccf113c3094315875226f42e4836d094614e418a86670cf922fe31a840b139a230c38a88bf13921b2a4e6c9cd049618d41cc823b1386102c49e89d504b20b144e949d58c6a0e6411d89c300f2274e16989d18ffa1b424e7c4f90ae616c24e6c635073208ec4e1840b0ffa272e36789c9858a255245fc39908561ff42b788bf135e16bc265850509fe14843738713138f059445049c581fa112a4e1c56f0a7e16ba468c3e711a1270612587d6937f0cac1ea49bd87520eda4ddc107053d25de2df85fe8767170c1d984ae92df02941ec47e782f212d22bdc7e712de25dc34c840b0af626e616189728af726e4205877f0af61d24205893d059a1d72363c029126915ee161824b130a0c2c18787ab0c0e1fac46785210e02057c28084b488bf17642ee85df11ee1b1c3cc874909f20fac4c5832b015615ec13f88db07ba00ac0ce845e93730b0c20588870c06181c2f685370d8e1eac27f87eb0e020a240178241116207324dbc3a9131126be2d885b313530dfc28c8366934b050c0a8844892ef1f9c161840b12ee25cc3da499f8aca18424c7c12300a1262e1f5832b12f6111420183d491ef176447b498988a60f2a2bdc3f3065622dc4bd835b125e0d9c242839b0af626941ee497b86f20dcc1a947ff8aca1ffa4bbc40b0586262a49ac2d705aa0142408c2cd0dd91f9e161840b1312263c3f3881112ee262c37e48d18c5a117424b839b10c92046161898b0e891f9e4bd89a9131e26244b787e7102226dc4674811873218b4238816112e21abc40884ff07e6234424b85b10b66100c4cf48c389f2230a3f3c2c308161f9c444897112561d0429b893504ad2656125825692e3059c0b086f8918718b44ca88c0911318b427988c28fcf22244b880790fce14244d7824b137126be16187eb135e14ec28f81cf05a61bb42f9829693731bac47089b08fcf1f9c4dbc24b049a26c23f3c62d05861fac3f389af0df214ec4ca85a8936b092c3f548898ade22224d9c5df0e85222616189b300f2097c12c8161111126ce4d7816111c224ac4d8c2d30e6926be3fe86c88fef1fdc27884db0df526b61bf83668fef1fdc37848d182a218b41f988d1092d26a64c789890dde25dc39b499788060d9a4c7c98905b21bbc17188e10e9526264bd896f058626244cb898f05b21ae2419c23f1065263e16c81e70816263c4d4814f135526a64d68281081626a424384831356090c4d083810c4215bc1b3842b0092004400980d904e6070a4d6c02913570ba417580509353038c0708071015624443b14997881618a4316898e931b02ac070498992f6102c4c4898d0c5a265a4d3c23f061126960548050931b26244b782c3081626344c4897b0816265c4d2823f10c9265e161898e931325ec4b78629131209044cb89a582a2268e1448308934300a40334997932a090431482c308161ad412582d30d6e17cc4cb85b30a4218124cfc37f133b15bc1b349978a02095c0b386c0932b0e7c432499380f2) (ReplayFast.packedGroup 6 0x10544ee4a918a5a1a8a547c41d0a6314c42ff4a738bbe22fc485873f14e61ce2546c5b704d709ac34a4a8b844206ba544c3a9150f17741e64a85926a184c22787ce950709dc51fca3f06112a06230845900a200f45064a7f8082007253ec21b0e31297652e86a894f701040034a798aca147a52eca5d0d3929d610e816309da06aa2a9c55314e929de1c9849494eb1a1c3d34a7387ce277a2a3c72f0a8e1caa2aac54f0aa9225e2ee889694e30e6424a4a6f8e2e151c3894a6d91da1c0a535c5cf0d2529a601e886494cf09344a34a6594221c0a531c5df0e3929860b2825a94bf05944664a5d94ae1a2a52dc2a5025a0be233bc6770849296604a800694af173c5224a5591161a52529c12f0181189e31386aa94a3057c0d54a4f8c4e18cc3d14817902e1dba2aac5550f4d293611082fa8cef0ee41b583ba884b190433b8424949708640d54a498c4e18c43da4a478e66189c3904a4594861a4a200c3ab081a11442004a4380ee02fa520c18104c528fe16b88aa947b000c04e4a3b8ad217843074a3980d60272291c523093a12b251bc59108ee18524f4c9e90611276e0b089da86e30dc41b34a3194620f6a51ac49b09a612b21c6c38d0c7e19d2519c163095928c6058846b07a928be20b83b8945b084c0d04a2b8bf22152514c5f90f8d289e18784ae90ab178c42a47c78bc21f1a512c5e91447134c510c49b0979287e2748a1d861e23f250dc5cf051d286608f81250811285e2a7860a942b13bc0d84a138d0e1c5a508c5590a8a0d9a507c52f12092836089810f010a03ea476c21b11d9282e0b188d2941308742c94a0782c606c2502c57909851bde3cd84e70ded280e08e806d0171280601e81fc93ff15e428f49fd8932187424841f1846a07c24e9c1d902d6063c0ae487980560e74033468993a623da342c02100cd19ee36481650db9198e29f83668bd717ac44b46618cc6198232dc6630cb5195633186548c9b198c32646478cc6191a1afc67b06bd193e342864e8c8b1a1432246718d1221e21afc67106bd230631688c092c714144b147e789ee1f9a471c54511c522f631188bc92d7133c450488b849e222a42bc50110ad20d613e8834905713fc415496589f625923f1c20d0fc5232e108896a820b041446549f98ad21f6a4efc62d08ba124a068c0d112670b1420f89de81a3034434645a3865624ca068c8090d3209441d7810901a227e42d1492780ee249a2d1c2d505ae24d401e810f022601ac04e80fb0006005c1b285a293f701dc4ba49f990120b3434c480993b21a5230dc45506be202433c45a383ca07f2259c0210385034634c81090bf6034413f830905b20b3416a82d7126a00f44af810f00fe022407d836106ca1f4c00385210c36168c31a855b118a07f40ad84b311ee262c3ae87590eae17b43e3c5690c2112ce25984c48b471a64068827f126a00f416a82cd0212043c16b895f00fe03ec1b287d30a420b6418485fb0c6e168c2a586811342262c3e349f789ce13b43d349f583b607fa4f9c565097527c620a85fe81a31a6408489f101a21a5a4f8c24d0be60ab449389eb80e204340728298939b0c3c19a498b8be60ab430047c78dda1d543a681650d5b139c32cc30f0961192e20a86ac81a320ec01e895f0c96043c038807f0112057c3e38521131627344f586590c6a034232cc03d0c9627c401e864b02be196412d87450b8a231427684ad0e8127c60af883f0dd527ae0af883f0e7d273620a8924931725a4003483980c220e24bbc5c50959233625688b18b8a096a356c97712611a0e11e822b00a11a0601586ac8cd7076c0ae45578aae150c1b340d1807a257c1cf849901a2019a2b5c35f0ad619ac34486808cb300f44af864b00e2057c41f464b821e0a740fe457b8cb21a0c32541098af6042434847fd80522684071838100220122084c109139911261bf838104050c560af81fc82130c5422487fd13160422244c0ab07ad042608489e70d2d0426205893d059a10ac2058935007a042435b8077124a057c10388cd03f904261668935007a052c215827f06121224084810b11d203723fec4491162082c3fe8315081627c411e803d0ed627ac0ee82e3053e1dbc07689ed0a4214b410288c50ecd27c618a840b00a20b844f549ef805e038a44fc89f0989262e205893c9163112418a842b0816262c29088cd13da1dbc17189ab0e9600f412682ad116207f24f6c5ed0bfd262e205898b13d724f43a549e9847224d24eec6a30a5a17fa4e9c19b000d272e015893493770dcc1bf85ae92db05943d348d18a9612d218ac57b062a1a42334c2c5055a1b4218ac669062a102c46889bb13b21ce435a807712da0b1415686cf13a61cd24e4c28f061126ee468866908161ae403b89c912da1b4c15687fd0e9624940ee83b902be26ec2df89e1040923463348315081623444ec873913ba102c4e989ca93bf01e44b649d393ce1ff40ee89bb131607f4290853f0a86057c3a289050e81262e3fe81dd1376080a468c669062a102c3af89c90da61ff40a2893d0e9607744dd88d1040a148429f85430bfe1dac3b385bd09d60c3c25548d182be2494038810b01da23143b384e5061e1ac61d983b68cd311242bd86908c870d7c321864c8a4b18ac2b985aa8893102c49e84490d2d14360bb800688931a64224883a8897152c3f343158af6))) (q (q (ReplayFast.packedGroup 6 0x37c08b88ae95df00940034aed8b8a1f5a428c62f10a12bae12b85c5095d2ba60b284b095cf081c0fe853f03c92b962b6892e95c7090414181c495c315b42624adf8b7e0f2a56ec14313452b6e2798956958f2b1c3004ad988ba18a431046558caa0f2256bc0751221248e491826895ab08dc2d54ad38bde14ac3004ad18b8a12f2567c5e50fb12b362078acb8be2180a564c6030c020dbc207866c958f16f42554ac592ee095a4e3c52d138d2b0e55a84aa91630c3c4584ac18716135c4404abf82ee010410381fd0a36079255dc12b0fd92ae61ec82750426049417749f9899a17844fc4ab78816180a55ac5bd0bfd2aae0c0800695530af417b4aa7871611fa552c37906512a863ef87c6953f023c0034a9d8b8612e251ac16514690286297858e8137026c00080a09537051c4d34a0b8436282a458c07711612a66048881895231cd42f98746951f0ae4153871e813f038406f8141013d29c6106815b03c522be12188ae916305944588165095d29a621983930931171e03982ab04b114a629485c693af09ec13a41df83be05724c4c23d072e275a460c45d07a922262f184530c1d20ae11d83088fe314dc51947118956170c1db46f78822180a18cc5330c01074e1d485e3131104ce34b81d314ba04cc34e868b09da1a9c2f984ed09ba13c427384cb0dee1c4435187f10632299c30087230e5a1ca429083990c6a16a424a88c10aca113c30787328633132c2ec888905b20c623f8c2b1055a1c0c391882b0e511c462f98a9915091bde3268aaa86331e8c2ec85dd11ee1dfc3cc839907ce0cac26188b706a615b418c436d883e25ca099c69d14ba074c273813306da1fc22f5c41512e50db62f984ed09ba13c42738a9b06da1c4453485d30eee1bdc541839914e21d0424c844f07ce17ac3c84a69882a174c2f987130562180a388c4cb04760c2413b85d30eee1e943a087110bbe1bdc1cc8a71118216c42278a9d0f551c463d287410bbe27c429085ab0aca15cc30887aa86db139c2768a9b05ea17cc315863506da2a3c3d18711056229a2547c4150ba61c4c3d58a73856225ca1b6c63506da174c37b436d8ba610540f3862b0f5617644b989ed05661b745538a730a1e0d7c1b683bd00e2222c5478a9e94e717cc5504a6992e6107c208841d154a1802099c1d309ce04cc3f8c5d30d8104ce52e81d309ce1fc42f98a690266180c27686a7082a29cc29085f309e2132c5488a970ebe1dbc3b2839914e21ffe2ec87ff0b512a762b2860e952f23b43484a918a42137426586a10d4a15cc26285a90b560e7c1048246826729740e984e70fe217cc3018a5d03a6139c27687f114e62a2c20f8411083a2a4454b8132951717cc542c4150c052a06529869894e7139c3f887ca94d3139c27884dd09da1fc42f981e70c06180420a8411083a148454d8a690ba629cc1af87ab0a1e2a2a539c4cb0eee1e9437b83990ae616a2534ca9115291fc61538a948c9308e43f841d383a61a5a2e3c49d1465128e01e8112876315c42d741d38d161a740e98aab14ba2a640e9c1d30d150c0e20d86d683a71a7452e85f30606074c55a8abb157a128c05f80710762180c1588ab90be6180c15885c70c921f2454f46499536174c55b8a850f35171e2f98abd0c060ac432480710b8e0d7c5538ab7153a1f2453445c795360db41db85c7150609aa324c50f150219242e3826a87632af417a85f3082a104420e83b114e62a96295813294e729cc1af8a818a1e144432485c9049e2a7a324c611156d128e55e80bf0be62ad4290853700e2192429a85270d4e2a9417a8aa907562afc1db84a3061e2a044b0844f0d4229c434d4abf8a6e17cc1d58aa7076e2adc35584a30b92093c534c6cf0e0a29a40894aa58b7217642ef85db154a0edc55b8743061e1ce4382857309f208ec2d546498a6a149c20a841105ea04ce33886490266030255ec5f305661fea55dc52d13b92ae62ef8aa505b22a7a539c5d9156e22262ef85db14e6242c3a087450e7e1d0c199888895032adc53985c9049e2adc3a286cf0e0a1d2439f873905b62a045384ab784ee0b64184871b04761ed255ac5f30bfe02fc03883b513ba12c4255815f0b8a16dc131827704d519562e184bc83a729742f981d3156a180a14dc56f0c41074e0e98699043606ba0e9ca5d156e17f420e8411083e17cc55c80bf00e21a3408680e50ce619540e9829a9573149c4ee4ab794ba17cc3008ab5854e1a62559c23b01a12ac620a89ec86070c0c34b4aaf83361312181c3030d152ab6058805086072974181869d15322aae533869295330ab4349464d854e0ab4390430394ba193434e8303153119fe31a86a0860702fc038830304c614e60af81ac86bf14e41af867e955319cc32d8225035d2a9e2288960954b176448586e50e362a3e5478112954701c405f4aa1953618ac5458a9c953f174c3a04a9d8ba61eaa54dc5d30f4d2a665488698952f149c54ac5d30ecd2a4e1d583b6952317cc15386010c0610541b78411152202fc1d886a10d4e18a435585d90c260f3430d4a918be6143c2938a8b0ba61e9c3cd86290f552a2e2ec86108c9b2974545864d0d392a3e01e89348cdf159c30844238cde108a326c5f30c9a23244eec5d30d45193615985d3017e2a444ee85f3151e17fc20883b501821a8c255849d0ce6193409949dd8be6) (ReplayFast.packedGroup 6 0x1c4220811297a7160c52681fb0d1e17545d181d902e6055c0cd81fd04322f4c5ea89d90e812f56273816503552f4e38e826d8bbe09b25e7c4950d41250e1108942975b0ae439b4a4d83222bc24fec2b9113918f610181fd0a42057c256458383f617345268bad0b062e8c0ec81730baa18f410181fd174214840af8bb5059a0b4c31b8437022601c45e789fd0e8e1d145a3874093fb20fc395872f168e1cc231ec58303f6173441c820b13ce21bc08f8bb300a2019431e8639086e27f41e08112975b07ec4b4823504162eb4437458383f621bc08f8583179b07c44b445838baa07ec2e68bb3174607640b9858302be07f410c89e712da2f1e5e286e90dfe2edc3774bc58d2605945e387a892db1bf44b6872e8b0717540fd85cd149a21bc5d9811f174607640b98bc50a42080c10c89e70b061ecc3978bb70ed5160e5d181d903f605cc2ea85210406279c2c1872b0f521be45e3cb250ecd160e5d181d903f605cc2ea886f17661484101811f0416014403284cd0a5a1cc43d7849b118612bc3a3830b05c6160c28f836708820e125e2c5cd176a08a45e34bb5978a0b8c5da8bbb8df21bf45a286fa976b2ed45dd8bbf0ed52eee5dd840b022601c45e78bcd17a31cbc41f8744979f1cb441f8742979b2c945a2872a976b2ed437f4bc5899a2f0c5e28bcb97961e9c45087ac97972f243968b250ed12f265aa8bca978f13342e682cd05a620ec184828f011a257c2058baf178b1ecc3d48b450f5d2ebe2ff85bd0bda12b43d54a4d974607640fd81730baa20e45d781fd1742057c4e3c91f024e2f1c17189c70dd21bfc3778a4d0dd5271e5e489c70e5e1dac3a28a4d857226524e3cbc5179229344e34bc7824e2f0c5e48bc70f6a2f2e3b78b250e652f263b68a4d0f652f1e5e186a716aa2f16526876897871be437f86fd168e1bea5e0c43709212efe3b489c78e42271c3b34bb58eda1ecc1108bb4977b1bf43808b550df505ce0b9855704092eee5dd8bbd177e1bfc11087b2977f0ae43034bbd8e5e08843744bbb976a2edc39586e91773234c3964bb785720bda5dac6ff0f52234c3d74bb383b20a7c08f81fb17461a0c5d04a158e5e1c8c50a86e8976317b442a485f85f604bc17b885f0d6507ee0ec8ba3008600f41b3883b10e60a7c08f888505e22c7410b81fb0a3d2ebe0ec816b14020a7c58e8bad823e014226cc20b175913362668baf0f4a13643d34baf89a6138c3d644cd8df21bf426686fa975b279c17844ef89de1bc437c86fd09c22ea2277cbad175e138c2778776975f1e9c274877a975b2eb45d5872e975b2ea43958bab8572097a5d4c52d09612e9e3b5875f142a1bba5d2c5b50c0125f61b1897c974703c443745878bee1144307858708f52e863318202973f13945cec30f16212e6e078810e973310541de4b978a7a182a5cac041040d2e4e27381ac972314dc302498f8612082c02e898e971f14d420c8606971b2db40ae820f05dd2e2e0b88aaa95e305ac4b34a3589a6059451a8521149616ca331c5510cc52b960ee853f0ada147a55fc0f10811158e144802901b115762ae83630ac52a6e27d8af094df09f454d49c789b2271a4fac003157d229e1f588a6845b09f411649518566254237bc5f10ded171e12685c69213150c4fa44b3846a12ca268c4d1121110062fb84009427284450946898d12242a527c4f915c9205e52788168aab15545374b898c62285a4fac17313e92e1e089810d008203b40034b8582b606825c1c22103552e0624d84d1144d2dfe0ee829e96fb0e2c19a4b218eee2c843c84b49893613442564a9d8a8a182a07ac0f5000a0d945a4829e89af135c54e83cc96eb065c5ba4b7b847e04725bcc30f077512ce0bb84b2868b0f7c1a283d896ef065c414c4fd10512a6e54d893496eb13dc2634835881623ea116c835032608b45ba800d03892dd6026803310692c8626b856916412dce05783de96e303b40884b6f89a22882564cb1715912db60918274826f04dc1844b6b8a5e059c5a24b69885610225b3c441085e0d9a5b2c12b083612025b1c1c5001a072a5b0c23500422d7e0bb81cc96bb065c13a4b5b8a66227205ac06d01692d660bf81cc96af105c23e4b558bda1f1a5a9c41508a617b42ff847b0b0e22225a8c52d11392d3e15e884886f70dec1944b4d8ece087c3894b4b8bc62d0a5a4c20f03c52d1e2968b45893613342564b438ad2126c26684ba968300bc0e6411d805a073205ac11d01692cfe262834509912cf62b684c89677066c13a4b39806a038259bc0dd0016038259ac97704b92cce00783289663107c48848b189d222c2597c2a105f10626000800503112cb60e2805d03912cae1b2851d053e01b407b4b2980f201cc35e4b27858a0adc3b6494f8bda253a592c2b91647088417b4b218bc6114c25c85bd0c1d2c7e2ec8612963b083c109815c96370584375481b87da206a58cc92d0bfd2c5e2f785270c01233e29b816712ee233a58ac1671627137c5624b118776170c2554b0f84960b043f24b0d871611ea585c23f12692c260518820960f02ac1f283da960b053449a4acb88262b2a581c1670a6e2c0646785c10c012bfe205860a95fb14bc3834afb856e2be620b8954909b0a0442648c18656230257bc091000d2bd614080a701c12bce14087c0822f038c08b80de95e30a040cb81cb01c6)) (q (ReplayFast.packedGroup 6 0x57c0b8883b028e044c03883850e8a13343a0438597760e1441f872a870b24a43978b450e59068e1248293174607640fd817303460e1441c885f02d62f3410280e90b05217e0d1868e870b07644b482030aa2271c37e43158d062ef20d1c3150346092414981d903f6080c0fe855102be05c43b583850e5d0c560d181a704922e8c0ec81fb02e6086441c831510be08141bf855102261e9c3d6808b12da234a42fc21903462e8c0ec81fb02e6057c5d9885e862b20e410c81a3049207e40018ba303b207ec0b98005062a08140af8171013a217c1e0c10b01d21a0a18ac551174d068e0d381d903f60c540b881fd02ba08240d14315974607640fd8173062a0a4c45081a7044217ec5e34315974607640fd817305262efc11083c084930a4c5d181d903f605cc14f80e904920814101815f02e208644f38683062a294442f83c1177d217e3d688d30f4d0f065928bb90e550c560ec8ba3053e03a40fd824904061a0c1028171179a0a4c0b986fd138e27fc374424983f607645d1829f01d22f34149817304920c541e086f90dde279c42f81fd14f21bea1e0c1fb03b20f040b881fd13ce092434c43c183f607645d1824902e60f04450c15f03fa279c3b381650e410f0618a824917460a4c0ec81fb02e60f0439089ff177d0f0618a8ba30a4207ec0ec817310be0b341e044cd968e1d0a1e0c3c10e561d0446187a487832d14352431584922e8c1b3853f0a4207ec0ec829f01d22f340b987a70ed6279c42f81fd099a1eb40af88a084932e8c1b3853f0a4207ec0ec829f01d22f340b982f5062a1bf412489f7078205c452581fc87832e8c0ec81fb02e627dc149872f078227fc3068bca84932e8c0ec81fb02be07f441c8367053e03a45e682f50a7e0924032815d02e60c544b6829303f21e2429085fb17560b8c13787b50c72098c2f685d9020a28dc3cf866709292eae5d183670a7e0c545d3c26d0e890c560fd81d9053e03a45e683150d1d271e37c86fb138e29e60af8b46938f07640ae8b1d03460b8c5de46898d122c945aa87328d131e940b2872c88f30bd45e48b250e590c5652882f517460d9c29f852103f6076414f80e9179a0a4c2fd81f902e611e453c89c710720c5223cc53f099a0bd429081d9053e03a42fd8ba302e207f40ae8249163a018403281a305c609bc31c8263020a088400180050d120bec2c98479092a1ec422789610f5511e65d389ed08f21a825d3c78d146e1e8a3d8c4950932113c237896107ce1e343d884d10efd29e65e28bb494a309b44378694946f17ec238841512fa044c50ac071163109260fe815d041209224ffc85f05262e8c0ec81fb02e6285451b815f02ca1d9c15c89fe946f0a4c42f886f142a2ecc51b8385857226541c28744946f217c34c4a3182121d8250aca4d0d1d27fe0fe89e184320bda437cba303b2066c0ae817103f60a4c2fd81f902e6175a42fc2cd03b207ec0fc8293149a279c0fe8171123e0bd442f86f301a21ba242fc86f10be07640fd8ba302e607e414989e703fa05c448f815f0406148416982f503ce0a5407e89e10e561c9439984e3175e2274208841d0592197c291864093c320fc068873a90df217c5d181d913ce07ec0fe81711742057c5e8485f83b207ec5d18173052629344f38ba110be247c43748cd8de60424374486f80e2044c20589e10405217e16985bd0bda1ed43d5870109c618f2403c6f309ce1e123a4c30f0e711ca62f187268b070dfc08744ef8b8a16dc13344d9946e0bea149c29317661a9a149cba303b207ec26c84ef09da0864528829289df0a4c0b5868e85272e8c0ec81fb0526081226cc2030527284435441f98b9a1aa45d181d903f605cc2c18a4d0d1e17540fc8ba117a605740af82030a4227dc25b82930e5e1e9c1e0860d0bda17645d789610c2218f457483fd093a0dac2b543c18e5e1ed417189d90e890a4e5d181d903f605cc2c18a4d0d1e17540fc8ba117a605740af82030a4227dc2e681e701fa0a4c39583c10e660b4c5c18720878318342ec83c10c721c844f6822105f6102c2c9812712c20e1c23b844f092a1ca21e0c5d90bda0a5417a89ed113a0b244b086110cbe0ff42b38ba906d61902149cba303b207ec0b98583149a1a3c0fc8ba117a605740af82030a4227dc14989fd13da102c34c82cd1076051c0898071107e096c3a085c50c790a4e2c18a4d03f61a3c0ec8ba302e62f4c0ae815f03f22e84101852113ee0a4c1c2cb250d310a4e16982cd10761d240a38baf107e01c4205811283f307642c18bd302ba29340fd868f0b9a17545d181730432279c0fc8839041621bc08f80510d06019426c89f70526044c2058441070a27fc1b34385870a13bc1e08b250e5513be5db872e878314b44f68bb70e650e163b787670ed60bc629689ec8527047c0ae815f000a01c40468105052627fc1b3838506160c5c2778ba685270a4c03882f10c72201c1e0849914620cac42f872b17561d9a42fca15119a097c29682b90ed5136610581fb107221bc08f805100ca1a0c0ec858317a605740fc89e70432293434785cd0baa2e8c0b980050f521db43d984e709b20b8c31c87b705f629e4089808d0526217c40387a107c2126253cc43708821e841b38a79146d13662e681d903f620e4437811f0b062e8c2ea873117a605740fc815f09b21d1c4ff883f06ce) (ReplayFast.packedGroup 6 0x18764a3878c851b187414685db13650a3630e88f70bb60a343b4461d8eae18742ef8bac8c3b1d5c48580cf0c4a177c30e873708ba0adc15a82a10c421b3c38287350af210f44b4855917bd1d5e2ec875712961936171857d84a215f432682b90e9515f647a876c897f11741f0819707b202bc17489ab04e21f1411a84b31782001c02f8870801f10dc2be84bf00a21f1411a8bc1001e017c003816b038d1d5e06784350bb202ec12887570c4a187422e85cd0c420b8c2bc857312060ba41718625072a26aa481cc03092b0adc15086d0872b10f43e2860b0b9612541ca806500b2157c089810f13ea28e23abc4710ede0adc15a82a10dca2f3438d875d149a22140a48235007a043c07880ed000e05dc34288e3072a0d9a067c5df17ae2fec06747538f160ab43a740cf8bbe2fdc5eb85bb019e1e0c03b82590e7e1d9415082e30ea5033e06785bb128e2fdc34e40cf8bbe176c5eb80cf0ed21d0c146c2a105c61d5a067c0cf051923d6150875a851b2fdc0fa80770b72240c5f441f58ec20ae43c540cf8bbe2fdc5eb8435017609442dc861d17de0a3439b873b056e0ad415080770d9e1c1439a8a4d10e607d439c80cf09ee23d43a040cf8e7200f411a8b61000e03b414f81dd0f7a172c5b8810f0e82033c272830f039a057c47e41f590e600f411a8a4d09fa0cac0168a0516c207343de81f5000d2fbe5fb8bd705c630145f7861c980b1d84150874e97df2fbc5bb843498071d2c15586d297df16e4481875f11ea172c3b3461d8bba2fbc3b141f596e203b414f806903ea21fc30e860a98030b0412c4bff8bb617743c94bf78bbe2fdc5eb8bfb85b21a525fbc6990bb61a942ef869517ae2fdc2b9843509f62fea5fec4a9066d2fde5fb82b90b6a1744529879f11921e6a5fcc79111922fe43ca4bf797ee1a625fdc19709892fe627d8bc697df17745f788be97ef294c5fb4bf397e61e9c272877a97ef17343d04bf58b9a1d1a5f9c4eb09be1dda216c3af085a2d125eccbd906a52fbe1508be185c61d4232dc6730cb6088a5d9c5c70d2d2b6e2ee869e956f0f9c24b49bf85561b8a4bac2d9117d25b61d780bb14b9206e27884e70eed1bf615682568df70b643a1443597ae177c34a82d9086a1bec379807717ae177c37586ef05c6206c37646fb97c22f5c2ee84350dea176c37d896d11621bf24b6c4350dde173437f82b90b6a23242e886f8886b2f845eb843512da290c3b0496d8bba1d8c22e85db0ed20f841ea832b0ebe13c405f807100e61b4c21b8bb3066d23061f389be90370a844ba443594862f845eb85bb17da10d415c881b12da230455b8adb17cb1f5c3c24adb88ba0f841ea88b1065d2ade2ed85d111621e1a460c5dd0bb616ec56d88c092db09442dd878904ae17444b6481b857217742ed85b5103618a41cc8be508ba0f9c55b848e97cb17742dd8bf111831f5c3c8481b8f2a1e2446087ac886b2fb42ef85dd0bb62f845eb8bef17ca10d440d87af0f2e1ecc458c57315b1206e2ed881b0bba1734458443597de17742ed84350f161ebc3cb88c187da230221ac5db086a206e22e86210b9a2fca21ac5dd0bb61e0445f87930f2a0fb421a839910360ba44e788c7091d2f965f28adb08ba172c3c587470f5e1ecc1f084f30ae60f6413984c497e71e1c2b9878895b70cb43c98adb0f292f962e88be50f0d2fc62e8878097df189431487b297db088427681ae97d70ae412c4be992621db25f3c16511452f963c0878906562b6a5f1c73b05c61d3a4abc4f912ad0c7618e83c497c32a043504bdf957e0d9a5eec7390eee0b8c0b288a30e992f6e2a683910b51246e15a891a97b30c5c1b34bd78bb21aaa5eac5bb17892f4e2da88c897a31e0c21e86d6979b1e8c21e86e4979705845e4c21b03552f1e2b984c493b725c44ed86e6978b251c3c54bc38b762efe12b81650d452eb65d68746977b049409183d89777042c089840501f52ee629684ac976f22641ec4bb590b21db41618708964f2c9c37182b90da5252e4a587b697670c2c1e248d79062235a481c0771205003e0bb81c7001e002c1e24baf843207325d5c2ad119129862dd8a60974f10ac55f4ba380ee096a458c7730f0222c43c84b9580b600c22aac5550e32152c3d94b678f5e1c6457287b2968f172c3c2436988fa0da423f4b458f162d9c37148f5861e23d2592c2b50f712c8611980d094f314b44f84a518066070a525c09500820442004c10b001200d251bc15b033d228620588a093ff106c163897293ef028c13a49c782c2097a4b4c43d0c15234e076827100dd2286093849490bf10543d8c30f13091a260bb8b948c970b144a7458382ea2532266c165035911e63d28b210f350e165b682df00a10c5615e8249882a181a0fdca5102e507e639584e70dd1068e3c280770d8105ce0ec81fb0492068c17081730d061544101417383f607640d182e1179a0b8c12482930bf607e45d18173059a0c540b881fd040a0864290837f06ea18e423c83850f4e1e243d687b50bc217b44f8879f0f62049c17d4385870a1eac3c688f705f6049c08987b100e2192c3d143858bda1f1c3d2878711ee0bec4f881270f621e7218ac5fb062a2f0c1c284798ed21dbc5aa876a870b11e4353431582be25b40fe83150d1222820d1c24905262e8c0ec81fb02e6068c4f38969040607f422485210aa2)))) (q (q (ReplayFast.packedGroup 6 0x1c8c38f830f0bf2184c17c84770669289e40d8bbf0b8a09343a6875502ca289a530c30f0d6223ea502c9f513f72a3c2be873093eb17ac35449b3875e0fd405589b2803f007c00349df85421a4a4d9c76b04ea03640ce819b13660026177804b023e00224d9c2e100a2237e00f805311be001a4d8c84d09fa25d62ea83f492af012c08c80d91297003401a4919832e13ec26348f78bd61bca47ac56b0c1d1dae065876a91bf03b408548d7814621ea438c161114505760cd815d03be0a7442943238282007c01c8113003a110c19148538f7a04323eec0d50ed7050441b4729856e097a38bc0d5106d1bee057806f11322dca326c0af176e01ba2ddc279032e05b45c645b7801e1ca4399400f801e176c35245b59042037c04883959082001a007c00f0729162e2e58740801f214c56d80ab051a003a233c4b3000d003e007868e87bb057c451400f801e0e562ef8694801f003c16c8bd6836324c43d440b1843206ba007c00f03622b6c05883e90d1502c634c86a1036202c41ca885315b60f94438869c872b172c5e180b197ae177c46b8adb03620e541f585cb07ca177c05887410e761f7439c40b18b960a845eb80b102ca237a058cadb03620e541f585cb07ca0a845eb85df05c62f7460280b10ea90e5615085df17ae003c35a82e30d6d06c62ef885303621a545eb8adb08ba02ac1ec41b197ae177c2dd8467072a1d9c0b281b104ae193439b41b188ce0e543b381650b76095c23383950ece139c2e6876103621d7c187871683630e543b284670ece059427388530bba1d8c2ef873701562f5c2db832b07ba113c4ab876b14c21c5c25683b508f6162c0d843958df616d42338853034e2f5c2ef825111ea1d04145816514c201c403c86cf114602c439a8739072a21ca47acbc305422f5c2ef88a711be05940588bdc91bf0b8c3aa46fb88ce2f5c2ef86fb1786235e3268bac8df7119c37d85bb0b9a2f9239fcbf50e751bee5eb82a10bbe17345f145b588ce2f5c2ee88bf0f2205944518be088cf119c2ef85b50e7e235c2e586fb0e8d235e2e58bac8b6b119c2da86a10b9621c637d86a88b6b2f5c2e5864c88cf12844298bd70bbe16d42dd88710ba21cec3c180ab11ae172c3c588a707b21dc423384f111be1e242b984f304ae1fac300815f0e1a1484468868306160cec2d648d7968e07d2438c5dd17e1214e007868a8c87190c4424829848a16ca40bc1971616072a3eec16501610cee1c3833a8eaf13ec56a4743811229fa38bc5b90b6e0eec12a84ae8df716d45424681915e1f02321c23d02821a0231ac0650b551876321813089d3066c26344bf831e214a1cac02b072910d60158050872b0504071428d85022d72116c025166e037c41c80170385033e287856a816316dc18784e9095d003e00785db0bbe02c437d800f019e02c42ef8435017616ec4ba82d9045a1c5c2ef8435001e02c406780bb12ea0b6411685bb051a2524367422d85b208b43a382ad136108b6316845d05b208b4128861d05b615e42b982d310ca1cd41ca82ab0d9d08b62e6828d0e8e0b1436740b18bba003c06784350bb202ec2da890b11ee1e640cb8b77059a1d7425f86350f561d0c3ab878d07c2205c3db88c90f6a13ec570822d0fba02c4534845706cd02c65bb84fb045a1f7413e819707b202c441987c116c600cc02f8496902f17643ab85cd0f191d5e2ec8435001e242c166875d019e12fc4fd8743855629bc372463584fa065c48684f710622cb449a44bf921609f447b8197059a1d742ee8799121a0bd423885b50c6a205c18287b50f6e235c15688c90f550a361f0814b086e277a007c5bb051a003c2ed84bf001e176c2ef8743019e23dc5ff845d086a0f841ea83d9065e02c43ab86290a0a0e64457848f084e26ba3abc00f0bb617343d787570f4a0a345e987ac8eaf003c2ed828d0b76174425fc9470f0d003e14685bb001e12fc2ef8717928e1cea30ec6250c4112fe007890b051a033c2da85df117e17343a385d10e8223244588744801f0a343ab861d001e10d40cb85bb097e20a44388573178a1c5c2dd88f5128e1e2247ac43509ee16ec47a84eb04ae2e940af8521123212d247ac5bb128e1dc2438c435019e12fc2dd880115b22f5438bc7170b6a16ec12c88c900ee1e2238bc0bb0346096225fc5dd10e1003e30e8757051a10d42da85d1001e1db43b388f5119215cc3b5400f8ba218743ab8435032e0a3406785bb129611741f08b7707b20f5405780b10e2e15cc5f989b3001e2f4c25f400f8ae6033c21a85bb04b201cc36e8ba5001e25fc38949b3819e10d42dd87a904b201cc3718257001e059c38c4717886a187414681970eae17444a580cf0b76131456c84cb136627d43d384bf919e096438b8073097e1b824fac28d0eae187421a81970ba2252c0678ad9136616d446480cf0c3a0a3421a81970eae17444a585bb04b201cc36e82f7097e2d324d9c435019e16ec3d9825900e61b8c59284bf0e31252e2ee84350b6a2fe43cb489f913e132247ac1970b6a2004262876709f623243b5461d8eae0a342ec85bb0f6e18742ec85dd0f3210d40cb88290efe17442dd87ab09ca095c5fe8ba48eaf0a343ab82eb05c60ba42e689fb051a033c23885b50b7601443a7825900e201cc5e886d705320524072810c90e316ec4a387808eaf176414685bb0b9a) (q (ReplayFast.packedGroup 6 0x28b65168274961b08345c24adf83ba147a01bc699006e1a8256dc6d70c961e2a01bc6930d561c041f2869d0d5600dc3548aa7857217aa01bc6990d421aac01b8a5b81561c0233ec8550cf900de35080370d5526c637a8a2b0dd900de01b870190aa1a7a36dc9b30d3919f639386d915f61e0206ac0d50e49077e076867c81ab0e2438640cd87121a4201bc03704ea00241098b8507d60cbc06682ef024a0f7a066c3eb065e035201bc68f00120fac19783e5019a00dc0ae86db03b20356380829e806f033406a80d300120fac19781df006e0f7c2278899021a214c30481db0a3e159430a41df865e05cc13785cb07be061444c81df10a5033600483eb065e0f9406683df0d1a113c096847d082e1a720aec15d0fd304b452d82f90f47240c38f415d8d9a057436b470191320f7a36dc70106461c0c15d86cc86470e240f4c2b70d950336069800907d60cbc37d80d5019a0b841ef889908d610c408640cd81aa034c1918a7b006f219c0f44009806e00240cb89d701461f0c0cb89d7019a02ac4d840098d321a8435586db001200dc2e785d506071e8c18182bf0dae074c36c43038f4625cc2f583028f471e5c4db878a8db7002401b86db0f461b9409682f9057e173c3db46db806e02ac13d8b3b07d60f9400487e90db61e0c2e787a111af0afc1b647e98b9e09ec26c82630ba6057c3f486ff0de61bc436486f9057e217a3f4c5d3103606b2380c2f705f2086c09686ca89b3020454f40098d321a84553819b006e173c00487010f6e13644ba83f10f1a2b6c045827b04c6235c2e9815f000e1eac0c084e717921c6a26cc5cf0f6e02ac1f283eb0f1a1dfc2e984d90f561d74153885e80132a9c01b800915be0fc42e78b0d03ab07542f6896117621fa43c082a715092c360cd85cf011609ec13188d710aa1e043cb85eb0f2e001c15e81810e1d2b7e0048975006d0026553819b006e09ec3b5808b01560fac00484d984f61dac04584d8954f00dc2e789d701562a9c3d187a10bda18442b285d5167e0fd2553c03713ae02ac55387990baa26043c64adb8eba2b561538a8a954f00dc4eb80ab0b9e17541fa8aa70aca2cfa553c6110c2a17b422987968d03105c4c940cb90aa1d8a01bc0cb0eca1dbc01b8ad50ec6114c34083f1112e1d82340c7630eca0fd42e68bb10ed9032e350803701962b6c39986cd025a0a040cb827516da02ac06686810e4e1cbc2298aa707e22b7a553caa70e45119e140819705760a9438184670e3d2b6e56d8af18502065c15b82b51206119c36540cb806e032c3998ad50e4e2156229885495bf074c392485595be2152065c03701962b6e3558ad515b52bbe34f8a2b0d2d2b6e0cb828104ea033417b82190386057c12b85c110aa1a7a2b5c281032e00bc27e89e10395143657780d8819700dc140819705420ad4065875d0e36119e13a8af1110a028c23340cb806e2b5415a856b0a1a032c2e689fa81970ad456a850d07e21734065450d8502065c60283f50e1a2bc413a802f09fa028c286884c8ad70a040cb83af07ea00bc27e856b0396089c11a8b6d00a12b56140819711b500de34c86a1006e0fc434e8aaf87d626ca321c6430f2926ce4c0869e8ad70ad40e9870e806f00dc2b589b30e662a5e39886cd14db106c502c2bf12e526ce355868d0c961aa24becafb0bd61b8a46fc6d914561b422b5c0370d2611de228815d95f61a3201bc15d08ee00dc4fd88df0ad61cca46fc6ab0d3a0f94328c1d512e60efe34b81f5965e11d44b041d58f2e28ac3ad40378d2611dc0ae84b7006e1c0437986ff14fe0f941df85ed12e627f437a81f51112103c20c84530dce143c29988f4806f1aac14a80fd0176032c34e808d077e07d4348821b02c20bf412f8127022600dc0ea86510e2f191403e41f5811a223a065c0fd096e07d442c82b9056a0f9404688d705261df43cb800708a6010446f895f0226032c38b48df88162d145868b668ad71c7c39283e50a2b28ac393447782ba11462e6869c880317343924389856a086c17b41f98b9a0fd20f4c1e90dd229b438f41e983f21bb4373824d0bf2228c14b81e905ed07e654b869682bb1aac1d783f50156057456a8a0502ba0ebc1fa80ab0fba26cc06b897c82bb0ebc1fa80ab15aa05742e584b7080211dc391871f03f21cac2fc830f0c26184422885650a2a2abc28583350b0a0e2223bc8d3144e1a3a004c27501b20674004440182ba172c1d783f501561f7425b847700de039420088df0e461c7c0fc872b0bf20c3c30883350a2a0e2c1c4c3890ad5237e4698a270dda0a6612685f90531234e150869688ef001c2e588d308ee1a3a469c86700820c8e5dd811f021505761d783f501561f7456a85cb064607ec0c2815c864702ac19184d981b2237c442432391a6001c2e583af110a00e4191811302be06142058431088618241b38ae503ba2fcc101851f0432159426c877b14c21e9a56ac0d300fe022453ecb3b000d25f64be81fb10b217ac17b8a7d0dfd216642c8731057a1c0a4bec9f511ae25f453fc6e905721bfa4bec3af14fe1c8c003873109e2105415e88850e0600e44af810b12fa10141b38379003a057c0c18a610e5529fe1d78bb505721df400384f1110a01044af810b081610142228379003a057c0c18a610f51219e433871f05461c0a534c54f040511de40d8a270e56) (ReplayFast.packedGroup 6 0x27a31dc78114561d3a2bec69d04a22d3219fc01f0d3a0024030833d936e1a7a063cafb0d39018605580df01ba016c41b401f8d32018413d801f018e1934392808d0fd21b32063c01f00c209ec00480c70e4a1c7c515872701560f642e6844f03eb258439840c7803e0184063863b0d1e15f4004869d0ca202ac26e84b707b60cbc2e887b50cf625cc20581f5078a1d543ac833f067a28d233dc75b17ce1ea2063c06108a1007e13d86930d1e018425b84dd003e05cc33d80710fba12dc26e8173018d1f7626e8ad104b1077e44c829e82e7023449c817317961c3200fca5b003e077c33dcb270d1a199e4a786a88687258417c812d0dc5077e00f800900c21c0425b82df05c20f6c197843501b6049c17c80c7856e173436b401f80c212dc00f86a905722d844b9401f85c209ec00485cd01aa05cc16f80510282036c0ef801e80c31a6403080c704f600241a1864d0e3e17e4515861312ea1c9a326c071069324fc34b425b8b82096c0b285cb0ea90d0e13d806100e212dc1a486e9154e2bec37f86c9011201fc00381730dce0d0c15a861308ea254a1a4c34904f61a4a31ec73110b217aa1a4c27b00c2031c0048afb136e0d2436c8afb0ed601c41ec844f1122193412d434980c2022403f83488a1b1c6442c89c6869312dc1c4800702e61a421a1c5c104b6172c4ed406180c21a62191c5bf02ab199c1ec406190aa1a7c13d869304f614343ee82e106920c8c0558009154e2bec31e86e30d921ed4370834301b6049c0aa891b00c2015455086ca86872bec55386e3096e02ac00483db065e0d0c326c5cb0cf50c8e25b80ab00120f6c197864d02be0d0c06d812702aa018402a83230c7b2bec26e86c8869302ac25b8009069221c431e47dd875e057231ec009120d0d2613d87dd0012193405584b707b60cbc19f834901b6049c0aa806100aa007400384cb075e2bec36487b502ba1b8448d84ff0d961b740ec849b0c791f7600480ab096e1f744838871865e0d2406d811b07b11f7626580090c9a02ac25b83db065e0d2406d812702aa018402a83238646001c0ac8aa715f60be437182b50f6a1b2c53486e086472bec17c86c9064628840c186dc8a1b1f7454a8b1d145e12dc0558aa705c200242868907068221c42ab8b2f0d45155e25a855708ca0d1a438c8710b96276c44a48718e321bfc438875a963b002425b850d152a009c517864d163a10d254aca2f00121934055827b01b604d40a08051152a2c7658e8006952b2a540284b2f899e2882550c54f040d2a560938839041e0b7c17c8867008207f2517c009096e1434055815f145e0d0c2d6c12507b10d0e055800907b610d41a1820b042e0b7c55388a30dda1d6c26e83890f6a1c1c3ac854f0b5928be05580db024e04d40a08051165e0b7c34b4975889e0f6244ac8a3112a1bb426987548fbb002425b850d0fba0d244834895914606b437647dd801212dc28680ab01b6049c09a814100a20b7c26582f905421ed43ac84ff14421d523dac56915411436197890680130024355447d8f6a2dac38d4479854a0a84366422788f21e9a0fcc0250772089c0bb8193038500de2fc861080131a840fc8895001202ac3b1845308fa17543b04009912a07e401b80090ec625d41f8876107521434038808b145e1b4a286c3f10ec200bc229828101b2049c2868b570da51436140802f0fb90026004803707ca0fac3b0832f0ebe1434369841717620edc1878a94912b07e401b8895014603241408b478f86098a44ac1f9112a2e92502c6fb0f5d225601b8895168e114c1f88781005e0a043ee86d9082e173c5028796968f00bc1f882810fba2eb42e7883d168d2eb63c088050db11f7604587dd01b12e960fc8975112b00241f5832f174a173c4b086a88a1b022c286447d912e1d8a0fcc1f90d310ee6012808916c6225406c41f987722efc52d81f9077200dc004832f08fa2eec22987970e4e0ae423a897288fb11f45d641f994b60ee40fc8bbf87e21a720fcc1f908a6113c004832f07be1a7a0fcc3b903f22eb45ddc3cf0d3d2eb61f287250dae04b415b82f883f30024197803708fa07e228ac5150e3d2d8e014814101b111f61408841127214321dcc3b908fa0fac5a6c9b7155f1c9c55387968ed71b3455386e288fb0ebc004832f07ea02ac5d2847c8df70afc20b897288fb00dc14083af07ea02ac42083b900120cbc23e89fb16c61bec3b5447d81562abc09387dd12c22d3423e4b6381560a045b3883c955f02ac14082df04ea0b84028818f0052258406c873112722c9c4be483d92c2201437143b9955e0ee23c9c9b70f250ee61d78009006e2d8c41e807107ea02ac1978bad17620ee41dd8417061e2ed62e586dc976316fc33383de907b00dc14083af07ea02ac13a818f00120cbc37d8b63000e009406c8127106e20e402a89e3107a2eb63918afb0da9278e3968afb0dbd20f65d684170d9a0be42e586dd056a0c3c41e84d113c61b2a5d6c47d174b113c1ef4b63875e0fd4055828116c62d9e03f839581120e525b1c3af07ea0cbc286476b800e0a0401288b301b11436055828104ea1dac37d818f0a1900de35586a110aa00da5a3c5d508a625843c540378d3e00dc0048b4696c3258423ac47505f12d3620b86e2968f02ac1f589d7065e084c5c283df1132049414f82ee968b152c59fc683040d))) (q (q (ReplayFast.packedGroup 6 0x5d41934515857a2d6a286c2bf0ff50c0e0af830289ef005c00344bf8936134c51944778f862e2c3734395872a1a8223aca590dc510063a382790dfd0c9600a8324872b183417a839487af060c5a243bf8a9616ca108c449070226ec10887d2817b01d405e43bb8cee24b21caca5306810d0e330867286830024345433f88622e6a19ec2b90d510c9e0458262860701c4131425b82ea098a113c4cf0fb507562728a6081ef03dc14f41b18036001a0b9c719054e1c1a07bc11f01ed05560478a40815302a41eb41358a7a284a06ac0ed16fe0d9a065c17110b9007e013801e818f222c38f400984da002434a40c5802a0c9a03dc21b1551014e336864500f5002600486aa803f0c7c0c18742801303143b281550012007c02980ca803f03143b2801f00121da4063802f0ebe0cbc06a89070ec5031e004801f050205540d880c50eca089c06540c5803e031c0148155050200240628081014620dc06e40c5803e031c0aa80250502001c42080c5168d031e0aa801f050200240d885d5018e04d427e87c3109904d6140819703620c8c02985d5026a1e0c3ba878f0f861e6c0e1883901c601c441641358502065c02981b10646175442a87810ee61f0c3c881c31072038c038808b11fe1b62063c0c70012007c14081550362089c19881d502e604d43cd879f16861e7209ac69f026a114c12d81d316861e2212dc7a70f7608b62b484bb0b7a28ea0b9c1d5050214140b9882f02f60732113c281015601844208a9e826b1e1c3d68b5304b5031e1978009120e031c3c189810f1d031e004801f065e241c0aa81350ba6089c0638453045a1e1c3bc87ad071611ec20a825b8b9e1eba116c0d516961dea09ac281036204d40b987c3039906c604080a301bd05ce14088af0486029c41b8af4826b04d42808173018e114c0d88b6f0daa20143b840c783621b642e780c683630a040458199168d05ce0b9879082ab1a8434c801f0012096c0aa81b1045a21543cb86d90c961c9a116c1550362007c004822d0606029c19f802906790cfe18180a7011a0a040718141067b014416f8aee8607023414080dd16c620da116c855155e1e020d8c01f050200240558061120e06c4420832f005e0cf454b8b2712fa2b6a0aac01f00120554181822d01950c0e00f830301950cf64108af686070a0400480ab120e06c419786d3005e038409385cd07b21d842278b5682ab0c0c0aa432389ee20c442643038012007c12dc701045b065c14080ab121a2104116800682ab172c2e6825b02aa1e143958afb0db9096e00f80090e0206c6140806100fe06c20aacb2f02a907d65b5870c83ab00bc1408503097e0d6c1ac831f000e028c0708063106d06c614080ab072a01820ccc0a300fe037a0b9c77701ab114c26d8654819b07ec003401f8d42007c34c405384f602ac0308b3b09b1007e3478053003e033413d80810116023c04985cf02e6035418141738dbe28143c340d5815629f2066c053019a03544fd81b113ea1a34046869c81ab06c406a808d0dc61b3415c897308ea0d0a06ac1b101aa1dac36b40d5811201fc06a8725000e07ec31e40d58d3a01c4553893905261432066c0d5019a014c03883490a2903562e680cd00a6007c06a867c82ab278c3c340d5826a26cc06a886f127104d63c98786819b1734055805300e20024066833d127e096c0aa40cd8bf6014c0668725026a1b5c49c829301a903360558009019a11dc0b986cc819b02ac2fd805300e2007c004808900fe001c1498199114e0334391832307760c3c2e5872a83331cb41c4871480a71a3c0298009033209ec03085cf0baa07520ccc053033214540fa89fb0ca107d60cc85cd0db506660298009015606644fd89f50d3a0f6422781f5067e17441df867a867f25cc35441998b9a1a7402980ab0012066419ec71f0bf205520ccc053001202ac00f88d30d4a212c2e58a2680a70024029827b00c2173c0cc80fd025a031c229883d0fda2032063c0fd0f2e0afc063419984f6018442a827b0b9e1b643cb85ed0baa098c2e9878102be1e4420a89f109ce29842968b4f0ee6190c387405380a600240d88855033106c60d88a6d0e6106c615b8666833304d439380ab080205ce4ba8804826b2bec228405390aa1a340048052813f2bb425740538d3e0b8405582df00a2050406d8053176e042a00fc6a10d3205cc04f801f001206640388093011a06c446f81df067a26c43ee8134867b1d4449f872683bf0a943d141b181562ae20ccc173013e007c004819900c217544fd86510d2506662e6809e82e7007c25b80090e0202ac13a8a2d07b206645c281de82bb126c26987f0818f1e5c4a786d8813f027c19f801f018e0cf431d413594561c7a063c00901560f6c0638081011e275c00381990b5a0bba063c4b7065e02ac0ae808900fe001c32682750e3e1ba41098157145223b426e82ef0e0612f409a849b01c2204c39583410aad027e063833f00e2007c004809f0afa1a74349808b02e6114c41e41738f2e1bec36c409f896e02ac1ed8275145a0cbc0cc82e1000a000c028843501c2027c0a081730f1629b436b417382e61bfc37d86c882e713742e984bd0b86126c0d840c7867e1fa406385cf0e49031e37984dd096e031c0b986d68fd3002425b801f136602ac1ed8a2d04ea0cbc002800303320b8402884350b9e) (ReplayFast.packedGroup 6 0x1b2c16f854f0db2182c214836705c2077421a80f7053e028c08285ac833b18bc36a83850e15062e1c484e70c5e066409887a282e30594273830f0cfa287c29083b315fe0eda09ac0790e5104c61cc83f30c5e0bdc17c8219024e21a424b8429089e18542b281350b5d039e28285b080731a8c286868b0f3a11c401c817101ce04c435440e797ce039c3ad41718bb2007c34981710c7609ec0ce86a48073143434585d9003e1e7423881a904a20c9c09886e30dfe0514140803910b207ec49c8667000e009432a80d880731bfc17b82190072133c27287af0ad61df201cc6ff0502051412885d9003e0b7c1708051073e00a44d0803d00721c640c585050f1d04c60cc82b910920bdc17c82230af604c2193c38901ce1b8c1e0871881cf139c15c80e712e506a6349850d0d161e7431d817104f6176400f86e7064e1b8c3d7808b03510c9e13d83268dcf1b9c37f47ad8c5e21aa3d2c1990d4d1e8e0b28aed013e12b4187852112d21b523cfca170e05185e1878616864f0c9c352479d8bb20e520b8c27b0c7605c2073c16501ce027a3cdc02f109d027e0b2809e8f1f2d3c3be8731061e059c57547878a1e0d7a3c1c41d06bd1de628d829e8e2b093c49040cf913a25cc1b783fd019d0a7601e829d140112e6287849f09711b7e15e870487932e2c38c43ad87fa0eb41e445bb8a0a214218ec091063916b63fc80da870b153c4b4419d85ea18340ce85d9072a1a3c2d68775153600942dd88ee864f0bd4306819d0352174c37341a98b5a065c54d8029070906760458081011e1b2400384fb032e16ec0b68b2d070905c635485d30d16235c0d486a30c1a0bd45a786a50dbe1a44346832702e2060400380a3015a06744eb46df8116020404786cb000e066c0b88b8c8353235c2ec83950dbe1b74045814504c6057c3c38713043606a236fc8d70bb20e545a786df0e2a1de41f480608ef317645a78715072a1a340a282630f0e2a2438747158116020404786cb000e066c0b889668dbf1c5436f832703f6022c0a287828c771a2c3bc85d9072a1a3c31d878e8f27136c26787768f1f17644d946e78d921be40458145169e098c373866708ed1e1e0fd87838cce2aaa3bcc5d30d461764511450d8a1a17b4354450d8a1a1aa237dc79701561b120ccc19914861a4c2e786fa8eeb09e45ae476b87ce0cba251c7c509451bee2c285f78bb2007a276c0af10f506662ec8198896710d41aa446792061b320ccc26d03321a521a4c5c104b10a4e21f86948333066437d88d30b0a0e541a481990df60be4093801f0d1a10f434b85f9049a27ac49f4199872a161400f868b06921d0c37d8b2508ce06643da869113a60b7c149843d05c212ca149c2f515e21b7a0ccc28109aa137c27582930e261c2c365871507e600bc0cc8322896713b402844678b0a007c1a486fb164a0e54345874305020bdc2fb87b508ce10f434881fb0d4a065c4478385096624da233c2810d961b7c52682df05c201440cb84b311de09d21a4c58508ce1bec03c83488df71614535801e8cfb139432c45e985862c0a177c2bd05dd134e2f484d28b4713f42d141df85ea077a33cc37306ea182a1ddc5ed077516e62dc8bb08ca309f440b42ef857e0bba2d6c3f30b5918ee13d863a845b178411646438bc21ed21b6c2c506d9179e091895689af179c26b4133834e04ca269c4d30fb5168e1f585a28b87179c5b741df81fa077a2b1c14d0ac515f617a89fa8aab12842aa40c586fa031228ac20d146d0a4e2fd8bb5087a0a4c44284ed9272257a233c01f0b8615f415b84ed0a2a173c26a84670e5913b627686398b9e1ba22fbc2190b960a0426587bb12ba2fca2e1c01f0d161d0c2be82b70b9e119c3da872c8afb007c345874305020bdc10c8a6b00f2097c12c815f0b821f1c16f86a505c2065c0288029038514562e786b285f704a405e401f8d521a9c00f82b905f5115633c898108a9007e34987650a2a007c05f80710cf609e4131855782ea1a42277c9810e4d007e3b2860d05ea18e446b868b0a2a007c17782fb8bda190c30842ef85ea0a9c4fd81730da20a1c2ab401f8a2a0e5446b82ef09be13ac17d86cd0e061cac391814503f6007c49c86fa85f70a1c2e9857c85df0e5446b85ed0c2214542b282ef0d9a1c0c0a281fb127219dc205842b087617fc1b3852115bd0bbe2f6839511ae258422785150f8e0a1c2e9857d0a5a27b420582ef0bee13bc18785c307e600bc2498651024e1b2c36f82fb02ea13f45d742ef850e174c17746438cfa18022fbc6b50e3a0a1c32143bb8bea17dc2df83ba8ecb1a9c3a1cbed0d1d1c3620e85350bfd13be27784aa8e03092c4a346fb8cce001a36cc4390ab2182a021cb710086035214ec29d02150f060fd8145127219dc215843b0cc20d9c00381dd00820f045d044758dc6021423a467d8b120bda33dc26d0d2919de0fd8b868ccf03b40868661885610ec06a4655815626043cb40e7876a097a056c0ad01ce01ba08ec505115e047402845ad87d20cb448c40df87e600bc2d680df01560cc2328c1450116038a321c5ed0a2a143438285570d9d18f601480e28143087c05042ef872a18ec2f682ef032e267c44f42ef8bda1e9428686df169e155c38a419d833a0bba31dc3e90156018442084d88b871ddc36a8b4f0aae1c2a2d6c505103915f636e87130aaf)) (q (ReplayFast.packedGroup 6 0x2b1a0d4c28101462d8c4d5403f807e06a2270c52d09c212aa1a1c34305911cb627c856d0b551ca616181610a662c02382cab50959072601784fd03911c0e12682ad128e17cc126800f127a2c5c1ffc60106de108c25283ff0b9116d601783e5050202ac2da4009801e0f5445b846300110486203812086fb00541be832887b7003c12685f90b91029605283da8dcf106c33346df8612053441d46dd966e2ce236cc14d06111b3e3678669137d1b3e39882b30d991b2e00785dd0e4d1b260c28157113d19de50887088ceb1bbc3b484bf0ecd083e107851e8ccf14cc330c2c70c0d16262f785270bfd0bde1ce85b0819f17b42ec89610c220bdc44e8589019d12e6300860306de12e41af4655849a059c15482568c2f137c5d446158a5a2c4a2c5c36106ca15821dfc501077d15ee3b3870902c61bba2b5c4e70aa3058c29b88d482e705cc3b6870905621d2a2a4c14f0fde00221c2c01f0d390bee2a485b2853b05bc0e2425b82ce2652066c53702ce2d2200fc01f019a1aaa0efc27904b50336066803f03be277c34b42358e3a07a638a872683af0a843ac40cd85c6077c06682fb0d9e2764366412f825e07a4381412f85760ad436640cd818204bc35080cd0b9e075c01f826d0469075e312843d03ae1b6454e8366846b1c1415a871c83bf173c066c0cd0d5200fc088c2bf0d19033606686a9022200fa066ca43019a1a4a0ebc459174d03361c280cd0aa20b8c0ef81fb05ea02ec52c8b8b03ad03362a88175019a0b9417380510f8a08d414e40cd83be03322a8c2e3007e09b436f8746804300840bb801c88030c3c449403f803e00fc355438f85c61a5a01fc38f007e0e562ee89b2871f00fc34f421f872a1c9a10dc3870b1904a62c58746807f29142e785d3043609941c785510f662c8c37f84011356012c17c82f7024e04a40978219043e1b8c3d08719007a05d413181fd040e11d428d855b03b200fa2a8c5cf071e174c3d485510fa21e822a8c8b115b21ebc2b284678bb6089a1c7c55108ce174c22e86a309461a944608bf3071e232429685bd09560c3c34d438f871e1dea251c5db165d119e2338550871f1f4418784e50dee261420e8b17066b18fc33a838f0669119e10d845d1162185431482e315b215dc22e829b155a185c17c81270f9e102c42389d08437173c354821b0ba61a9c35188c917a61704135421b8aa2173c2e988b10c2e0bd4314845d15b215dc23386e3094615ac10d887288cf119c459857a88cf15dc22e8629065e0f7c091805108ce0e7c36e86d5061e0be445089848c7701d4598461d849e236230bc12905f1185630a83de868b0f7c1a2832e8c2b1dac1ec45bb8e921d022a9c24b049a1cd22a0c5410aa614f43d345ad82320bb22bdc6290732117455b449f8dee16f424d849f0c061e0c300456b88ba2e9c4ce8ad883bf03b433081de8aa31f4435045138a9213fc2d4403f86c210ec01f8a0c8947117431082170ade0bb43e2811f09462da41b344a3887629da233c7c50f9e10ac10d899c8777188c50b43b38dc610ec3d043958b9e1e5a1c2ca530d410a4634185ae84371f1421d87ce830322bc0c041d78522098a0c5c51d14e1033604a80cc803f25b4522801f0bb20be409382f703ae06641d780bb0bda25cc44e86110816104420e850f0266062c32d41d7948a295c354801f0bb20be4094812705ee08641ca8973113a102c29080bf0d1a01c4089810d01d203b40eb83850d22086c3474385819629ea0ebc18b034e0864348847703ae07fa0c5cb4f13b9007e17d818b0b9e007c3544181805a019a00fc01f02230a9c34b401f8316173c354801f057a1a4200fc68d0bb2007c0c58395030214fc2a8838503f611d41b3842b01e204421c2c86d0a4227b420581fb070a062a0c0c5d903160e540c0842b087619840fd83671716001c0ee8041040906060fd85d9003e062c0c081fb070b17641ca8a4b000e077e04283b282230444086803d0a25060607480ed0302001a0ebc1d7094621f20c0c04103022cfa0c5c5d9072a06640c582b7057601d40ef81310e5e1c0c317854f0f3e1b64205842906ce24b40ee899f0a3d062e2ec839503320bd41c2857d08ce219c21e81e703160a843ac862f142d0e161c28a430bb20e5423881990e5e1b34317843d12d22e5c2a6836701e22afc14f844f041e184c3e283bb00e2214a1c2c385075e175a0c5c18b0e5d143622788f482630afc09843858ba60e141e0c2b90d250ece33b81490a250e162e586a882e705cc15e8876864f29fc42c85010a9605e411b820711a20c961be8324835306a412ac5cb007106a635481a904aa25ca0d4c79d08e206a212ac41d082217b42ec81990072128430887871139088e46886908353235c4b98411083a0be4569861c833b0a1c282879a807300e434e418b8c5e1b341c2870282e31cb41958726807309b401c4131856e1cc201cc0390d29037e2088a9280731a8c34580390f3a1e945358171031606a406f82b5033a0e643d686c90b761b2a06fc19901be04c40ce40df82ce097c038868f0d360a042b580de835318bc272830f0352088c290860b08160ef41db82550765088e18784e50cfa095458841a98c5e06a41c2868c83532bac0b386908317066403c82b7026a185c0b381310d3505c631782f502ca0e2409a8171031606741f987ad1206) (ReplayFast.packedGroup 6 0x143e288850f097524de33f882a916314141cc835c8f4b1e940558549106d1c1649b870490b7065442d43238102028c45840ad814601fc5b180ad00a10a3614680a30645273e1c983668977136c25d49c7829201424dfc4591129154615e8550935f141412089ae9007113c401845c8bc3114c2f047cb926a054c350478385621f2a13cc1630f0505d60ba8279032e13ec11b81c491e308dc47849b7840e07fc02a81f293630d841b2855a827f04fc0a98050933b14dc4b5499787320d6a4c6c39f092d26161cf893492fb052c2158bce91bf141446f497b805a071a4bac8af0b611e1e1b7878692db10a421c836692d3188c214836692cf265c24b4965815609fc0a889cb01c124be1258165058a095a235c40708d5246e1cc84f907ce0cac46b892f09320d6c4bd8b3291af19fc0a9813f11ad0f8e19583e309f2246a3f4c56d0fd1258e4f2831292bb076c2a281fe9217242c45f829b88ba18a414d44338866256e213836692b311641b341a1807e1a720abc1570341255e1c9849883af095c12f824d03ad253e44586ea9003065c40044eb89d62df2476c63311d90e0e0a9893483df0e2c2b48ac103de16420ebc74f00f21b42081c03f0332075c397409d820600441c1809d01ea1de41b34947803e1a2a49bc15f04c524be19583e706a5246e1cc83ed08ae0cac4028bd8923322ac4d74913873e2192483c49300c6123a476c4390c15237e1cc85b286e30d6c1b8835891b3117431048d780a222ac2ba85b091ab0fcc0a884988bc317841e748d185ea2aca45dc2f5164121b62f98baa90ab14bc58a470385121c0a2f1c5e310a9060602581808f9f1414468463d851218f2052c3eb01491dae0a6886c8c27179430946cf84fe1f3a350c27d0ed5144e1c8851285df17ec1774549809a152231bc2950d9d112e280844a863b0fc418e43418c620d02238c4710c6d0fd623883f487ef11c41fb444788e2111a222c47108890e8e23883a2874f11c41d343a188e20e82235c47108d511a6238846888db11c42364497892e1a82248c4910d41124e24986a0891f123c350449989321a820a7c14f0d41054e0a986a0827304e4350413d827a1a8209fc13f0d41115e22b86a0885710ac350442988521a82213c4270d41122e24586a082a3054435043e187c21a821f4c3e90d410f9e1f386a087e70fcc350448d891a1a82243c4870d410e7e1cf86a087370e6c350439987321a82242c4850d41118623086a088b7116c350445988b21a8222ec45d0d410e4e1c986a0886710cc350443b88761a8221cc4390d4118a631486a0886f10dc3504145828a1a820a4c1490d4110f621e86a08907120c35043ef87de1a82317c62f0d41189631286a08c5b18b4350414b82961a82319c6330d410fb61f686a08c4715b445d43418c4618bc1a0479d8c6209043ce48d38656131a19cc4f106712346120889e91831ea43ad8be70dfd0d0634c86a114a6003c1a048b9849a095a3e0c52d09c605945624155850a05523d1c91f0f451c0e36387c08a8714145a042058e06228a0eec1dd0a860812364c2c7083e1b2245bc16d032213ec571463d829a18f2036c06d01b922c62b18934915b13f40178650914f0b0c29b8167099e2b12450c19704fa258c49a425b8586096a44fc28912b5226620f8b90814b0cac05248958ae61882449c56d0a3d223e27d8631048214f42b685aa90ff1fbc07045b58b6a0cbc583487d849a0aac12b487b95fe249243bc123016521c6582827f147d21be2b4800f006d0726140819703910976155825c82771e8c36f813b045121b611f89a083d706b40f581ae81ef00140ec81fb01ed15760f3855c90d708240cf486982c619f242ec2c1138d0f8e1f183d48e5b15a426b443f858a10fa364c92d0c091a9639686a48ceb1b2435244b7896e19d20e4c1c90d4921665e386a4868b12dc1a2485395e61a92428c8b90d491dd63ba86a4909f2dd4352432386461a92426cb3b0d49212e25b8bfe9003200435247578eae1a92274c4e90d49168e2d186a48ca31944352428d851a1a9241ec89f0d4920c625b8b0c905f2ddc352482d95ca1a92410c87f0d49207652686a4902f229c3524813967a1a92406c92f0d49201652786a48ff72b8435245258a4a1a923fcc9650d491fde25b87f68fcf1f9c35247f1939e1a923f6c8ad0d4906560ca86a489831304352419183221a920cdc19b0d490cae19586a48aeb15d435245798af21a922b6c56d0d49065e0cb86a489f713ec35244fd89fa1a92284c4b70a1113d627a86a489f313e435247e3896e1f8a0d0c4b7034115fe25b857e834b12dc0d244c989921a92262c4c50d49131e26386a48987130c35245738ae61a92198c4b70661141e25b8506865f12dc19747c18f821a92279c4f30d491fa629d85a882030404060437786ee0e923f2c65f05911f7603581208fb70a2436f823f10750c662f983188fa30b0c5ad43cb92260f2a3e7c02f160a1e923e2c7e502ce14bc4bb47bb882a14b44ac84150a5a2c623d7c02f051207323d6c0ab16cd1e961f5898c8f47279c18446fd849a1bf23d0c3090f3f091441d479d85121b7a3cdc02516b10a760c7829c81af0d5c06b83528f1f17c420785fe801b003403346138bf2184a18cc2b106311e0e10e81aa85e3107c178476b96160c223b4c2d50fde03623a4c2bd0a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x24342db884109ed005e00881b5062e028c00b84f7036a0b541d0401782f60a0416b883303960894282801102da05bc0b580cd002e132c01b815f059a0b641d381bd0ac6074c3ca4225802205bc06681b502f60a0416b88330396132c01b85db02be089418380e300e226043c88a1d0ee508960bd828105ae20cc0e5801102de00dc4388506802f06d40bd828105ae20cc0e58011006e054400b816f044a141c16c87070cfe11bc2018935073e1262112c28102f60b5c4198011036a0544071801702da0b340b7816b00e2072c0af80370a0a08b431982250df61c9c18e8794845b05443504225819a0ea40bd828105ae20cc0e58505002205440718317075e05b4166816f02d601c426580370bb6057c05d86330c5a1bec24d81bd0b921cbc1ed8758802f00440da828102a2038c00b88ef062d06d60bd8281044a27dc0da422582f603341d782250f9e0fd44e94225802205b40b7816b02f60a0416b8833039600dc28383f305b20b341d38225037a28ac4528758837b11f439941b5960a05ec14082d71066072c06683af006e0044003893502fe06d41a783f5073e141a0bdc27302f506d6009868482f7064c3f7818f019a16dc03886a1037a24e416680370cea06d4318817a836b00dc166867504ba06d411687b284bb176c2d3422d8cd217b44b987c7141906d6166867513a606d433485ea836b00440af81b4837b004400b818f127208b416682d9006e1ccc38f85f90f8e1cbc4e986310c6e2a2c39841b58dc609743ad417b8bb605ec2d3875882f717e43e386a6819b033434e81b500220a040bd80170b6e029c4198273039506d61408b0b10c505ee3218006819b00dc00882810996033436785050a060cc40bd81b507e22c240de8355070e0b6449a80070c7a023403885d50022057c01b816b059a0d2c1d385810a5e158c38d45818022057c397875904ba1b822b1c5db0ad216021d3c7ab0f4e28a43aa434b92d61eac44087a6862f0a042eb41bd85022c2400881b106960c5c0b58b05050206f40f5431d96d61c3a0dec08d00921dac49a41b5819a1b3c3c081bd036907d62378490837b0b343a782d914561e320dac281006e004406686cf0a0a140c0bd8151060a028c3e1800702d606d20bdc33102f6006c00b8177036a0fc418e86510c7a0d541b983a6836b1e243c281f50e49033600881b5037a00dc06687030ac605fc00b80130a0e16dc16c80ab0f1a1e042f08151126a26144d04563802206d401b8281000e05ac0b788db0a0e1e0416c878d0bc2054433f893514de0e7c2b1876a8e0700dc140890d05b21e04166878d0e9e17842fc89d30f8e1e22066c0cd0ceb0b6435540cd819a00dc1978b070d3e190c140867507de19440468703000d1c1e0a8867f131a24d2381c151002206f401b828102d605bc283867f126a0e7c3fe84988ceb178401b40cd806e0cbc583869b00220a040bd801705b2194406687270bc21cca066c037002205fc28382d90b0a05dc33a87ab0e3621c452480cd0f6d19d601b832f160e178434f465182a20fbc07146438146020c2db45d785aa21fa2dbc2810ed10976126825c8b4f13543da456380920e0448b4305805e0fcc070401180222c14350401180220c140c987ef0502158c36380e08ac709cc18243a18fde0a0431e88b501b90c16140830507410c8e2278b7280232c1401b828100220fa4316867f07e60fbc3198305126a0b3401481c3039a063c13984cb01b201c42db822512720c8c3b887890e5a1e32191cb310dca190c37042258f2a1e64514875080230c140088037044a0a0449a82d9005211c40e685cb0a0d00465828281048218c449a8029038607340c782730a02169c06c89a1002220642eb822d8646001a112c281044a09042a14225860a0fc4367802f006e0bd414080bb034e1ebc0e1893505b20b3413984cb0a06063c2b184710b9e194433a822d114a28ac07e82248ceb291c3c689390ce919463ca86510f3119d634086e48ca327e43c8422d88a608b43c486e10d021cba2dbc7b30f6e1df43968796806f0a040cb8b0b006e0e8636381c2806f1b1c01b83230f8500de49a814d0ca2132c146815f032e0a0446d82d9074205ac33a8565006e17342db46fb8e561ea444d87548b6f1a842db865109960a345858703059a0a042388a1307de038c03887130b021ccc3ae889b0f6d00de16688ad142616dc01b883d0b03184447285f915f90e860cb828111b60b642db8275014624d40a6804d0ca2132c146815f16161c0c16688ad000e005c00981770d0a038c1c386fb0aca16041b183a107de1a9c2c68707006f1eac01b87548e0f16dc41e852f0c2217e4383483d8efe1e34507871a8df7065c41e45c997721edc37d878b0e621d6c2fc83a9049a1722389c72b0f521d54389897f1315284e58587030d4d04f60a7813d00a1283620f86e0940b007c12a4a018c4226ac43982170b5927ee0a7839b092d234e0c888d284ab173412a49f5979e124c1cc83f893df0fb41cc8498922f0d841c98917179d27ae35982ad0d8927961f989ee93c70e642d449df825603024eec5d50de5276e0868011021d1ae640786b905061aba4ebc4530bbe0f3a112c6ed0d6e1d2c3ac86d1048218c456e41eb805e0fc407141af835e07ac11247cb8c661f2a4e9c67f0f95274614a81328a230e640a283f30931) (q (ReplayFast.packedGroup 6 0x79c0c3466b8cd61a421dfc3bf0d2105ce0f381728af7079c2bd402180421a42225c44b0d210eee1dd86908d432dfc34846898d121a420c5c1e7031506760ce869087af0f5c34840d581aa1a420fdc1fb0d21160e2c186908cc7198c348468594221a42341c9090d2103d60f380f48cdf2b9c3484669918a1a42328c82b0d2119263248690845308a4348464d97121a42224c4490d21034606886908c8f1a0c348464393861a4231bc95f0d2118d647186908baf223434845c983ce21d22dcc8450d2116de4128690807b00f4348403b80761a420fbc1f70d2108f611e8690845708ac348404983ce01220edc1db0d2115162a286908ac3079c2b0455f83ce157a020c0410d2107660ec8690846708cc348404783ce011a123c1e7048d078e0f381e283c3079c0f045b58fa61a42100c2010d21080e10186908ab31564348418583ce06120ffc1ff0d21081e10386908a7f14fc348454f8a9e1a420bbc1770d2105ae0b586908307060c3484237846e1a4211cc2390d21169e50a87048b1f163c1818b988b1f10543588b988ad70af42b54587874a125a065c0cb0d2116061f484928743093c1d0456391761a42040c0810b05152e323807c83fb07f434845498e6e009437745318ad211f2283c5f50cdd1136127844c89ef276434944f182a213b614284d9926e1a4224ac39909fe16ca23ec4dd0fe911e62978a0888d70e6c1fc441793121a42206c62908ba22521fac31113061c321f6c54b0d210be61cc82f882f3140c0bc87ae87cb279c48f80d087bb10e44b4432788560c9a1edc39907e6235c1dc8403092d0ee61cc88d4876f0fcc24943b3858226421d4c01f0d810e9e12683a1855626421a7c771082a1df21a5c1790d21069643181a4864f0d9c21c83b2863b14cc2c743178bb61f7a17ec99f10010a661f983ed05310be609e849685d71cac272872285b309fc16c89cb0f490b8620785870f1d0a9620c8530854727a4348429d8f921c7a14cc725052b007c359423b84761a42116c8cb03c20834262422587c20f520fcc6f50d5e2c1c37941df881a0eda0e6c139138d070e31a83a2837b1ce400886f083731fac34741b585521f520d4c8350c1506660ca889e832f0fcc0a880e28327161441185050b55063e29684df158d024e04983c48303024c14381ea82ff007c01c417b8c66182a0b7c5ef0be219b20b6c4f1035904be1be835c8187049c06141158cfe237a072c62b05b604fc5e740e18c521fc2066c4fd11a502b61ce8180814f116c5e740618a0a0182051c2370a85024642c857309f20cb4264408f8176023c2ea85d30071023e17586aa80c300bc1f98996805310241b3402585021a7c01483eb004a0cbc0cb88da804b1a7c01483e5004a0a04486819300c2020403880ab07be113c05680a7011e028c048889104b1028e392803f0e65023e012869f050224340c980610102028c01483e5015a1834048869d01ca1b32012c69f01560a0442080070d3e02ac01483e5019a02b40538281004a04541dc80e1024e04b406c86d700e2023c01f86cd0dca0b8c12c824d0da1045634f802500520f9405682810176064c174820b038605fc01c86aa81c302b4070869e81cb033420b80ad0d3e029c01483e5007e02ac1ef88030d5500a6014869f024e02b4070c0a705f100a634f80ab05020384017802911b6064c0cb80e500a1033634f80ab05020fa446d8193032e033441b8051060a0396092832f09110336014814f01c102b6008869880c30a0403083e9015602b40378b73023e101c23582e301f1029e14080ab1082004405380cd0b9e1db426c81df04c61c240b987c3058e13b436940cd814e02ac00882810e42003c066874b05c60b7c13a82e10ede065c02885b5005215243b087a501b20384197875f00e20fa42dc8b7912621d9c2e5876c819b029c14080ab1082004414a82a91206033438440a7850202ac42080a7052a0a9415382a301ca11e4066886681cb173c38c847503bd029e05d80a70ba6175401c86ab05c6173c177875a814f0a040558841014e1c7c4338495019b028c0fc8006814f0a04055884101760b8c16f827505c201440cb80290b6a039405382b90199039607e82b7025e1ccc39280390332215c39740cd850202ac13a81970b6a0b8416f805100520b8c42080a7001e152406c80cd0dc61b5c50286e4819b0a043d640a78d9a24e45b14091812226ac35540a38502236c0c980ac812300a435582e30c9a028c14082e30352036424a88b2810700945af403780220a0426584d509b6133c3bd875f0eee005c01b88570e16020c003879b0ba6086412188af0e46029c15a809101b2049c17e4091812203344d5877e8107136c26a877b099e1ddc14084cb006e215c38580110ebe174c39182b5010603343bf82e305d61d3445783dd0399020e00884db0ebe133c3bb85d30e46028c26584d50ef600dc2ed8281010601bc06c8115115e07340e5815f0326228c028874d05c6152201bc01700221d7c0128029000e174c051872313561dfc01b81790e160ad4066808300de039408f805105be0a643a640378052009400b800713561dfc2e980110ebe069c01b80cd0b960c9a01bc0a3010601bc0148281006e047c43081c4819b00fc3b84037850222bc0dc8b6c802f0a040c7829d16da22ba008c6c700220a040bd80170156) (ReplayFast.packedGroup 6 0x47e317802b085202440a885cf0b9a19342e5836100521aac24c8493073e116c20388ab008e1a3414d887110761a4c16081d7023e1be20ebc16703ad011e08789db008d02462e68090816b02d420441cb900e02f20bfc17f0d3902462e580908057172c01540e58a221a72015c02b0b9a024634e85cd00521444355402b8056039404885cb039502462e580e50056024421c834509ce13941b3820b0de10d16265862f07ba1be41cc881a812318bc2c280910a82182a048c0e50056139c27286f104160242145c81b0de2139437c41cb899e137437c40e59152039444782410056132c31789cf0b650396015862f0b0a136c26785410396172c3bb402b80560392105c62f0415066e2a98c00823f047c0cd89b50e49066e063807902c220fa08fc1a7020b1c742a98b1b04ad00ae145868d0c5e14f42e785cd0c16102c0cd810506aa0c24015811f0d1621c427b820f0e7509c629e88930a2a204a107c71d13261cf208fc0bb051e0b345d9869d15ae1c9a015c1050c5e14f430583550612066c205828b0d1a173c2e680290d5600ac345828f126a09c4166839f0b5e16cc2b2856d068a113c08f8bb30e49047e2ec8075125a1862015c53d0c5e182c10785cb051600a40154105820a172c145868d0b9e086411d8451023e281c395411f80f22172082c19b0c5e172c145868d0a7a173c2e686f90dd21bcc082823b12e20e14438811f0d150e1658786ea820b14f42e6819b0de618bc2e786e90c16102c2e5828b0d1a00a41aa8309041e264c37a83850d1600ae43883e900562ef4179402b86aa20ec168839f0b5e16cc2b6851d1656142414f802b020a036a1c2c6e90176171c408828e833717342e7888f0f96066c39288c30e75066e120862f0a7a182c1aa83090b9e0a6c345888f03960cbc20585cb05161a3403a8911077a0e142d785b30a3a07041f2819b0e560c3c3914385873e1214243883b07aa2ecc393420f8ae2083a1aac13f091a0ec214dc15113450a2e317843d172d082e1cc84f90c45072e12088de81cb22a4072411f80ee21ea072c62f12da182a048c367115223b2014c091023e15344ac8028817b059c4bb8ba308a100a605e8029122603920cdc0750582254a08fc62f0c1602f6048896c805318bc014828b0b9a072c21c85cb0726255c05e87ad0416173c22e85650ae604f434583a9023e0ea40cd849b109612ea105c577041616ba05ec0290c5e02f2145c54d039700a4048862f06ce116421480bd8926241c5004029812200a422c86870179047e1c287210ec201dc43d816502ce1b8437740bd8052120c317860a8053024431780bd07260e7c24386210aee014408f8028817b18bc04881cb009a25b45e78127029e0734228868d017a1a2a0e5c09112da18bc5008bce812318bc2b780910c41066e0e5875e812314f42b7851f08c218bc2b7853d0f6e16bc457820b05220a6c14580910a2a066c17181e08517172c2e787c7087a1a34241840b0c5e15bc29e87b70b5e1184105805100ba231c45788ab117a0a442e6829b066214241aa83c3154a000c0f082e30516038c345869d15ae1ed23e3c62f172d1ede230853d073e083c02847b58c5e236434f47ad8c5e153421c85af12ae082c4634371875e00fc3558629132a04d4346837111820b8c3a345918e8e11f437f438b8b220c741c5432781fa0c9a1c5c38b0ef91eae23e868e8f4f1c84518876c8bcb003c2f2871c8f4b07c40bb81fc8f47003c531409981321a323d0c963095503861cc80e08f3f26fc355451182fe1a621b8c43d0a2100261f5802f0a0a2014195800906e11e6e2f486a8828b051434640dd931e03723ccc23306111e56205841b078a1e46046868c8f1b10dc346477f8fba2f3a3bdc0730d191dbe0a5868c8ed71a5c0b2887c8ed3132c26784df0d4e0e7c2b985b08e170acc42346d78a0a0bda335c67f0e1506de36b81b70cd51d7629081fe82f308cc0bc475780e20ed4131815f17510c0e26f890506062e72066c0cd014a001a399c0c1024e034236ac67f0771192610b813c8a4b0b14346426185860ab43608143123e1ada09bc52504ca069c35580bb0c5608ec36886d5026e0a3c43282db04c2192236ac62b0d1a2aec22788948c9315cc315841705a608ec0d381470c921f8429f828f0baa0d9c099840311291b4651286a28a4b09940d386ab01760fb42e9828f150218ac11d852508fa11342b285af0b560e1c27f8b6506721d3436886d48a4b13cc292471b82c614dc16388e686770c2c19d471989322f3c22b83f885f70e4c17d4713865e1fe2344c689000d1c3e12586948e1720ec0a987a08e132b245c7816e8e0f1e7c36f4703804a1cf237dc6c5003e1e2a097c12f00cd072e35d801f0ee106960d281ca82af20c40ab82008dcb1a2c371c6950d321a46008868e83b7076c28f43c387860064552459d8e6e1cec00f86b487530ea43c243e58b3a16540ff43a987521d9a040c0810d2105e60bc8690845b0f94348408381061a420f3c1e70459028e051869084230844348429185221a42370c8f10d211b5e4ae86908087010c348417582ea1a42369c9b70d2107760ee86908da31e8c348413b82761a420aac1550d2103de07b869083e307c4348409d83ce0272367c7e70d211b3640e86908d8f20b434846c191a21a42358c7570d21162e0f3858a830f))) (q (q (ReplayFast.packedGroup 6 0x172c3518367005218c42a689010887110c30542f789f20bda1ecc0430d25062e1f083e507b105660c581e302b225ea292c03d021d147e01e81128a3b13e44f1451594861a7204bc2e505c6067a043c087012e001a288c7910f1a0f12287c51b040d138e0ec80f701e20a7a264c40b0e361e3225dc0ed000d12ae07686a088af115c22e84c907ca0cb223dc03d00cd11e604a8085000d04e6249890702720142238c43b06cd05260a4842b179d039e45780e688df14fc14844478a7e0d9a07ec0fd088d012607e8048808b03f402240f981fa03e204dc0fd0135042e085868c821f043c346410d821a1a3209cc1390d1905260a4868c887b10f4346443b88761a32215c42b0d1900f601e868c80830104346408981121a3204bc0970d19025604a868c828f051c346414182821a320a1c1430d1901fe03f868c810f021c3464085810a1a32045c08b0d191106220868c8887110c34640f181e21a32083c1070d1903a6074868c81db03b4346446d8c1a11c2179c60d05e5118e306846c88c31834237445d8c421aaa22dc4610d55116631686aa88af15e435542e585ca1aaa173c2e70d550b7616e86aa85b70b6c35542e985d21aaa21bc4630d550b4e16986aa886315dc355442f8ade1aaa216c5730d55103630f86aa85c70b8c35543ff8c561aaa0fac1f509310fd62ec860e84230d8c10841b7858e22620b5c16b036d0f6e33f83da87c710741fa43dd8bba143a04fc4e7013d0ee61f183b8879f139c34743ab89c611e217cc3f305f1077e1d581de878317b430843bf8aae0f72121c2430dad00de01b87f6802f140400b4115848204521ddc3f312c90dde1f989fa867f13cc3f4433d80721f0215cc4fb10b50ade41c86d2856b08dc1df402180760082150c53d1125095602c83768223102c21b81110c0d07ee38e82050e6d024e1f7809283e300a435341cd804a213c1e3832c820707343464043803e1a742e8804281ab24f43a640c988b21aaa021c01f0d3a1a8c2e680430d5100e619e80390b9a02364a3869c80730cf415b868d056a094405d8255007a050406481fb067e02341b1863501aa173433480070072022435582a107fd023619e80bb03e20cf412882b5056e1a3412a80c90572040c216808d07fd040e12882b70d1a0cf408182a1807e10f2081c251056a0adc346833d04aa03240fd893907fd03260a0803d0096013405d82f502061ef431b810f011201fc0468121000e00fc2e5802900721aac31284930c42034c064857f109a0bb212ac2a104aa1a5a081c5450b9a1a7401f8029087a040c305838f8c4a1aaa12ac0bb067a21cc0f8c2550d5500fe20382530d3a1a4c01f838f003e0f04345800f079e0eec0f843cf8d2600fc129869d15f61a341c7801f07821a2c007840b08f60e1c3de83cf03e307c435343cf8682190c11e89aa871f1a7400f868b001e0f3c012838987121a3a129c2530d5100fe12986a904a61a4c01f869d07820e3c203c8090d250ffe31b8872879b05dc00343c1940a1aaa01fc44f0d3a003c126803f04d6003c00f868b03e30dac3a1403f8d3a0a8401f86ab0d4e1aa4007824d15f61a3400f834103e22384345826b0d1e0dae4c0802483e30eec310856f0f7905de02581f1007605dc103425384a6003c349425387821a7401f86ab082a2b5430185c10d2e0b8c13542018fc60802102c4df056a1f12070c6290d55010e529804317d603843bd404385722c5c00f85c1049a221c300840b0a6a081412f807308460fec15c860111922e4c15c825f00e61a3403885210d4e17a43478697046e07ec0218688840b094c05f40e18572003c58b80fd040a007c12b83ff0b7a16fc2f685f10d560f34303842306d612ac0c784e5099e1a9c4f0862901c21da44ec874d110a1ce21e6c00f0a5a129c35384bd081a0f3434f43ff962e0ffc30143e588ba1aaa116c2f50c9608b20fac62503e908b6116868c87bb08cc0fe41c3838616a206bc5990b2a035a089c1130d190f0e1428706877319fc48d43b187ce115c24b43838cfe0e0c5414393873a20a2130c0bb04c214921c2c2c311390d564888796868b1c744eb8170864f2ac434e428b88621a320ebc3270d19072e15e889c829710bc346411f8b6e08cc47581fc81df1bec3b640eb8b9e171c38e40a78e761cf431d86b4813b115c2c040918e562e7439140298b9e173408f868b00521a3405f804780ea01cc392402b8e4a072c3c240298052047c345802b0c5e10a404885cf0b9a19342e583610b0a052c228860b0a42029c1cc8499179e0f9c2278407008e0434087809d134a274c07580ef112e1c9a077c16701de139c094c977174503be05986ec81d71a2c2a3875501670aa453340a78c5e00ac21480910296029c08f85cd0b9e19341b080290e320e7c023840701e203ac077893513ea0bcc059828f0e260f7a08fc02b0c5e10a404885cf0c9a16140a883b9023e0fa4196812908a2182c4388695014e148414480d3021a101c4be859f0b32130c0eb88c30a8d075e25f84d10de104a6094868c814f024401584290c5e182c18488ab0b4a029a094c5cf0d2618bc015842901220ee432685cb058204a40b381d7041722e434b41d782ce0b043ed860b0a420a2c5624129805610a4048864d058218bc2e685cb0bf61e140eb87550fb621c437c89b50251075e03c82c10fa9) (ReplayFast.packedGroup 6 0xd9c2018405084e0a7c41d869d059e0bfc18082d1073e125c05b83f900be0134001802303c607dc033405f8a4201bc03889ed06a9013600381d90063174c2b04027803a0ffc2168027005a26ec2d8845d080612142ea8444805b0b744554027885a0ffc26584f3004e26ec11d82190d1e06ac0b186a2804f10b41ff801d08ba0b4c20183670baa111434a890b04ce093c34b401d8b9e18c4000842d05ba22ac16d805105ee172c33a82d308ba173400e8403086e1934305832d0a42130c27d80270f4604144ec829c804f009c34e87230e5621a4374402793b2172200ec631000210b416e88ab05b6014400e836700520004318842d05ba1174234867511560b6c028801d0b9a0bdc2e5888f0a7a2e5c13881c30b5e03f41e883d30996017c031869506120a3c06d8071011201fc00381db004e1a74391872b0dd20c3c0b188fc804f25c441f401d8a9a0e5c2d740058e721c7439d874108021ad2000c005005603d4000832b00521a544eb8026800b00142a7803101ea0004195801d0b9a00a42e780b305120fdc12083650c62172c27c804d01e61fe4028839d005a0c04097404d848220ec14f804d02b2090a059c0b3009620ea059c02901ea00041958463115600ac002854f003a18c42e5883b05ee1594304840901e207542e0819a805700142a78521006203d4000832b0b9a18c42e5802910e209f43458277059a17ec01581d3043e02cc3a8400581ea0004195801d0c62173427c8029072615c42e7883b03c20012018c0f500020cac00e85cd09f200a43188031072615c42e7883b016a22ac0028a3f106e09cc5b640b58b560c242ba8119126a0bca018c60901ea007427c86310062131405a830905ee0464109893510760bca05aca19115500c630485cf0a9e03d4000832b003a00a431885750982166c18487ef0232118c02880b5028e09d431880f500020cac2e68029000a20ec36f82f70aca0d140cd82c116520d22002c00513ae1cec39a83a70e3900163c0873d0ea20e843934001803a0d842e680f50c62172c27c85cf098e130c2b28575023600040028289033e000c19480d7072615c441d815a800b03d427c84c30aea00043f7811b0aca173c00e86310b9a00a438383091156166c09181250ae220840cd85f90e9e1d44340871e8003046c07a84f9098615d426385cf003a17343188005048200040dd81b310860472000c5cd005203d427c85cb003a0d8426180310b32068c1fb84c70b9e046c00282410bca15d42b283fb066616141ab837b06fa000443b83df089e11940288067024e183c23f83690bea0e32018c0f509f2131c2e6801d0b9e130c08d80050c6200a42b8860b0ade102c09540058aea0d8431885cb09f200a40cf828f000a000c19481850726182c018840306b20fdc43b8820830b166c2cc8309172a0d5a08dc0f509f2130c2ba84c70b9e00741b086310b96173401488710d160614305859903460fdc13981b507be046c028805b028e0d5c023830b104e1a720dac26f147d068e1a98b3306b506162e7863110e200742e6802903460a2a095c387090204ac345415b833617e437687550ed61c7a00ec0f509f218c40ad801d000206144288367072215345ed83930c1615bc2ba837906ae00c4438819f098d06160ad80f509f218c40c284c117b60d9c29e82a107261a9441d81e70475061607a84f90ff60d9c31880f5072213e42a685a90b6608ec2b783930886172c01485cf107608340c285c103a9056e07a86310b9613e401481b502b61fec1b383910a9a110c2b785b30b9e08ec10681d50e1e0d120eac345058225c412b415b89f2056c26082a117b60d9a0dac0f509f2130c07a84f909d218c42e685650ada0d9c1c8854d08860e4c2d985cf047620ec0cd85c10bf21d3c1d9871e8337179430841858aca03d4014832b030900762e680f509f2001c0da81d50ff600741b34185926a222439e802791161d4200ec0f5072213e4318854d0b6608ec30583810ade0e4c18d84430b96173401485cf030a20ec263820d0746009c00e807103360d121d1c3450582154c5948258841b18c42e6802903c321c40d141d589f218c40ea839d07220d9c2b6853d054220ec2d5820d03c208ea0eac4f9005218c431183670a9a0c6c2b785b30b5221ac260887107ee0d4a0dac0f50c62173427c8029100a0cac1b383910a9a110c18d8357004e173c0d1c68b008e23e207ac5cd0b96075434d854114d60e8c290854f0d3a00a43188547051603d427281670cb103d612886f904821fe41b180f5034606d43aa40f586ca03c407a883b053e051c0f18a3d0219151e1608af887471a6c0ea854114d60d84318857107460b0434e8aff12a90e8e318823b074601e459486f305121fe43f78308874708ec01486310b9615cc3c286f90ade0e8c02c85468ae71934205823b005218c447f86f30ade0e1c1d1848100c604ac18482890d79150634d85cb103629ac2a086310d46059434e8aff14c115c6145860a8a83069c290854f12e21a8c33e869c86c70a240a1830883ab1a6c34e85cb0d4618c401485410a7a0d8c2b68aff111e07540af868f02c6193411d820701fa16bc01e83a28a83173c2a0456f89f623ca2a0c6310d2615041b387710a9a2bfc221856f058225522b7c6310a9a110c03c864d04760e042a3c20702be21ea2a0c6930d3a)) (q (ReplayFast.packedGroup 6 0xc220f3cbcf004616ba0f1c56508fa10b20f0c4d50ad20c72088c42d022216c20eac2a3028e24d20e1c153134d06ee11f811a836b1dbc0428bcf0242043a0d9c42f08dd06ae01e80508027080c0ff80130089067e08d82d30cea0e7c38f871d179e093c1f289210e4d066e0a8867f092d02a61f4845b0151066604582628303008c2ae417d8a1e07f201dc4c3012e0cb2006c03b06fe0dcc006820682e70f24131408980820224089415d83321fba09fc03d1075046602084ba81e71d6c1668746816702cc28840d987b21a2a05ac0b50d51031626f86a6816b17340bf40b3818a044a03dc0ed0219017e01184970b5e100c230840c809300bc1438181057204f2013c2bf0341008e0be80158052038405980150862008c201842708560be4013819b0df5009e0708015086202cc011840305f210ac2138029016a0e643d3812f07621a7435481090e4e18ec359402393520056070809701c20054213879f0bb61b6a00ac02701660e6407089ad002a16c4016853f0052008c024805f0f52282c3b6405f8a42102c0ae8607057a1d9a024c0b3073203842d882190a7e00a402484e70f5201ec3b340498a7e00a40248a070f5101260d3853f005202cc070837f0a42102c30382c3057a05cc02f8720804702cc290840b00520e64070802301ce116c07940238dfe008c3774015935a14fc01480270166148420584f90a0a005425b804900461bfa024c19f00470af43034015816613e419885050b4226b429f802701c20dfc011812f02320fcc06c845b07e604bc1cc811b05b621e4259837d002a01243c6412f85b604fa08cc6751391008e01180b3816614ec1bf836701660fb4290840b005210ac33086a881671a8c07080b30f26139440d842d02321bc2059c0b30d3503660708151025d02ce05980d8825f125c088c39f0235036606c830f0d390366290840b0e221a72059c029084e02cc40d80d90cc61ea40b181ac81b30364205812f0f190366213837f088d02ce213866300520dfc2b085190f1a148420580d900620b1c0d580b3065e04443b182d302b21d420d5c78d00620b1c20585210c0a16fc54340d980520364354411187ca089206cc521022102ce07081190dea025e1f2845c80bf0e6427c85b108ba13141048483012e091c001805d0166175419440278a7626b2011c67f0baa0e6405a802309fe16c412288ab1072046c092849707ce017a011c383004619ac01340238602008c1698277004f036401341a38bb6248c05340d98d2a187434b40238baa02d406c8399004e19fc290840b0052008c0d183b113da14843d484bf0cc5068e4f686fe833f12fc3d4417d8a42102c4f6803180521aa2013c521081600a42ea869d02fa00c427984fb004e068c0cf853e83470dfc1b385d50d3a05f401884f300520dfc2b084f1004e1484205842b13da1b143d4877d00ea2e7a013c67f06fe03d40be803109f616842ea867f06fe00a41b28457138a009c137812a82fb175433f80b5073213e42d885d30772017c0164031806219fc05a8521081600a40be85b1070e0e7c08d89ed0dfe0ce43be417d85fe00c433f85d50d3a02d4290840b005205f42d8823b048a174c08d819f93da1bfc3d488690ef905f633f85a5091a0c22018c5d50cfe02d41bf80290506090409585b1138a12341b280310ca103be163889c816b1464219851906fe0d9c34e842b02fa02d40778285050609dc17a85990b2e1594290840b033e068c03a89ed086204fc3d589110e7a1b241d883bd07da16ea0d1c6b908fa1ad20bec0b501de0a1428c837f00521b141b3842708561a74083c075017d03be28c837f12b614641bf810701de02d413d837f00522714201817c833f148420581a282fb16642cb817d0c92125a077c51906fe00a41b38427085603bc34c819b8a42102c0c2c2bf0c0d04be1638940816b14641bf80b512b61a7205ac37f0a32041c1d7837f005204bc05a89c4825f04bc1c185d50d320fb40978185005214642cb837f0a421a740bf8431085a066c3d4866308060be4268877c8337102c30382bf020d0616014851906fe14842058367084e10ac34e89470eda27b4171874b056605662f98604825f0fb42cd85190b2a0dfc290840b005206140cd812f042a05641b384270d3a16741d485df128e15943b689ed044e10b20cdc18507da14642b2837f0a42102c014819b02b20d9c213869d0b3a0ea40cf86ef0eda11f40d1c9ed0859067e2b2801f02fe1abc269842c833715940148575033610c20c2c59b0a3216542b2837f0a42102c0148185042a15d4218812f033727b42c84185827a0612097c12f038906162cc85190b2e0dfc4b3817d87de0fa40adc69d117e26ca0acc13f09b104be0be85610aad04ae3b7830882370b7416d805081b314141cc867f101502e607180d907d202e208cc4fb08ba121409289748123024434e410788560d9a07ec0e101eb1e7c1b340f381c2117206bc67f10e102d601485d30b1501360a883090462013445540b3873213e41ae405f80460e0c335805e809b049417c808b0bce098a011c67f0166008c1b282cf107604fc168839f08c2013424b40b384ee017e290840b00521a544f6875b0e2a1e5a026c28507f2121c245837f0cfe00a401183650a3220ec3bc89c505fe041c2d8835100cd008e1bf840b0cd619fc1e182cd0052) (ReplayFast.packedGroup 6 0x23240d9830b0b82102c48e83c480c31754004c6990d3a007c00480290d161a9c03080a907d2036421e82bb0f7102a601a86990d3a007c34581ab072a1c0a030c0350d321a7400f868b01ce00d400486990d461a7400f868b02b60fa406c843d00c20e3c1f483e5012e085c09e8497070e15941e380290d4e137c2c6852101ee0ddc1108051024602a4143846702e103de1c783e907ca025c10b813d092e036421c842912de00a411383a501ee0f32030c03900f20a4a004c699011a07d434e86a9006a01841f483e50d321a8c11f80090d4e038434d821f045e0be2004c6a30d3208fc01a806100120a1c34d826b04a900263498205114e08fc35380090d3509ae20f866684ab051404589e480c3018435440e7804a17741b540618d461a6401a80e70d4e0384030869b047f139411f41d7885a1a6c1cc825481cf0814349828703ae051404589e50d36137c11f40618732013c03080e7066210b2123c42d09f616c20fac1f5011a1a620fac6a3006a1a64354828b078e009434e81f501c20a7c35341f587d20f9434e826b0d4e08dc10f814f04420bbc0fa83e507d21a9c0a7822105de0514123849308161ec20a7c14f1319087e1cc821f11bd091e35382470d3509ae34e852d078e009413d82bf04d50a2e34e801f05160384353868b053a1aa414fc1d704f50a2e34e801f0d161a74145829d872a0092145c28b0d51091e0a283f3048d0a2e13d82bf083e1ec414581d70d4e067434d4299857e06ca145c27b057e107c0d986a7046e1ec440486070e46148446f427b880e09be2ab8287033109ae20f860684ab013c073422780520e3c1f283e901b2025c21c82170b5a1f342c34221844e025a091c097042e16b417681230609082e26f852d083e169a104c42d0d6104d6045880f04c504c60d381450116203c4f240358d1e04d42ea86a30d32082401a87430d4e00a4398813102ca08843a382e304150886351802913821cc2104c1350baa1a6401a86a304420824171869484431dac3494209857e270434941358d321a7400f868b0d461a7434c8035026a0e3c07086a703ae1aa209ac1350412083210cc0310d4d08362e786a884131a8c34e8699006a0afc20f84e703ae1a9c1048399009e08342ed849b0c0e148429b89f30521083621689410a39082615f81f5883e1ec434d41d7857e107c0d9c52d0c0d04d634c86a3006a1a4c34e8165026903c6217809681bf11bc137404f809e086206cc38f07ca025c3248492806b00d434c89470d3a175406c40a180ee06345d189770bfa2492047c22b0c0d00d6351808f006a028437786ff00521a9c2e782050dd102860478031006a037c228838f087a173c351816309ce0514353852f01e208140508565012e11741d5812501920e1c33e81f505321c8a078c5cf0e421a8c29788550cfa0aa43af820d0e95037e01a808f0eda1ecc3518163128500d60478145006a1bbc37f838f005210f430585450ab2173c1b386e9019210240788493179e1bb41f98255041100d6047814504d609d434e822100520384398803507e60e6424c849703ae116c0d94035811600a4351803502be098c13d87470bbe078c06f87c90eb500d6014877d061e022c07084e7028a2e04216828b0226043401e8041006a0a741f48797137a19f41b784af093a10941fe8896853b038c13d80da8517102c4de80970f2d09d62ea82718b9a1cc2110c6a3011e09c427381450d4e0884354838f087a182c29085450ab20d9c0648bcf070e164a135c6a3011e09c4273803902ca2e0c353802904d61e2c13983710ef909ce0b284e7061e2baa138c1450eda0e3c21e860b0b9a173c29086770d3a1c840648165092619f41f9875e847f0c3c3a4408f8d461a6404783cf0aa21a3a047c6990bf61a8c047869d07de14442ea830b04d61a9c0c7823f14fd09ae3c6814501c227bc059423f811e1a742ea823e83171b2c0c587a2848f03841cc84970932116c064843b00460d9c2178290813f1fcc089408f8d1e1a640a2824701c2023c1f983990932125c011845b0c8e0a44218843508f60142047c09f0116023c0af826304f61a5407081e3012e06ae2ef89b281bf038413882250a120e7c11e85b0811f027c0458585028a1a8c139852104d609d406f87390e9a023c2f982a70c060ba420581aa81bf14d429384e7061e037c19a427581c209c41128509073e08f42d9426b8d461a6c27385df04ca0c3c25785c504d509ce4b582710d5a24ec3a64271885a038436382250f3e09be20b8366813f1a8c13786930072095c12f809f076a221a137c1650d25091e3b28698847f08fc34c424389c612ea11fc6a3067a1a4a112c2e5044908c617382e5035706ac08940db8926036c1f28a0284572b0c2ff8589062217c42f98342844f085c112c2e700a1087e011848e843708ac323821988b60be20c5c0ab031507661f2848882231164088400d807a044c08580f101da1114224800d03b2001a10ac30904270b741144119821a046408940b38f1a0fbc3c880b2841b10f41c7814507e6124c24c845b07360b940284209822601c449f41e581e2149441d4003800607943d2409d8852054404e42038a160cb444584c30192159410d8bce83ef10f430541b5836a044a0cbc8ab0db1017602e894a81bb05441f980dd032d017e02f8498805b0ffc1428143005a)))) (q (q (q (ReplayFast.packedGroup 6 0xc52004c6a30006002434c80150d1e1aa4353869d082a15ac1f1858900ae011c09682bf09021ec402ccacd0719015e56a8696808f0894271823d08f2003200ac7430d310026001800584a61a62001c0090006001422c81c30235001600285cf0012116400282d30236054c001830900ca015c00a8675001208e435180a10159005621e81130efe043a001c00900ba0a0c002845900060a24345827d00521a8c169830105fe011c305801507ca025c5e7851900cd005601486a70a5e005405e82350e3d011e00482d300ba0a0c002800300521a9c351843d0d2e0abc42a869280070014004805d05121a2c141802908b2173403783e505a60b7408d82db0602026c3058907179e14842a283e700b22fcc00180b70d2e011c2e38090816f149451c811281370b4c144868b04fa0a0c21e86970f461f24075406f88b21734144827d05060b4c16e811b060202dc062809b01a602e414484590b9a0a0c169811b0602031404d827d05ba02dc21480f912da15140bb806f02d6001a069c11b05ba0b4c22c80c9081a03e406980dd8d0a182a069c60900de05dc4b681db000d031621e80c10173241c2358bce80bb017433a800881432c3c349405d800a286c02e8009050a0b4c05080ad820a1cd4154871c8143002414282d30141019e33c855e80bb0024142800508b2173418082db02360b4c351805d0d2e02b41bb806701ea1cec38e8739055609ca056c5cd07ca0324050873b0d0a2bfc10740a9818a1a8a050c69700cf093c3d1826880bb10f40694005800a1aa200ac4df01421a9a002c6a300121164169811b02a6005403380050a6e0b1c02e86a7073e2f3c20581590d2d017600280090236017422c86a3015a070a002c067002a002408d815300ba0b74419867505a61164054839f03ce2f3c21780230b66070c011811505060a2434b81c1042217cc15981ff039e0d9c14b8427049e0012054c06700120b4c35186a70d2e17cc0544067802a002408d815300ba0b7441984590d46019c05c86a7073e079c5e78149085e11c205cc833025602b626f828300d7233c3494067802a002408d815300ba0b7441982db0cea0b4c22c803d00d6019c1cf80f1179e008c2da40678012116402e82dd023600540e1815310661a8c35384df0a5a019c1c3858d0aca1172033c03d179e019c21d81bf040e07f428d855a80d720cc14d803d02a601ac1cf80ad00be2f3c3c683f880d700f441986a30d4e14b405c85ff08161494089806b01f60d944d885b4802b002408d805d08b200540e140b98b8217cc54889210ea100560048675081a046c0a9805d05ba20cc16986a308b20a0c05c80dd0d2e17cc15988c90d4e0e7c2d78015033e154c4a440dd8d46002402e82830cea1034064811b02a60b7441982d308b2037406f86a70d2a0e7c2d7825b0302067a06fc53709be1e0c467871e81bb00f406084850876019c0df80f6818300f429287dd022502e614482830cea103408d815305a61ad435b86b313d617cc46486a704b6037202ec05d0d51028626584cf02210176351805d001201d629b878305a61a5a02ec68f0012017405086750176002422c82d305ba046c1148153017203041368745073e037c0f38497179e10b42058023020216cc34e850900ea0f9c0d140df873e032420680de818300240a9822908b200f434a80e70d4e078c1cf8291002a06d205cc11b02a60b7411480bb08b209444e440a1801219d4050805c81530acc46440a181421a8c05d80a9017e02e406080ff036503de0be836681531a8c29684e70012046c0a982d305ea02a434e81330816023a050c6a309ce00240b280f710da0284054812185a61d3a07ac6750dd5017602e80f482031d14217843281ef0594162861481eb002406cc6750d290176354868f00ba036434586a3001203dc08083ef14ea03d42ea872e81eb0b7445580f48203139c34e841f0e35017606c868b0d46002416980f70a6e099422c805d0f061c7a07bc1631255036635480090d46036407b82d302021adc15985f30d5e232436181e3025e037611d845905ba037408d410188b20544142821481ef03dc34740f582a2116416e80f5023503de35180d9125e1a4a07ac39f029e0f9402f40e781ce1cba06dc39b11a90366132800908b20bd435180a901b2036c35c82130255036e16984590d3a09443b782f505ba046c114812b050a1adc2f980db0d4e039e0f180dd873e105c23781e701920d9a06dc4e70a5a2324099840b04550366004826501521a8c34780d90ede099422c82d305ba046c16d822906120a3c069842b08761a9c0f1839f08de0d9a069c03d0226149403f80d3024204e206cc52d09ce09943b7845905ea0b4c16e82db04520c2414780db01a2023c06c840b07ca0fa409c40db8e4a1d4c4e040d981a207a438f40938a6e058c26484b10616024a05cc101017d01763b7808b050a098c09580dd030e179c02e80b8815300243b785d508b202a4147821481531e34004876f08b20fbc3c880b30a221264086834d01b500d613f81d4801300242e6803500121a6402180618baa1a4a01ac68b0d3200d4351806109ee1a4c05480d90e8e0b8c32a869681b3081435380e102ce233c4ce84e503ad02a603086930012062c3548699007200241f780350d4602a435380e1046e2cbc104824706ea14fc07a40a9831e) (ReplayFast.packedGroup 6 0x1bbc35184e700ea000c2ec85ed0a6e00744f6840b083e104420e81450a5214342484049805a069c024805d00ea000c2f686a30a6e00b41d7817f0ebe13940db830f0962057c09a4049805a0a1c050800300ea17b43518537003a095402482c70d3a107c30240a180ea1a8c29b80a100aa15ec4b540a18d4601d429b802d014201743518003075e05fc268875e814300b414386a300ea00740018255013f0b1c42440758d4e0074018405580062d3c351401d8d4e015403a801c81332434003407593fe000a02ac6a3005a007404f80a100ea026402a85d50d46267400185ed0a6e176440386f313da103c20c8529096218fc47a866508e60ce41894099813200b203ac02d0142027c351801d0a6e000c0578055133a175427d894d0f8602e434a8775114201d43f640b9911627b43a7840b01da20ec0a3810c815f00b404f809981321a72050c01d0d46000c5a78698813f000c00e85ed0d4614dc4f8408f8d5e01f645b800680eb02bc196401d8006003405b801c80ab057c0b1809f04c5006e35184cf05d60334071801b0b4500b6349802d00061a8c1618848805b02dc3538003001a007600086a8801b000c004c0b50d31000e001802d13be00b400180550d46139c07c8009003a01d412882f500fa14b4047800d15461a54273852d0f1e09dc38282630832057c30b8523020100362ea8aa305ea0944273852d011e17ec226800d0e9d023e20a808e80fb002406c802d0006015407c8009003a04dc353400d801a089202ac009003a01d407c80030d4601f42ea809f00aa1a9c105869c80ab0ffc02a82d312a21bb203ec003001203e403a809f0d4601f405486a70a5a03da04fc2830d1d01f61ff80c4805b002403a86a301f2000c016807d0d16139c20d828501ce027c353407d81f2000c016801d00ea1a8c00482f50d7201f405486a70836027e050809f056606ca050c52d01a5027e2ea812080fb0bd435c83ff00aa01f2016c0f9003a01d400486a30172139c016852d0d160a1404581990286057c47280a1013d00b603a80090d4e00b434540b9800603e400e807500120bd435186b9017202a4353852d01a6044608886af0d7a045604c8582822309bc4ee410590da1a5a080c16d12c502e61ff823b017103fe144868e801b08e40a3800c80b7084c05c40558aae08cc141830905a6046c15b805500b60efc28d811e81f3083403a40f592ee2a3425640e389fa1eba05ec23306c5028601e811a80eb0024031c675080d007600e86a314ea018a00ec01d0d4601d4004401d8d4e02dc004801d0d51018e031868e80fb0284357406381ea018c35380bd01c6000a031c07d00120a0c05b83ff085a13ec12085b10236018c18440e38dce1aa206fc02f09fa037c07140bd801201f414186a301ea000c05e83ff0d4e02a429786a901ef034c02e40f58b9e01f6349807d0f361a8a03ec07d016e002400e82c10d46215435340f18de6004439d407d80fa1a8c0b380b70012007405486a70a5e12b42e2845101d72e8c345407d80121a8c03e80eb14ea1a8c00480b7003a03ac47082d30eb103ae32a82d30dd9039e1ff80a081bf045c419815c81a710542d340c58d1e02f614181bb01730c240a3811a816f128c35140ad85ea04d2050c2dd032e046a04dc79103d50246161824880fb189c0dd836280cf1a8c2ed849b09be12f2032c8830349002634c80090b9e019c004405381da1f0a00ac6b500861c72004c6a90d46000c004869900a6005402ec5d50d39014e3cd869280131a6400480030b9e0192023c0610d39008618784ea80131a640018a530d521a6400480030d46028402980210d16017403082bf0836011c44384a704ad0176353826f0d26139411b803900ba129c03e82571146221c205809b0502024434d409b81361cd202ec0390f22276449d86070c02102c2e0825702be017405b407d849600e412b402180a61a2c01080ad0a6a149c0d380b9015a0ebc13786930072003e00787090c8a01f40af84a510121a6c25e81c880fb01f412f40b78e6a1d3414080a2815b1a2c1d780b7008e02b205bc0390c0e180420c840f0b7a17bc3d040218d16069c01085270a6a02e413780b681730afc48a8acd0cb502de01083af0d2600e402cc7090c8a0cdc03e84a904bd0086345804704de0082023c41b0309008649d83af0f220084205804700722c5c01c86010b82096420c878f0e2e19b2023c79100ba1c7a010cac30c0e0c2c5478225008e00f401082430215014e34e8253016e148429385350aae0944353823715aa014c02c826f0d6e081c01e822480b3105409682bf00b21202029c415061e217c47d81df057e014a05bc69d04a61a2c13782bf0491028634c800300121a8c34580a1015a106c14c40ad84de1a4a050c4df0a5a00e43dd81b30c02106420d85c102de1c5c12c409b8f22017204bc20703fe00f402087e314a102461f8802f0a0a150c584879500df218c0d84067800601962e6803e8013002422880090b9e0ebc34c803f0005017602382308013002434c8a530005002634786a900ba1754004405d8d32002400186a3075e1a4c02bc4e70072059456285270a6a1f5c12f8acd110e19cc20d854a808f050411240098d521a6400486a30d3a000c3a1868b024e10542408ad507c6011c1128696808f16240a082bf15961ec41c640158a6e)) (q (ReplayFast.packedGroup 6 0x1a52040c081005a006407f805d0d4e19fc09d8abd0d2d02060168003001a05fc00c806f003200b403ec80900eb0544008827f0dfe18cc151406f82a21ba4398881f00f901a60a886eb0e8e0a2403e40678dfe18cc04e80dc80bb000c17886a2805b000c00ec0e5001b0034351801b89ce00562ea84cd0d250036347801500360034030801d00061a8c016852d00cd00b6001801d016a17343b6401d82a20a244f2802f0032000c3518a9913f20072006c05d001a1754016400d802a1a8c006852d00060174033400d801a017603a80690baa0174349406b90120182034c06900c1006e00a801b0baa1a4c351800d0a5a000c033c9fd0d31006e00a806b0d46006c1f785d500de14b400c8003113a0b1415980670e3e20ec3668a990c7901be037827080fb18cc3cc406b802a0ebc00c80030d4601ac05a868b0a5a010c44e89ed057e0a9c20585d50e3e019c39186cd010e01f438e811905be040a03ec6a3000602d429685d9113a0afc4f685ed163e141c1fe8423061a1efc270406b80d61a6403ac27500df1aa43e5880880d71754349869900ba01a6166880880bb005408286a2802b1a3c00a85d500061a4c5678694803705140594015802a0fbc00c86a7046e0a0400d8505005e028c584806f1161006e00a8025078e1a9c196801b09f61fb200dc0250d46170c34d4015803601742ea806904da0052034c72113b21cda02ec6a70036017434580430d31017605b801902ea00b634583d90e41006e03086a70036274c34a401b959e000a005c68f00320154009841500061a8c0bf801b00ba002c47d80710b061a4a005c00302fe004c02a801b0d4e002c34d80b711421a52005c05d0d4e006411d84150006099400587230d76160c2ab828313da243c2908097012a021403e400b80ba1a9c00c800b0d262a8c2c1400b8a0a000c4eb8265003208ec35986bf0b06155c14185b900162b8c035808f032a01a4016406b800617b400c87e30eba27c202ec6a7003208ec399868a8037015400986a70d460a2402e801b00d61394187858f0d2501ae02e80190476105400185ed0e46155c0aa8081015a001c4f886030a420acc065874c8037004414480190476000c2ec86a3033a1414017871d0106218c4eb80070e4e029400d8a2080bb000c13085ea809b15941e040138d3a000c0bf804d002618e437f40138d4e004c02e86a90006176435184e514420002009c01910461a9c009805d14d61b143be87310a0a160c2ab828316f601ac49a874680d70064001890f111611d4271875a8027207c02e80130efa067439840138a9e004a02ec76d0b9e1c82026c68f0d4e000c351817f0032276402689010dc6017434a827d03aa0d043544065889e0fd202ec0190d461db4345854f068201dc0d4404d93b20064001817f10461a9c026805394861a2a026c003009a0a2400887470e720004017850500c9013600186a300321db43af87370a92153c1a0802f08a6064c4298565099e0c5c1fa402d823a04941a3401d8322175a009c64d0c621e7410880bd0f3205340f98012803300742c286a3015209e4347806b00ea0a0c00c801d0d4614bc181805c803301ac2ea806b003201d43478003003a1a8c297802d064e17b4141804d0d7a180416382b113da1dbc3a7840b017e01c4086805304c501361418003005a00742c280a90d4614bc4f6801f8eae02fc345401980321754347807500060074351852f005a006419382f50d3600b409882c70d46000c0168b510039006603a802d003a161405486a3009a006400f809280331a8c00e8585015200b400c8093919e1ba2026c8cf0e45007e001802d0bda0074351801f058e232200fc289003d0066016801d0b0a02a4351809300ea1a8c00e80030bb200b42f682f511920b0c391804d003213ba049c8cf0e4901d6001802d0bda0074351852f00aa072c46482c30baa1c82035c02d003a1614054806b0d4501560728002809b1a8c00189f9003900b635485cf005a1a4c351801d0006059c50780b5009a195422880f30ed9013600e858501521a8c0b3852f000617643df84ac805b1a4c00e86a314ea276401686a30e7e003432a8451059a1d6a016c02d13b21a8c0b38003016a00742c280a90a5e04a4345804d037a1d7a026c6a3003a14bc00185850152059c094868b016a013434886a302ce00742c280a90a5e015400185d913021522026c6a302ce00742c280a90a5e07ec3758747009a0156094868a809b18cc0b3815105121f6c4f285c900e22cd2016c02d0d261a8c00e821d128900b600686a309ee00b4391877d0de21ce40b382cd002211443a686bb049a2e8a016c4f70d260074351852f02ce25ac016804d0e7e114437f882f0f2d0136351801d0a5e000c0b385850152176422983ca805b1a8c00e852f0006059c05a8585015212b42e286e301d5006640f85a307d6033400c80de803f050c04d401d8d4e1a8c03a8537000603bc03a801d005a007c02486a30a6e0e0c347816309ce03d2024c67f05060904095401f803e1a742ea802c803f012400f869880931a2c3518075000600740168055009219fc142809f0099015635180750006012400e802d050619fc120809f0255012635180750a6e0074016868b00920f3c02a857b0dde02843af865901261a72050c02d00ba00741cc83f30092028400183af02fe) (ReplayFast.packedGroup 6 0x1adc0618132803f1764004867b00d2036434e86a9082a17b44f8807103a6148400d845f00d21c9c0b8880d09d2159400383230c1d006e00f808f00350366166800481930b0c11640718bda10545428a7305861c7a033c0c90856124a02cc2bd034100ee216806701c200ec1cc805900e203f2069c93300f1033e0048067047600ae00c802a819b2ca421f405f93da148402f40cb82c226543a240c78e521a9a060c76f08b2124c3b780c10235031634a82c3049606e205fc42b08e102e6161873b136a1bca05bc0690cfe1b541cc83db00e211c2016c109005a034205ac67f073208ec00c85b28097012c41d403b885a038401d40b3852a1c82057c57d034102b634c80a980720682052c533070a1a4a048c5330121028e01f8698800b0024002407980121a7202fc009011608cc02f807881430b0c2f5409f8816042449e874e805700ac02fc325040d012e025867f073e091402f409d88da192c01a409b82c206b200ac0150d4d016e22c805a812f261c44e40958e1e1faa000c1cd0001024e17d8000811f060c000408b86960002043c179000101e6367800080ef1254000407585fa000200bc0170001000e001878680e30cfc000406d851a0002035c1dd000101a627a800080cf13cc0004061800612e202ec2b500010166289800080af112c000405587ae0002024c5550001011e34180008087000c1af402b84460002010c4ff0001007e18f8000803b0c84000401b896a000200cc3ed0001005628080008027172c000400f8a060002006c3190d2d002e2e9800080131744000400389420006000800d0006002453680b48003000434e8699001601ac030826501761a8c00482cd0ed61b92005c68b0012277c00640098016000c00785fb0011003e00580030026003c00c89fd0029003e00580130d46006400a800f099e006a007c6a3001a000402180570d1600e402c800f0d1d006e01c80cf000500660008046802b002c34c4013800602d43b6400b80021a742e686a900021a74351801b00160054009868f059a275400c827d03aa02fc49a830700e2147a00ac0190039004e00980150d51007634781150d25005634a80030bb21a8c597800b00ba2a8c34b82f51012007400c80150882052c35386c706cd005600a813f0225007600185d90d4600342f6852d11920b84152888b009100560a3883a801702dc00084510016004c3458019001a000c01a814304fe00443c882cd0baa11b411d82d5126a0b5c01e81130216052c47480fb109a0624337401380021a72005c0010032002c08884068017000435184e7002a1a72000c3af00aa000400185d90d4600341d7800b003a004c27386a90d4e28840154001800600341d7800b003a004c34a86a90d4e1b44000401d803e007400185d90d46003434789b313f220bc010869a803b007453586a309be133202ec88b0005007e4048a6b003b1aa4005c00d082a1a8c001800b09ce27b429a85270bda180c53c83af02fe06b40d784a90cae077c338400b800617b41d7800d0d4629e4005400d801a1a74001800d02fe1a6400e8067003e1a9c001805d0ede176400c823b0cfe20ec1cf83c112c2159422781e6803b019c351801d003e01743b7801900d2059436086fd0eb101a600c805d0ede019c0348075000601b4397867f006a295203ac28509b21a9a036c71f09da1d62034c067003e000c00e805d0ede00642ec800d02661a9c011823b0cfe0f042b285af073e24d433d4067803e000c2f686a3003a1c3402e876f001a05fc29688c913da102c208806700922744351801d0006007c29689ed00ce102c02e876f003201a4036869280df0eec277406d8116044c01e893480d3000c006817f00ba0074351801f0bda1c3429688c913da10440338a550093006402487e480cf139c57483b514bd012600c80030d46194c320849d0ace074428b401f80ba007c521868b00321aa431980351011007e02e876f003a006400f806700d210f42e7804880d31cc409f82850116042c076817280cf000c02e801900ce18cc01a85cf018e1c72033c6a309ce1cc41428539033100b609f822901d2043a00fc00d14b90076016801d00ba1dbc00f868f0032158c349401f843201743b78019003a1a8c00680030b0a137c00f86e90dfe18cc21e817b0a421a140f28a5d0dda01d4034806710de184c101844f076d007e00f87cb0d51007e0018019003a1764006817f003e01bc3ec8068803f0074345801f00320174354843d101201263b7873102f60794532401f8006007400f888b14861c7200fc6a309be000c02e85d9001a05fc00c875b0e3e1cd431981f700ee1c0429085590a8a0b2c58883670cbe141c18883fb0c810076001801d00ba006400185d90d461dbc106801f0d4e08ec33f8049078225842b2844f03ce0e1c1cc86f109ca273200fc20d0d4614b400c805d0ede000c006817f13da102c00f880f04de022c09a83030de2043423b83f300d9007e001820d0d46137c29689ed00f209dc00f4079800600340bf8251041a17b435188c90032017426f852d13da104420e8087059201e4141894e810f1a8c00c865d0cbe193c32081690a4501e634586a309be1d5c05f405d801a1a7402e81070d150176016801900f213c4353805d041a01e2042c565052102060f8873080f3020434986a3005a01e43b58929059a))) (q (q (ReplayFast.packedGroup 6 0xe000801d000a000c00f80110ad2003c01780110d2600042b48005005218cc3ed84d7000221bc3a64029805a0002007c01d0006007c00880a5001d004600085db0d4e00a4349802b0dfe00443a3870f04cd00ae3538693001e1a3c33f8015048200042ed83850a4201342d5400f8026003c015802300f900be26b86f0805700045aa8730801f004c353802b001e1bfc00080050d4e003c3fb8151078e176c2f686c10de60fbc02586ed055a24f41d68060801f000411d80190cfe005402e800f00220a24045808301260e7c0e280450401007e001802f003e004c0008005005b1cb43be401f805e007c00187d1005900be353868f003a274c203401f80020014001801f002615a401784d70ef900be011801e805b00042b4800509ae1c8a00fc001003a001400183c70d4e00ac00f802d058a00bc3788973113a0f742098421008500be00e89d300120334053402b80021a9c002872300561ba2001c00304ba0002011cb550001000e349801d0d4e00a433f8003005e008c1f481510d4e19fc014800505ea00c437f80090de60424062849904fe02ac1cf86dc8063005412080330061008e3cb86f5002a090401140338cfe008a017c003003a1a9c349868f0012090400a867f0052014c011c5ed0586180c44e8ad306de14842d5856507ea0ff430d4003803a1a4c001800102a202ec353823b0052001419782f500461bfc06881f91011008e00880090045000e00086930d4e007400280030ee600ac37a402d80021a9c01480050efa1bfc015c4db0059000e000801f003a1a9c0148005065e00ac26d802d0dfe17b4162893312e6227456586f300060f8403283d4805b19fc02b833b00b900ae33f8029000a1df435d86f100e6017421f839f126a1ce200fc6a7003a1a3c007c67f00ba0e7c00a80bd126a003a00ec01f00c5003e007801c803f004c03c802b003e1aa42f6853313e1007e354800100f200ac349858508da007c17a8415013a192c49e8143017a00b401785310e6900ae03c803300561a4a019c00100f2007c349840700661ecc02485e10f2e0b343ad803505562be201ac001059a08ec13f8011126a0b5416b803d0b6a055c02a8047013100ce20a809d04c225ca011c001000a0a2435380150482022c02b8019038a0c94100401f800201e400280230ad21354349801f0d3607bc048838b15821b140f6818c803f000403c802309aa1a4c46e801e804701e434980230057028435440238d2601e41d7801d00e20ebc20a822d127a032406186b6803f0ebc002877d069e08b406a401d800a1a9c120808b0d4e0054015400f80020904002801900ae022c103801d03fe00f43f18033038d00363458009148a1a72002c0130d52002c0068009000a1a7420f89330e160b4c38f400d801e0034002400f8012001420f869c801b2054349400580161aa4002800f07e61dbc17a800d006a007c011845900ce00ec34982c30e52042406d849308b6014417480ca8077116436a83990042013c48c4023801a008c06380010e5e08740f040238bda0fcc36a83990cfe00840cd80230ffd007e00681a70012007c39282cd017100d60008005001e003426e876f05ea002434e869301620342006c03b006a1a9c02c82d30019016601a800116aa1a9a01dc001006a1a9c1f9876f05ea021c00486e90de600b408486ed10de030201ac2f500121b541cc867f085626bc466400f80161aa4002800f006a1a4c0b082c300760634345403b801200ec166801e80770b0c04a40358ede0024349803505ea04240168132806b00d4004876f05ea1e2402f8001034e0a3c39d853100b5003e00286931012003c161868f0cea274c04b400f90121dbc17a800f00121abc379802d00d100d601080b4805f0bd4374802d1331007e39288e10e9d0016005800500f21aa420a845f0d25003e007808b04fa2dec49a4005859a101a000c0130016001433d801f001200d4051803b0d4e1a640008742800b00d40048005015a009e39880270e41001600f8035001202b40024001800200bc036400580121a743988721000a17dc0578059028a1b1c05f808909c6001c03f807a806b19ec01a86a901a61cc40048725059a01d201ac67b0cea007c33d8693006a1aa403782c301ae025a037c009011a1a7201ac6a90d2601bc00f80350cf6004404f84151335027e161867b04ca002407887eb049a0b343a74035828619ec00482cd006a11b436080cf0e9e1d4c0af88b880df19ec0378674811b050c04f406f8d52007c0a1867b00de023405b80790d4e1f4404fc2f501a208e449a408d80de007c0a1867b011a105404f846d137200d204fc4150022002413086c112f223da046c5d90cf60b6400485e30f0101be2ec801f0cf60024392806f003e19ec0048725102e074c393401f803e002434e80b30d16002428a4075957a1c7a00fc67b003e19d202fc2cd013e04ca00fc01f0d521a4c1b68078803f00240468699003e002433d876f059a1a4c02f805380a61e2a02fc00900ea032402f856280eb17b42ec80090ea625cc205813300ea1bca064c08d021204cc3578069924e1bb202fc7d1058617b42ec838512e60dbc29584110ce2115447a401f800a007c02f800500f201a4398807194861b12034c5ed150a0324349405f80f21aa42f68415001202340388a8500be1a4c08482ad0dda) (ReplayFast.packedGroup 3 0x176c1b54019803e004600680e10032086c03b400f8002004401180810dd21374171800e8047000c00480a9015e009c2714021803a007e354800d00f2000401c80370bb6127c25e401d80f20004197801d0bb613ba007c0790002176c547871f0dee003a00ec00d07d2076200bc0030012003404780a9015e009c00e4015801a005411b8281002e020c003401b8032008400d401d828a0104044806b017d004600180090145003e2f98060801b002c00640058d32000e00584070cea003c001801d0046000426e800501361a4a002c6930d4e00042f685db000a2022007c0130d51001600c867f05ae24d4308839f0109)) (q (ReplayFast.packedGroup 2 0x3434980251011000e0098005080e007c0048407000a00fc00386a70006004401040038006002400680a9015e009c07684ab028a01fc05f810c800f004c0028407003e00242038005007e1a9c00380a90031001e00486a7080e0054002803f001e001c00d80170039007e00f83890d25007e0008079001a) (ReplayFast.packedGroup 0 0x2c00280030e8601e400085db1302))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479626 : (runProg 6 (evenMask 217) (s2479626,get4 s2479626 0) p2479626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h28 h44 h58 h64 h94 h95 h122 h124 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479626 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1125,(R Z2299 u173 173),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z469,Z1428,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨Z665,(R u95 Z1638 95),Z2686,Z3998⟩,⟨Z907,(R u101 Z1940 101),(R Z2856 u103 103),Z4132⟩⟩,⟨⟨Z179,Z1200,Z2349,(R (R Z3258 u123 123) u125 125)⟩,⟨Z492,Z1501,Z2541,(R u3 Z3925 3)⟩,⟨(R u71 Z746 71),Z1758,Z2753,Z4019⟩,⟨(R Z966 u67 67),(R Z2058 u103 103),Z2898,Z4151⟩⟩,⟨⟨Z290,Z1226,Z2373,Z3324⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z1517,Z2639,Z3954⟩,⟨Z795,Z1848,Z2784,Z4044⟩,⟨Z1011,(R u122 Z2159 122),(R u57 Z2925 57),Z1011⟩⟩,⟨⟨(R u71 Z368 71),(R u122 Z1329 122),Z2418,Z3604⟩,⟨Z597,(R u95 Z1591 95),Z2659,Z3976⟩,⟨Z875,(R u101 Z1891 101),Z2804,Z4070⟩,⟨(R Z1070 u69 69),Z2250,(R u57 Z3010 57),(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1161 71),(R (R Z2325 u105 105) u125 125),(R u122 Z3201 122)⟩,⟨Z477,Z1437,Z2473,Z3868⟩,⟨Z696,(R Z1658 u94 94),(R Z2697 u124 124),Z4002⟩,⟨Z914,Z2022,Z2863,Z4136⟩⟩,⟨⟨Z184,Z1210,Z2358,Z3298⟩,⟨Z526,Z1505,Z2560,(R u3 Z3935 3)⟩,⟨Z770,(R Z1763 u97 97),Z2760,Z4027⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R u57 Z2067 57),Z2906,Z4156⟩⟩,⟨⟨(R Z298 u69 69),Z1233,Z2378,Z3470⟩,⟨Z576,Z1521,(R (R Z2646 u113 113) u123 123),Z3960⟩,⟨Z799,Z1854,Z2791,Z4049⟩,⟨Z1020,(R (R (R Z2191 u35 35) u44 44) u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185),Z1020⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z1364 u11 11) u28 28) u31 31) u155 155),(R Z2430 u103 103),Z3661⟩,⟨Z628,(R u95 Z1597 95),Z2663,Z3981⟩,⟨(R (R Z885 u2 2) u17 17),(R u37 Z1907 37),Z2811,Z4074⟩,⟨Z1077,Z2256,(R u57 Z3014 57),Z1077⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1171 71),Z2335,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z481,(R Z1445 u124 124),Z2483,(R u3 Z3901 3)⟩,⟨(R Z703 u94 94),Z1729,(R u37 Z2706 37),Z4010⟩,⟨Z947,Z2049,(R (R Z2884 u64 64) u184 184),Z4141⟩⟩,⟨⟨(R Z188 u67 67),Z1217,Z2365,Z3305⟩,⟨Z538,Z1509,(R (R Z2567 u58 58) u178 178),Z3941⟩,⟨(R (R Z780 u8 8) u15 15),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2767,Z4032⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),Z2124,Z2910,Z4161⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1288,Z2385,Z3521⟩,⟨Z587,(R u95 Z1582 95),Z2650,Z3964⟩,⟨Z803,Z1864,Z2795,Z4057⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),Z2201,(R u122 (R u121 Z2980 121) 122),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩⟩,⟨⟨Z440,(R u95 Z1373 95),Z2435,Z3668⟩,⟨Z635,(R u95 Z1604 95),(R u60 Z2667 60),Z3987⟩,⟨Z895,(R u101 Z1932 101),Z2836,Z4105⟩,⟨(R Z1097 u150 150),Z2264,(R u57 Z3111 57),(R Z1097 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1182,Z2343,(R (R Z3237 u31 31) u191 191)⟩,⟨Z485,(R (R Z1470 u31 31) u157 157),Z2487,(R u3 Z3909 3)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1750,(R u101 Z2729 101),Z4015⟩,⟨Z954,Z2054,Z2888,Z4146⟩⟩,⟨⟨Z284,Z1222,Z2369,(R Z3312 u124 124)⟩,⟨(R Z545 u67 67),Z1513,(R (R Z2615 u35 35) u179 179),Z3945⟩,⟨Z788,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),Z2776,Z4038⟩,⟨Z1002,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2921 57),Z1002⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2411,Z3548⟩,⟨Z593,(R u95 Z1586 95),Z2654,Z3972⟩,⟨(R u65 Z843 65),Z1868,Z2799,Z4061⟩,⟨Z1054,(R (R Z2219 u105 105) u123 123),(R u60 (R u57 Z3000 57) 60),Z1054⟩⟩,⟨⟨Z459,Z1422,Z2450,Z3752⟩,⟨(R Z649 u69 69),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2679,Z3993⟩,⟨Z903,(R u101 Z1936 101),Z2843,Z4109⟩,⟨Z1115,(R Z2273 u124 124),(R u57 Z3118 57),Z1115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1126 u94 94),(R u101 Z2304 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z470,Z1431,Z2462,Z3823⟩,⟨Z683,(R u95 Z1639 95),Z2689,Z3999⟩,⟨Z909,(R u101 Z1941 101),(R Z2857 u103 103),Z4133⟩⟩,⟨⟨Z180,(R (R Z1205 u8 8) u23 23),Z2351,Z3292⟩,⟨Z522,Z1502,Z2547,(R u3 Z3927 3)⟩,⟨(R u95 (R u71 Z748 71) 95),(R Z1759 u97 97),Z2754,Z4022⟩,⟨(R Z968 u67 67),(R Z2059 u103 103),Z2899,Z4152⟩⟩,⟨⟨Z293,Z1227,Z2375,Z3328⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1518,(R (R Z2641 u113 113) u123 123),Z3956⟩,⟨Z796,Z1851,Z2786,Z4045⟩,⟨Z1017,Z2161,(R u57 Z2926 57),Z1017⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1335 u89 89) u94 94),Z2420,Z3613⟩,⟨Z598,(R u95 Z1592 95),Z2660,Z3978⟩,⟨Z877,(R u101 Z1892 101),Z2805,Z4071⟩,⟨(R Z1072 u69 69),Z2251,(R u57 Z3011 57),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u95 (R u71 Z1163 71) 95),Z2329,(R (R Z3208 u94 94) u125 125)⟩,⟨Z478,(R Z1442 u124 124),Z2474,(R u3 Z3895 3)⟩,⟨(R Z699 u94 94),Z1712,(R Z2699 u124 124),Z4005⟩,⟨Z915,Z2028,Z2875,Z4138⟩⟩,⟨⟨Z185,Z1212,Z2359,Z3299⟩,⟨Z529,Z1506,(R (R Z2562 u58 58) u178 178),(R u3 Z3937 3)⟩,⟨Z771,Z1799,Z2762,Z4028⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),(R u57 Z2070 57),Z2907,Z4157⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1239 57),Z2380,Z3472⟩,⟨Z579,Z1524,Z2647,Z3961⟩,⟨Z800,Z1856,Z2792,Z4050⟩,⟨Z1021,(R (R (R Z2193 u11 11) u44 44) u171 171),(R u122 (R u121 Z2977 121) 122),Z1021⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R Z2432 u103 103),Z3663⟩,⟨Z629,(R u95 Z1598 95),(R u60 Z2664 60),Z3982⟩,⟨Z891,(R u37 Z1910 37),(R (R Z2829 u23 23) u39 39),Z4075⟩,⟨Z1087,Z2258,(R u57 Z3015 57),Z1087⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u95 (R u71 Z1172 71) 95),Z2339,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z482,(R Z1446 u124 124),Z2484,(R u3 Z3903 3)⟩,⟨(R Z704 u94 94),(R (R Z1734 u2 2) u33 33),(R u37 Z2710 37),Z4011⟩,⟨Z948,Z2051,(R (R Z2885 u64 64) u184 184),Z4142⟩⟩,⟨⟨(R Z189 u67 67),Z1219,Z2366,Z3306⟩,⟨(R Z540 u67 67),Z1510,(R u122 Z2578 122),Z3942⟩,⟨(R (R Z782 u8 8) u15 15),Z1818,Z2768,Z4033⟩,⟨Z999,Z2126,Z2911,Z4163⟩⟩,⟨⟨(R u71 Z361 71),Z1296,Z2388,Z3522⟩,⟨Z588,(R u95 Z1583 95),Z2651,Z3965⟩,⟨Z804,Z1865,Z2796,Z4058⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z2214,(R u122 (R u121 Z2981 121) 122),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩⟩,⟨⟨Z452,(R u95 Z1384 95),Z2437,Z3670⟩,⟨Z641,(R u95 Z1605 95),Z2674,Z3990⟩,⟨Z897,(R u101 Z1933 101),Z2837,Z4106⟩,⟨(R Z1102 u150 150),Z2267,(R u57 Z3112 57),(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1193,Z2345,(R u95 Z3246 95)⟩,⟨Z489,(R (R Z1471 u31 31) u157 157),(R u57 Z2490 57),(R u3 Z3915 3)⟩,⟨(R u71 Z740 71),Z1751,(R u101 Z2736 101),Z4016⟩,⟨Z958,Z2055,Z2889,Z4147⟩⟩,⟨⟨Z285,Z1223,Z2370,(R Z3313 u124 124)⟩,⟨Z546,Z1514,(R (R Z2616 u19 19) u179 179),Z3948⟩,⟨Z790,(R (R (R Z1844 u4 4) u44 44) u164 164),Z2780,Z4041⟩,⟨Z1004,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2922 57),Z1004⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2412,Z3551⟩,⟨Z594,(R u95 Z1588 95),(R u60 Z2655 60),Z3973⟩,⟨(R u65 Z849 65),Z1869,Z2800,Z4063⟩,⟨Z1056,(R (R Z2220 u105 105) u123 123),(R u60 (R u57 Z3001 57) 60),Z1056⟩⟩,⟨⟨(R (R Z461 u2 2) u9 9),Z1423,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩,⟨(R Z651 u69 69),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2680,Z3994⟩,⟨Z904,(R u101 Z1937 101),Z2845,Z4110⟩,⟨Z1121,Z2276,Z3158,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1127 u94 94),(R u101 Z2311 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z472,Z1432,Z2463,Z3854⟩,⟨Z685,(R u95 Z1641 95),Z2692,Z4000⟩,⟨Z912,Z1957,Z2859,Z4134⟩⟩,⟨⟨Z181,(R (R Z1206 u8 8) u23 23),Z2353,Z3293⟩,⟨Z523,Z1503,Z2548,(R u3 Z3929 3)⟩,⟨(R u95 (R u71 Z751 71) 95),(R Z1760 u97 97),Z2755,Z4025⟩,⟨(R Z969 u67 67),(R Z2060 u103 103),Z2901,Z4153⟩⟩,⟨⟨(R Z295 u69 69),Z1228,Z2376,Z3415⟩,⟨Z574,Z1519,(R (R Z2642 u113 113) u123 123),Z3958⟩,⟨Z797,Z1852,Z2788,Z4046⟩,⟨Z1018,(R Z2165 u105 105),(R u57 Z2927 57),Z1018⟩⟩,⟨⟨(R u71 Z370 71),Z1341,Z2421,Z3632⟩,⟨Z599,(R u95 Z1594 95),(R u60 Z2661 60),Z3979⟩,⟨Z879,(R u101 Z1901 101),Z2806,Z4072⟩,⟨(R Z1075 u69 69),Z2253,(R u57 Z3012 57),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1167 71),Z2330,Z3211⟩,⟨Z479,(R Z1443 u124 124),Z2476,(R u3 Z3897 3)⟩,⟨(R Z701 u94 94),Z1724,Z2700,Z4008⟩,⟨Z916,(R (R Z2034 u8 8) u39 39),(R (R Z2880 u64 64) u184 184),Z4139⟩⟩,⟨⟨Z186,Z1213,Z2361,Z3300⟩,⟨Z531,Z1507,(R (R Z2563 u58 58) u178 178),Z3939⟩,⟨Z774,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2764,Z4029⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u57 Z2076 57),Z2908,Z4158⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1242 57),Z2381,Z3475⟩,⟨Z581,(R u95 Z1580 95),Z2648,Z3962⟩,⟨Z801,Z1857,Z2793,Z4053⟩,⟨Z1022,(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),(R u122 (R u121 Z2978 121) 122),Z1022⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u31 31) u155 155),(R Z2433 u103 103),Z3665⟩,⟨Z631,(R u95 Z1600 95),(R u60 Z2665 60),Z3983⟩,⟨Z892,(R u37 Z1911 37),Z2833,Z4077⟩,⟨Z1089,Z2260,(R u57 Z3106 57),Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1174 71),Z2341,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z483,Z1447,Z2485,(R u3 Z3905 3)⟩,⟨(R u71 Z733 71),(R (R Z1735 u2 2) u33 33),(R u37 Z2712 37),Z4012⟩,⟨Z950,Z2052,Z2886,Z4143⟩⟩,⟨⟨(R Z190 u67 67),Z1220,Z2367,Z3310⟩,⟨(R Z541 u67 67),Z1511,(R Z2590 u113 113),Z3943⟩,⟨Z785,(R (R (R Z1839 u35 35) u44 44) u164 164),Z2770,Z4034⟩,⟨Z1000,Z2135,(R u57 Z2919 57),Z4164⟩⟩,⟨⟨(R u71 Z362 71),Z1305,(R (R Z2404 u15 15) u39 39),Z3525⟩,⟨Z591,(R u95 Z1584 95),(R u60 Z2652 60),Z3968⟩,⟨Z808,Z1866,Z2797,Z4059⟩,⟨(R (R (R Z1049 u5 5) u17 17) u23 23),(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122),(R (R (R Z1049 u5 5) u17 17) u23 23)⟩⟩,⟨⟨Z453,(R (R Z1391 u89 89) u123 123),Z2439,Z3689⟩,⟨Z644,Z1606,Z2676,Z3991⟩,⟨Z901,(R u101 Z1934 101),Z2839,Z4107⟩,⟨Z1109,(R Z2270 u124 124),(R u57 Z3116 57),Z1109⟩⟩⟩,⟨⟨⟨Z87,Z1195,Z2346,(R u95 Z3247 95)⟩,⟨Z490,(R u95 Z1487 95),(R u57 Z2493 57),(R u3 Z3921 3)⟩,⟨(R u71 Z742 71),Z1753,(R u101 Z2742 101),Z4017⟩,⟨Z961,Z2056,Z2892,Z4148⟩⟩,⟨⟨Z287,Z1224,Z2371,(R Z3316 u124 124)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1515,(R (R (R Z2618 u19 19) u35 35) u179 179),Z3951⟩,⟨Z791,Z1845,Z2781,Z4042⟩,⟨Z1009,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2923 57),Z1009⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1313 u58 58) u154 154),Z2414,Z3601⟩,⟨Z595,(R u95 Z1589 95),(R u60 Z2656 60),Z3974⟩,⟨(R (R Z859 u89 89) u113 113),Z1870,Z2801,Z4064⟩,⟨Z1058,(R Z2221 u123 123),(R u60 (R u57 Z3002 57) 60),Z1058⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1425,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3813⟩,⟨Z652,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2683,Z3995⟩,⟨Z905,(R u101 Z1938 101),Z2850,Z4112⟩,⟨(R Z1123 u94 94),(R u37 Z2278 37),Z3178,(R Z1123 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1128 u94 94),(R u101 Z2317 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z473,Z1434,Z2472,Z3866⟩,⟨Z687,(R u95 Z1642 95),(R Z2694 u124 124),Z4001⟩,⟨Z913,Z2011,Z2862,Z4135⟩⟩,⟨⟨Z182,Z1209,Z2356,Z3294⟩,⟨Z525,Z1504,Z2554,(R u3 Z3931 3)⟩,⟨Z758,(R Z1761 u97 97),Z2758,Z4026⟩,⟨Z970,(R Z2061 u103 103),Z2902,Z4154⟩⟩,⟨⟨(R Z296 u69 69),Z1229,Z2377,Z3420⟩,⟨Z575,Z1520,(R (R Z2644 u113 113) u123 123),Z3959⟩,⟨Z798,Z1853,Z2790,Z4048⟩,⟨Z1019,Z2170,(R u57 Z2928 57),Z1019⟩⟩,⟨⟨Z386,(R (R (R (R Z1363 u19 19) u28 28) u31 31) u155 155),Z2427,Z3635⟩,⟨Z626,(R u95 Z1595 95),(R u60 Z2662 60),Z3980⟩,⟨Z882,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2808,Z4073⟩,⟨Z1076,Z2254,(R u57 Z3013 57),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u95 (R u71 Z1169 71) 95),Z2332,(R (R Z3232 u64 64) u191 191)⟩,⟨Z480,(R Z1444 u124 124),Z2482,(R u3 Z3899 3)⟩,⟨(R Z702 u94 94),Z1726,(R u37 Z2703 37),Z4009⟩,⟨Z945,(R (R Z2035 u8 8) u39 39),(R (R Z2881 u64 64) u184 184),Z4140⟩⟩,⟨⟨Z187,Z1215,Z2362,Z3304⟩,⟨Z535,Z1508,(R (R Z2565 u58 58) u178 178),Z3940⟩,⟨Z777,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2766,Z4030⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),Z2117,Z2909,Z4160⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1248 57),Z2382,Z3491⟩,⟨Z583,(R u95 Z1581 95),(R u60 Z2649 60),Z3963⟩,⟨Z802,Z1861,Z2794,Z4056⟩,⟨Z1023,(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),(R u122 (R u121 Z2979 121) 122),Z1023⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u95 Z1372 95),(R Z2434 u103 103),Z3666⟩,⟨Z632,(R u95 Z1603 95),Z2666,Z3984⟩,⟨Z894,(R u37 Z1913 37),Z2834,Z4078⟩,⟨Z1091,Z2262,(R u57 Z3110 57),Z1091⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u95 (R u71 Z1175 71) 95),Z2342,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z484,(R (R Z1469 u31 31) u157 157),Z2486,(R u3 Z3907 3)⟩,⟨(R u71 Z736 71),Z1749,(R Z2722 u181 181),Z4013⟩,⟨Z952,Z2053,Z2887,Z4145⟩⟩,⟨⟨Z247,Z1221,Z2368,(R Z3311 u124 124)⟩,⟨(R Z544 u67 67),Z1512,Z2594,Z3944⟩,⟨Z787,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),Z2771,Z4035⟩,⟨Z1001,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2920 57),Z4167⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2409,Z3546⟩,⟨Z592,(R u95 Z1585 95),Z2653,Z3971⟩,⟨(R u65 Z840 65),Z1867,Z2798,Z4060⟩,⟨Z1051,(R Z2218 u105 105),(R (R u122 Z2998 122) u124 124),Z1051⟩⟩,⟨⟨Z456,Z1421,Z2444,Z3746⟩,⟨(R Z647 u69 69),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2677,Z3992⟩,⟨Z902,(R u101 Z1935 101),Z2841,Z4108⟩,⟨Z1112,(R Z2272 u124 124),(R u57 Z3117 57),Z1112⟩⟩⟩,⟨⟨⟨Z178,Z1197,Z2348,(R u95 Z3257 95)⟩,⟨Z491,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2499 57),(R u3 Z3923 3)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1754,(R (R Z2748 u113 113) u125 125),Z4018⟩,⟨(R Z964 u67 67),Z2057,Z2897,Z4149⟩⟩,⟨⟨Z288,Z1225,Z2372,Z3318⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z1516,Z2626,Z3952⟩,⟨Z794,Z1847,Z2783,Z4043⟩,⟨Z1010,(R u122 Z2155 122),(R u57 Z2924 57),Z1010⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2415,Z3602⟩,⟨Z596,(R u95 Z1590 95),(R u60 Z2658 60),Z3975⟩,⟨Z864,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2802,Z4067⟩,⟨Z1067,(R (R Z2222 u105 105) u123 123),(R u60 (R u57 Z3003 57) 60),Z1067⟩⟩,⟨⟨Z467,Z1426,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩,⟨Z664,(R u95 Z1637 95),Z2685,Z3997⟩,⟨Z906,(R u101 Z1939 101),(R Z2855 u103 103),Z4113⟩,⟨(R Z1124 u94 94),(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z1124 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479626 ok2479626)
