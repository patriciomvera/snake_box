import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2482595 : Store4 := (node (node (node (node (node (lf 1204357) (lf 797232803100295312) (lf 139103322218715) (lf 3424553)) (node (lf 14295474309) (lf 1126002723126591642) (lf 59930430972003) (lf 1245208)) (node (lf 123705863954585) (lf 1153027620231053472) (lf 8389501029) (lf 117659287601196)) (node (lf 162734700625961) (lf 1728595) (lf 17114783927) (lf 138553498501216))) (node (node (lf 110511187370117) (lf 6863008549520194945170) (lf 8265136760400524181660) (lf 3375425)) (node (lf 963857191877664914) (lf 68723839311901) (lf 1612353544764842082) (lf 85772107743256)) (node (lf 15235063971) (lf 954875284611965060) (lf 7449960551) (lf 139650057355316)) (node (lf 129204361732267) (lf 120960574963908) (lf 17114816731) (lf 129204361732267))) (node (node (lf 1302673) (lf 105015642841255) (lf 1008928926708973726) (lf 3375461)) (node (lf 120407060603027) (lf 106115691372703) (lf 7047274597) (lf 94568469331996)) (node (lf 125906229436579) (lf 936859236700815496) (lf 1657384043480219696) (lf 125356808634426)) (node (lf 95119232770189) (lf 5839069209) (lf 2089087) (lf 95119232770189))) (node (node (lf 12013723795) (lf 106115288703129) (lf 1013431976714698912) (lf 3424633)) (node (lf 12819112095) (lf 1441187619047702576) (lf 128108608659625) (lf 102265856147496)) (node (lf 96218610196643) (lf 15906480325) (lf 1859795) (lf 126457259802696)) (node (lf 12819226791) (lf 14967070931) (lf 141304359002305) (lf 12819226791)))) (node (node (node (lf 1122437) (lf 3691421747) (lf 139103053766813) (lf 3391797)) (node (lf 954848893111255172) (lf 35738222026781) (lf 13134568226422339960868) (lf 1474612)) (node (lf 123705863938201) (lf 55531042054213) (lf 68726792429613) (lf 138550008840236)) (node (lf 128104984289445) (lf 14295916691) (lf 25233899624) (lf 139653278580836))) (node (node (lf 110512261177481) (lf 169328347856932) (lf 9298167940976408625308) (lf 3522881)) (node (lf 10805780631) (lf 68723570745373) (lf 128108608413863) (lf 100065759117336)) (node (lf 12013887651) (lf 127008023060679) (lf 140203773452463) (lf 116560447045686)) (node (lf 102816082649251) (lf 1108007568553951430) (lf 2072701) (lf 102816082649251))) (node (node (lf 11879456909) (lf 9076653869361651925158) (lf 6510338129) (lf 3539301)) (node (lf 120409073868947) (lf 105015911309487) (lf 7047274569) (lf 105563585773596)) (node (lf 99517145063557) (lf 1044949476249731208) (lf 1007715) (lf 109964048269376)) (node (lf 792728653582860428) (lf 6510256153) (lf 14093884496544365527102) (lf 792728653582860428))) (node (node (lf 12147957907) (lf 833265998702641304) (lf 1153045214430625952) (lf 3219847)) (node (lf 14966579355) (lf 1441187618913386528) (lf 128108541313192) (lf 117659019165736)) (node (lf 127005338443943) (lf 15906480269) (lf 2023543) (lf 123159530176596)) (node (lf 1450033) (lf 9224371956933029675162) (lf 141304291885248) (lf 1450033)))) (node (node (node (lf 11074117765) (lf 12550840499) (lf 139103322218701) (lf 3359031)) (node (lf 118207768879251) (lf 68723570860085) (lf 1062977070778040484) (lf 1638472)) (node (lf 106113677861009) (lf 125907840344261) (lf 139104127590605) (lf 105565196386356)) (node (lf 8560118009301034123428) (lf 981902380739747986) (lf 8389615707) (lf 8560118009301034123428))) (node (node (lf 900812294115631236) (lf 1499191) (lf 123710025195735) (lf 3162443)) (node (lf 101715631349911) (lf 69823350956091) (lf 9076870068535266394310) (lf 116558433779736)) (node (lf 55528357437477) (lf 1646665) (lf 139654017630382) (lf 126456051843126)) (node (lf 1053937981860438178) (lf 1108007568553853078) (lf 14020088513050138345532) (lf 1053937981860438178))) (node (node (lf 11879587985) (lf 9076653868811560468630) (lf 123710025212113) (lf 3408241)) (node (lf 981886983952621714) (lf 140200551866527) (lf 7047258153) (lf 123155772080156)) (node (lf 125906229502117) (lf 1925339) (lf 13651140118577370775602) (lf 125357211287616)) (node (lf 1062946280693858444) (lf 794697) (lf 140204578693311) (lf 1062946280693858444))) (node (node (lf 14295670931) (lf 94905178124558541550665770) (lf 7181492323) (lf 3441021)) (node (lf 8191210140627843104918) (lf 141300197744817) (lf 15906726059) (lf 138549740404776)) (node (lf 127005875364007) (lf 1513262256791060552) (lf 974903) (lf 139652204838996)) (node (lf 4362477609) (lf 68725718605853) (lf 3285391) (lf 4362477609)))) (node (node (node (lf 13221798021) (lf 12282388643) (lf 121510330736797) (lf 3359035)) (node (lf 100615985488019) (lf 35738221977629) (lf 1892455) (lf 1867876)) (node (lf 8265006124671624773776) (lf 125907571875973) (lf 1135037413930598604) (lf 123157382692916)) (node (lf 8560118009301034107016) (lf 1531274456545771588) (lf 16980599019) (lf 8560118009301034107016))) (node (node (lf 112711552966797) (lf 170432221601842) (lf 123710025162911) (lf 3342667)) (node (lf 87421711769747) (lf 106115691405487) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 99517145063587) (lf 114912455614601) (lf 7315726385) (lf 109963645616186)) (node (lf 33538393350181) (lf 6510272585) (lf 140754468946156) (lf 33538393350181))) (node (node (lf 1237139) (lf 106115288719529) (lf 141302345474257) (lf 3359091)) (node (lf 121506572230797) (lf 9371810785588751483038) (lf 860201) (lf 139648446742556)) (node (lf 8412526040113757855906) (lf 14027432133) (lf 2023603) (lf 116561655005256)) (node (lf 16040468655) (lf 14967087323) (lf 9445881521099197104318) (lf 16040468655))) (node (node (lf 12147957893) (lf 855786745484361882) (lf 15772475619) (lf 3383707)) (node (lf 53330676293657) (lf 141300197630113) (lf 1941613) (lf 102266124582956)) (node (lf 1035927981531652258) (lf 123709085524113) (lf 7986798647) (lf 138552827412566)) (node (lf 106114751766697) (lf 68725718556749) (lf 3383707) (lf 106114751766697))))) (node (node (node (node (lf 1335429) (lf 864788446912544912) (lf 123709890977949) (lf 3457321)) (node (lf 14295670941) (lf 9224227823600260169882) (lf 13134568226422340206660) (lf 1277980)) (node (lf 123708011454623) (lf 9445602264933327044768) (lf 7315693613) (lf 123156845821996)) (node (lf 1333122667527872548) (lf 5839167571) (lf 16577781975) (lf 139653010145376))) (node (node (lf 110512261111941) (lf 1482805) (lf 9298167940976811344028) (lf 3408193)) (node (lf 963870386419851410) (lf 33538661785629) (lf 1612353545167503463) (lf 92369177608216)) (node (lf 11476983971) (lf 1026932878649892996) (lf 8523735147) (lf 102266795671606)) (node (lf 102815948431523) (lf 1761367) (lf 17114816699) (lf 102815948431523))) (node (node (lf 1433745) (lf 100617327796375) (lf 1144037465621479582) (lf 3391845)) (node (lf 120409073885339) (lf 140200686117047) (lf 57731273498665) (lf 98966515908636)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 1007735) (lf 126456320278586)) (node (lf 130303739125901) (lf 712729) (lf 14093884496544902529118) (lf 130303739125901))) (node (node (lf 12013756563) (lf 101716973658265) (lf 1153045214564941984) (lf 3449251)) (node (lf 14966595743) (lf 1441187619047702560) (lf 128108608430249) (lf 105564391079976)) (node (lf 100616656707747) (lf 13758931085) (lf 1859763) (lf 138551887888456)) (node (lf 16040452263) (lf 14967070875) (lf 141304358772929) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 3959857203) (lf 123709890928845) (lf 3424565)) (node (lf 954862087250788484) (lf 68723839311931) (lf 125909316706469) (lf 1490998)) (node (lf 106113677893777) (lf 55531042086981) (lf 139104127639781) (lf 139649520484396)) (node (lf 128105521160357) (lf 14698602707) (lf 2056315) (lf 138553901154406))) (node (node (lf 110512261243017) (lf 1387141674136125476) (lf 1826911) (lf 3547567)) (node (lf 10268893321) (lf 95507501207548606221221916) (lf 131407143526567) (lf 102264782405656)) (node (lf 8338730055520019054755) (lf 14362935495) (lf 139654017663206) (lf 117659958689846)) (node (lf 129205167055019) (lf 999917328870719638) (lf 1711436586065690716) (lf 129205167055019))) (node (node (lf 10805715081) (lf 9076653869361651925142) (lf 53332689952801) (lf 3359079)) (node (lf 837756402579759250) (lf 105015911309471) (lf 7047274537) (lf 109961632350236)) (node (lf 125906229469349) (lf 181426532859980) (lf 1007667) (lf 116561118134336)) (node (lf 1062946280693907620) (lf 696393) (lf 14093884494345342271550) (lf 1062946280693907620))) (node (node (lf 14295441555) (lf 864792845495894168) (lf 1859683) (lf 3375485)) (node (lf 12819095703) (lf 106115691389105) (lf 128108407095464) (lf 123156577386536)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 1040503) (lf 125358553464916)) (node (lf 35737416605737) (lf 1810525) (lf 141304291655872) (lf 35737416605737)))) (node (node (node (lf 13221601413) (lf 12148170915) (lf 123709890863261) (lf 3408183)) (node (lf 100615985504407) (lf 68723570860077) (lf 1044961022799544484) (lf 1736788)) (node (lf 123705863905425) (lf 112713432342661) (lf 139104127590573) (lf 109963242962996)) (node (lf 8560081976655523119240) (lf 1744981) (lf 8389615675) (lf 8560081976655523119240))) (node (node (lf 95117487743109) (lf 170428463505458) (lf 140202833862875) (lf 3195211)) (node (lf 12416393353) (lf 69823350956087) (lf 9076870068535266394278) (lf 117657945423896)) (node (lf 55528894308389) (lf 114912455614661) (lf 7449976937) (lf 138550679928886)) (node (lf 1053944579064430763) (lf 6510272597) (lf 1711436585126035516) (lf 1053944579064430763))) (node (node (lf 14027071633) (lf 106115288719541) (lf 141302345490653) (lf 3441009)) (node (lf 1286173) (lf 140200551833775) (lf 7047258153) (lf 125354795368476)) (node (lf 125905692565637) (lf 15705260236) (lf 2056439) (lf 126456722931776)) (node (lf 11879702699) (lf 794649) (lf 9445881521099734106334) (lf 11879702699))) (node (node (lf 10537345157) (lf 94905178124558541550665754) (lf 15504023779) (lf 3473789)) (node (lf 1318945) (lf 141300197744801) (lf 16846282987) (lf 139649252048936)) (node (lf 819750800968704162) (lf 123709085556937) (lf 8523800679) (lf 123159664394326)) (node (lf 97318524526761) (lf 68725987057749) (lf 3449251) (lf 97318524526761)))) (node (node (node (lf 92918464454789) (lf 12282388627) (lf 139103053717661) (lf 3277117)) (node (lf 118209782145171) (lf 68723839311925) (lf 61029942616163) (lf 1884262)) (node (lf 11208532131) (lf 125908377247941) (lf 1067481769849749676) (lf 125356405981236)) (node (lf 1400875) (lf 121510330785989) (lf 16980599003) (lf 1400875))) (node (node (lf 918820095555379332) (lf 170432221659191) (lf 140202833862815) (lf 3244369)) (node (lf 102815008792731) (lf 106115691405471) (lf 9076870067985174806694) (lf 138548666662936)) (node (lf 125905424130211) (lf 128106595147913) (lf 1657385143260479568) (lf 116560715481146)) (node (lf 59927477723173) (lf 794711) (lf 140754468946140) (lf 59927477723173))) (node (node (lf 1269907) (lf 106115288719513) (lf 123709890896033) (lf 3252619)) (node (lf 990879889489084556) (lf 9371810785588483047582) (lf 7047028777) (lf 94569274638376)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 2056419) (lf 117661166649416)) (node (lf 11745452199) (lf 14832853203) (lf 9445881518900173848766) (lf 11745452199))) (node (node (lf 14295441541) (lf 1126004372998078634) (lf 15504007331) (lf 3408255)) (node (lf 106113677910173) (lf 869299194036617376) (lf 7315742821) (lf 105564659515436)) (node (lf 1384489) (lf 123159329734856) (lf 7986667575) (lf 139652339056726)) (node (lf 97318390276241) (lf 68725718556701) (lf 3522841) (lf 97318390276241))))) (node (node (node (node (lf 1335443) (lf 864788446912512144) (lf 139103053766869) (lf 3522857)) (node (lf 14295670917) (lf 35738222026805) (lf 13134568226422340206628) (lf 1376296)) (node (lf 88521223381137) (lf 1153027619828400288) (lf 8389501005) (lf 125355869110316)) (node (lf 92919941079177) (lf 14430150867) (lf 16577781943) (lf 126459138850916))) (node (node (lf 92919001391241) (lf 1387141674136125476) (lf 9298167940976811278492) (lf 3440961)) (node (lf 1253401) (lf 68723570810925) (lf 131407277777095) (lf 94568200896536)) (node (lf 12013854883) (lf 1026937276696404100) (lf 8523735143) (lf 105565330604086)) (node (lf 129204227498147) (lf 122609976631495) (lf 16846250171) (lf 129204227498147))) (node (node (lf 1433759) (lf 105015642742935) (lf 1144036915530088606) (lf 3424613)) (node (lf 102815008776339) (lf 140200686117039) (lf 860263) (lf 100066027552796)) (node (lf 95119098552453) (lf 1044945627757707400) (lf 974947) (lf 138550948364346)) (node (lf 130304007577765) (lf 6510256201) (lf 14093884496544902529086) (lf 130304007577765))) (node (node (lf 14161240211) (lf 106115288604825) (lf 9445746397716005126304) (lf 3473785)) (node (lf 10671579287) (lf 11806208975238779502624) (lf 128108474212521) (lf 109962437656616)) (node (lf 127004935774371) (lf 15906611405) (lf 1728691) (lf 139651399532616)) (node (lf 16040583343) (lf 14698569883) (lf 141304224555201) (lf 16040583343)))) (node (node (node (lf 13221568645) (lf 3959873587) (lf 139103322218709) (lf 3473717)) (node (lf 954862087519223940) (lf 33539064504365) (lf 130307766132933) (lf 1523770)) (node (lf 123705863938193) (lf 1459212463857270853) (lf 130307900350637) (lf 100067638165556)) (node (lf 128104447385737) (lf 14430134419) (lf 8523849851) (lf 139653412798566))) (node (node (lf 756688309946753156) (lf 169328817643556) (lf 69825498701911) (lf 3178821)) (node (lf 12416393367) (lf 1564735) (lf 127008828350631) (lf 105563317338136)) (node (lf 1351717) (lf 15436677319) (lf 131407344877742) (lf 123157516910646)) (node (lf 129205167022243) (lf 1108007568553951382) (lf 1711436586065690684) (lf 129205167022243))) (node (node (lf 11879456905) (lf 9076626847213796245654) (lf 6510321745) (lf 3424615)) (node (lf 981871590655615122) (lf 140200551866551) (lf 860261) (lf 116558702215196)) (node (lf 125905424130181) (lf 1794253) (lf 811059) (lf 117660629778496)) (node (lf 1062946280693907596) (lf 5704851481) (lf 141304358887615) (lf 1062946280693907596))) (node (node (lf 12147990675) (lf 864792845361676440) (lf 6913040483) (lf 3391869)) (node (lf 14966579351) (lf 106115691389089) (lf 16040960235) (lf 125355600674856)) (node (lf 100617059360931) (lf 1712209) (lf 974951) (lf 126458065109076)) (node (lf 3288703017) (lf 68725987057755) (lf 141304157438144) (lf 3288703017)))) (node (node (node (lf 1351813) (lf 12148170899) (lf 139103322218653) (lf 3424567)) (node (lf 118208171548823) (lf 68723570860061) (lf 1062975421309026468) (lf 1753174)) (node (lf 123708011454617) (lf 125908377215173) (lf 130307497500845) (lf 116560312827956)) (node (lf 8560118005452542083208) (lf 6241820755) (lf 8523833403) (lf 8560118005452542083208))) (node (node (lf 95118293082253) (lf 1396180759832092722) (lf 123710025195679) (lf 3244363)) (node (lf 828750302635278472) (lf 69823216705591) (lf 8781695141208057757862) (lf 123155503644696)) (node (lf 55528894341157) (lf 128106595147973) (lf 7449976881) (lf 139650191573046)) (node (lf 1053944579064422562) (lf 712789) (lf 141304224653533) (lf 1053944579064422562))) (node (node (lf 14027202705) (lf 101717107974313) (lf 123710025212065) (lf 3457393)) (node (lf 10805813403) (lf 140200551833759) (lf 57731139051561) (lf 126454307012636)) (node (lf 125906229436549) (lf 5436448837) (lf 2023651) (lf 138551351017536)) (node (lf 11879702695) (lf 598041) (lf 9445881521099734106302) (lf 11879702695))) (node (node (lf 12147990681) (lf 105015911211163) (lf 15772459235) (lf 3539325)) (node (lf 35736342732825) (lf 141300197695665) (lf 16040943787) (lf 98967589650476)) (node (lf 1035923583082487970) (lf 114912724066449) (lf 8523800663) (lf 125358687682646)) (node (lf 106114751783085) (lf 68725987057741) (lf 3482023) (lf 106114751783085)))) (node (node (node (lf 110510650499205) (lf 12550824099) (lf 139103053652125) (lf 3326269)) (node (lf 118209782210711) (lf 35738221912093) (lf 13208400242012188368994) (lf 2064508)) (node (lf 11476967587) (lf 125907840311429) (lf 1135037413930401964) (lf 126455917625396)) (node (lf 96218878664867) (lf 14832804051) (lf 16980598971) (lf 96218878664867))) (node (node (lf 918828891648401540) (lf 105015777091735) (lf 140202699612375) (lf 3424597)) (node (lf 120407194837147) (lf 140200686117051) (lf 1908841) (lf 139648178307096)) (node (lf 99517413499043) (lf 128107132035269) (lf 1657385143260479536) (lf 117660227125306)) (node (lf 97318390292645) (lf 6510272537) (lf 139105000063196) (lf 97318390292645))) (node (node (lf 1728659) (lf 101717107875993) (lf 141302345474209) (lf 3375481)) (node (lf 10805829787) (lf 9371806279240076607646) (lf 7047028777) (lf 98967321215016)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 2056403) (lf 123158724870216)) (node (lf 12819226795) (lf 16846135515) (lf 9408965512754617893054) (lf 12819226795))) (node (node (lf 14295670937) (lf 1126004372998078618) (lf 15772442787) (lf 3441023)) (node (lf 123705863954589) (lf 1153027620231119024) (lf 8389501035) (lf 109962706092076)) (node (lf 1333122667527872548) (lf 114912656949392) (lf 17114783975) (lf 125359358771296)) (node (lf 106114751766673) (lf 68725718491165) (lf 3375401) (lf 106114751766673))))) (node (node (node (node (lf 10872832132) (lf 1466419) (lf 121510733455517) (lf 3375413)) (node (lf 810733705035399300) (lf 35738222026797) (lf 13134550210374361710628) (lf 1409068)) (node (lf 106113677893785) (lf 1613893) (lf 8389500973) (lf 126455380754476)) (node (lf 128104447402149) (lf 14698586323) (lf 16577650871) (lf 138553766936676))) (node (node (lf 110511187435657) (lf 169328817643570) (lf 9298154428528259072156) (lf 3473729)) (node (lf 18790744089) (lf 68723570810909) (lf 131407277777063) (lf 98966247473176)) (node (lf 15235080355) (lf 1026937276964839556) (lf 140203773485287) (lf 109963377180726)) (node (lf 129205167038635) (lf 122609976533143) (lf 16846119099) (lf 129205167038635))) (node (node (lf 11678236816) (lf 7010591510958326464662) (lf 1843297) (lf 3457381)) (node (lf 120409073901723) (lf 140200686117023) (lf 7047274537) (lf 102265050841116)) (node (lf 125905692598437) (lf 1044949476249747592) (lf 974899) (lf 139650460008506)) (node (lf 130303739076749) (lf 794709) (lf 14093884496544902398014) (lf 130303739076749))) (node (node (lf 10537345171) (lf 864792845495992472) (lf 1153045214564843680) (lf 3539321)) (node (lf 12819095707) (lf 1441187619047604256) (lf 128108541542568) (lf 116559507521576)) (node (lf 100617059377319) (lf 14832738445) (lf 1126035161941164210) (lf 117661971955796)) (node (lf 8781505959783715651750) (lf 16846119067) (lf 141304291885280) (lf 8781505959783715651750)))) (node (node (node (lf 1155205) (lf 12282405043) (lf 123709890928797) (lf 3522869)) (node (lf 100615582834835) (lf 33539064504349) (lf 1062977070778040516) (lf 1572928)) (node (lf 123708011454621) (lf 117111747322053) (lf 139104127639725) (lf 102266661453876)) (node (lf 6789194545579406164104) (lf 14698569875) (lf 8389615723) (lf 139654889193596))) (node (node (lf 900803498022609028) (lf 101167217918116) (lf 1576312652513886294) (lf 3227973)) (node (lf 88520954929289) (lf 35738356244535) (lf 131407143297191) (lf 109961363914776)) (node (lf 29140078370853) (lf 15436792007) (lf 139654017663150) (lf 125356540198966)) (node (lf 837765199746654370) (lf 1108003719927611542) (lf 1711436586065559612) (lf 837765199746654370))) (node (node (lf 14026940553) (lf 9076653869361651826838) (lf 53332555735073) (lf 3375473)) (node (lf 981886983818403986) (lf 140200551866543) (lf 7047258185) (lf 117658213859356)) (node (lf 99517413499013) (lf 1925325) (lf 679987) (lf 123158187999296)) (node (lf 1062944631225090188) (lf 696345) (lf 141304358756543) (lf 1062944631225090188))) (node (node (lf 14295474323) (lf 1531963) (lf 7181475939) (lf 3416479)) (node (lf 14966841503) (lf 141300197744825) (lf 15906726115) (lf 126455112319016)) (node (lf 127005875298467) (lf 6510223433) (lf 974935) (lf 138552693194836)) (node (lf 4362477613) (lf 68725718605909) (lf 3187075) (lf 4362477613)))) (node (node (node (lf 1613957) (lf 12550856883) (lf 139103053717709) (lf 3522871)) (node (lf 118209782161559) (lf 35738221977645) (lf 1062977070777794724) (lf 1835104)) (node (lf 123708011454609) (lf 117111478853765) (lf 139104127393965) (lf 117659824472116)) (node (lf 8560118009301034123400) (lf 6241820741) (lf 17114833147) (lf 8560118009301034123400))) (node (node (lf 95118293049477) (lf 1396180759832092722) (lf 140202833862871) (lf 3260747)) (node (lf 1269787) (lf 106115691405495) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 95119098552483) (lf 128107132035271) (lf 7449944113) (lf 105565599039546)) (node (lf 1417261) (lf 5839167513) (lf 1153060609606910172) (lf 1417261))) (node (node (lf 7674638256168252833928) (lf 101717107974297) (lf 141302345490641) (lf 3482023)) (node (lf 14832345243) (lf 7084410014100092207262) (lf 860233) (lf 138548935098396)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 2023635) (lf 139650862661696)) (node (lf 12819243183) (lf 6376104027) (lf 9445881521099733975230) (lf 12819243183))) (node (node (lf 14295474329) (lf 138001528610971) (lf 15369789603) (lf 3359103)) (node (lf 53330676293661) (lf 141300197695649) (lf 9224444023324234498218) (lf 100067101294636)) (node (lf 1035927981531660455) (lf 123709085556881) (lf 8523800631) (lf 126458199326806)) (node (lf 106114751783081) (lf 68725987057693) (lf 3547567) (lf 106114751783081)))) (node (node (node (lf 92919001325701) (lf 12550824083) (lf 9298167940976811344076) (lf 3350935)) (node (lf 819742003801809042) (lf 68723839311917) (lf 13208400242012188368994) (lf 2080894)) (node (lf 12013838499) (lf 125908377182341) (lf 1957999) (lf 138550545711156)) (node (lf 102816082665643) (lf 14832804037) (lf 17114816747) (lf 102816082665643))) (node (node (lf 918828892453707908) (lf 101717107859607) (lf 140202699612319) (lf 3211615)) (node (lf 102814874558611) (lf 106115691372719) (lf 7047274597) (lf 92369446043676)) (node (lf 125905692565667) (lf 1044949476249747652) (lf 1657385142991847472) (lf 123157785346106)) (node (lf 97318390292621) (lf 712777) (lf 140754468831452) (lf 97318390292621))) (node (node (lf 10403111059) (lf 106115288703145) (lf 1153045214564942032) (lf 3408249)) (node (lf 10805829783) (lf 1581121) (lf 128108608659657) (lf 100066832859176)) (node (lf 8412526040113757855876) (lf 14832738501) (lf 2056371) (lf 125357748158536)) (node (lf 16040452267) (lf 14832853147) (lf 141304359002337) (lf 16040452267))) (node (node (lf 12147990661) (lf 1126004372998013082) (lf 1876069) (lf 3539327)) (node (lf 106113677910169) (lf 1153027620231119008) (lf 68726792478821) (lf 116559775957036)) (node (lf 162734700568612) (lf 123159329734800) (lf 17114783959) (lf 126458870415456)) (node (lf 106114751733905) (lf 123709890978005) (lf 3408169) (lf 106114751733905))))))
set_option maxRecDepth 524288 in
private def p2482595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124a4acc80d08c922864a488a1119b1b444ac88cd12c21b3a4b2c43112c70e2c1d449618b060ca425e84cd09b21b4c35f8473096e05940b489610d9a0f3c350802b068e0d141bc8319008e001c21c838d075125861c2882b062a0e84228833e919b256425e83c3076a1a8436684cd09b21b4c35f8473062a23340a6849292bf024c023495d85660b824adc3870741256626286d492af04ec2484955846e1fac335495388ea123a450c94907a21b2c1e383d307761b3435086cf11421b5426584c10d7e1b4c4a8c07b119922861c284bd0652160c4678091062e001c23d84b702ca046c35f88a109a61b4a18bc021062e0d124a6c7d7129d25264a689490da125364a68588929f0c3c1d0494d92961b642b4856d0ade15c436a86cf0d8a10dc4a686a1012e0eb41d8838506521b341e586ca929b0f541e786cb0d9a0ca4415494b8ad61622318c05103b2011a2f7c5ef0c620d2a4a4c94907a61a824a4c5890ad215b42b78571078e0f4436a86cf0d8a1b343658385128f025c19483ae928b082c1428224928711b42424941865e138c195493f8b1a16b249ec20b052208ae115893b900616b249cc6630ce124de276852f03ca077c13d45cb8652233c2b084b68b93172c2a185c8926b151c2a585c6926715242a58931890e1f7c112492f820e04243a7492d83f22442495c577056a08da494c54b0b5d249e21c8046924b246c02380bb059609f248dc19f1235244e0cf8912924707dc17d81e1032d248618a848e923f149429d48678bc2219a48ec1a304f118ce319834a92370b2413d49198b02092a48bc2cf05a2011a48ac4370afe175a41fc219107d2426478890904fa244e05d8046922304dc0c7490f83460a02486c0c306a5242e2ce85a30f1d22be15c88ae885b10b42e348ef81ba09f414080e111dd07ce0f980469213019c003821d035209ea483c37308d124162cc859b06a5233627288cc92070a5c14286f892030b14163804691ff065c08d819891fb0adc12548fb82c6093247cc167008d23de14d86ba91eb068c0e548f3852e0a6c38448f1843e087400348ef83ba011a476c13b0329239e2b888e691d71eec2c448e988e6123a473c5890f7622e2472c5130921238e2b6856f0dde0ca437448e1827a08ba46fc58105aa092a46ec36106be16da46dc16b032923662cb85b691af15f42eb48d5868a0d1c188837e91a7191c2c488d18bea1992467c3290b060eba466c8a1027621f2465c4c5119318a417448c78b2616ba462c4af0bb9230e12588c18aa609f245fc6570ce522f618a84929177058c10c824c9173082411448b788da130424348b5858616042ea48b3845222c63ef8486915f0aec02348ad82ce229645282bf1157156412748a983ae229e0708046914b0afc12348a38bea18323e0c7c10c85228618a888f0925227e0fb8046913b194444dc66f0c85226609d800682bb06640cb811b02b9225e09c822e912b0af413e4893842608ba448c347068a0d64193488f88ee21f2446c329068d222e2bf83ac900f13342c487e505cd18a631488070b11222619484b6910f144c2dc48858f72188a441c26304ca1c42440c4c10b1121fe262858890fb01ac00346458cc6191243dc5df0e9d21e608a80b490ef1b8c08a86ea90eb098413186e290e71394131814b032920d6285883685cb20d417245fd8fd617f2438c0e9019921be15a85c690db092412680eb014121ae28787d690d3106c2dd48678b2e16e2432c7f905d1218e1c283ae90c31fdc328485f90b6193a42ec071000d20d641a86768c9b198c32646178bee185a42dc6790ced2166331867c90af16742b34855856608da429c6630cc1214623984e10965213e10a884d8426001a425c0e500be027a424c0f505d1211e0a08155000d21160388843810a001a420c42b0b8520fe10d8006907b0e141d6483b883616f241cc67d0c2b198c30a48378a220d4a41ac6790c4120ce209840306a520c61e1875a905f089c416c5f70c1d20ae1c283a890530e840358017000d209624988250921209e1fd85ae904b0d8419048238226011a410c4cb0ec117e62fc864b0945207e2bc849f0a9a08e240ec3eb0b55206e01a81d0903303fc0888046902f04bc1124815854a204e09a82249023048c0bc480f8a92127a406c103022e011a405c46d093d20261048234900f17dc333480582660892401c7cb0ce1200610582268fff07440e6811d03691ff620583528ff70b8c3fcc6230fef19bc33647f58fd619723f9c38f0acd1fc624f86410fdf19e432547ed8c421fae33c86108fd3001c0ba805904991f9e17187e58cc21f8e33186248fc312143efc60d0fbb195c32347db8412089a3ecc5f70c511f5e20287d5882e0d4a3e9c40108220d4a3e8c04100860b5a3e7c40d0b6d1efe32e85f90f7d1f361a884268f9717cc30547c98b2616b23e3c5ad0f8b16243e1c66d0f8319bc32f47bf8c2208da3dec40106a51eee32f87b98cde18223dbc27503991ed62cf85a106a51ece08680fd008d1ec608783008f5f04e40a4c149000d1eb603480068f57102420e83528f4f1e9c3d4c3bb07a21d6a3d3c773077e1d723d2c3bb07a61aca3d1c76707761da23d0c4c50e611e7e262877e8f3b0eec1e8875b0ece1e6e18a83a08f33133426287848f2f1334397479583de0b823c9c22f0f2301a403c8139000d) (q (ReplayFast.packedGroup 6 0x263c35b4977878e1a5a4b9c56b135500861e7868100421a3a43bc35f06b60cfa420c583065211cc25883b108b7147c420402188b60e4c01083b507d60a9428385b30cda19bc32f81150cea18ac30782230ef615ac50e86e90056099405a805910ee023400b89ff08b20de444fc2ff060a03ac44f48778056045413280b500b20a94209840301ae01cc1a980071146089c39e82070b4a06b4140402187d60a9428385b30cea18ac30780210fb609940158879012e1a2a40ac4e306520d141d4830707020e6222ec2c1057e011a010c11507d60a9428385b30cea18ac307845d12ee161c12d8097016a008441f88a3045a092c09782b70dc111761f582a51469116e1e783eb102a111c22d845d147a25dc4b986a310ee0f2c1da86e50dd2290e2f1857f086e119c1ad83790f6a28da4bbc2a512ee1b7a520c3b50e5517ce2f98224947f15c4398482190661afa264c82109ba1324377482190421b9251ec45d08b61b8c4b987248bb71824337865f1439117622d8815054a0fac22e85db0dc625de28384d90b6619b433a866f0c56197c30785890a8e205a2edc5e3022a096c16182fe88bb160422d8815079e0a941f586ad0d46178c16185db0bae162c2d186ab1432265222dc815079e116c2c0845d12ee1ab41618259147a175c2af824902ce203417f4a3d88aa10ec1818a2383fe227a4bbc25d144604541618977060607dc51e8451145d28f62c085d90bae157c279824902d614b251cc2d305aa011a515c37908cd288e12e858107960ed43a4874d005610dc04b80b5075a044c2b288a688bb178c22e86ad04ba0f2c1da87490e9a00ac446c0970169116e40a83cf07d6116c2f18459111a1ab2502c041004a281222dca2b06b62054228845b079e0f2c1da8a3914461d343ad826506f2240417f4a23854a0fac5118a350e49288e22d8265144628ee0ff8304944709941ad845b14460df40fb802b10f202540234a398d5a1abc35987b506f215fc51bc9010bad28ae1e782a507d628ac3548a358a0e08242d98a33905e19d2515c81507d6223408a8a2b03fe07dc5174a318a4e0d4a46bc8d70a5928be233843b008d223615287250a0e15c42d9866d0cde197c2c483cb076a12f426287490e9a1d4c015888c945b1f0c4f34a2b822a28a61328304944f009402b45db886e0ed435945d98bb6154c2ec4a2587961aba511c26512020c0a510c3cb0e911f361a787cc902b0f1c40a49b78ce226da50fc545090920561e7874f102a1ad250ec4d90b1125ce104812f13aa181c33c86110ae208e2214c3b50ee5108e214834d084523560118972902b0fac15285070b6619d4315860f0cda19bc32f83930b520f2c1da875d0ee620542c484bd0f3e136426683290dd61df4132802b068e23541ad81ff13c610a240ac2a50a8e15c42b68817102a1cb43bf86eb0efa05ac4c74a1b844e286630589390b5d285e1838348942b19e430882389427161c2b34a1189ea06c2507c13703460722506c1a30255282e0148196941319c42d5465b8b1a171a317c65b0c5d281e1568234940b02d402c80a2940705ac015819694031984331865293ff0d044a0834893fb15f423d8566915b096445649fb875e0ec41c5844293f3164c4fbc3f70b5d18e614d8756869718e41a549f58fda0b8a4f9c13313e313440c149b789f216ca4c1c46d0986260c4db848493df082c142822693db155c1d049eb880a0fa2453c24d0496078445349e98582011a4f3c291118d27962a9824893c700ac47f89e180e6277e033800693bb152c2a685b113b7191c24249d980560d124ebc32912ca12c423c835293ab08244be49d3826622e2451c2911001180e451860293a316b443085408af7058c43642378af608da15dc2bb017609e24e7c10b115d27360fe81f5008d22fe2d58647917e191a4e5c5010b5917ee03888468bef17dc2fd49c98aba11a41ac83a0938f165c34f49c581d2034230ac6250c2a2632468c8d10c0517d62fa8602938705ac12447e98abe154c00280590fd209340f0824a8c0318040c149c18296097c11747e386c612522fec5fd030118063f18600937f026c12649bb851226ea4dec5710e6918d631a834a937703d417149b9891226de44d85fe936b11b424149b3812e0eba4d8c309099e12224d7c097049526b61568248935715b43c649a98ab6139424849a7812e097412549a589c21242057c0af031d268e0478006929b24142cc855d129926860b18248933f0c6c24a4637850e0b822f8c34b0be218da4cec03903a106d60ed81230369266e2ad84750fa616da4ccc319092517ce305860d0be617d433886470b6215242424995851a26524cbc1a7039d2656105881692af11cc2708956864325840a6800d832a12442498361001a0c8244cc14d1131208e0808822932702d4004883e9323025c126498f88e6160c19484df096d26362bc823493171eec11349898ff20b824c3c5850b0e1db41da8776930b12142a485ac9307130c0be4981914225fe3dd822482bf085c15b827c82b30564001815e92fb0a94112497b86ca13c41a9497980b60f7c0664977822207fc132830292eb08441174973829a06524b8c0e312df0144023496d82a604fc00349678aba259a4b5c31b074125a6239831509be124a4b3c3a10b32166c4a4c31b06a522864a488a109ae1b2a4b0c14d063e) (ReplayFast.packedGroup 6 0x1a3c13f81fd03ea16a4023845d01f629c412d89e30bce0bfa4f1c5810126092c039883e925f05bc003427f81b21a3c1e3842914e209fc04b892f04b60bec05a802708b92556194875281b3008406c8686921304942b348cd841220462b88a148c230a9c14886c687630f2c39c40d98762036430847b184121ec2308c3cb079e1aba1d8c0d90762126e1e58726876320441d880d907d60f2c24d8a830e71126e1e583b50eb608241f5849b0d9620842c5858d0c221d9224dc49b03ea07f4466449b879620cc2d281a7093621e40e4850d025a1d7c46bc4cd11cd233602388af14dd21e641981a70b4a126c0e6481181b228821d8c0d904fd0bae0a2800684ff0f2c1e3875c81b30084347827f05d60ec406c83cf0d490ec61f585470a8615c41d88821021e1b1206cc3eb01b22a0c1e786a904121aac3d8c3b5079e1acc35082a7104229942c586118bc60af448a40d981b2104e1e786a881b3088c06c81f904d20fac0fc81fd0412043c209864b10f20bfc2f183cf0d5618444f3464b83fa07d402388af017609e40d3883281b3043c20983eb04460364134830505f6178c32588790086010416e464b87d622bc01a83cf0d7a1a8c2c68833143a069c33081cd0cc613e450440d9821e100c20983eb072616a432580d910f21ec42f183b5079e1af435986ab0b1a279c15a881090f30ab448083b5079e1af435986ab0b1a279c408c66b0cda19e433786770cbe17142c4851f0a4a12f44aa86b881b3100c087864b115e20cc0d385a504f209ec06c88f1028a0722325c3790052298a175c6870b520e4c52682eb0763299c52189bc85d716a41c98a4d07d60ec40fc82eb0f9a2a0c3258811076a29f453d464b876207f417589e30b520e4c3e683eb149a07e40fa88790c9629e243cc5e30b4628bc22888d70bb1192e10483b514ba163441080470d9e111c21c864a90430a9c50d464b91422334367865d012a19e41d5864b12110bae1f585a9072629341d881f903fa07d40f480d305d621e440883b514e6178c517836d08a21764410866f0cda279c53e48218a3e194432f853f143a131441085270ddd29ce1da820907d618444f386e10e7a1d1c50e84d9008e025421c865d075619e4194864b09461d0a43cc3b103f207d40fe82eb14e50ce604a843907550bae2d48393149a0fac15682f105d622bc023881101de03ac233887906721e7c1d58589076a1efe26c86e88f3f08243df43b18f3e0ec453a4a8393ce2a0633a8a7f8c56183c4514a7d94861cf253dc2090c22275a53ac5a9072629341f582fb060209942f18a7514f31b1439a86df054e163450e8a778f8616ba53ac20914ba29d433686750cde18ac32f860f11420a9c1134a758b1a08241f585af054e28544504a5d8db21bcc1538a2d93162872484c3290daa128e29284a287630ec42d48393149a1e7c17d82650f62178c1f5890910231c8c40886de921309941f5820912121846335866d0cf219bc308865f143a1b8449586f2921308244f386e1142a28721d8c5a907262934201879f0f621164516890887570eac2ab83b0921320cc2d28073121128b60138a628f3f16a41c982230c5a1e7c4f1c5a907261f3448088af13ae19b433a866f0c56197c30788a1054e089c45182090e45275e1f589e714ba1d1c15389398b1a16ba3cfc413076a088c2d483930c5a0ab41f5879f12721cac39189010b26279c39a866b0cda19e433786770cbe17142c4851f097a1e844aac58313ad24e615683eb0412255410482ad13ce24043a3858d0b5614043a089390dc21efc50e493984ca13944f1491d8b060ca41d8479f844616a4457862d949a0de4013805714c600d401983d908ce0bbc43c8059011909fe13f8a708bdf17bc316427f80421a1c347827f0f3e24740fc81f5127215c45164a7394de011a49cc5a90726108c1f583c70dd6011c50e8a6f0cc224e439f4a6f817609e451ac1a313c124765168571123928b61e3872c923b16a41c9868f04fe293448e82fb04ca0fac1e386eb0e7e20465168a1c8f3f09fc2d48393084629340fe8027006a015c18082fb06b6179c20f83db07b202b4445842884ff0ab413f85a907260fac4578901137a20442c483c7085212f451a879e902326f41568a6e84ff16a41c98423149a010c0fe8027006a015c1ad841f07b60f640338073000e09fc40885690ae215b45338a590e6120461e384290e5a1bac1048a1d09b219744738679025a04cc30881c90efa2634091898f0efd09fe132813711fe24b40e484e3102109e613f855f04f126f62b589bc94e30f1c1e786b494df197433086790cc6184433889e710121c8a48ec42300ce035c039800711e22472536c209131910a61e38428927324e44f34a6b92260732534c3dd07be09f2533c56f0ae21caa532c3cf0d7a1aa42c682091435298e02b8367006a109a530c8f10acd297e15e830094bb20cc3634a5b81a6109a50aca150cb9296619483a894af180c0be4a558b4a0d4a24dc03701b223c4140438381220eb21c0c5c70b8a10ac24d855107020e0c3a680970759294e1258249012623e2528c167049128662c68a18949f13b41a94a4d820e04542114a4b802a0232010c021148d292626284d70ec1291e1e58690948b20fc1264a3d855a147c2e24021804225da51ac583065221dc20f89ff87b60f641d449ab82d6))) (q (q (ReplayFast.packedGroup 6 0xa9c1fd86bd09b216342b58a770b11068600780b70d1e0f3c53886a10d520fec3d8419b8b060ca4258400f8d1e003c12d82b705f5003e05b819b001e16341e583b503421b143958727054e0fec05c85af0a9e19b4338866f0cc6197c31e8589143a0e6425e87a10dbe0c1c0d2c32913b106862c6820901721a0a0cdc5470a8615c436280b987f62082007c68f016e0e4c2d4822307960f1c1da800f0172297c2f186d10e5a1bac1538209145902e639a820914b9003e13282fb017222bc15e80250eca1dec05a8379012202340078056816f02dc0bfc3cf0d01033e00d818e81730c1417d82bd0bcd02de34780210b5202dc12d82fb055a0b0c15b82bf0582117401a80db00ce01cc068834d06a20f9c1f287ff000e20fc27c851912da11dc0e48123017202f44b982750dc21d1c3a18a1d0b1a1494060c66110b2171205ec5850acd02e6012892c816f1a3c01080b706020bec13289770bc602f434582dd137a02e40cd82b50d3d02e637084d9143a033c33380b90c5618140bf40b9825a04cc0e8899d03961d0401b80b900ce02b4003819d034a011c0d08352817302e40608046834310d407840bd817a0702067c03503a204b447340bd87960ed406781a10e4e1cac489892701b615742a983e7016602b41d680bd0702233c22b836109ce0d220d0c9130f9a036c09680bf11ce136453540cf806a033c06d835d018602f652a8926817302f405c8353000e25b40d281ca818306840ce83530182001a067c0350166015a05bc68f00420ab405b8901137a09cc1ca80cf03370a442c9820b1146181c30486790cde186432f82710336072c0338a1d14d5033e067868c872b033c16ec4f90d1a09d62c98291150216b2139c0cf016e240413283c70d2e09d42d48273007226f416e826503ba072c09681470c1e082c2c988a3127a181c304860b079619e433786630cb2197c338858913ce12f41ca89230aa200ac240875e8c1f1c8c46b874084eb16a41398039038e09d416ec04701de03ac05a802b06fa118213ac9bd03c2064425e85890cce18ac30788a30d1909ce06d827301ce016c16e80d103ba0d341a881c912da1462139c0db039a039c0ee82dc816f033c1568043008200d416e80db00ce02dc06883e3078e09cc2f1846284e71cb439f82090b260a4445182730c0e19e430c40cf857a22bc4de803501b6019c03987b709f229a401a80cf14d6287401a80cf025a199c32f862b0cde183c3218275045215344b684d9090a1cba535c12d0dbe239c4b684cd0dd929a65078006915301444544a6584da0922531c477025529362a68484946b026c1254a1b8f6a0d4c21985d6918b231412849e983f6011a489c0391225275e27c81ce924f019c0398815800e23c4211c1a304f50706211892713ae00e401b81c11029275e53580da924f00d451a81cc8f9b1f3401c84230f9a244e01b81c3102b23c413c827b018629523e6c0db1226072233bc5a504f5108e0e881cb006e068c4ef43df834a04aa1c0c5150a1a0d4a13fc85b0cb909d601a80cf025a22e2067c0db04ea0722010c021019e1a1a06cc0fb008d033e06c83eb04fe1a3c0678a2f0702033c2d48393084607d40fe89e9042e19dc1ef82f5008e109c2f946778206011a2f9c3b5079e1aca213c587013a092a1efc5a90726108c1c081f503fa033c4f4821714d2109c1ad83b5079e119c49386b2819f0e040fe81f503f216a41c98423044629344f48047012619dc2f9845301e20f7c02d80ce8be7088c1c985a908460e040fc81f503fa27a412d80470cee024c50d83930b521f3421183eb13ae20542f94a1b8b0210ec46f88c38abe175a33bc09304b6085c461824b048e03142c28175000602321b3c36506ce07321c0c38107d628bc50d858d070219dc2d4839307d6085c534842706ca0d9c0e8812d079e1a8415385af1487200c1164a1b87020fac50d8a2f9506255250dc3810cee16a41c98423042e29a4213836506ce07340cf880d0602178c1e786bc9067157c12446778b520e4c3e6842307d60b0c15b89d70be619dc40ac66d0ad619bc32f862c8cef0adc16182ad0b520e4c3e6842307d6275c33586710cf2198c33b863d0be616342b585c50cb610ac22e83cb076a0f3c35786b30052161c29288150d710e062d48393149a096c1c082fa8c5b2a0c2c484d90dc117ce54187468703088c1c985a908460fac15b845d0c5a2a0c1d8427f81b209fc1c08a090be5192e04b83aa8be717cc325868c8be70fac2f98a831065285626c894a90671a344bd88328be70fac54182b70be625561e786aa8be70adc22e83930b52088c31683b08703036413f8833142a09fc2f981d7106603641f58381006a07ec37184d912aa2a0c39b4955842e16940d382cd05021d5c05f89e309f214040e7896d0ea10e0615680d907d628e40238757059603bc075858d0ad61cdc4f3820b0cd619b41e583b5079e19e433787490e9a1ab432c86770cbe161c1d58589070225524a0c941096517ce13f883301b217cc50aca0912f61cda504c3eb150525ee10b88798b4a069c13d45f384fe0364156883308060fac43c84f912f614343a884cd13c61d5c1668a390e6e00d41058291039204b42f949e38b1a252c3e185aa90f30fac43c87370416164c14889e70cd619d433c862b0c32183c1388225033604b40e5427f81b2) (ReplayFast.packedGroup 6 0x1fdc112854b0b612d7e14d88ab83e20b82123c8ab048d2d762d3835296b71d1c14a86d896b307740f0812a954f16842bf8aa68fc70da43f14b578282224a5aac38f00b60fa2127c26503fe07dc22e80470126093a4afc58512bd2d4e250865c96a31f0c49f48d191a2060a46dc25d11b52b961948ae4969f01ec0034b4d84ba024c05a48b187420c1c458822c9697271c2dd4b49849a15944454b4792fe16225a2c1330911036608580d895931364564816b0dc12b2626b84cd15912d0e239898f15aa066a461c2c30b020bfc17e88c30c612d061948ae8967f15b42658588967b19743f5823a967712fc59946478c8e24fa59cc043005d2cde21b83a9075615741c6809f01d6175a53eca7d0b892cd644d848295ef140457b4b33945a149453e461584120a6c30a4b3190b628b24a1c5010266250a461c0df01c6230a597c4830a9216aa499c133091224cc56e4b2d89fa163c2d64b2b8712001a594c009002a0652593c06f164b020400345cd8b9a079416c496d92da1be213ac4bf0ae609d20a7c14f000d2c8e49f82b30ff5230e461824a964308642c2816f04a12c7e1d783a901da2c7602c809e901f203c5164b1b825e060a58cc079000d27ee1d583af13f615940778426962f050c1174b15870a0e82589c4790acd29be0998a6e962322141134b0f8a0614f2402c2091009184e2cd84050b7508e630982388c2b07c4159861512b92c3603d887c96170c7c00a849696130d7c24b4839907228b2583c1f113d512863f784a0960b11cc25b4b038c020ba2580c7230b261cca57fc29b05161c3a57ec63d0c4d2be60ed8af8902b2bec40a4423843a108a57dc21f017e09f257cc12303612156104885495ef22742414af5828625d247ec21711f92bce06f809e91d723ac1134af187422bbe00b832295db118c234843b05b92bae1ff843308c5257e12d845d0492092c0b8895e95d3161c04b886295cf04c40f6850313052b9621b882a95c721942d94ae18aba0ea256fc93f10c3218429e4add8fba19cc2d64adb8b5a218429d4ad98a0204cc1154ad79006089256ac1e302e52a4654886c495a7026c1c688ce909307c44244ad18a4a15cc24f4acf841a0ad44c6883914a52b361c782150acd2b2e3ae83290ee52b263a0898f0e712b1e2c98295104d2b162c2847b02de12ca561c22f042a084c5484ac182a208ba55fc28b05221c4255ec2b50b892aee0f4853c95730f543ac49198586246255bc3f90a0a16aa55ac571137a178c3964ab384721a2a558c47309be1242557c3cf0d2529ae5358666955b0b0c48a4aab8fca0b82554c1ef0db52a9e1c58566954b11dc24a4aa38a7a2a8628f84f6953f05fc3494a9d856207c414282e09537276437a4a998ae21c3254bc20f04a608ba54ac28901ee0b8a549c06d152301fc0034637856218da547c5e10d3d2a362f085e50f0521ee43d87569517144c2de4a898a261a1a539c28514e52a1e1588a52950b11dc0034a83855a0bea27dc5250ae6170a237c4fb08de12122e4c53f08961722540c31109be123a53ec85f0a7929ee2cc850b0b7929e6442822493770ac44dd4a77860a0bfc16089cc94e727bc1588a7294eb22141704a73910a0b8a52eca5d075d29be23684c3090929ae3028180885b1654158842c94d304c42424a5f890a227644e853c94bb027422183a894ab01640034a538b2a28b2517c4b1096e078c297442d8aea10b2516c5730a4a1712508c46d094127ae26d818293cf16642cd883693b3145c287835293930eb41c58352933b0ca425889978ac20ea231bc1eb0c6d25e642d85c4927b07b42a0492f925e1b0414386c6925f0a2414e86f8924b15f429384b092471df426986ea923700d40e44913832602cc0c848e18a4e11e427b45cf88d2173c23041f383f607ca46bc217034604dc0b1812b0aaa093412480930592011c01281fb031d225615b825b11820bec0fa89cd01262252460c1f904ca0bea44ac217048e092c2a9858504f6068c0ba4881834619dc1a94873843e21e41a9485986f2015a420c3d30d5120c63d2877307861ad2309c7b90c2520862d383e88ecb1c9c1ea86a88d7b1af41ea87648f9b1f3441886ae8f9b0efc1ea86b28f6f1ec435a83d50eb91ec61e983d10d5d1e8e1d583ad0b060cb23cec4750acd19e649789728c67169c319827c8cdf02ec16582788cdb085c16686698b4609ea331c01b00ad19862d188948cb307d40fe86348caf156446046558a021bb231ac8af008e02ec13c43f18b6616b41f883fd0b1e18d2321c21d050112e635f81330da512d625a8555097118ce06480068c3f164c49e454f8b36153a30ec61f0c3918ae33486328c0b18ac302463d8cae1952316c4df1081186612e8a528c23085c492460f878e1e72305c40b1391172e2c185ca8c1315b443f45518ada22022a7c38713d5139e2878996890313044a14457842e246a21ac20d125510a601588728733084c470439588521e8a0d0c1df142102de06b8978801f1a3c01080b7001e068216ec379008d09d6292880a84e7007c41f41a18c220f1c1da81a107f62a0c517873f0e7a09c43a3858d0ad602e42d78207041219b4391866f0b0e096c04b865f049602d4316802508b909c62f181c1886e118a0d0c8a10d8e29fc333400f8d1e02dc00781a1056e0c0417d8259079e29c435086a30bc6)) (q (ReplayFast.packedGroup 6 0x13e40e68659055a121c38d87870dda2f8e3a8878505362cfc3f288aa890f000c48781a3038e2fa4041891b17c209dc27c81cd01ce075c0238055039e048458382ad0a021bc438f878b167e11b432e865f0fd6226c53684870e660c1c336853109ee0d4c20c836a96472fec4e789cd1645273e15689cf059a2c1c5f186ed0dde1b7c24087c117512f8e5f18afd160e2fcc5fbc71d11ce1cc25f9cb3f0cce197c3ec889b16be120438d4be397c61bc24e7cb07170225cc5f887870f16273c2c44bf18cf61e1438e875317ab2d7c5e586248cf719ec3ab8be70e412c8e15b830500ee09a24eec609139f1f04240498d8b12197c44d87f70b5615242c684850f11246e001890f0346071c5f480831152246c0e681c909f204b44e780f3055a2c8c1678917059a1ecc082898d0dd60f4c351498d931a1e143a987310ae22fc24c6cbf7160e250c4c681f113ba11345ea4b23960e03cc1568b8117e62c8c3d94bf397022c1c07080f3055a2fcc082804716470b245f18bf90cf61c743a9873105362c8a5fccbf90f1d2fee2ce886897e72e045fb8bf317f31d5c3908be70f192fde3c08bf587a61aea5f9cb81160e19ec3c2875312e62fc60f888068cf716345168b330cf607c444d8b770ea12e0636e86ed0de21bcc3778b810dc52fbe207846095fb250c3a9498d928607c45ea854115fa23da4a1c7110ea21c944c6894297c71d540f88be297db1e1438e89d30e612fae37686f316761bba5f4c13f0702073a5f3cb5f0c42188c42d889b12861e245b0c58d145927765838b6117ca27740f886f093bb0a6c2d98675105a089410489dd0e5d2f960f886dc96c32f8c5b0871b0dba260c38e4b6185360b845b0862297c71bc43c389830f15267e09f8515133d27ae38989eb0db923de47b82e697c3068c001890f01b6190c20c835297ab1e043be86eb0e321cb43a7829b17a923de07c82e111ee1a9a0e3c1a30006243c10e8039006a0d4c457891708fa190c2d280e70c220b6c5ac81e5038e13da48dc1a30006243c10e8137141e246c01c835308fa190c5ac8bdf81ce011a5eec003121e16745edc41b17b327642de4bbb945a1c725c0c29b1701185638d872f0f0a18543a8463383ae18ca583cb0709a2131c3c24b078dda12fc377498d84122eec4c646338cb20b6a26dc0d70741133e26d86dd0dca1bb414d84cf13721f7c11644db8c66134426d875e94af295c116463397b217fc58387130c661d7a5ecc7b9113626e438d829b045926e6280848889ab1d243aa87510dc6135428089b913d52f5e187841907412f56170888510092f4e2dc83650b752f462a185ac92531ee43fb8929044d243e06185a711e2243a5e7c59d179b29ec41b85bc979713645e4c64510a62f1e2428545143919a615e8668978b149444e4b4b882a2d2a548c22f04262a420d6c1ad0c852f0e06180da83570ae40d5827a8c8716943214bc1843e001a33bc4f10ced0e0e1c68382977f1e24159872e83bb2e6c124812b03ba0b625dec25b0495053e09e814e941b087423d813714192eee30b864890ab15dc42a482181862082568c9c7080a16da224c5730891251e2c3894688b7160c22d4a5d898e2b42319c29b0c65222612c888894ab158452a4943898e250a46bc58714b9235612e88d691030874440432191aa0c824fcc29513f12ea62b885889687137c5a147e980021fa2064c5a701912e5e0fd8ba8971b13945c64a8d8b022e5a4d9c58713652a062398a808cf319e44de48ef808223ba4dfc587137d21ee546887a91c3167c470492588f224925aec5a516b9216601a88589773131c0f8817c976f05f4301c60304492ed60d382809767143c2dc49f593ea20225bcc0a3016924ce457827a8c67140449940c98192087c002800106a218cc5bc8280976305ac2c28b0496e307fc5b840cf83fe033a5d7c2b7042e09225d4c145019d2e3e2c380e49113138c2c2816b0652222425b81ff03ee2ea2444c16b09c62e3c44448d589ca23525c7c5630aaa05ac2718b8e92a70c542728952975b01bc0034b0589c22c125d5c50b0b712ea62b18ba788ba109c023402f96d200bc0ca4ba5842e059c164824894ab0e8400b8a54974704d42818480974307fc00d8198973f000c0048b29002e066424981d508e605e25cec47b02ca12ca2bdc0050af52e6e12680eb04912e6610d80a0840706445b48202972f059c169824895bb140456e8b76972b064400581968af708642bd49a184322682141c4f505052e4e283893e81cb017c0724b9183fe11725c7c249032e00a422e45cd82d612cc124824d01d6173222dc3290336116c1d44b8d80462e2e0a68198967716342808b3a912f084c44b4b898a022b7a5c3c74d03de1c025c2c74b03de1bfa5c1c75303de1c1a5c0c5010c8e2dda5bfc32906892df617d81e701b12dee15a8a5296f307740d84b778a02120204cc21b08ba02640234b758a4a19ac3f78b7388da12fc24f43bd96e62dd43b483bd0ecd2dd61e483b70ee52dce35886b507661aca04cc09904952dc6014819881cb03940504673886616842eb44498ce618f4335885b097e149448f84490b852dbe10c816f049900c601880b496db002405a4b6b8432001a565cacb0d6a0f343b44b69832201340ca49e983ae27a25b3c2a705321d525b2c58d13ed26fe10d89be96c7084413e4b618f72) (ReplayFast.packedGroup 6 0x2fa41de841f0dce134c3b543bd877a107e1e3800f0e310ef638a88e70e510aee1b3841e8573000c48781a30896087415d8669021e041c06c84430572108c2ae8553077a0e8c1e48acb07510f2634083c90d2521b626881a305362f5415684230b1616b456c86710a9a191455a45758aea1c5a192c7150a02000c389832513620d4c32285a50ca62a8a2fac66d09a214042d2897b09ee0ab428f85f50a7a16343288a7d1136287a319c1a300720734001890f06a6220447086328f3f14042c5827b055a21b2192c7150a020c94389836b13620fac45f45ed89a22f1453745cf86ca036a2e4c7ef04e9148e2d285a30a5d136e3f58854899f076429744878006243c0d1803917d2087424385a30cda09ec15682d113d2133c3c386ed0e5e276426c85711752073c32e813d0fd6202438d44cf890e08740d185a304f6245c01c82d113d20ab4336844b0006243c266869d13b2073c0e6812d027a07a44548055099e1b743cf86de899f13344f8866717521ca41e3872d082a173a243c003121e068c01c84cf0d3e136c26c81e9090e04b4468894a89b7121c09b8684890f000c48781a30072121c0e744cf839a121e4ec869c88972f7434e8003121e068c01c8be9090e2d44342821d0106133c26d847b0bda04ac09681cd09f213645ee81b701a6172438d83570e4219a433687110e1a07c44688ba886af0ab42e0856b06ae17a43888bcb13c607c440386530cfa0fac2a080f30cb60db4225842b08ca1c621abc56b0b1a0ab413782df1796252c4f1891b0cfa197c155865b0b8a226c30d83d70a4626e41ab85f08b93000c48781a300722fa42438b510d0a087426784db08f617b4095812d039a13e426c85c913ae252c333865f105a226c34782b711ce08a4397854d156917262438b5100721a1410e81a30006243c5f484db08f617b4095812d099e073427c84d9055a17242fa866d10da1d443978b5f0fca2ea2436cbd50d1d17d63c48bd50ead172633482b711ce1cd2267c21d0346121c23d85ed0256136c5a8803917ba020c001890f17d207a432c81c51152075c5f080e7008e015426785c889ab14044f144cf81ce11ec095812d000a01dc05b85f511c20d4c1b58307061e133c26a45f584da0b6c2f4858510da0e1423488d706521eda2e4c4db03ae00e44548be101ce011c02a8277043a068c243847b0bda04ac0e2865903d20ab45a8868517ba020c001890f17d21e1c3aa84d30bea19b42f4878f0ad6252c403865d0cce199442d87d90c7a172403b88f708d21e022e4c40f08321e041a98aa10b9117d65ee81a30072121c5a886850006243c5f4878709a60874041871f08f617b4095812d11ce1cca2f6c4db055a121c5a880390d0a020c001890f03462fa408d816f0392073c0f484f90bda17d439784d90f3f15c43cf8ba88beb134c099817d0bfe17d444d8665178d17b638d870d09a615c459e858889b700e4001890f0346108c44082790aba17b408d84db039d22e623286968bdb068c13c8003121e220421185530aba121c5a880390d0a11ec5ee821d01062fa4095812d11721c7c3c384d30bda196403b88e704da092439948b9843a068c243847b025604b4211855d04f2000c487888116a200e4342808317d222e44f585ec93e318144f849eb8b461c8438d84d30aba07a44a586670c0a2f5c4f548b9843a020c001890f034600e4243847b025604b444084230aba09e45a886850bda168c2a9865900ee09b412489bd0bb608b445c81c785361c9201cc003121e00e40e3888096a3059450649d78536246a4bfcba9041225fa32ac6ed03d2196437186550536133448d86f30b4619b413d86df055a2aac5d4491b96a2252a243cbdd0106068c001890f090e108c44082790ab6168c01c899f0176275c4f486dd0dda1bbc379891b0de2130452e491b8006243c24388810072068c13c80bb13d2275c211855b133e168c5ee8083039204b448d8b8094bb07a432c86e3053614945c449e983e6283a4ebc4870846156c001890f1102267c01c85a317ba020c4b98077123627a44eb87850e3a1d4c2698bf293af087404184870846156c001890f1102267c5ee8039034601dc0bd891b13d209b42d189730b16154c2658a5d0e361d443c4829b0b12185432f82490fee046c4eb85ac94bb132c04184870846156c001890f1102267c5ee803900ee246c4f485a312e629743ab872117e70a6c2c4813317bf1eec1164a5d88da2cfc32e87ef14b92ad60e681c909f204b424249e98846154c0d1821d0f0e1e2c38f8133098205ec1368b3f11ce197c399889b049229bc08d89d69237068c13c80bb0006243c4408039084615744e685ed839a136e1b084da890f071c5ee891b090e000c48781a317d2087404185ed039a072427c812d160e273c15b86690bce111c4f48ab517ee2fcc399872f17be28725f9c8e70e361c7c59f8bdf8f822dda4f4c6dd11ce1b7a2f6c4870346071c5ee88a903ae19645f080e7008e01542f685e9081e173a48dc1c7141e07ec45481d717be2f82243c1c717f6246c5f080e7090e27a450744878106071c5fd8003121e068c5f48b07090e04b40e481e90cb22f8e1568b230dba1bc437786e3053615b4314c62905c12c8e156868902662f8c3c344878106071c5fd891b17c2039c001890f03462fa45918003121e068c0e38be90106)))) (q (q (q (ReplayFast.packedGroup 6 0xe45f4821d03ae150413681f1057604cc386844f0e420acc59d444f8006243c0d1803917d2075c10e84870a8205ec0f88b070b52168c5f1827a8577185438d872f0f12168c13d82ad16be1fb453641d78006243c0d1803917d2121c0eb81cd09f20aec0f885f110da0a6c39787850412180c5dc42bb82f62c1c3a887530e4a2bf4240846d0af20ab432084230fde168c24f85250ead075e001890f034600e45f4848703d217c40eb84230b460aec3a887530eae107e28085ec8577121c01c8003121e068c5f481e90be2087415d420582f62c1c5f382050a021e120ebc1e90be20ab457e829b16be188c3dc822c80a3121c001890f034600e45f48353110211f432185a5055a02ec4f48051039e073427b812d027a07a432c81d70a3e107c2278b070a6219b457e85f105362d7c31186270f7218f4112853d0412140439745f18e361c742808982889f01440d18003121e0d4c32180bb016218ca20fc1a30006243c1a98643017600e402881cd0cb2073c09e89e908fa22042438be90dc60cec11a86dc80a300e40d18003121e0d4c32180bb13d22204156848717d20874028841f0dda1b8c32c866904de072437986ef025a113a20fc0390346107c09e81c90cb20144347441f8072068c001890f06a6190c05d89e900a217c45f48541083d17c6001890f034600e45f48b0709a209bc3a84541825a072432c875102661c4220fc05109f2000c4878881055a121c0d1803917d2107c38882350ea619ec3368942883f000c48784f90072068c44082ad090e2fa410e866904de0adc20f45238e621cd4227cb770b1a2cc4320441f883e1c6c39787850f1229b42c68838883f107c240869a883f190442d841f0e3a2d84390441f8c9220b43208bed07f3216c3f58a6d16c21cd2028c003121e0d4c01c81a30c8602ec4f480510d090e9632e83578fd608ca19dc6ed0dde0cec096813d16ee1b74324829b105a2b742a5822486770ab40d1821d039204ac5ac81e902ee19b45f542e784da2f9c38d8b3b0e4109b63c281330e39081616f867b0f0a2f5438e405184da0b7c001890f06a613e401c81a30c8602ec4f48881090e16a42258be906762c1c16f84f90346190c05d82ad08fa16a410e813d039204ac1028b5900a201540bb866d0bd202dc0f88003000a19e42c486670cca1f6431e82e70a8211a41ab89e3089e1a5a1abc771078e1e0a19dcb23139d09b6001890f11020ab411dc26d047602c43454337846a0cda102c1c9025607541024335834600e41368235016209bc5a8833503920cde09e8688866b001406981c504761c34548827780ea09aa11dc1f109a217f4119c23b0a8e08ca136c003121e068c01c8be90d3108d6058826f090e000c48781a300722fa41368277025a04cc0e787510e5e13e414d8209046a0ab45df85a3084509de10e81a30006243c01c8be9090e09bc058826d057609da192c60d0f961f74338898485770a6c26c897f0e5e0a6c2808bcb0ce21e7c2d6427784de1a3a136cb510d0908d60e481e905c2188431187eb0fee2f4411a40b196a2121c001890f034600e45f4821d016209b432a81a3016207a4001890f00722fa410e847b02de04ac096866d04ee1e242b584d911a2162213bc4870896000c48781a300722fa410e847b02de04ac2c280b1038a09b413b81e9025a19b413780050bea14042688353099e2b1425d833506520cdc1b5839107d6159c2c585ab179219c2136c2770346112c001890f00722fa410e847b02de04ac09e812d0b0a19b41378b51090e16a40db80d30e361c5436e87210a0213442f4835713c60f1c440824907d61c641368109120d09de0d1866f0162087423d816f025607140f4844b0006243c01c8be9027a04b42c2866d04de2d4424385a90bd213ac56284b703b2133c318832b040a148c02a8567074a119c15d83250a0217d413b43258ed60f1c3be42bb8e361b7439084d10b1a0c92058c21d034611ec0b7812b027a1614336826f16a2000c487803917d2073405882bb065613ac56289370a4607945908249012e09b215dc0b1034600e4001890f08f605bc5a88be90b0a13ac25b42778dda1b9c37186f30dca0a6c32389b08163068c10e847b02de04ac09e8b51007207342c2866d04de02c419484bb126e148c2ae81e5128e2992058c277043a068c23d816f025604f4337844b0006001405882c9008e041404540b18b0a05bc0028b21049202c40504277834600e40e6858502de11ec24385a90896000c487827706ce0aec1a985a509da184456284bb07f20cec42c43f98006243c0d1803917d22d4413b836706a6073427684eb158909de001890f0346087423d816f025604f45a88039039a1614337866d08962fa400280db01160ae41648277008e24dc56284bb083e093404b80ab07f20caa20fc0b309d60fe619b8056857316140b78b21015a0922137c44b0072068c00180050cb2072409e82b904de2254045426f834600e4225848716a219640e4813d05720b7c13786e7001e1b72137c21d034600e4001890f17d2112c2438659039204f415c812d039a13e433482df036e09bc069841f0e361c54390870d09a215dc4c68a1d12360fbc1fc865f0556226c30d846f0be1107e20f800f0e51107e26c88e6877b0ae42258003000a068c01c8659039204f44878487011622545a8812d05be) (ReplayFast.packedGroup 6 0x10341c286328f9f24dc1e787ce894f0ddc1ae8359008e23a404e84a704a123662f1856f0ada15a45338777058622d43398a308f9f1f3c2ae85970b3e16843b783531292102c1d047cf8bc615c42b787cf0e662ab43bc47cf8bc615c43e7890f122a0b0c39447cf8bc615bc2b4876714ce23643e782c30a16286a49bc56f0ad615a44de89730ef61e3c23989c70bfa24ae1e787708bfb10341c28567097317f458a434389722602005c32909be11cc1c5838d000e0d4c18c8a8106ba124c0058342920f08ac3db48d9882e144446c48d38a4e22d2434c4770acd1d8618d8515092d007600e876110b30f3c373478d8ade1ba42b488e307511d8600e88d7113a15bc37484370ad220ac471860387aa1b9200ec56f0ada235c44e8569079e0f5400e87530e9a1d2c5728748803b0f541e785710ade15b446b889d10b200743ac875b0ec20e142b485ed0c061d7c3658473081e2c54469831b0ace2a9c3c6401d913a235c42c83cf0ae215b443485690bda180c00e876d120e1e1200ec4370652247441583a912ca1ca43b5838d013a137c4c7892502e205bc1a98047003a001a434c29b0ade15b43b38777045617b43ba485987aa0f3c42c8759121e1d8a42cc3cf0ade15b405285690c0624ac2ef886910b2243c3b648698b2e1d9c43486ce921f177c4874325864a0892495c76f0f162b943bc490f8b2e10342dd48598bbe165c48a8437088e0ca4415823b05a61b343f08858920f1c6436a48f787a60f3c3b448f38e521b3437f873b059a1074204865891af0f4c34b48d38e4e1b2c10c821b1649234614d8285038e1d1448582170acd08ae2a1854709be11cc4b48921025a13e411548c3850a1b8245fc3d30dd520c6052883091670c3c1a9489d8ad61a7a403c8070ec522062a189ca90db230c45a48598f662bb241cc5430a8e2b62403c3cd0edd1fd64e388688fc31da420a86cc8f071e0c20a86d88eff1b943bf875e8f3f07ec308479589f22b6a3c6c59f06a50e6e2b0839b09291dfe0f881330be11cd62a189f68e33103c36bc3850f3519ee1c383528cf31f84112466f8f160a6c3a9431380460c4c5bf41c7838e1cca1bac8f30eaa0a9437d401d803a0c4c1ba83488cdb2d9c36b829b0d9118e631c878e8cb325ec1a94655828a00240c9464389c2190a324c0170741191e1d088dd15dd190e2398899064200ba319c5450a8e18cc1d0463594320892319c30711650bde1488ad885e70bdc179824a8c2b151430a461b89a2121230ac50309a229a2025c04b005908fe4c7823f1239180e2a38299162221222fec017107d17d6399872908361b122f8c54714f20ba22f6c5430a8e0a6c56c45cf8eea144c3804541842e093229cc1ef050e148e15782e0893f161c10b89a689130a5c3ca444f85461f6a20fc1f9001d0ff629c82e087f313345d4433b8ada1f1a19bc50507fa16ca19ac5070b590b9e1248b8f048d0b9612d810705f509de1728a528247048c0b9426f8b0e26ba136c2af152908ee2bf8b36840b20b44a241d7853624fa0e4c5c105b50486106892b0fea1622079c25f112d02ce262856d11a62e8a058c503174612fc44e405197362e940234039843a068c0288b5104de00e42d1827b0d0a0ab411d868e81171c6c26986dc80730144058826f16a2087413b8051046a02c41378b51034600e438686dd0e221c841598335066e073a028c003121e068c01c8be9024219b433789e9160e022c0f48051027a073c27c80f314d602ca079c6f30dde14944a58a010a7902ce59f894b0f19014624381a3024219b401c80510cde0d3c29580b30116000c4878be913d207240d18003121e00e45f48487024219b433789e9160e022c10281e901e60ab4211858b03ad081637986ed0dde297436e41d7825a073c27c854104da2cfc32f86650fee18f42d6853d0536149439041c9960e16a45c081e90392075c14d8a5683af1c6c38e87210a022f1424041c98ea21d4c3ab841f0e21022e0d18039024203cc15684230aa6112c10e81c9023604f4124825100060014056808a81e700e40d181210cde27a43368051069e121c2d4844b0006243c5f48b070a5602cc0eb813d0392073c0f484f906ca0d742f4833b040a1e243b88973100e03cc234807514e108162c68b330f0a1db44b98807078e03cc234877e83af16a41738b8103ae13e40e681e9040a0cee3a8875316761d5a102c501040a1c6a173c12d039207a422782e70a81075e58385a917e22e02059c2b701650486028834f090e112c001890f034600e45f4821d000a048432c8669141e07340e484f906ba04b409e852b01660ab4457810b00ae022c01381d70a461cba0ebc1d7160e0cec38d8785041208a41fc860686770cec38e87210a4a12042bc858d12f2190219dc9d30c0e18343f587dd14da12243b683090ec102ce0d180390cb2072409e811b00a207341ae844b000600145be81e70c6a036402b80b30115075e58386f30dda1bbc2b9846d0a4a1fc4240412180a2121c001890f034600e45f481d7093e0484454833b026e27a40e780bb0b9d0cee0eb86848243068c50781c90dc6048419d449f83ae121c2d48003121e068c01c8be9084609e42d180bb13d21b8c36f86f30566113c0e4812d027a2e02227c1e917d5075e0bd821d03ae09de09e8277045d0aee0ea817683af121c001890f0346)) (q (ReplayFast.packedGroup 6 0x25c47e4663828e239232ac1a711c118e62a3813303e213445db461982d6184402385630a520432308ca390c3117f60b188ec8233010c08c43c58a8a151c49843b38bfa0ecc1e2875a8bfb1d9c1dc87588be3009c023432190c216b211ec29901ee17c211dc25d02d62ca204ec4e10641015e00f8b6d115200540c7401d887a175a00dc569003a1e0400d856d0ae217f42f1805710621cc421b82c304b2175c2ec855f0b3e08f202bc5710ad2007400d85fd0f02178c052809d086e015c11d8764813b178c2b4809d14cd17f62b7801b003a15ac05289bd12e61dec44486bc8b9709640b589bf1112190a11eca8d0a5902760b582c304b2015c123824908762e6202bc16b0586096441985d68037015c2b6880700ae1e044b9856d121e1e2c04e8785003608f204ec0570ada15c4398878112e620c421b801d014a088c2b48807070a20ac1d6832d01361c64272879b08160ffc043835308ea258202bc057013a15c41e7872881cb165c2ef85d2813b015c4de80a50f0215a42b88a67086e20ac194876480af027402b801d02d61e042b480e486ef17cc3b3431387aa1a42086c9410975015e04e8057003600740b587810ad20ddc18984a50bfa149c2e58385021a1bca2fec01d02d615a442885cb87aa08f43af44a587aa1d8a1bbc56f0ef215bc3c68775047b151c5198880821b1684086409d8ad624ac2b5856f0ef600740b58781014a15a404e86bc821b1ff43ce409d89c60ca42e584b712ca11e423d83530816295202bc01d02d61e042b48057013a03960728437021a07ee1e78ab8821b138c1948997096d03962b787ce813b243c3c040578ad6271c2b5892b0ad615bc3bd8781014a15a420683850bfa192423d800715a61af200dc01b00ae15b451f40578ad6006c4b988310f0215a411888d10ada1d4c33782850bbe1d0c16689148037006c02b8571038d015e2b5801b137a1e042ef85710e4a0a645a586c480371e0400e856b014a15a4118810d0c7223440728037059a006a01bc223006e2afc14d8736806f23643aa401b8cda0dd404e88d7086e088c2ee85270a521ecc00d8abf0536003c3cf873680370dd43368755050a1d1410b88150c2209f401b801b03f6030c1bb8056813b10dc4158385062605ac3d1809b013a12942ee82d3147208f43d981fb172e2fbc003804f1221129629484a5008e1ecc0fd8bef0caa013c0038137032503962b7874d05360392086c2310f0200742b580a50ad216a408688d10bbe039448a82cd09ce177c5a544e790d60a6414286c6821b16a4223875705320a5c14286d90f061c2c3a3890b16a2184408681fb006a036c06180bf000e051433184e706ef0ddc1a948f78bc2165c436481b8ef20a4439e478f8ede0a4439d47818f1e23da39fc72d0e9e234414c829b052e0a1436887810e061cfc166821715f62d4413e897b000e030c308814510360d4a468c2230ab615742cb85a311a21d5455f873691b30a143a248d78e960a6c3b748bf8e960a1439d486b8e6e0a3c36440e58ade03943a6481b83f6145c40d48318ada15bc3bb4821854616ec2dc886b0ded1ede0b58b95107d1e3e2b6869b0ae21a2c418889d003a02942b487b7062705ac1c28ad30652138c1d484b7124a10f423d800706260d4a3c6c56904560cac58246f389c211cc4b085f481cb15bc2b6856914ce1ddc3bc816b01c917d641f8566894f0e141c987330e461b142fa86f70b2e16f428b850f094e0d4a301c4d7099a1d7a072c597050a1cf4166821701ca09f2253c43d104103960728250879b0e145eb409f871a159a00ec56b003a027c379856f0ae21ba436f82c3079a178c21b89150aba1e3430143cd917e027e00e82df0ad2235c1e6809f113a178c253856d0ae200843c782c314ce1cc4394843707fe234e3fe859f0a4e174a3c7c2df0042178c2a185470ad219cc31989150b46167c3fe876b05ee1cea253c01d11ae22742f184a705860b143c78a66894f029400e88d7113a129c54f4807879e1db23c7c80d0381129e2f185690ce618cc21b89150bb2167c25383528c6715bc34a44a78aba10dc2f1860b0f1e14a440644658b3e234a04fc3cd11ae007416f889d0bc615c404f859f0b42129c2e882c3058e0b141a98047101a182c1bb872900421192253c89d013e16842cf855f0ae215b41e688d7003a0b7c2b48633100e00843fe83530eda1ca42f184370bb214a440684a708cd201e00e88d7113a18cc04f85a10b3e157c2b8856d0ad20f3c3ce85e3086e17643b6872906a614a425389588f3b252458a4633913a027c2d0859f0ade0f3446b801d05be0d4c3ce80210c651e762b7889d013e16842cf855d0f3a1f3e1e787668f3b25241d0463388161d9a04fc01d11ae22741e78571014a15a431982c314ce1ca41c2809e8c6715bc2b685e30ad224542eb85d50eee23643b3843b0a522034319478f8752117c1b9832c813f10dc44585e3122a0b0c16382c5013e2034030827115d61e743fe4633881611a41bb8046879b235c00e85690c66178c2b6856f0ae20f34399878b0ef20b0c21b89150ce617642ae859f0a520d4c406860b14b2201a1e6c5710bc6165c3c78437121e245416182c7058a1ca41e6880d008e28ac393478f8b2e236420885970bc616ea11dc329047518ce00e88d70f9e15ac3c787890ade04cc269877b1256) (ReplayFast.packedGroup 6 0xef438743c584ba05ac2c28299052e139c36083bd842e150450683bd00a1065e12e816b0b0a00ac27188db032e04b40f4822505c2081c4d643bd811e0ef21d3c2850d190dbe00383098b0a2dba138c9030e1e0a1c37a423d95fe00dc38f422b91861b720eec59d0b71057e0978945110a18da072c2990459036612a816b041e11ec09c81dc819f1664589401d801615d4390400b801615b434d401b80d601ec41f88fb000d002e0af800b113a15a4138816b0c6610dc3c5809704ba2d22005c5710d16002c11e889d0036150c2b4827102d608ac1618259048e092404b85cb1112158c2af86b50d761adc357860301b214041b78adb0a3e0e9a005c23d001622742b7801b0a8615a435987790dd209740b5801d05862ebc3b289a10492206c04780930c32093c2b1809d000e044406787b7021a1dd400884bd0a3e1404513836d15b500762b7800b0dd2006c359889d0e9a007415682cd0e7a03943d3401d803615bc00e86b2847b15c411e8569113a299c00d86a900161b7c184872707a21cb2184c3290056138c0d28925068e0d641a9843d12c508f644e878b047a08ae3c585690c66025c115827104ba05ac4df824d0aca08644a3809d169e180c12e83f302d622742b8856b0ad21cfc3b4875d000e1df41848a39078a2e5c09a870287e70f1c3d943bd972e001a04ec56302d6027441f427180161a12115c78b0c66025c00587650dd608ac11ac3d10dc908ae04b87650016238c57481c1878e1b9a072c28502d6097401584e311b6065c09681e914ea251200ec56f00161ba40b5825d113a15142b487650492268404780930ac6001c30c810d013a2e5c28f8775170e1c042668503026a297a005c1c101ca002c44e801d0bc60b7c2b8801b0ad2299c3548733086e045413880210e522bac46941c180162274161801b0ade00742f185690ce6070412d811505fd07062f1846505861acc1a98437122a1764294880d0c162a7a072c00b113a00742f18571003615a40e08a670d5210dc08a80e508ce118c293835b0f790706005801d113a165c2f1856f00360b0c48a823d0d65007600e815f8ae21a2a00ec15f001622742b482c304b608d41ca856f003a1de42a181c10a8e2b6411587748383057c2b7800b003a2274161825b038215a411ac097177a1e0404b899283831de440d82a7054a1b3c38081071129057e00e800b113a15c400d86a90d7603640af88390d6d057e00d89070469036616182df05220a9c15286ab0d421a942d1815f077a1c2c22b80bb000e03644e6800f01021ac2092c01709250076005889d0ae215142a381c107e60074253872d024a1cbc2698133044a18343ee848509f2219a092c89d02f615c409287a2894f227400585e10b2e15a4161809704b622d45de82470aca12bc4d943f3913a002c2f085970ae2007411e872d07e60f1c39443f380ee2084362423d84b623da00ec1c1113a002c2f085970ae2006c2b486a90586119400e85d0846b29c435841c1913a002c2f085970ade006c53386b304b621b2005c89d0ae215bc3c5800b03821d343928437012e222c48e8385038f1d241e5874a838315a42b58571113a1e2c0e0800b038e1a2c2b4889d0c6610dc04b888b075615942ae88c5055a22ac2a38b10838f17b40e341c180161e2c44e85690b2e177c31984370ba6149c29488230fa60702005c78b113a15c42a18547001608f43a78751026617d43aa8235044a1f2c33885af07e60fdc3a580770d9108d6392866d006e0dd41668235094d17d611e874f0ae21c942b7874d0f1622742fa8597070a01ec0358007107e27f22fac3c70e9517b6468879c847b25dc11e44a78e160d0e0398006847b1dcc005878b02f615c42a3823d094e17b439787290e5a1ccc09982250f9619c439a8077068517b634b817b0a8e17b43d9807706860f442a3875f0ec604cc56b87348bdb0ca4574876b0bda1dba253c8d700ee19b211ec77300161e2c0bd85710a8e129c2fa872f0e521cb40998077047a0d0a2fac89d0b2e05ec2a28569012e18e4491877d0ed204cc1c283ad116210f420b835300f611e42fa463982f6151c31c86cb068603dc0bd83d10efd1b2e06986ca8c730ca457486390ed5129e2d487730f1622742b88299052e0a1436887cf094e1ca2368c76900ee1b423e7c78b053215c444e8297050a1f3c365c3d10eb201dc36547cf8b2e0ca44a38ae9071623cc45f86ff0b7a0b3428b86588ee7002c3c5856f0eea0e542b78773026615bc03b86cf047b07c411e479f87a21d22092c47306522d0c26f898f124a049408d8aa7106e2ac2005c97700151e7601b866d06ea0b3449345d197a60d4a005c78b113a15c42b7856900161d3439285d10e95002e3c5879d0f3e1da42b88729113a002c3d9c3d10eb1002e194894709be263c492816f00151e7e3cf878a8f470f44393479f8ae215a444e85d10e5a01dc362857103e20f4411e8727025a25a22e8c38500f611cc04b83ad107e159c2e88b2110f91e762b787670f3a1e2a115c22b0f4d1e760f8856f0ee61e9c2b78969025a01dc11e86ce8f1b143424a478b80361a023c0c25b103205c4452423b84ba05ac11d8a448ecb09740b582468ea7024c46f424f82d6093a00ec5a100391d1e0b5824f032d0e9e25d83a70bb91c664ed85ac8e17168c57d46d9863e1af60a984948cdf))) (q (q (ReplayFast.packedGroup 6 0x27441043ef855a0a6c158819703ae14043bb829f92720fbc596858d156e187422384c50b12197442d84fb0c5618fc1da842e832f19d433887d9105a214c2c484c5099a135c3bb86b90e86065c39c414382861a1a11ec3cf0b1a2344251880f0d020a7c11e80c1051616b41fec53307f90a2e335867510b61f642e2853705c103062c68589104e030211ec2df05161b1c11e429f853e203c46c88d6853f0a7c43148d984c601d457a86c090c707bc4c4886291af1b0c37a889d80722782413c5890cce1f6444e87c6901f163415088270cd619d4338885b0fb2214c2e282e10e6314dc2c444a391a20ab415882b30e62128c26284cd101e1aa4444c6c500ea1c32407c7770d721b1c38744a38b12197c3fb88631112203c49f850111ae162432f87f7127e140432e87ef09461dda407c2df101e08f435586c780ea1b1a407c17b101e097440386c30dea23544f04807910a201a407c6a70d42203c35248d78e1e1b1c3a0825502962b0a444c6a911121c32398c8d105660ac4156858d104e0ed4335867110b6214c2c484c5099a1cc43a182eb15921cf2398c3cb076a1ddc398872f0d521c343958727131e18b4048807902ca001a3bbc3b50726085c4c386b904ba127c124816b0eed1ae61e586b90be626ac35745338c42189442d88530b8a14cc2c448d3812e18b2468c8c50d09230e26c88c2918b07c450e84d914d5230e0f88180917f161c4c847f38b4e001c47887f2916b144c4cd866291630e0424848a58a022dd449f489d8a6a0b8213bc2b1051209da445c583133922262c6882700ea1b12442c069102921b60f78b0e90d725d4034884690cf161c04b88bb08c9218e14f8b92904f0a844134839802a001a062c0c5008d20de283852515bd05260a486be9067268400348218b0a270a40ac7af029e1b6a403c20f045d18762e082df0c39026e1c6809b0759107620e8806901f00e4549480d841e095458b461d879e20321a5c61d0695203602e86808b9b11cc04e85cc900f14442de47fd8b3a16ea3fdc62f06191f7628781a7039510262048bc28fa711d424847cf883a1ef628b85bc8f4f0a6c34e405d80ba1a7a3d1c07b111d1e7629287ef10b6203a3c9c13702ca064a02ec69700ba1a3a3c5c0f705c61e161ab86208eff2bbc58a42db88460a045ac80e705b502e610480b88efb18843b9c7eb086915d613185748edb1c343b4c263162e01e4427475f84c608443c9444b88960e24592472184f61c84140475d86a629ec382474f88f6087442b473f81ee0a8417140bf86a6169405f405d80ba1cd6306872d80fa1a2200cc019000d1b2607b83f70d911b3e1dd870089b7134c2c4405d80ba1a2c15986cf00ba183403b868b1142136c32e472181ce0332385c09507551c0e10f87f2817f087c05f8bb506a51bae09e88f48da310d438746cf81ee0a644fa46cb83d60a7417046c985421fec49c46b580f20e64003432380260c8a33cc4b70962046c56a44a78cba0ece3f58ab2872b0acc34542eb85660ac439142b9826e0baa02ec69f00ba01f41d982b900ba01a41ca825d012e22ec58c43b38b0e0e5202ec6970d1e0ae41d9805d094e0cbc15c83bb072a1e9c3bc87170eee00ac245858d05361dd426085fd8a021f1a253c2b904ba161c04b88bb161a183202ec4a700b9139e270889911b5129e15c83b38bda05ac2c2825d012e26fc3b288bb00ae001a02ec3bb07660172245c31509ca0d121d9c5870d2901762f682b904ba025c02e88bb161a139c236812789822d4c2c4405d85720ecc253805d065e1a64015825d09ca17f41a383450632001c41f808f016a014c453405d84ba025c45d805d161a04661e3876a80bb09740158097016a122c08c88a900ba2e340358126891709740158097016a092c1238565107e059c1d6897117190176272825d0056025c05a82170b3a127c45388a900a62e340cc8349011a122c02e8566894f0ae412e832d094e1e9a1d9c2b907661a6412e802b00ce13942fe83428ce70eec3ba43b38572097419684a700ee0eca2e8c54b0a9219e2256c47509ed0ee61dc8766894f025c4fd42b98d2e0ae4347436f87ca0e4215cc6850ba20ae412b806900f201f42738395012e0dba15cc2b9143a129c216c3c70d0601dc34942b9943a12b415c865d0cce216c41685e1085912b650e82b90ba2199c339854100ee0eec25686ce8ce70ae41ca44e7878e1db215cc5d10746161c04b860d00ee01ec0358385107e001c1d6842b0ce60ae435a88a1095e139c310862310b61ee42e389350b2a089c38746b58cce1a0c3ec84e685730ab415882b90e8519ce42b847b08ee1c7436a8785095a134c3338588885b1c3c21687168beb0f4434844a78cbe1fdc2fa84a70e3d17d632f87f7053217d231cc3d10e2512b63ec80f7078e0a6417182ad0d361a4c34a8585042e025c1288863070a12b442b44af851212ba2a0c3bb0e2d049e10b8587012e0e142a08007024e215a319c3bb0ecd18661e387148c1b0f1c349460b87761ba22e8c5d10d0917d65b2869c8ba3132c59f85d10cb917b61dd86948bc327bc34645d18a4a17e216cc13703e6063a08cc0e102320b622e5c25d0aeb225c232456991f2091a2a3c2b10d1915162898aa489cf03dc54a82e3095f139c38744a78b1a0a844fb446580d22c621dec25d02d6161414e82890dea) (ReplayFast.packedGroup 6 0xa64028894b0cce20b43ed868a817b1a04165829d00a208fc06085c105be231416d84c5099a02f406c86dc817b16743af86db0dde1bb40a880bc85b7252c32e87eb0d0a08cc0eb42cb80a208fc17082cb0d01036606c86f4859703040f7819703ae1d7c37a80d905930e944a541d78ebe1c320cbc1f10d0902f6108806900f2001c0d1847b05b5014611f8681032e014405e86210c46189442d87b910a6075c42989ef0671075e4508339076a01d42ca8a870796171c2158746817b014405e83a703ad08ae2708658840712f426284cd0e8619643a041d7847e02f424486810456097406082df05c207a40eb84bd098a135c3cb875d028e198c0cc84730f39075e02880bd0b120526333882d0bc102f60288681017a114c34440d9897a131426686b8817b014411581970d0208fc06082e103d207bc05e867d10a622844a58075097a13143cb86a50de902f606c82e080a31a041158197047e030430e85c100a21894429894b097a131426680bd0b960a5c10140518c3a030411f8681032e08ac2e081490912014405e81d70d0e23544f082df078a1b5205ec4c5099a135c05e87050dfa1b04383802b00ce139a028c0c1032e08fc0a484890c3a1a04115825d05be0b843d085890cba1fbc16482cb0d0e00e434d858502d601445cb89de8597167410b825d0d82127c36a8b5108ae0b2c023858502d62e5c4d1824c859308fc0eb41498d0208ac0cb868904ba05ec03a897500d2225c0a4422b847e0b2411586210c4a216c4298339076a252c2ca8a87079612f426c85c70b8a1bbc37286e90856147c445422b859208fc11583a711561a12115c2c9032e1a0411f839505c2114c11584d90945114e03a8453125d0e560f88be500ea1afa164c1970d02030430e82170b3a128c26c84c5099a135c1ca86bf0dde1bb437282cb0592042420a858508e6011c53d841d0ace0de41a983e108c1065e340823f032e1cc42e686210c46189442d87b910a6252c1da8339098a133426b85950b8e10ac35a89ef0e8f1c5c38e8713012e247235ac6b50d361d6c3ba816b08511736340873104ba03040cb8777047e187416f82e103d207bc3a384bd098a135c3cb875d028e22d40cc85cd0f3b00ac52447479296199c41685e11296197442d80d983de0364406868881b3170416f86f90dea2a1c383807901b21eb2398c681032e1ddc11f873105c21884312885b10a616241da83390796136426284cd0dd2165437286ef11a61bb2398c1f10e8e1b8430387b90b2a216c32f87310b891dde069892f08a612ba3a3c1f103de1b843a389ef17c91d1e12b88068b9b16142e646c78b0a1b1a2bcc501179508ee2c2823a80a3085c02844c38af2130a308c5810c21069627181a48de7084456044af85be12ba2a2c13f0a8914c62c385308da70d6c1ae85be8b9b13842e646c784b21d1a090c57702411ad612b88668cdf15cc3ce40d98b0a0362316c5850de508ee270823a8c5305345cf44c38986202a127c585049d12be06984ae8a67167413e453184b619ba243c477133d0fbe00588088647002c50e409b8b0e026a0edc3630645048e0ed8122817b16a405e848713c102f62ce8457042e0fbc36984110802144c1a981a708ea0a0439084f700ca02f4298445384ae0ef603486b4832f065c2298299053a18b40bd85330c5213141de871c8c5b0b7426c86290db9114e0cb84bd047e030430e82df08a618b412e84c5099a172c10187a105c2188c3bb87b905960b241168047104604b401286c716d11e8626b84c5097a16740f4875d0f2e2a2c0a3841108021f741a9479784ba12f43cc8a030c051d760f4825d1706280c37e420384ba0b7c0db84890c461ddc3dc82cb059208b40238823025a009410186c7848a02d235cc71b0d4b1c7432cc4730cc5172e12e861d076a1ddc16582c9008e208c01280b5012e172c38b462d898a133435c4453897a167430e82dd09b2131426684d70dde1bb4372858508e6196436e862d0db62a2c289888711d212442298319027e0ed4003809b0dd118b624486210c460ed442d87b90dd2089c04b854b0c59196612b886a85bb13643514197847e1a04251817b05ba0a6414e8629077a16240cb871c85bb030411f8681094609742ce85890cba199c42d87d9105a0b840f481ef0cb208b4113812d0a9628b4343845705ba1a6c165816b008e00940c7465982f61a24314c257110a25d22a3c1ef0c5114ce353880d0d4908fe159868b0a8e08fc15682dc893f085c12e8821093e167436a827507dd0b7616e8680847f0ac4346823f055a030430e8217072a128e1458588893f105420884010cb21b021fec75d083a1c121f7c6d315161b021cac59d09b2133435f86ed082a09f420e8a7b121908fe11f8394847b18742c483b5097a135c3cb87a10e5608f4393423f856208fc34643398b120ed4262873d15921d0a11fc681055a08fc16ec49f053f0ed434a423f81a60ab411f828b8cce0a0e30288c30d0908fe10b80c10b3a18742e083930b120ed425e84d9098a133426b86e90dde261c37686e504de251c239823f06522b4c0cd838b087228bc0668282847b00ac4c78329068e05a419c82dc83af16240cbc79d0cb9030634e858d047a0a6c0cb80c105160ff40eb4197879e0acc11e88d10d160ac4156829b032e075c280829f07de1aac3a1874104ba)) (q (ReplayFast.packedGroup 6 0x20c624c883090a3214434d409d813a1a6a32ac6550d351ede3db869a8ecb1d9434d47818f021a6a46fc8e90d3518b6316869a834b069434d46c78d8e1a6a11dc23b0d350436086869a8577126415d46438c861a6a46ec499160d236e24c8bba91b32d4434d445b88b61a6a46bc9470d35066e0cd869a91a728bc34d48d196861a6a467c95f0d352316569869a91872a0434d48b595621a6a455cac50d352296492869a8fd312643f448a192ae1a6a44ec9690d35223e4c7869a910b233c34d417182e21a6a0b4c1690d3512a6254869a82cb059434d416f82de1a6a194c3290d3514a6294869a8a4f149c34d447b88f61a6a0b5c16b0d3515f62be869a8b07160c34d44e189c21a6a271c4e30d3516162c2869a89bf137c34d4177893205da0bac49902e914b624c852c82f312640bc44bb89761a6a25ac4b50d3512ce259869a896f12dc34d44b189621a6a295c4990a551e6624c8798895712ac34d447988f21a6a239c4730d350cbe24c832e865b126419644e9893213a2330c2110cc121ee18082ff03f209a23c6c15108ea1e3229fc4cd0a7d21c6104886290df164c3e3486d80b60d8a433c4c50675218e00588ea8f0b0c8c3dd87848ed309943b482ff03fe22ba42bc6670cbe20b444d8812866b164c19a48558056025c44688ad1031209e12d82fb03d20602409c813026a140c5264823856e085c13d42e983e20ba240ac02b04ca0662407c30505fe07f4457480b84160a44112480984ca1da2172c2b705c9201e00f8b8a8ff301ec116888f0f9626dc24743ed8b220fb42d547ed8a0e24f23efc59510dd0cd614983348cd308443344049845e158c02447dd80e20e6442147d3808201345bc44d5842227020e9c3fb09a906f62b887c6836306f40e981b08f430c145c882fe8af715ec42244c9897a22f426442e981ee0a64174479d87022a92362c7f7113604c4362434b8f8616ca155c34b05551e5e1c084948f0b136400582a5025e141c4be854b0f8d065601584e303291dde23989a4803709742c3809700350176005838b0752259421e805c86c70f8c4e2401380260d8c19343af829a2e82048c38d01220eba3b6c3f70c751da618282fd022222ba018cb6d00611d7e105800b050a23aa3aec0a900b22bca3a7c5e104491d0e005856f0e2d05660ac811b02191cfe41a8719862a002c4908495097a04b436d45d197461f7c37e4325864a17442a687188e63165455e43ef855a0fba16dc5a505b518ee28382a90b6513fe2c784ff0b5518be317863a8e3b168c13d85470ba914d62c6856b0cba199c32f885b0fb21fdc2e282e10a6a24fa384c583070a159c109823e8e0f0f2c4b386b08597148416546fd841604d414682248df313344dc46f79746172432046ef8a021bba37ac00b07f91bbe00584cd0ba21f1a36dcbdf0b111b561a683510a351b2643d85ba8c2b134432288530c2a162233fc67f152d1b1628489848d870f0c39e46c18d460f0c37446bf87a61aaa35cc84712d11ad6089881900b91a961078253049119fe03888148cc714343e94659843628d2157c2af13f21fe439f461d86ca1472171c2e30fda0fba11bc2370e2d185e07a86828bc30824105872281c3038416b45cd91ba1444474441d883a0d4a2e5c65310d9171e15787328a8f13d40ef852c8a6f2f4c52785b880cb083c032869a895f0f8c438449f8b461a7a0b0c1610255114e1508452893b0f2c3894489876a0f2c3ad44718ad613342a344578e3a0ca438b445385321c7a1fec4cd0b110f1601e869287670f2c3b1436f841e095c1374345897e0dba027c31509ca052c2498477108900b618a8345067e013c004802c872b158423d823e86df149443643578e9e0d5a11bc20d046d0d5e5e0885684e304c413843398b4e159a16dc5a712910b2e238849c859303d4539414f829e1c22138c1eb160508fe324885c847b19245d6423385661b22101c59d0b79064e2b988a481b301d434140c18ef2025c35d403d879e00f205ec0f510922aa4174406584aa2082028c06506dd01260928824807b15ac11f8233007a02f411f80c10d0601243408051059601d40c980d904060d5c30389ee8407080c37c4193847e0b24165405185b61a12024c1b703de0b84143827100ea1aaa01ec23f00a21e14340861d018208fc16d823d021210541d984bd098a133426b8049072a22742ce87070e0a1bf401e83fc80931054084859d036e122419c80750e3a1c6c3898bcd007b1074015840913c201cc09d8165007a01240c943b380a208fc1644395913a1b6a19cc0750db908f602880bd05b6228432e87eb0d7e1a043af88550d85014611f8051017a0b6c36286a9047a1b7c33381d70fb2122444e86f685b708fc19c82cb80a21a2a05ec23f017a0b6c1ca83a50f0a0b2a1d2c289053a0e9425742cb872a02f411f80c105c207bc1d986e10df20e9410182cb0e1d0ece16d823f0b2a0d5c32e85890a6e171433f861708690e9635586e10ed21be21cac2db047e0ce626c82c885b702f4028823f0d5208f4391865d0cce1654144885b0fb2171417081f103de14dc36f86f705961db205ec23f017a08ce31086250fd6214c119823d8b121364028823c817b014411f80bd05320b8445582db0cfe19f441688530fb608f6354823d0dbd0b6e14c8051047e0b2c29b85c50a96089c1d986068597) (ReplayFast.packedGroup 6 0x5d40a0813b027e057c39b86fb0e221b8c4ca87b90cbe28520afc03d0e2a1cec373815f0dfd06d62cc859b138e055c1a989e700ea04b4315859d0ab6004418e8155091e12f40da856b0b1200f43338715040a1cea0dac74b07960f1c3a4841106e60daa0bac1570d1e271c0ab800700ea04b4315859d036a129c15f84cb02ea054401e873b0dfe07ac300863682eb271c0ab81b50b3a18ac03a8175094f129c01e8714894f052c01e86e6857f16642cd8353057e279c461862b138e00f43ac83d500d21a0215fc9e70b32166c1a988c30c56071e24e8714836b271c03a862b0b3a088c0ba812d036a0ac41428945007a1f2c3738625028e2e1417041b5807a1cea0bac17b0c7d055e2cd859906a618ac4f381c7079206d44e385230ae6055c2ce81750bc2132c253858882eb148c0ab817b00ea154c2af8175012e06d44f381c7138e148c2b9815700ea04b42ce84cb0b12199c41683bb0e7a082c114417584b609345de82bf02e906d60da86888a47166c2cc835313ce230c0e3862b0e0e1eca0c5c3b50e2d05d608d817482af062c4824001800200140ab43b991c605ac4df832a831706d43668075029a04ec00389e7038e18ac4e3859d0ab61df40c5848f06221eca0c5c4e109ca061c0c585230eb226fc1dc477d93ce1c1e1e381c68d9b279c0e3862b0381165e26b86e4899f11745de41c78bca24ba0dac1c7079606d217cc11708b906d60e381b500ea271c2ce814102aa1eb40a0815502960f3c35580070d5e137c56782f90d51071e0da8075028205540a5862b138e167439d8007038e1d6426f8acf0e520be612987e8838f01d431581550282001c03486cc836b01d40a089e70c56156c247801900d22a7a03ac0750d12071c31585970b3216742ad877d120a14443f1849509220c441af85bf036a1c1c1468686836b154c2ad81d1039e07e44e681fd05f20bd426781b509d22a7c25d832b012a00c23bec59b0b320d4c2ad8511092212f424a83110c561674431820b0e0f0ec439d41c78c56166c2cc855b038e0d4c3a58511092a0c4451041c7838e18ac03a89c70b3a18fe01e87150e761b9c54e87e51429071e315859b0b3218fc1a985111352071a31fc62b138e15ac2cd85990b3a00f41a9873b0a221ddc13f8a868a471c5439d87310e510ad60fd868080eb18ac31f88fd138e15ac31f855b120a144424884bd0a46162432e885b00ea16742c5803d0dc61cdc3bb8255056a1c92291c9050a22156c24a8075062218ac37385750a451b361ea86b08a4707ec3584075938e18ac48285110ab6124425e856b0b3a18fc47e80750b12197401e8737153e095c3b9872480eb24142ad8511092a0d7c188863f0b3a18ac47e874b0eb21cec4e381fb0e0e095c03a81f10e521b343be85228c7f157c117408781a6021a315c5990fae259a1f3c37906810f961f283e70acd0b2e31f82cb0c5524ee1bc811708cd24de21c80470be20de41a3493587b20f841d0492189be11cc490493186520ea2029c46300a6117a497c4110b7d24ae4a688eb881a16ea42ac11508d10fc628083f0883f0b7c20f42f78b260bda057c265015d1f8608888ea8fbf15dc3ef47a184b6215235ac2590f411a5e02186b48bcf10343f04447888e179a212c4470849108622384208bd7111c2f5437f888e0dfa1bdc44706f5110e22384428883111c220446788ce1a5a230c4610d2d118e231869688bf117c34b446988d21a5a089c1130d2d045e08b869681fb03f434b410182021a5a081c1030d2d10c621886968807100c34b440188021a5a1ffc3ff0d2d045608a869688b3116434b437986f21a5a22ac4550d2d11462288696887310e434b443b88761a5a219c4330d2d10de21b86968817102c34b441188221a5a1b9c3730d2d103e20786968213042434b4415882a1a5a206c40d0d2d177e2ef86968bc7178c34b410f821e1a5a2f2c5e50d2d249e1b28b088a7f07c429f49258a162482491c511118524762c18329096d237e0a3877691a70a9449d46558a1e1952225c4b111a613b446f423d8072112c11e471988ea1c6248ac3d30d011fee28084d102660c92057c81902ce02bc456462f8b060ca458f43718b0a2eba1aac355061a18bc1b843f1899a16243e3865f0a92226c3fb84830b660cdc1f883fb0ff5224e12f8892922305940ca490f89ca266222dc4e308b5243608888ce9217138c01586c690ff002c43f490788e6159a481c09300610ad615a8a2c8d7301c435c48fd84c22a7a048c3290121148e144852291f7206405a48f988f6161410c8566851f082c147822491ef167441d48f5915e09f20ddc1ed163506e60dd81b90a790bc613282f1144623ce04982468e631494005873104ff09fc43f48ed84ba2082455c16f115628f412441a9854e2d9206fc2ff03aa037c4b74161843a06a40b048eb83fe289a390c005034600e439042518b0a0942474c3850b06159a3edc5470af91a6e41f809704b62db225ac1650969132615387da8933126426445478932151a0acc1590d351dde3bb869a8e131c2434d471d89321c720cac1950d351ae635c869a8b9b173434d435786ae1a6a1cac3950d35222e445869a91cb2e7434d482190421a6a471cbb10d3508ae115869a8f271e4c34d44e789ce1a6a33cc6790d3523865a0869a86130c2434d40cf819e1a6a127c24f0d35))))) (q (q (q (ReplayFast.packedGroup 6 0x3be04b8ae90b0e0e14196807b075a20fc13788bf0d2e078407785f0830b13940cc415985ce195a093c259058211745118a0a823f0f941f440cf848a078402385f1019d044e089811980fa0f12089c2570ea61a7a055c3c50d3d015e3f3858880371a5400d860d01561a542c3809704ba015c41f88bf02ce05ac08988a7008e02bc077832d0c95044e01280cf822602d202bc6950156161c04b825d16da015c0898241114d02ae34a8587012e09741378565015620fc1d68b6d0872044c2b440ab8d2a025c3b280ab08da15b409340ab8bea1a5400d825d04de158c41f814d0231023e0a68006803f19742a684a08027004c0558158803b093c3ac4013803e097408f8013012e161c4df88bb1071004e00983c704ba047c0678a23003e061404780130726061c09c8a4b05ca04ec09b812d003a06342f281890e0a09cc38b418d822a1ad20c4c3b50025061e00f80151346061208fc01f023e058c498411f82ce206412e80b481ff0b0c34f401380261a4c07f801f002a21f207fc01f04ba046c47f8a23019f0b044794013803a007c12e84bd0312090c3d084e5065e0054009806b023e0d041b680ff030e0634003801f025a007409b81e7055a0adc06782f10ce6140c36742f189021e242d28740819f190442d83bb019d079e088825d05f5063622e837f000e0d6c4f689a081ff00743d0832f06820974035811506f2117407f845913da20ca0c2c25d0309061e12e82c30b0220ca08fc06b09ca1e8400f8187031212f41838019067a0c3c08e8137023e1e8400e801f025a0634088881908ba079c28f86730ada11b43f888b6831b097403b803f0fc20632139c7010ba21cf208fc01d022a2d341cf807708d2118401f85e3088a1f841a8845d008e14ac0f3401384ba007c12187a109ca00543b383bb022a02bc08f8093107e0cf400983270fc20d341af8611088a118208fc25d003a007c12187a109ca00541978115015e023c1a087af000e0de408f81370c221dc43b587150dee1bfa121c01f030e1a441218273002a007c0c3825d000e047c45f824e84e709744df824f877e1d9a121c01d065a2ba41218690849b0efc38b4243877e1a520c2c8ad11f5056600f825d030a009422e8246815f00ac05a401f803e1ad445e80ae81ff09741818b4d1445007e00f83bf048603fc0478163000e01ec121816701fe02ac0498047011e007400f83a3065e058c1da8759000e005c1a083bb06f103fe00f824302ce20640b1825d016a2db40158159000e01ac07f4159877e007e0ac824302ce20640b1801f003a097412680b5169a023c04b8047065e1d6c003807b002e1d9c1a083c706f1093612e802b004a1fa43ad41598486059c40c8163003e097412680b516da00943f4800700d60562126c24302c6023c04b800700f60562121c25d05e202bc0c78025031b117417d415987961d9a07fc3b50eb1033e3bd8a530e7903061ec8440803f0974139801f031e02bc12180b4803f09cc51180ff1699007612e816b049e00740c7801f004a20fc467401d849e097400e8025031a1edc467401d8f2224bc08880430d8e12f411d812d049e08540b5858512160974052891f11da22fc12682ad0586023c00e8937000604dc23d81590a3e14bc1a7835109da13cc49e80cf00ee00fc513836d0e0a121406083bf0ec51216280853b0c9e194442d889b0fee12144c285490b8a2d6a382c71b0f0e1d04382861f8a0e187a067c585019e0e742de493d872223e249bc16b04ba247c2c2824d1263023c41c492f919e247e10d82191071043623c84ed11d2043231bc3850afe18da487c1130202011a481c11306f2119a477c47b02ca2472461c6a705221aea253c59d094d14d615985348d431ac404186a0917b07dc40c488f88e613844b084b5000d217e43a86ad04be1a8a0a6c14d121d207e23984908f070984435470784b2179435a870706e3040c51182fc864b1424192421584b205ac1b8409f842a027a364c7830d91031610f80c511e90c9609a832490271334409480f89ca22f23f4c58708ba29445d341d580e2225c421417983aa05e234bc88d012e1a5c45344e7881a16da11dc23b011e139a3f1c42b06da117a3edc2610fb5049623984e1029604923edcb5708c917fe0b2800682fb17fc0be4753841e1d4a3e0c2930f911df6231835b08cd1dce20885b68b4b247c42f8a528363097c10882fd05fe288c47780dd0b4a09e44ba8897036111c615e84708e1315c40c1470788ba045c35a4183899a060c2c446fb899a1b364a581838cce18140c1447184be0bf417f81031445060e09881ed03050a1e14382b108e118fe0a888b48c6f10dc1d444eb865213aa28cc34d06a21462315c583065227fa300c65d0fd61fbc40f45a38b46175c13d87db0bb117be0818117008d150e28085790ce216ac2a1854907fa1f0430d44298bbe129a006c47302961384214800c8bcf15fc21b85d68aa7203c17e8117115d148e2c6827f84fe28b2253c5e70b751076200841106a50eae04b888f06520eac0b88936872b01044814239812e096c08a80b50d36009c22e826e844b082409982a7047208921b5c38707fe1e6a18ec20f0b0a159a186ca7b08390afe3b986e0840b160c1c28930836b17bc18641758b762ecc3eb415f872a1c220abc40b07fe0d4a03ac0750c56271c2ce8157036a) (q (ReplayFast.packedGroup 6 0x1a3a336c6c50fa504260848682847b07e41824037806e08f4336487b87ee18b603b86828b4b01d42d2410d852e04320d2c319034902462c18090821b0a8c086868283c3238c27084730c5a25840f0419d881e1a0a0b6c16d033a298a43cc26b0f6d21d613083bc821f043c34148738d1a04cc147486985be099443a86dc909b0a5446347c9852a1f22334c5e3042219a415e85a3033e10ec2f7868690731794273482984be1eda411c6d9000d208610988688f1b0e1c3c6439d8aba0e72408c5df09cd20363c8884485eb0e14442414783f2051a048c1e70122001a018c2f50061044e08a8750819f083c12b811306de033c45f4809855a18f455d82fa8fff079448742298f7208a23f8c751042e243235ac4f50d691fa60388399000d1f9e104868a8fc7006c39547dd8d021a2c34787cf80261a12120c24111f221123e1c15115121252209c4130e510e761c3839d0f0d1e362ae80850e422caa36ac5990f191b1e1b0836507411a1e36386868d7b1af4343413f827e1a1a0a3c1470d0d06de0db86d4821b06dc086442f836e10ba0bac1750d0d1ef63de86868aa7154c34347b78fba1a1a36cc6d90d0d195632a86868e431c8434347a197b61a1a0f9c1f30d0d00060db80008f3b237c343479790f21a1a3c9c7930d0d1e4646c86868f1b2ecc343478990f61a1a30ec1b70c391e1e5ec868687bf0f7c34346638cc61a1a05ec1b701791dee4588686845708ac34346f38de61a1a15cc2b90d0d1dc63e786868ed7203434342d985b21a1a05fc0bf0d0d15162a2868686eb06dc1ba47618ec21a1a01cc0390d0d1da64ec868687030e04343442388461a1a243c4870d0d03260db80c88ecf06dc57c476590e61a1a3adc8c10d0d1d5e4e686868ea72354343436786ce1a1a3a8c8950d0d003e00786868e97283c34341a1836e068238dc97b0d0d1c16496868682bb06dc0ae4035806a1a1a019c0330d0d070e0e18686833b067434341bf837e1a1a0fac1f50d0d00fe0db803e834f069c343451d836e14720e2c1c50d0d143e28786868a1b1434343451b836e146a0d1c1a30d0d07e60fc868682b706dc0ad4201836e08020d7c1b7035d06ce0db81b28e031ffc34341cf839e1a1a0e6c1cd0d0d145628a86868a2f145c34341cb83961a1a0e8c1d10d0d05160a28686826f04dc343413d827a1a1a0a9c1530d0d07f60fe86868dff2b1c3e18ba88def0df4233434b86961622375c6eb0d0d11f60f2852c87bf11f41ef441f883e1a1a1adc46708c60d6c1be44e989d21a1a0cfc19f0d0d1b4e1c2882887b30f6440443178652160c27181e701220c5c00340ef80361b9c37486e5012e238403d80ef107e2462367c72500361b8a364c5250c0108f611e8686841b132c2b88589041a2042363c9cd06010ef61de86868d8b016405a45cf8ef21dd43a685cf00ea17942dc423d881e08f235ec6bd0fb61c5235ec31506d61e5a09fc381092a1b6409f887c88bf132c22f46b784122aca35ac79d0d0d144e3bc87630dae1dba261c4f90a261ad429e445f89861fbc22f4333879e0f5435b874d0eae1d24199874a8d6f271c1e788eb0ece1dc41a681fa8c03132c2b886010b111ad60f686868d2f07b4587467383de19be26688c88c8f117417e46438862118a04ec127013918fe22c841c8c2313e4283849502a30544343415582aa137c4cc45cb8c2a172a1ccc3990d0d179e3c686868b4b2a2c34341e1870a0e24595832b113207822c7c2a90d8915ee20685bc8ad315b45b9414789ca051c40a44eb88f2160c27684bb09d612ca295c50711a625f2290c63f0d0d13d609f868688ef178c2d0843308ed13ce0f6883689d301d444344a7828e1a1a250c5070a79027604e882088bf19745d44333881a2c542bf84370bbe20ac199845e89231af434343b994ee1a1a0b5c3b902d6190a225c4730895121641a84e68903163433886530cfa16ac29d85c307d61f8a23bc93b146d10a636f86a903ae1c8a1e6c6a10d4d0da604f884c85cf083c2b08557070a0e241c38847092212544a48315063e001c19584e902de0b9c531430d899a04d400586da821b0da40868690851b1c9c00986e4821b0f3434980d30d0e0a34193894d08521b2441d830d0ea2146c0418711026a133427c8b2711ce1c9437d89dd04321b8c2c2816f02190c364a6841b06d60c32146c68f08ee0f34349848509421a2c482868700de020403b883b0a3613bc27880071046120410c86bf051a082c1e987a510c61adc25f88e88943106c25044858d26106c24284a180ee1b5c3d244858d0e1a4c23b85ed046201dc19e848507a61ada242c0b309030f4c353447781061a4a1e6c6930d1e01dc1e687a5064d0bc6178830086d30da434944598b322eaa0ddc60503750da61e8868f01a617940878245094e16642cd8353083616fc3698369117201bc1b180da885f156c23c85b917a6146a1ecc8bd0ed10d7e262866e869b10dc2f3893b12010cf61c2862e864f1794495430f87c603a422042258ae20892178c51f15750616131802b03090b9e27a84ba85cb17942df42cb88ee08742b342c3859610ba139c075120d093e2f8888c81bf037c17e412782d6138c09342458bca23aa121ca090dad09061c2855704aa01f42bd41e789c623ba0f0c477101d06362c7852106410626202859b070e191a0c3c40512b5) (ReplayFast.packedGroup 6 0x14413e407f88f2144c2be84bb086e0caa036c07f00da001a07ec57d08fa155a029c46300a603f402340d381a61082212c0d3084902260698088811b034c046403f81a600fa01dc0d30075033606980cc8197034c06540db81b61a0a07ec0fd0d05105620a86828807100c34140fb81f61a0a01ac0350d05035e06b868280e701cc341408181021a0a03fc07f0d05035606a86828217042c3414107820e1a0a20dc41b0d0501be037868280db01b4341441988321a0a061c0c30d0502ee05d86828b3317042f544478b82111a2c0c5c10bd1110e2e084428a5f170429744458b8211122bfc5dd0d3d15f62e9869e8aaf175c34f45338baa1a7a294c5d90d3d10ee21d869e8a4f178c34f45138a4e1a7a21fc43f0d3d0b3e167869e85a30b4434f42c7858e1a7a162c2c50d3d0b4e169869e85ab0b5434f443d887a1a7a27ec5290d3d0af615e869e859b0b3434f44f38afa1a7a275c5a10d3d131e2cf869e895b15fc34f44998b021a7a114c13304510dd610c88aa86670f0c19940ef84b603ba0c6c4fd031902f614e80bc806f0dd401b4489898e13ca242c50b09d505ae055816a84ff15cc13f42f784160bda23ac0750909112e2688696886713d43bd43ab89be0eaa192c2a506490036131800c883b126446e42e380ce0b8a207c06712fd10262d3870282db13d40b6409d84b202721d3c21d0e4105562398154830b052c0c243638b3a23aa1a7c0670ff50d0e23a892481f3166407c42c988ea155a14cc4010b350a5e108878c850b161c32c41dd8e1a18dc392410583de2aac1fc40f98a1612b205fc5bb0b72143c20e40ab8036238c1d1832a814f10cc34f403980720f3c349806707a60f0c18980a703de02fc055850701f20fac207861715c503e634986d70d2902fe1b5840d0f36158439f40ab87a60f3c349803907aa0c4c1e180a703de0dac18a80670016144c3bc840f08161a0c1a980f51196112a01cc03900ef18dc34c4039879e1a4c05280670d3200e41058077002225343018862807302fc34183cf0d261a6414d80ab00721d12055c0ab0d1902fe34c80f500ce002c33781ef099a1d7c346807701570f3c34980a50b3a0042053c06706d60e04244840b0e320d4a03bc29b0d39004634080bf0022101403b80ab01f21bd433385f7014d03e607c80f50b5a1a0a05fc0110d020e1c34f80bf0dea19743f587ef028a09d447c8405070e0f0c18986490d2a231400340bf80221014340807701572a2434c40779076080c05540118f42004403b83530a2e1a04055c68307a62044055869e80ef00443d0868300ee1a7c34080ab85921a3203bc50f122a2042008c7a100ee0d4c28782030af6077434180f7034e143c033800b05be17ac32a84c51192015c0f482ad002209e43b28041019901de20b87bc80cf0a5c14c868300ce2a7c1d3803980722c9a033c7a705321a0c14b80ab006a04140338039081201dc1a780bf068501de14c86830156041414b80350f4e019c204859d0ee1019e08280350a661eac06d806700ee0d8c30683c50d3e177c23140ab850a02ac34645338b32143c41d86930c1a105401e85bf0497177c34f40ab8f4e0a643418297116e092c3cb850f122e23dc055424b85321a0c3d3859d052e092c061877084970a6434188b70f4e0a5c01c8533122e1a7c1e2806b1649037e129820f0d4a037c125459b8bca166a1b3c3610a39074632e81cd8fd60516345800b0d6d00ce003804103e600cc0a281d0802307341b381cb002200ea0f5c56d099607ac46441ab87ca06aa31bc4cd00160a5c42b85888c47212446486230fee220214dc29b001617e637a85fd0cce152c41745ad8b82177c3fa4437886e1a7a1a3c55f13c906ae0d18280818b141c1528a43127d02d60d580c4814701041bc8027068e02d436283290145168e13083988aaf143436c4505824613da257c5e50c7e1ff223bc3fb08e30a9c4944339842e0ce2203c4070d050fbe1f7875a87af102c4b5434d82e212ca161c37306a502de0cf85ef0f11020e11183c307aa0f4c05b800504260b0c34f85e307ae162c2c9834d057a19842d18083095d02de11183c307aa0f4c238869f0bc60f5c2c58593069a0af410886610b461c7421d8557016e08fa1a6c73d069a1ce2238c223108a0b0e34483c307a611c4304865d0cbe1fbc42d87f70586221c29282a9027a224c44c868a88e313142b683c307a6094c041868308e2287432e865f0fde216c3fb82c305520e62238c0830d0614942c6867f0a0e0aa42d685f90cd50f5e34483cf07a61a4c1eb857f0c6e0cb41a684770b3e22cc58a840b0f690f5e1e183d3014a0f5c39e86090cbe1fdc19a84710eea14043e4888688e31f340428071110a001a1ebc0a50f9a0f4c2f1856d07860af410884710dd219a438e8a1d0a0e060c2ab865f0eea1fdc40e879a858713142b6858d123613ec49c850507ae0b0a1a6c5e3069917f626685fc89230c6424844898f3622142b083891045112e26f858306522294225401d8912007246ac3c30ee9166e2cd85ba91a702941e18376918f059409544b591ca12d42c1832a9183062c34948bd876a1ba245dc115145122de10f821d068522c639986010de1226630086848edf1e143734577801615dc38643b387661dba3b8c77106a522560058a98910f020c3414885862a0dac35a47d3878a))) (q (q (ReplayFast.packedGroup 6 0x15f42ab82ad03ca0b8448786270c7a14fa067c43703e20dbc17083cb0c4a214c067876286df12b4156836f0aae127c13f4453886e12b414e828908a6271c35b857d080214da229c4370e8a084424f81270906243c166853f0e66194c42983f8817f1a6426980bf0262140c2e5861513ba147c31284f30d960ab429983b5138e1de205fc69d138e02fa185c6990d261a3c27f828385420fec28085b3050619d2072c6990d1e13fc2ed824b0616039438f430b8496114c18586928bb71a6434784ff0bb612b421b86db01ca1c7c4e386b70c7e155c208840103ca0d4c48785130a7e280430440e58016039236dc6990d260a84185c66f07960fc42b6830b1129176e347869909fe1d0c34480e58bb604cc07246bd893215f42ab890309fa0b5402346bb852a1cda35bc24b138e10dc31f84630ffe155a352c3cf0d261a7e443818e89ff13fc347817f0d26221c045466f826619ba06ac0d5008d0aae3fb82ab0b651a5e12588ea89ff13fc34e89c704961a0e20a85ba8a7f10dc233863f06da147c29f40cf87f20ed439980cf0ef101fe27984c700fd0d3e443834e8c8f1d0c323889489ff13fc342466f89a6002c03386da8b3f127c2cf44ff81b20d3a06dc49f01b50d3e3478699069e1a22185c56f0e8610dc3a342ab8fee226c59785ab09fe0c2c2c8859305550d1e28f863e84930794168804680ef096400982b7037e01dc2f740a181fe149c12c80130932040c2f78167115a09241a3821b0bae10dc050465989fa243a049c0930ead191e04b85c0833f043c29382bd05fd03560cf80d504f1190e18282ff0c430b1c3ab41bf83f2096417d40bb817606fa2e3c5570602167621d875685d3002c17487e5143913be231810101950c3e50a87bb102d070e27784ed0335036e10e830e8187030c2d680db115e070c13c455f857a14ca2aac3290c65154620081150c85151e2ec85568983029c2eb42f987720be41d2437586ea001a241c49f0a5209ec2ab854709e5049e10880ec80cb049c032446b91ea02ec02340df81fe126406f445b877203ec08587570c8d10a60858046874b0bf417f81f50bdd0e7608b8a3a859f07fc2ec41b7836e034a159c2ad05660baa076c49f059e03b21c6c7150f460dac35e84f507021b6443e435f898e155a1aac0ff093214ca183c43b0e150bae24f865885c710ec51142b1886e155a143c213108509fe2e38744834b157c2dd417989e6144c26385050975057e23984f3103e147428984c7096218fc19541598a660c0c27e82008293002c43987bb09b503b60cf827a8007000c5948179100d023e1c6808e817b06940484077842e059c0ac8ba480bb1a7405e805d0d1217d4033856b078a103430185890d3218dc03b81490b3a057a03bc3c500722c34340405d817a0f1402e840d129a03b4344806700721a04035807b000e01dc0afc56b04061e1c21184f9070e061c156830702be09fc3cc84d90f221bb213fc87110c61cbc2a5827f11f1057e266858910c6197c2a68b3481ef0d5424140ed8d3215ac266858902921a2202ec0bd00ba022e0c7868080bb0f1405e805d0d321a2416f808b01ee15ac1dd85ed01da1a2c1c2801b11ae057c1a240ed85660b8a045c59d08360a1a02ec0bd0d320f142b582df05d60ac42c4855109b60eec04586e901da0ca42c1805c85630f1434682b10cce1f6454a862c868b154426d83bb11c21ba2175c2eb0776006a175c68b0c5a0bac0bd80a5074a1e2a02bc4cd00ad0a1e2cc85ba817b02f41e2807d04830c4c340416180fa031e1ea8680817b1a7406380bc82bf11b42608b52818f1a7c063411980fa1a02063c3c50232031c3cc83c5129a10340af877500fa0f0c34040c7878a221c08c894d081a01f442286810272225c12a872f04820e743c3828711aa1cbc1598681078a0b7c218835f07d2188442589bb107a1d042aa842302c2031c0e442878d060f12120c2b3078a01f434080f50ad619ba08cc8870ad613342c486650c7a199c3ec894d02f6088c08c829d050e0d140f7895d0ce6090407a8428823315ac26685890cbe226c33387d90cba216c4a6840d0af601f41ce84f90d020e844dd8307090611ac2a4846d08b6203436140bd8d3a15ac34b869f07fa0f144a6857b09f2103434b81190d020b7c333865f0fb2226c44380bd108a0e741d08879060e23e446e89b48d3f046448a462b8c5603b234bc1190d020f4c34b86650c7a1bb408c8681078a10344a6857b09b213e40f8853d0a4a1a0a34bca150dd91a0e1e1815f0ee919be14e80568cd31964330c55d16ba102c4a746598846211232ac43708cd19260a286888c7f10dc256857c8c6710dc256882a8b3f12642cf46178b261a322fbc20f142507ee0fd8a248bd713cc29945e989f2246a2f1c4a50d75177e42f86010d51177608783048bb30b1c1628046863b11cc18e45d7893203fc2ab417388f605ca2eac4eb098e0d4a0d0c767034212ca23dc47b12110bd61e3863281db0bd407682048ba705c40d742d987961a4a123c265020e0c120c7c0390d11058e0b1802b05b2063c0498b4d1152091a2e0c4ad086e20f22d6c03501b506fe06d81bf04f102060408b2a899320b426445a180de0204003459f859a14ca2cdc80309910c3e0d183a701860a0213ec30f04f911f624f82cd0afd03b607684428843147c29440518ace) (ReplayFast.packedGroup 6 0x22ec08b8895006a288c34c850107fa197c3fb8105070616ac1f585ad00b603441a885190e01041635381050d550e0e2c986c284f300cc2ec8527017e09e41ce433b864a1a9a13fc593052a17f213cc699006602fc13c83c304fd0bde43685ac84ff097c07f843714ce0af439e87170b260a4213cc26504be03fc21b8a67057a1aac46185930bf9089627583ff070e2d5406583e8833f0bfc17e81030c6105f6293849f0aae156424140cd8a4e127c05b827b04f2087c066414384ca2812082c7b9114502fe34e8685017e1a6401981310a12149c2bc89dd0ce2194c27987c10896147c0828533093e1a32082c509026215e433887c1057a1a3205fc6850d3200cc29380bf01fe037c34483230842199c229860503d227ca05fc6990a0205f42698033033e089408283cf0d26050c38681270e462c0414a85fd067602fc53341438a02134c2938571143a09fc32f86650fee18f43e482f70a52147c29e845f03d213f40a142f7824e0bda112c17d0066149c34c82bd0bb208943918b01020a0a542fe8a67060f10dc1834105820a2aba112c0330bb20af434c8501014a149c2b88a1d0cbe1fdc11287c905ee0c1e49d831285ef10dc3614225820a2a7a0cfc699014a00cc111842105ee09a41e78105033e1cea0bec69d074a0894019817d0d521a8c293878501be1a9a0bec685074a1a64183813109a607b42c7817c860f0e0c1d28033022a089429383071112096c17f4307860e1a621c1c225070600ca1d2c225074a1a02229c10f0601108609982a70ddd0e96019852707060e9412d868a870703fc3454291852217f2112c2250d090c1e2698324844b0894175c7090d310b4611880ed81da2752112c2250d3908de27984c70a2614ca112c0330d3208dc112812705661aac14a85930ae217f2159c527022a098432142258d0a1a6411b82250d110aae289835284ff134c11885710a4e2874280865f0cca1fdc31e87c905560af41d28269022a09fa155c1490e1d0a261bc8854846f08c40198105046e149c14488fd07490a2629382c70eae23f42ee4237806608c408286990d0a134c08785710a4e287428086650c7a08dc13fc30103d21d5c29e843b084108de28084d30ae2287432f8667105a043c29382df055a0af416382c50eae09fc00782ab046e0fac21b805284ff1c543c78804846f15c450e865d0fd6003c11b870e84e3149c08a825b01fe0bfa128c4f30bb205620e5c4370b821d7423141438bde0c02093c527057a084409385ef06021674241404d809a19b2082c033021e221c293862d04d21e24310830480af096c22d40338066015c075c9c70d2d0396008868880bf271c12584e70a2e143c07280ea80af00cc347805f020a00e402b81430e3e094439941438d1e041434c803300be050c15080f50396142433981ef10ca2f420e5c18f05420c4c1ea83f10ada1dac2aa8a6682871a3c082803904aa00ca02bc68f020a1a642b8805702860a74183414380661a3c082803904e2221c38f40578d1e041401c82710e3e15c4019805f110e03d40e586990286015a0e5c231056609fa0a1c88702860a243a2884505d6127c0d183a705a214640f981ca84e31a3c082869904e200ca183c0f50ce509c62b8831306621a7c15083f084ab221c344425184aa0752082c681020a1a2401986470d3a1a3c03385f90d3107962a58862820b01f401940ed839a181a075c353014e03b42a740338d1e017c34c8693079e09444e3824b0d0200cc31b81d7074612b421b801b0aae1adc1568415053a041407541d7853e1a4a019c05f0d260f3c340845300be094434786990d260f3c340824b138e1294255803307f203ae0eb870d04e2098c0754033849610dc4e3863f095a155c0f2890f08ce0db428f83a3099a197433287ef0c7a14ec27c80331206092402380eb060e098c2b484568067092c21b89c70c7e12b42ab81e5121e119c35b841108020e0c138837d074e00ca255c4cd00ce21c434544a58d32017c34983cf0d0212941da85750e2d129653382d4861718dc34442d78642152457b4251953e1a6402f868f0d3a0c2c34983cb0a020e8c00d82d705420fec2d9867110a60fe439383fd0c12094444a42d781b2225416b430b8d260f3c34086930616114e1da801a86171a74533830b05420fec213c4cd0a020d2a185c0d906150dbe0e885888617299c16bc68905ab07441fe428385aa109a138c24b138e12b421b86b70c7e155c20881e501c21f4437b4249886e12b424f863f0492155a128c079012103ae25684370c7e155c0f280e105ae03ac05740ed881a01ac27740cf814e155a05fc5550625017e34284ff0d321a3c067868101ea0944138869909a6033c07686810d1e02fc27f808b00be092c14182cd0cd2129202fc2710d32134c06780ed0d021a3c05f84ff01160c2c02f82828617271c475428383e203d43a2828911920f0c189856d0aaa1de2138c69909fe1a3c067868101ea02fc045887904a30a74268827081db1a3c067828309fd017e24c820f093e0b342cf8085052e2d8c38d80ed0846001c2b3805f0a5a12ac12842838d321a040f884d3054203d431140e5893e23aa067c0bf00fa1a3c05f86990c8e134c25140bf8d260f3c34086990d261a3c27f80bf04960a0c34e40bf81ca1a4c34784ff06161a640f880bf095a10dc22980cf138e)) (q (ReplayFast.packedGroup 6 0x2bc009825b0de20e542f2840d0312118c23480a3088902be1e880bf079600d4124811506621b7c39985e5081a11a405183bf0fc5028e58a83590efd027e34480110ad61a640c180bf013e1a6409a8503014600d437a89dd0cce197c416889b10261bf408686f1042a1d12051c733021a0c3204fc09f017e004402e83cf0d02028c1468748814700441e7868100ba028c3e7817f076a1b3a051c69903ba1b7c39980b302fe138c2f2811504ca028c44f80ae816702cc34c40bf816e00442b580be813f0f1c3448699013e0c3207bc0110b1a1a644e586710c8a140c292846d097e03dc56d41b98b1a196c2e2842b0a3e222a0dbc1df0a5d06d634c84bf0022149428186410c9e19ac5bb81b9127d06c60cd81c3123a078c297417580f203cc3d6417395d21c5a068c3450dc902fe118836e813f043434e403580220174347401d895a13ac21e8556802300741e9801101a21a6405f801d02e600d4340807904c20fdc2a1812d109e08ba01ac01105be034442f801d006a1a8c0ea83c8806b027c068801105be217c03c87e9006905ce00e80d1078e0364350410b82161a32068c01d07a6034207dc1cd03fa07943ab40d1817e007434c80d10d1204cc269800b0b12197c3fb889b078e14042a186f908de0fb41fa83d10369034606880bf0d32007434483f7054e0356005842681a302fc04f80110d32034407d81730d4e1a8c0fc80d502161aaa06ac2bd01aa0bea0b9c1730216041c31686e70e760af43ad41738c5a1c52085c59300160a4207dc1730d01035615e80fb021603520b9c01104ca1a12098c5d905fd02fe01a80bf0d39040e271881481bf13cc23c8513096502fe04f8011151e271c0ba40b18cba1fac324409f813e1a6400e8131017e1a740088a8f016102fe123869d00222a3c05f40b1813e05ec0db81b109e6004400e89c7016102fe00e89c7020502c62dc85bb0c2602c43eb80df0a6615f416382c508820e140b98484813f1a1404f8247036206dc00e80bf0f62138c1dd83d307921acc10281e706520e1421e823f10ee1092123c1b7003a02fc1e98246817f02fc0db409f836e06c42798011003a2a3c4e385bb085e02c4299857d058e030404f826f02060a1c474426f88361832098c4d3026218542a18653089a1fb2136c0fb085106de0db8688849f127c2af41b7836e1a6426683250d3906de0db82a3061a1a62124c6e700261ca20dbc011138e2a3c00e81b7079200440d880b7138e2a3c34c800b09e6041c07281830a06002c1fe86670cca20b431e86fd0dc20af4178855e848f0f1c35041e58bb203ec17f41cd85fa0c1408585d8836306c448a801c836f106c2dd41b1817e06360c686988287004c0888142831b02cc34440e5820e099454782ff059e091a008c68f003a0f4c34080bf002101564438a9e80230044185869880231a3c0c68055003a00440d880e50ed62102072c1b1138e039430640118d1e007400880550d320fe433387d904da073454f81b70d7e1a6426683f90cba1fbc2b88a11101906de0db8688839b1cd40dbc8cd07f1004634786a5031a1a3c4e380350c5a221c008418d803a0f4c0c6869c83630eec00d868a833f0734335418d8d1e007402a86990d020a6c30683d102fa0fdc15084270ada15bc2b8801b0fc60c5c393417d81b21a2208bc1e50f8d041620c840706a5040e5e985b9036e16ea008c0110d4d03461c98034819f095c1de405580aa0f4c00e40558d0a1a0402a80bf80fa00d202ac68f0d3219bc344404d812e2db441f826f05060b4c12740358c1a0072019c4fd0bd5007600e8035006601344e3852705fe067c29484550b7501360198527006a176408b801d060a03fc4e388eb017e015401981170a4e19543408033022e007402640cd8a4e05f41718452817f0c1c469401d806a00cc00e852704ca1a0416f8332816316e45e980b0803b02fc34c801d09e62b9c342401d817e00d40198527138e007429985bb082202c42dc40bf806a00cc29389c7003a16ec20080bf0a6e14a205fc5270876115434340b189da146a00ec035138e00cc29388eb153e00d44e380330a4e0bb415e8699017e02c400e85510c7e1df406682aa803b00cc2ec85270162240c00e8034816300cc01a89c70a4e02c2066c0cd15ce174443440cd95ce1b8205fc033006a149c17685d9017e240c00e85510efa1b541a9401d938e23ac00e40bf938e02c621b80b0816f133434c40b191d6075a01ac0350d39028625682b0806b02fc019803504b2028405b405b8d8e2bc201ac035017e00cc293869900b602c40688371016f00d4019852705fd02c602d84cd0a4e06c444a80b7019a0aa40588303022a045c19d8249064a0fc41e0871681630aa424f85270362140426681e903fe288c124843b0a52155c28f84f309420c8416b818d016219442c887170fee0efc31d833707f606d2066c1f90aa502de29381b100b613341328053093e149c05b878904f6040c2ac80cf0199016e293810f08a607e402d82fe806b00d401985d901fe0af405f85270d320e74068c25f0d1a225413f4035806602fc16385270d3200d451185dd00b7133412f8053864a1a2201ac0330a4e02fc15e80ff058e17641628279006a0e7412f8895022e1a64266850107fa197c33287f70c7a014c23383eb06da16ac29d858b068d00d61ce825f1446) (ReplayFast.packedGroup 6 0x18b43404065878e00d202dc111114d00ee05d8756806b00d401d869280870df445c403b802200d41e2868f006a2a7c34c803b09a6004402d894b0a02278c032804302f9019632f889b09a60e5c5a2405b8022010c01d8a1500b60f3c340865d0fd6014c34e85e500ae051202dc0430076016c057806500ed02be0088a150cba1fac021810f00a601dc2f2841500ae02bc368870c815f0984057407781b21c7a032c5e5082a1ff202dc035153d00ee01d80b30086043c02d868500a6107c344405b8086043c0298699006a0044266894b0cba216c03286f10bca1054172876901862a7c370807700b61f7c215846280cb0194383869c80cb004434c84cd129619743f58043021e014c059856b006a0f140bf80650eb6016c1048a068167010c06c817e808700d4349817f0076014c43a8042815f179417281a5060a0714117404380861a2434c84d3002215ac2c48667105a00ec08a80530292274c3a8868a808702dc021803b002200d41e280530d3201942668053007601dc00880838ad60dba03bc1150026096c37885e50771019608a86dd0e3e220c085405b822a1b7c39982650215010e00881d30d3100ee00887d3006b016c0218035069e00ea02dc0350d321404008803b09a6010c48d82a10d1d00d601a8043808618b4021807d0d3200ec02d84210d11016e09a805b0d32014c021806500ee1404008803b09a6020c03c85a310b9020e38782951235016e34c80530086019403b85010076134c008805b07d6278a02dc06500b61a2203bc07d017d019601d8699084201dc0a4405b80a6021442e813d052e068c02d404380ca010c01d824104aa020c029868904a61eda041c6810d321404269801112360a54344868b00221b241e18083067a1cf2041c053052e18bc34a405b80a60e8402d81db039d01de079869c80cb014c02180bf048200ec0088a150cba1fac0298065010a0c9c39984350e8a1984038884f029e001c11781a308460e9c499828105de0f8c49d406584a62a5c03882f90bca053a021c04300761a6426980111296197c44d81330a02186c2a68228808704d4120403b8d0a02bc03b872d00ca004434c84cd0076140408d403b8d32004403284cd00a601743aa840d00d6253403d80070c5a04dc01d8737008609740b1404382421c9201dc0530022080c47881a308461d4c28b828101ce07cc0e4874b008600ea032c11504ca00ac362807d0c5a014c0088699099a03dc2c68083161a019413a864d0cfa1d6c15688da810700442c6869900a607e415389cb0cd60ae43f78275020501de00880770d3213340598501018e020c48d8139110e2afc387413985421aea041c0110b52160434c8501099a15ac029894b10a612042928791108a020a063c69901661404266801100ee046a059c03500ef014c0638077027219fc0598688827304e40ad407780ee056e02988290d1101de029807702731a64008856b05a9031e34c8053105202fc06386f4826b0c9c34e40af848202bc03e86890d3200d428080110c06046e4eb868e815f090434c86030c5a01f407b850100a6004448d82a7052a02bc3878791161903de02980f7017d042e2f2823c81ef0044063894a81e717941b140c78cba1fac34e8707028902fe38f85e5081a184c54d85be8167042c34c40af8d3200442b580af07f9028e1df8690813f1a04048c0390d1d020e340818f0e2101960b2870480a7004434c80b70d9a0194041816100a5020e16c805280cb014c1ea86810166014c04f80b70d320f2c06340538d0a014c05f809f110e0aa4051809100a602fc07980830022027c2c680b70d32140c07b8313078606f4032833d0e5503de048868081070e4c111809f01ee0aa404183cc81e7014c05f809101e60f4c3d286af03ce211205fc0530122028c34280110d32140c05b809f0c1a163412f817f0eb21ac407980650e5206f4154829312961cec32e821110b6043c271856b11a6160c19481b9017e2a0a079c0110d32027c2e481b4817f07fc51181f708722b842354091812201f434280a30122183413081150d22027c06c802b05521b1403c80bf000e04e448840d588ca1ebc48840bf8d3200440c9809e8123028c04f80b70d32035404880bf01e5024634c80b7013e0244079c3250db903561928712817f02fc08a839304ca004404f858d016e1a64281802b0c5a1b14154807b139603dc33884e30c8a001c0ae816503d206544e8812d06da285c37c40bf8022027c2c686990a060eec348862d05521db41fb844901aa0c5c38b4091813e02dc34c80c701461a642818011016e027c2c68691005606342718091002e0054039834902060db40f482a913a1024605180130d220ed40c684e3005622440488457017e1caa063c3250e29028e051811b018d02ce03e8053813e02dc02986988147004404f856b0d32028c05980f3110d046e051807d016503ce15483f081671f4c00840a38d321a2431b868e813f004434c86fb0146031c008856b0d32060c04f40af8b92197204fc69d006a02bc04f80b30d260c9c372825f03a902ce3428035013e05d40bf40af813e02bc01a8915077605ec13080b3041e2a5c00a815b023622fc34a40b385d61a2a057c685006a027c1e380f3108a1a4a051c6850aea027e04f8689002215ac34c8183018e02fc1e8801107960cc401a8249022a)))) (q (q (q (ReplayFast.packedGroup 6 0x74c07640b3870e2cac0bf816f05220f7c1a9409181661a0448a8090825f01d40f0827505e103ee03a80fb02fe08640b7829107be19ec47c40fb83fe0b2c15585851656001c10d827281671a0402e802f01661a7401c868f054a07fc04e80ed09f224fc48d83c3062619c425e81b110a6285437440ed84fe0c4a059c0b3062503462c281ff000e05b40b780d0815f05ac096880a805f02bc01740c3951e0ae2032c06505ad00be017869c815f030c3408091862601be13f825f0452052c1a94065859601d41cf85bc805f16a402e806f018600bc057806500160a94096822d0f72197c3e5867103fe083c0ad813b165603b42c484d7012103b60ae83eb0c760672057c12d05a1024618986ae80df00bc09680c300ba020c16a806f0d16088c1348209015e0c1420780910d5902be005852701f60c141538b4680df079412f80ec805f00bc34540658f0a1b7a017c1df0186020c02e822300de0194133802f0d1e00e435786a3025e1374207402f83be13cc0ff820f02b600bc0a4816502662cac00380af065617042ea80610acd02be10784f303fe0314258406580de030c02e808300ca027e3c2868480cb149c0ef820f00c901be061805d0106027c0ef822300de0a9c057830510e102be29384f303fe083c0ad830d09d60e1c05783ff014e23c42ab83e9058e018c065406f8a4e077c27981ff033a03ec0e582690656083c0ad806f0bfe12da076c2d503fe074c08f818f098e144c28280de81871e9419e87b081071a7418b805d0106030c01b868b05620c2c07682b1048e13e40cf893e86170c24316824709f2166c49f42b1897a252c29a868e81871a2c18b805d0106030c18580ed825a03b2061c05d0412030c096829102a61a3c59580670561030e0ef80c30c590c5e02e809f0107020c34e43118c560632062c20f03fe080c0a484ed02661472041c68b018a01741048083025a0c44184c29102a621f2041c1df0612020a18ac2a50243141c48d408383be18b4153808303fe0bfc090820f04ca07e40c8816510f90c360a481c9031d0ac631a83eb0da60442062c69d05620174186812d01890c462c6852a861b0ac402e830b83be0c2615285071236135c34842b185621a72183c5a705010ac602e82b105aa02cc04142b180ba02cc158808381060c1626c859685ff052408d84bd0bd10ac60ff820f02b60ac40fc81c909f20bfc003806f054e246c49f84d70cea132439342ff841e12d43c98b390a5d02ce13f80b3026e053c1a987a504bd004603e85e28007000c00842fd950a0042047c08f002102f605e801085f30e3400842f1863a0042176c3d700210bae23a801085930b2400842e7895e0042172c491002103e607c8010815702ac00842e389aa00420f0c1e100210b6e442801085b3208400842d78f8600420b6c16d0021054e0a9801085ab129c0084147828e004200dc01b0b9d0b4e3d18010859f130c00842cb951200420a8c151002108ae1158010857313a400842b18f3a0042155c6d900210a6e3b08010827f04fc00842958de60042149c43300210a4627a8010851b179c00842878c220042141c5a5002105560aa801085030b2c0084185830a0042139c273002109fe490801084f31164008427585ce0042121c243002109be3c18010824b0494008407580ea004212fc36b002109761d5801084ab203c0084253911e0042123c81f002108fe2908010847708ec008400d801a004211ec343002105360a6801084672544008422f924e0042114c923002108562fd8010841f1384008420590a20042101c777002107fe23980108093012400841f7914200420f9c5cd0021079e45a801083cb137c00841df913a00420eec8d10021076e531801083ab1fe400841d3870200420e7c3af0021073655280108393198c008404f809e0042016c02d002106f643580108373122c00841b5908e00420d2c825002106562a2801083270e6c008418f929200420c6c6d7002106264a9801083072f3c008417f890e00420becb57002105d6314801082d725b40084163961600420b0ca7b0021057e41a801082bb1e6c008415b92c200420a7c50d0021052e28580108293124c0084141891a004209dc13b002104f60a0801082730c6400841378a2a004209ac511002104ce18d801082430c7c008411f891e004208dc4950021046624b80108223183c008410b82960042081c311002103de18a801081e7139400840e7872a1d5a068c3df0a5e12ea066c52709d61302063c38706710276008809d04b205aa061c2330f3d0176344805d023102fe3ed80108177004410882970ace211416d85a70d6902ce00884731242137c0d840af89d6029c1ff8387023d0196008847300c9029619a868c80ef141c154893e80cb124c18d815e80bb004434486b90625014e15e80cc806b00441b583811241006e23f801180a600d4008856b0d3201dc02e83c507a60a843408b6507a219c442980bb00ca006c26d80d080cb1a2c008805d00ee08cc01a405380ca1a4c34780af0166014c39680a50bda00d2052c0110ad601dc032869907462ba4298832d02920cc40774053816602bc3968231014a1a6403b80530fe205243ee40b784b6025c0358309169d02be00880af0ad602dc1b740af815e1cb434040bb877600d2059c915006901de03b80af87a600d203bc0650d26) (ReplayFast.packedGroup 6 0x23a2037c58500ea00bc1c388f904e6007610d8b4e8033009401781ff003213cc00e824b05d603c4053809102020894084406383fe052c0bc401d80be00743d4403780ea16f40b0803680bb07fc0314037826a0d4a00ec02f004a07fc00c84f3003a01ec03a88e9006e105c1a9814b0a2613dc094887c806f2c540b0818e803b0e1421e80910c5a01ac02e854e803300bc03e8025003a01bc041832b00320c142b5836f0e2e0efc3894019805e01ec03581ff041e00dc0af820303ee006408f4037841e00bc1a8800704a6059409d8036810700bc012806b081a01d40ff8583070a23a431686d3043a15ec0af843107d201761d68095019500762f6802500ea00bc0ff858311d201ec1b4801d03fe009403a88e9040e0c4401983930c72043401fc30f0d090076012801d00ea083c2cc81f30c2600d613c8352803b00940178035151e007408a80f105d50076012803509e6007401f8a8f00ea07fc02f832b00ba04d40a58353070e10141d0814100c712dc23d806280bb009403a81ff00b9017e01280f703ca08a411e818706a501762db8ad102f21f5201fc025151e13cc0198075005e07fc119820f02b6039419581f3096e00fc258837b03c61f8428985d9008e0d4c21f8556803b009401a8a8f005e017402f813502960d4c21e801d00d618b42a782c70195017e01280750b71017601a802503fe01d40178a8f09e6024429b824e806b009403a8245006a0094019802f0726017402f860b017e150408685e1061d017e188805d004a0c1401a856b006601d4017839303fe23a410380bf0c7204342c4865d0cce20b440b82bf0dbd017601a80250106052c2f6820f005e01f403a81ff0b0623a402f822102760172041c20f03fe080c0fb811f0032017e035802e80bb23940b280378a5e07644894035804a00cc03a802f072609bc12280350a82043401b860b0fce0c3a01bc02500ea091401a8033005e07fc119820f02b60f641958037026a052c2da837b0c5a00fc3f088af030607fc107815b0066009403a80c911e2094c0db827a806f07fc107815b00ea00bc0fb85bd023e1014003818f0286087c05a4035805e0e1403d80348067009407d8025006e00bc019805f03fe019411582cb04fe2254182836f0c7100de20d82828067009416580750af600cc0128599057100ce012803303fe01940618577059609fc11580ea806b07fc2c18356806707fc0328688804b00d40128033006e017401c868f001613cc0418217059a127c25181ff097a0c1413f81df04f619dc08e81a08107002c04186f10e8a28743dd899481071e1409086e1060a187c09681de806f00cc0128039006a00dc02e868f0d1a1a1426c875e80af0c14251403789e607fc10b80c7093e159c05982c9055604dc1a94033804a00d401782710d3a0094019805700b900ce012803500ba00bc3f880b700660eec40d403381fe00cc01c8305005e1fc400585890cce20b4400868c806700bc12d827f03be071417d80a90f010096012805d01a21a740418033018a0174012802f046600dc2f0800b01da089a098c169040903b63e587b90ce2197c19a858909ae1ce2019c0350106031402e802501da00cc34e407f80fe079406f4033854a00cc1828121854a002c3c2850710de1b82019c27f03be13e4096874f0f9619c401983eb0c2e16c2019c02f022a149c0ae828908c615742ec843b0066011a076c02f01bb04542938265073a04c2062c05d004a00d406280d1813e1a72062c49f09e607fc107815b01a2031409d813281a307fc258802f0466056c47280d10655020e34e802500ba0a9404180dd0f0a08d206ec02f01ee07940ef887b025a0752041c02f0466020c3b68675105a0f442278726810718b40174025804a1a72030c11501d9009602e800b006a0094041806081230e1c2048307169d020e01784f303fe08cc10782d502420a6c186862d070e13ac05383ff044a0fa402080dd06fa1182012c05d006a00940488083005e0f4434587490e720abc3164083804a002c27981210d1e0c1403385890cbe1fdc04180db85d208d2041c49f09e600bc0ff80db01060aac099cb2b14c104860ff820f02b60b543c887f3061903c605383ff08c503b6293849f057a171a012c0250016018603080eb860a0dba068cbc111d1020e27c887b0b65018e0ff84b715aa12c2030c02f0612077a012c4f3005e07fc132820f02b60b540fc830d033206441c384eb004a05a40b285670bb2011c40c800700c6018421f80f0806b020c01a869d00ba027c01cc02f046602aa01ac69d005e020c01c856b01d600d406840eb807200bc041856b0122034605580af860a0276251868e8123017401780f703ca077c43d868f025a019c0ea40398d3a020c02e8039054a16342b5802f04b61614035807b012213e449f891b0cd612f442d8374812300bc152801304fe0c140904057805e02dc00987850c1500e601c84f9010600bc05b805d002607fc02b862d054e246c18280f704be04fa02bc013088e015c153891b07761efa01cc083005e02dc009827f060a0cac0ff82ab0fe201744a58667105a20fc03580af01a100be048802f122a03aa017c68100ba00e4347813300ba0f4c111802f013a024406680ff0a4e08dc076831303be00041a9861d06ba0054043810f08d104ce02e80390d1e024401783d3019a)) (q (ReplayFast.packedGroup 6 0xfe32f8b3e805f00bc54f401980161a240208001007e043c16f8019005e1b9c304803b0cce29fc370404180020a942b684c50a0e045a01fc00100730744304402f81ee067416d80810741009e12d8587012e2234013869b099d002e216800a803303cc0fc82d504b206445b8816708ba09b40df400b878e002c349401785aa03cc09b80828017221c5fa80f707a61a243d285a1162a090c355810501ae06b2002c0010e1a1b74106870e8003001402f8001002e001401c806f0d12002c0574001805e005c002803900de015c03a801903ca0004347860d078a0974125805d00861af41c8843b11f217c4023800706f204e41a4402f802e015c00c802f0d1e0f1412582b8802f001401c806f0032015c03a823100e6014400b804107e617940248689009a0a8c04483b1041600fa026c3550a2601b2020c017001a0f1c03f800c802f096c037801903ca018c0008041022a1794026802706f20d2400b808c809b16140ff845d060608040b881d909650106037806303ca096c03a85850d12023c07f8a8f00ba175c40c804d02b2010422080c107c20442047c063054601441188019078e0226124873b04160c3a028c0750b0a00640ff82170a620adc028407380ae00bc00e406d819a0d4a031c2290b0a00640ff82cb001a0a0c1728091107e09ca000c5850436000413981e7071e057a02bc00500ae017e01c807904ae01a402f4057800a00e400c806d0d26018c306868f001601bc02b806f04ba22f4145832280c700643498063093901be055802b047501b601c800500da0064306827080db00e4002801900da02241d980a90026027c08a825b00260b7c00c869301ce003a036c073000a00e40098019005e0974037806d0d3a0a8c3b783fb127219c442983b506461ba2036c1150d3a096c16f80190d2601b4007809316d901be12e806e80e700e400286890d3a004c04f801900e61a4a044c3c700ff00643d94073820e01cc036406f80322302036c25b05be161400781f503fa233c04c8b6a80c7018c12e818a80c7006430c405d8b0a07fc27e834c806f2b1c38740258a4e13ac05389030a8d00160178019000a1a4c012805d0496012401b83cf0d02010c1a940378496018c03f84a9006d010e12584f300ea100405384630cb215f201bc51301be048c07c4025805e001404e803500ea07fc1158037026a052c02e84f3049601bc01281b300da0224003815506a6100405385570fa20384021408980ea2b340af406d821607fc10988c6804b00943fe405d800a006401787d3006b179414c8035009301d409a877280671b1404640258802057a00ec5e500ea1a0a006c5e50571001634e8019013a0094006869300920fec002850705520ed434a801d060a0d2c2b8849a800b003404e8025000a012400c869309e607fc019805d09360c1437f868c80bb127c108807900d2001c0d583a68067027400c8025001a1a4c27981ff03ca00cc14984eb00ba0a7a024c09d01b200160068019013a009434984130ae201241fd80050552141c1a584d910b20b72024c09d005e0094006806d00321a4c02480050be600740fd400580321a4c0fd801902aa00cc00280888093006434981fb00321a4c024801d0be501260f2810f0a4e13cc0ff803304260a4c1f284eb014e100c2d68546806708fc09b81e503fe05440e4815509e6001c1a984eb1599003604e8019041e042c0198263001a01a40b2800702aa0122019c019005e02740128693006e083c0ff810b02920d841da837700660d4c0e181fa8067006434984f309d60e2c16c808f03f5009634e80b5013a00641e280330d260f2c1da80b90e921d3409e80248067006404e80b5016e00cc154869307f624e433888530ad628743424033806621d41fd80190d0a13644f184f9047e07ea05cc3cb076a1d240ee874c804b00940f340b7816e0272036c26b02fa01b205bc01901b22a7a05ac09d00320f1408581ff041e05ec34983cf10be02d409281a4816b00dc01285f300d20352059c69308ee02e432f83230dbd027604e8689112a1a140e88a1c812b043c2938463021e149c21d82f70eae1764229403188720254018835a8077008400781fd115e00ea04ec09d0032291c34940a98032071a04ec039017a00640eb408f89e607fc21b8329011e0ea2048c3db01a501760f283290716017200ec1e503fe07740cd801d027a144c1b381488107040c08c406f89e613f4098405f82fa001a01cc019153d00de085820280670064349402f80321832012c1ff03ca06c200ec58303fe0794194867903cd00660128075003201bc017801d02be15ea017c02500de057c097401d804a01d400c801d00de161401981ff00be00dc01c832b082e00bc10c821706a6052c28984f70ba612ea017c025082e01d400e806f0b0a00cc0ff827302be0d4c0c9851309ee12ec08e8171035e0b3413e847c803b00bc0ff801d11d100e600c80370122017c01c8305004a01d4041874301390246012806f007200cc03a802f04b602dc54785d70882038c0208250806f017c31c8025003200dc048841b00be00e406d868e812300640178091003b086400e409180be00bc00c80b704b600e4012806f0b0a00dc182841b04e6057c035807b0326001c096816f175e1a242b585890cce20b41dd828f0e7900de012801900de00da041c1ff0972) (ReplayFast.packedGroup 6 0xfbc18a87790bca0f62007c00f0d0a004c0138019003a000c011849b0491009e0008019003a000c1968ae9004e008c39940278bca1544175402380021824333882d089d0076001801d0c5a0eca00cc001098a0c52007c00d0d3a000400784c500060cb41538019022a008a007c00d000618b41d9862d022a000c16f80230dce003c0fe80310ead008e000856d0eb60ab429140218006090200cc6e500320f2c373401995d21b7c4a582091315005e2fa8003800600d400b80bf002e006400980210d12008c01481c080470bd400182b90596009c04b858705e6158c172883e80430cc41c986890042008c014c001098a1824012c1bb0ccd008e000856d077603ba010c00305a603dc165819505ca21f200cc0010162182200bc9150d022abc193800280170194038808505f90026010800080071a740008009000601f400c80251062000400b82b300fa141c005869307f60aa4262834a80330024001800104c2002c26280190d0a0ef41548488803300040c2814703d20aa441b4003801200640008023098a15b400b85890cbe09c400087f7004a005c29381150016000c34983fb08ee18ec52086dd000a180403082bd0a3e195c180852901d21d5a001c001002e045400580f304ca000a012c0170a4e04540058437095a118c3be802514b5008e00b82710002005c262856d0b1219743f583930a4e008c014814505f100a6332863d0cbe1fdc00b800b0c761fb41f5803a804708cc34240198012005c08a800b0032008a001c02b000600ca011c0010c12197c3fb8077028e008c3a8869308ee00da011c0010b1a02cc010c6dd0d921c3200cc00105a603dc1c980170016182432f87f700ee0be416d82a705fe24e40a983eb16560572004c0090032008400086930046197c304402380160fec00b87f70c762134093895480430064004800b0002131429282df1296197432f885b0fee01dc0a88a9700422b1c1e785df052a1aaa010c0010a4a1ca4300802f0dce0b8c39d4019802e0064004800b0d2600041fd85270c12197c3fb8477109a1a9c38783b7057a127c05087168033008400c800a8043002400583fb0d2500260008017001603dc12f802310620cbc004804f005a12f40108029081600fc1f580f7010a01c417e8287069500fe154828d06a500a6293804f04be03dc0ae89ed108a15842b2855d071206d404281cd00520b0c1a0804b08d100a600084f109da04ac1aa8533058a05da010c0010042008c19780170012013c01684bd01ee002c01483eb0a4a011428380468053005c004800b02ba1584021402180120056027868480130004011832f002e097c0058021005200241f5840b002a0a9c19189290cbd005600083530baa2cfc32f87f7109a18ec38782c9057a23c40d3827a8013005c293825f01ee002c0ae89ed0ac215741c48087001200541f38341023617641b98a4f0a6500a60008023065e005c010800b00520fac34482a7127219c442983228053097c07b815d0ac20e240438009002a0d041b9835300820b22010c00100460cbc0058021007e1b0400b840b0a4e097c07b80f303720cfc01484510bb214a41a984ed031100fe00080f702ba15841c48087029a005436e841d02360a9c43184f90a96219a010c00100460cbc005858d007e0fac34482a7004216ba01fc0010a4a163407b815d0ac20e240438009029a00541a086dd083a046c1b682a70f29008e00b800b004600fc042807105fa010a023c63b03da2182022c28d02ad010e03880f7108a06d416d804185520bfa01fc18d07d6006600c868880470e14176825f0a4e10dc256893b06a617641af401980020a9c00c89388043000400cc67110a621fa00bc5ed0d3a005c005860d00fa01ec00c825b004e161c04b883f00b50066000806b070a01ec169823301ee0fdc00c84ad00462cfc32f8471161a00840024023895a0e1436e800704861b84010c49f05010066000806b07ee163400c8b3f0cbe1fdc49c85ab161a0aa427c82910399006636e8007054e006414882fe802f1e9434e800b002e00841e480f7070a0634042807105fa17dc1ee8425108a0d9410a81cc80430f2400b800b0002021403882fd00420fdc1e986a90d46180459f820d0cbe1aac3fb863b0a4a12b405d40218216095200bc3c9002e002c010868900020a9c1fb83d30d4624a401f4021831a03dc07982590042021c0b18023039e0d941bf834880430a1404d82c101fe24d422140178792002c00b868900020a9c1e986a90d46132c43840178042063407b800b07ee03cc0208175095a021c02c883d126a109400b822f055218ec344812d14850086000800b07ee09a40208043004218ea021c001095a03cc0c6800b05aa005c12a81c9084a156c21e883d01fa2c7417780450a5a15fa020c00b0082006434440418002163407980f700160fdc16a811909f216ac010c67110a6182200cc1a90cea20b4227868a8017006405f869d0016006401080410002002c00c80210996043c16f862d0d261a240078b3f03d229aa01dc36d10a90086010803b00860004304865f0fee0292021c0530d0900ee010810f0002149428384c50ada182418a85230cca21a440440218002043c16f81470c5a1b74373803b00421b8404a87310dbe08e445e401980aa0062017cb7b0001006634e800b003200bc020c7850d11))) (q (q (ReplayFast.packedGroup 4 0xc39b401580061b8a009c0030e49004612b8008801f000c3aa400d8d26002c03e800880170004002868900ce182426288630ada007a004ca9f0d020004002800f00160a7407a800903d60054189400b80162454004800d05b62112005c0010ae61a04009800b000a03d414e84c503de2322005c00100261a040028aaf01ea005c004800b00321bc400881f101ee09dc1e9828d0e8a097c14b82ed06a500660008013000a1a0407a84c5002e15cc15081971191005e3408aaf0012013c1894013953e003e4438009811600163478003800602fc0104003802e002400782710002005c00780090072149c001871301ba001415e849f01420932007c009002e000c006c001065a1f3431982b48013000400b800f09960084009800d001200944a5400980021494265817b00060cb4389871f00120b9c03a870f0b2a006432782cf1072071a00cc00110b60efc00c84fa801b000429284cb02f615b4001832d05be00343b188b10226252c3a2865d0b2a216c1df85c3003610ac32540138042003c00b8012803310ac3258716802700042b680130a460ab400083230cce181408a84cb104e07441914013800205ec001832d0e2600241e58715077e05ca007c00f0006028a007c001002e1a242628021022a003c37487e30e62182439e865d0fd6) (ReplayFast.packedGroup 3 0x60038017001e002c003801500120004001400f8016003c16580070021003e003800f002f0a2c013400f8032001c009800b02a2003c00b801f000625d4008801b09f2074c09b814f00421a544f1843d095a272200fc017003e00ba008c151042225d401680110dd6068c01181da800f002c015801d073200a4003403180521264419402f8f8a2132009c02f0015000600080128013033c004402f81b20022000c20d000100b62328008805701a4004402980f20022013c609000100960de8008801b00f4006402385760002010c3b50019007e2b68000803b098c004401b815a002200cc4c50001005e1fd800c8007)) (q (ReplayFast.packedGroup 1 0x9c33386050302000400281ef00260a7401386670fb20b84156800d00161a14015801d0062002c342801d004a1a2c0028001004e199c3ec85390d19) (ReplayFast.packedGroup 0 0x400281ef0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482595 : (runProg 6 (evenMask 217) (s2482595,get4 s2482595 0) p2482595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h44 h58 h64 h74 h94 h120 h122 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u56 := (R (R u3 Z3931 3) u120 120)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2482595 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z1231 u120 120),Z2358,Z3510⟩,⟨(R u74 Z484 74),(R Z1498 u94 94),Z2542,(R u3 Z3895 3)⟩,⟨Z791,(R Z1656 u94 94),(R u56 Z2764 56),Z4009⟩,⟨(R (R (R Z995 u4 4) u19 19) u28 28),Z2064,(R u121 Z3038 121),Z4151⟩⟩,⟨⟨Z182,Z1282,Z2377,Z3614⟩,⟨(R Z541 u67 67),Z1516,(R (R Z2618 u19 19) u35 35),Z3939⟩,⟨(R u65 Z847 65),(R Z1760 u97 97),(R u56 Z2807 56),Z4033⟩,⟨Z1053,(R (R Z2164 u108 108) u122 122),(R u121 Z3143 121),Z1053⟩⟩,⟨⟨(R u71 Z320 71),Z1378,(R Z2430 u103 103),Z3775⟩,⟨Z632,Z1585,(R u60 Z2649 60),Z3961⟩,⟨Z899,(R Z1866 u108 108),(R (R u56 Z2885 56) u64 64),Z4059⟩,⟨Z1108,(R u44 Z2232 44),Z3211,Z1108⟩⟩,⟨⟨(R u65 Z427 65),Z1432,(R Z2483 u108 108),Z3860⟩,⟨(R u71 Z739 71),(R (R Z1628 u28 28) u64 64),Z2677,Z3983⟩,⟨Z944,(R u101 Z1937 101),(R u121 Z2942 121),Z4109⟩,⟨(R u71 Z1172 71),(R u101 Z2313 101),Z3294,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u57 Z1239 57),Z2365,Z3564⟩,⟨(R u74 Z488 74),Z1503,(R Z2567 u58 58),(R u3 Z3903 3)⟩,⟨Z797,Z1726,Z2771,Z4015⟩,⟨Z1009,(R u121 Z2100 121),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4157⟩⟩,⟨⟨Z186,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2381,Z3619⟩,⟨(R u74 Z573 74),Z1520,Z2630,Z3943⟩,⟨(R u65 Z854 65),Z1799,Z2850,Z4041⟩,⟨Z1060,(R Z2217 u108 108),Z3158,Z1060⟩⟩,⟨⟨(R u71 Z363 71),Z1389,(R u44 Z2440 44),Z3783⟩,⟨Z644,Z1590,(R u60 Z2655 60),Z3965⟩,⟨Z904,(R Z1870 u108 108),(R u57 Z2923 57),Z4067⟩,⟨(R Z1123 u94 94),(R u44 Z2236 44),(R Z3235 u64 64),(R Z1123 u94 94)⟩⟩,⟨⟨(R u74 Z469 74),(R Z1444 u124 124),(R Z2487 u108 108),Z3868⟩,⟨(R u71 Z746 71),(R (R Z1632 u28 28) u64 64),(R (R Z2698 u120 120) u124 124),Z3991⟩,⟨Z950,(R u101 Z1941 101),Z2999,Z4133⟩,⟨Z1182,Z2325,(R (R Z3312 u120 120) u124 124),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1268 121),Z2369,Z3572⟩,⟨Z523,Z1507,(R Z2589 u122 122),(R u3 Z3915 3)⟩,⟨Z801,Z1750,Z2796,Z4019⟩,⟨Z1018,(R Z2112 u97 97),(R u57 Z3111 57),Z1018⟩⟩,⟨⟨(R Z190 u67 67),Z1341,Z2409,Z3661⟩,⟨Z578,Z1557,Z2641,Z3951⟩,⟨Z877,Z1818,(R (R Z2857 u103 103) u120 120),Z4045⟩,⟨(R Z1072 u69 69),(R Z2221 u108 108),(R Z3183 u58 58),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),Z1393,Z2463,Z3827⟩,⟨(R Z651 u69 69),Z1595,(R u56 Z2660 56),Z3973⟩,⟨Z908,(R u101 Z1901 101),(R (R u57 Z2929 57) u58 58),Z4073⟩,⟨(R Z1128 u94 94),(R u60 (R u44 Z2240 44) 60),Z3253,(R Z1128 u94 94)⟩⟩,⟨⟨(R u74 Z476 74),Z1469,(R u57 Z2499 57),Z3876⟩,⟨Z754,Z1641,(R u101 Z2736 101),Z3997⟩,⟨Z961,(R (R Z2033 u8 8) u39 39),(R u60 (R u57 Z3003 57) 60),Z4139⟩,⟨(R u56 Z1200 56),Z2339,Z3324,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z1276 121),Z2373,Z3589⟩,⟨Z531,Z1512,Z2594,(R u3 Z3927 3)⟩,⟨Z808,Z1754,(R Z2800 u120 120),Z4027⟩,⟨Z1022,(R (R Z2142 u10 10) u58 58),(R u121 Z3136 121),Z1022⟩⟩,⟨⟨Z293,(R (R (R Z1365 u11 11) u19 19) u28 28),Z2415,Z3670⟩,⟨Z626,Z1581,Z2645,Z3955⟩,⟨Z892,Z1851,(R u56 Z2872 56),Z4053⟩,⟨Z1087,(R u44 Z2228 44),(R (R Z3206 u94 94) u122 122),Z1087⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1425,Z2475,Z3833⟩,⟨Z687,Z1603,(R u60 (R u56 Z2665 56) 60),Z3979⟩,⟨Z912,(R u101 Z1932 101),(R u121 Z2938 121),Z4105⟩,⟨(R u71 Z1165 71),(R u101 Z2304 101),Z3261,(R u71 Z1165 71)⟩⟩,⟨⟨(R u74 Z480 74),(R Z1494 u94 94),(R u121 Z2525 121),Z3881⟩,⟨Z777,Z1652,Z2753,Z4001⟩,⟨(R Z969 u67 67),Z2055,(R u57 Z3014 57),Z4145⟩,⟨Z1219,Z2346,Z3341,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1232 u120 120),Z2359,Z3512⟩,⟨(R u74 Z485 74),Z1499,(R Z2562 u58 58),(R u3 Z3897 3)⟩,⟨Z794,Z1657,(R u56 Z2766 56),Z4010⟩,⟨(R (R Z996 u4 4) u28 28),(R u57 Z2067 57),(R u121 Z3039 121),Z4152⟩⟩,⟨⟨Z183,Z1288,Z2378,Z3615⟩,⟨(R Z545 u67 67),Z1517,(R (R Z2619 u19 19) u35 35),Z3940⟩,⟨(R u65 Z849 65),(R Z1761 u97 97),(R u56 Z2808 56),Z4034⟩,⟨Z1054,Z2170,(R u121 Z3144 121),Z1054⟩⟩,⟨⟨(R u71 Z321 71),Z1381,(R Z2432 u103 103),Z3776⟩,⟨Z635,Z1586,Z2651,Z3962⟩,⟨Z901,Z1867,(R u57 Z2919 57),Z4060⟩,⟨Z1112,(R u60 (R u44 Z2233 44) 60),(R Z3232 u64 64),Z1112⟩⟩,⟨⟨(R u65 Z430 65),Z1434,(R Z2484 u108 108),Z3861⟩,⟨(R u71 Z740 71),(R (R Z1629 u28 28) u64 64),Z2683,Z3984⟩,⟨Z945,(R u101 Z1938 101),(R u121 Z2943 121),Z4112⟩,⟨(R u71 Z1174 71),(R u101 Z2317 101),Z3300,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2366,Z3566⟩,⟨(R u74 Z490 74),Z1504,Z2577,(R u3 Z3905 3)⟩,⟨Z798,Z1729,Z2784,Z4016⟩,⟨Z1011,(R u121 Z2102 121),Z3105,Z4160⟩⟩,⟨⟨Z187,(R (R Z1313 u10 10) u58 58),Z2382,Z3620⟩,⟨(R u74 Z574 74),Z1521,Z2633,Z3944⟩,⟨Z859,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2853 u103 103) u120 120),Z4042⟩,⟨Z1064,(R Z2218 u108 108),(R (R Z3179 u58 58) u64 64),Z1064⟩⟩,⟨⟨(R u71 Z365 71),Z1390,Z2444,Z3784⟩,⟨(R Z646 u69 69),Z1591,(R u60 Z2656 60),Z3968⟩,⟨Z905,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2925 57),Z4070⟩,⟨(R Z1124 u94 94),(R u60 (R u44 Z2237 44) 60),(R Z3236 u64 64),(R Z1124 u94 94)⟩⟩,⟨⟨(R u74 Z470 74),(R Z1445 u124 124),Z2488,Z3873⟩,⟨(R u71 Z748 71),Z1637,(R (R Z2699 u120 120) u124 124),Z3992⟩,⟨Z952,Z1957,(R u60 (R u57 Z3000 57) 60),Z4134⟩,⟨Z1193,Z2329,(R (R Z3315 u120 120) u124 124),Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1270 121),Z2370,Z3574⟩,⟨Z525,Z1509,(R Z2591 u122 122),(R u3 Z3921 3)⟩,⟨Z802,Z1751,Z2797,Z4022⟩,⟨Z1019,Z2117,(R u57 Z3112 57),Z1019⟩⟩,⟨⟨Z285,(R (R (R Z1362 u11 11) u19 19) u28 28),Z2411,Z3663⟩,⟨(R u74 Z586 74),Z1560,Z2642,Z3952⟩,⟨Z879,Z1845,(R u56 Z2860 56),Z4048⟩,⟨(R Z1073 u69 69),(R u44 Z2224 44),(R (R Z3184 u58 58) u64 64),(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z369 71),Z1421,Z2464,Z3828⟩,⟨Z652,Z1597,(R u60 Z2662 60),Z3974⟩,⟨Z909,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2935 121),Z4074⟩,⟨(R u71 Z1158 71),(R u60 (R u44 Z2242 44) 60),Z3258,(R u71 Z1158 71)⟩⟩,⟨⟨(R u74 Z477 74),Z1470,(R u121 Z2516 121),Z3877⟩,⟨Z758,Z1642,(R u101 Z2740 101),Z3998⟩,⟨(R Z964 u67 67),Z2048,(R u57 Z3010 57),Z4140⟩,⟨Z1209,Z2341,Z3333,Z1209⟩⟩⟩,⟨⟨⟨Z179,(R u121 Z1277 121),Z2374,Z3602⟩,⟨Z535,Z1513,Z2595,(R u3 Z3929 3)⟩,⟨(R u65 Z840 65),Z1755,(R Z2802 u120 120),Z4028⟩,⟨Z1023,Z2148,(R u121 Z3137 121),Z1023⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1366 u11 11) u19 19) u28 28),Z2418,Z3691⟩,⟨Z628,Z1582,Z2646,Z3958⟩,⟨Z894,Z1854,(R (R u56 Z2880 56) u64 64),Z4056⟩,⟨Z1094,(R u60 (R u44 Z2229 44) 60),(R (R Z3207 u94 94) u122 122),Z1094⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1426,Z2476,Z3854⟩,⟨(R Z702 u94 94),Z1604,(R u56 Z2666 56),Z3980⟩,⟨Z913,(R u101 Z1933 101),(R u121 Z2939 121),Z4106⟩,⟨(R u71 Z1167 71),(R u101 Z2307 101),Z3262,(R u71 Z1167 71)⟩⟩,⟨⟨(R u74 Z481 74),(R Z1495 u94 94),(R u121 Z2529 121),Z3882⟩,⟨Z787,(R Z1653 u94 94),(R u56 Z2754 56),Z4002⟩,⟨Z970,(R (R Z2058 u103 103) u120 120),(R u57 Z3015 57),Z4146⟩,⟨Z1220,Z2348,Z3439,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1233 u120 120),Z2361,Z3515⟩,⟨(R u74 Z486 74),Z1501,(R Z2563 u58 58),(R u3 Z3899 3)⟩,⟨Z795,(R Z1658 u94 94),(R u56 Z2767 56),Z4011⟩,⟨Z999,(R u121 Z2093 121),(R u121 Z3040 121),Z4153⟩⟩,⟨⟨Z184,(R (R Z1310 u28 28) u58 58),Z2379,Z3616⟩,⟨Z546,Z1518,Z2626,Z3941⟩,⟨(R u65 Z851 65),(R Z1762 u97 97),(R u56 Z2811 56),Z4035⟩,⟨Z1056,Z2207,(R u121 Z3149 121),Z1056⟩⟩,⟨⟨(R u71 Z330 71),Z1384,(R Z2434 u103 103),Z3778⟩,⟨Z637,Z1588,(R u60 (R u56 Z2652 56) 60),Z3963⟩,⟨Z902,(R Z1868 u108 108),(R u57 Z2920 57),Z4063⟩,⟨Z1115,(R u44 Z2234 44),(R Z3233 u64 64),Z1115⟩⟩,⟨⟨(R u65 Z431 65),Z1437,Z2485,Z3862⟩,⟨(R u71 Z742 71),(R Z1630 u64 64),Z2689,Z3987⟩,⟨Z947,(R u101 Z1939 101),(R u121 Z2944 121),Z4113⟩,⟨(R u71 Z1175 71),(R u101 Z2320 101),Z3306,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1248 57),Z2367,Z3568⟩,⟨(R u74 Z491 74),Z1505,Z2579,(R u3 Z3907 3)⟩,⟨Z799,(R (R Z1734 u2 2) u33 33),Z2786,Z4017⟩,⟨Z1012,(R u121 Z2106 121),(R u57 Z3106 57),Z4161⟩⟩,⟨⟨(R Z188 u67 67),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2388,Z3632⟩,⟨(R u74 Z575 74),Z1553,Z2636,Z3945⟩,⟨Z864,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2855 u103 103) u120 120),Z4043⟩,⟨Z1067,(R Z2219 u108 108),(R (R Z3180 u58 58) u64 64),Z1067⟩⟩,⟨⟨(R u71 Z366 71),Z1391,(R u44 Z2446 44),Z3787⟩,⟨(R Z647 u69 69),Z1592,(R u60 (R u56 Z2658 56) 60),Z3971⟩,⟨Z906,(R u101 Z1891 101),(R u57 Z2927 57),Z4071⟩,⟨(R Z1126 u94 94),(R u44 Z2238 44),Z3246,(R Z1126 u94 94)⟩⟩,⟨⟨(R u74 Z472 74),(R Z1446 u124 124),(R u57 Z2490 57),Z3874⟩,⟨(R u71 Z749 71),Z1638,(R u101 Z2729 101),Z3993⟩,⟨Z954,Z2011,(R u60 (R u57 Z3001 57) 60),Z4135⟩,⟨(R u56 Z1195 56),Z2332,(R (R Z3316 u120 120) u124 124),(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u121 Z1271 121),Z2371,Z3575⟩,⟨Z526,Z1510,(R Z2592 u122 122),(R u3 Z3923 3)⟩,⟨Z803,Z1752,Z2798,Z4025⟩,⟨Z1020,(R u44 Z2118 44),(R u57 Z3118 57),Z1020⟩⟩,⟨⟨Z287,(R (R Z1363 u19 19) u28 28),Z2412,Z3665⟩,⟨(R Z597 u108 108),Z1566,Z2643,Z3953⟩,⟨Z882,Z1847,(R u56 Z2863 56),Z4049⟩,⟨(R Z1075 u69 69),(R u60 (R u44 Z2226 44) 60),Z3198,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z370 71),Z1422,Z2465,Z3829⟩,⟨(R u74 Z679 74),Z1598,Z2663,Z3975⟩,⟨Z910,(R u37 Z1906 37),(R u121 Z2936 121),Z4077⟩,⟨(R u71 Z1161 71),(R u60 (R u44 Z2243 44) 60),Z3259,(R u71 Z1161 71)⟩⟩,⟨⟨(R u74 Z478 74),Z1487,(R u121 Z2519 121),Z3879⟩,⟨Z770,Z1650,(R u101 Z2742 101),Z3999⟩,⟨(R Z966 u67 67),Z2050,(R u57 Z3011 57),Z4141⟩,⟨Z1210,Z2343,Z3335,Z1210⟩⟩⟩,⟨⟨⟨Z180,(R u121 Z1279 121),Z2375,Z3604⟩,⟨Z538,Z1514,(R Z2615 u35 35),(R u3 Z3935 3)⟩,⟨(R u65 Z843 65),Z1757,(R Z2803 u120 120),Z4029⟩,⟨Z1050,(R u74 Z2150 74),(R u121 Z3138 121),Z1050⟩⟩,⟨⟨(R Z296 u69 69),Z1373,Z2420,Z3710⟩,⟨Z629,Z1583,Z2647,Z3959⟩,⟨Z895,Z1856,(R (R u56 Z2881 56) u64 64),Z4057⟩,⟨Z1103,(R u44 Z2230 44),(R (R Z3209 u94 94) u122 122),Z1103⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1428,Z2477,Z3858⟩,⟨(R u71 Z733 71),Z1605,(R u60 Z2667 60),Z3981⟩,⟨Z915,(R u101 Z1934 101),(R u121 Z2940 121),Z4107⟩,⟨(R u71 Z1169 71),(R u101 Z2310 101),Z3263,(R u71 Z1169 71)⟩⟩,⟨⟨(R u74 Z482 74),(R Z1496 u94 94),(R u121 Z2532 121),Z3883⟩,⟨Z788,(R Z1654 u94 94),(R u56 Z2755 56),Z4005⟩,⟨(R (R Z992 u19 19) u28 28),(R (R Z2060 u103 103) u120 120),(R u121 Z3036 121),Z4147⟩,⟨Z1222,Z2349,Z3508,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1235,Z2362,Z3563⟩,⟨(R u74 Z487 74),Z1502,(R Z2565 u58 58),(R u3 Z3901 3)⟩,⟨Z796,Z1712,(R u56 Z2768 56),Z4012⟩,⟨Z1000,(R u121 Z2096 121),(R u121 Z3041 121),Z4156⟩⟩,⟨⟨Z185,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2380,Z3617⟩,⟨(R (R (R (R Z567 u4 4) u10 10) u11 11) u28 28),Z1519,Z2627,Z3942⟩,⟨(R u65 Z853 65),(R Z1763 u97 97),Z2843,Z4038⟩,⟨Z1058,Z2214,(R u121 Z3150 121),Z1058⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1388,Z2435,Z3780⟩,⟨Z641,Z1589,(R u56 Z2654 56),Z3964⟩,⟨Z903,(R Z1869 u108 108),(R u57 Z2922 57),Z4064⟩,⟨Z1121,(R u60 (R u44 Z2235 44) 60),(R Z3234 u64 64),Z1121⟩⟩,⟨⟨(R u74 Z467 74),(R Z1443 u124 124),(R Z2486 u108 108),Z3864⟩,⟨(R u71 Z745 71),(R (R Z1631 u28 28) u64 64),(R (R Z2695 u120 120) u124 124),Z3990⟩,⟨Z948,(R u101 Z1940 101),(R (R u121 Z2945 121) u122 122),Z4132⟩,⟨Z1177,(R u101 Z2322 101),(R (R Z3311 u120 120) u124 124),Z1177⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u121 Z1265 121),Z2368,Z3570⟩,⟨Z522,Z1506,(R Z2588 u122 122),(R u3 Z3909 3)⟩,⟨Z800,Z1749,Z2788,Z4018⟩,⟨Z1017,(R u121 Z2109 121),(R u57 Z3110 57),Z4167⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z1336 u94 94) u122 122),(R (R Z2404 u15 15) u39 39),Z3635⟩,⟨Z577,Z1554,Z2639,Z3948⟩,⟨Z875,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2856 u103 103) u120 120),Z4044⟩,⟨(R Z1070 u69 69),(R Z2220 u108 108),(R (R Z3181 u58 58) u64 64),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),Z1392,Z2450,Z3826⟩,⟨(R Z650 u69 69),Z1594,(R u56 Z2659 56),Z3972⟩,⟨Z907,(R u101 Z1892 101),(R u57 Z2928 57),Z4072⟩,⟨(R Z1127 u94 94),(R u60 (R u44 Z2239 44) 60),Z3247,(R Z1127 u94 94)⟩⟩,⟨⟨(R u74 Z473 74),Z1447,(R u57 Z2493 57),Z3875⟩,⟨(R u71 Z751 71),Z1639,(R u101 Z2732 101),Z3994⟩,⟨Z958,(R u56 Z2028 56),(R u60 (R u57 Z3002 57) 60),Z4138⟩,⟨(R u56 Z1197 56),Z2335,Z3318,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u121 Z1274 121),Z2372,Z3579⟩,⟨Z529,Z1511,(R Z2593 u122 122),(R u3 Z3925 3)⟩,⟨Z804,Z1753,Z2799,Z4026⟩,⟨Z1021,(R u44 Z2128 44),(R u121 Z3132 121),Z1021⟩⟩,⟨⟨Z290,(R (R Z1364 u11 11) u28 28),Z2414,Z3666⟩,⟨Z599,Z1580,Z2644,Z3954⟩,⟨Z891,Z1850,(R u56 Z2866 56),Z4050⟩,⟨Z1076,(R u44 Z2227 44),(R Z3205 u122 122),Z1076⟩⟩,⟨⟨Z386,Z1423,Z2469,Z3830⟩,⟨(R u74 Z685 74),Z1600,(R u60 (R u56 Z2664 56) 60),Z3978⟩,⟨Z911,(R u37 Z1910 37),(R u121 Z2937 121),Z4078⟩,⟨(R u71 Z1163 71),(R u37 Z2278 37),Z3260,(R u71 Z1163 71)⟩⟩,⟨⟨(R u74 Z479 74),Z1489,(R u121 Z2523 121),Z3880⟩,⟨Z774,Z1651,Z2748,Z4000⟩,⟨(R Z968 u67 67),Z2052,(R u57 Z3012 57),Z4142⟩,⟨Z1213,Z2345,Z3339,Z1213⟩⟩⟩,⟨⟨⟨Z181,(R u121 Z1280 121),Z2376,Z3613⟩,⟨(R Z540 u67 67),Z1515,(R Z2616 u19 19),(R u3 Z3937 3)⟩,⟨(R u65 Z845 65),Z1758,Z2806,Z4032⟩,⟨Z1051,(R u74 Z2161 74),(R u121 Z3142 121),Z1051⟩⟩,⟨⟨(R Z298 u69 69),Z1375,Z2424,Z3752⟩,⟨Z631,Z1584,(R u56 Z2648 56),Z3960⟩,⟨Z897,(R Z1865 u108 108),(R (R u56 Z2884 56) u64 64),Z4058⟩,⟨Z1105,(R u60 (R u44 Z2231 44) 60),(R (R Z3210 u94 94) u122 122),Z1105⟩⟩,⟨⟨(R u65 Z424 65),Z1431,(R Z2482 u108 108),Z3859⟩,⟨(R u71 Z736 71),Z1606,Z2676,Z3982⟩,⟨Z916,(R u101 Z1936 101),(R u121 Z2941 121),Z4108⟩,⟨(R u71 Z1171 71),(R u101 Z2311 101),Z3293,(R u71 Z1171 71)⟩⟩,⟨⟨(R u74 Z483 74),(R Z1497 u94 94),Z2541,Z3886⟩,⟨Z790,(R Z1655 u94 94),Z2758,Z4008⟩,⟨(R (R (R Z994 u4 4) u19 19) u28 28),(R (R Z2061 u103 103) u120 120),(R u121 Z3037 121),Z4148⟩,⟨Z1225,Z2356,Z3509,Z1225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482595 ok2482595)
