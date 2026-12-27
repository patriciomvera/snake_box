import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2488221 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227943) (lf 155653) (lf 155653)) (lf 12013887651) (lf 128107668971721) (lf 57731139051561)) (node (node (lf 11678236816) (lf 3375445) (lf 11678236816) (lf 11678236816)) (lf 6789194545579406164104) (lf 1744981) (lf 69826438324271)) (node (node (lf 99516339626117) (lf 3441021) (lf 99516339626117) (lf 99516339626117)) (lf 132503030849705) (lf 1794203) (lf 8523800663)) (node (lf 1279039888305635340) (lf 139100905971869) (lf 17248821409) (lf 3162371))) (node (node (node (lf 78582687194285503361908741) (lf 3440943) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6778429477) (lf 5436448837) (lf 1080992018976014504)) (node (node (lf 14027071633) (lf 3244383) (lf 14027071633) (lf 14027071633)) (lf 102266259726498) (lf 103367511432038939215151126) (lf 1144045712696983726)) (node (node (lf 118208171548823) (lf 1523770) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 16980385949) (lf 8255266875)) (node (lf 10551960966121102983190) (lf 1613893) (lf 1876069) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 3522875) (lf 22541666230281) (lf 22541666230281)) (lf 6912548903) (lf 62128917192781) (lf 7584194667)) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 48934106603593) (lf 141303419347121)) (node (lf 101715631349911) (lf 846777897163571364) (lf 69825364418591) (lf 25502392428)) (node (lf 2214830105) (lf 125907571875973) (lf 1062977070777794724) (lf 3408145))) (node (node (node (lf 1155085) (lf 3408201) (lf 1155085) (lf 1155085)) (lf 57727112241161) (lf 1008921229187940496) (lf 139104127639781)) (node (node (lf 46732801122309) (lf 3408241) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 119311441666201) (lf 811059)) (node (lf 50031738707987) (lf 1531963) (lf 53332690018337) (lf 141304358887615)) (node (lf 123705863905425) (lf 44535120453701) (lf 135805189808295) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (lf 29139809902627) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 2214731785) (lf 3490133) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034123400) (lf 12544182333624451366932) (lf 13503584176538450182190)) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 131953275027600) (lf 14698569883) (lf 974935)) (node (lf 10805813403) (lf 140200551866543) (lf 7181475939) (lf 3227907))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (lf 125905424130211) (lf 5167947789) (lf 7449960547)) (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (lf 7315267627) (lf 122610110882003) (lf 13577312605488510992432)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 837768498751226002) (lf 16980222109) (lf 16980599003)) (node (lf 14966595743) (lf 46734143692805) (lf 107598382910851810972958756) (lf 3178761))) (node (node (node (lf 9740061028098951421956) (lf 3440961) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10847144907794660253730) (lf 53331750363153) (lf 68727060930661)) (node (node (lf 29139004465171) (lf 3408231) (lf 29139004465171) (lf 29139004465171)) (lf 3154468903) (lf 48934106505241) (lf 8892402629997261095088)) (node (lf 6789122479188201341064) (lf 846777897163456660) (lf 123710025195735) (lf 17249050813)) (node (lf 6509830173) (lf 1026932878649892996) (lf 61029808365607) (lf 3195157))) (node (node (node (lf 1946263557) (lf 3162443) (lf 1946263557) (lf 1946263557)) (lf 10920940892388331929636) (lf 6107603027) (lf 139104127590605)) (node (node (lf 86321931657363) (lf 3539313) (lf 86321931657363) (lf 86321931657363)) (lf 3288719401) (lf 123709622395033) (lf 2023651)) (node (lf 102814874558611) (lf 1414197357163397146) (lf 1585320401457250336) (lf 9445881521099734106334)) (node (lf 1335331) (lf 57729796874249) (lf 9076843046387410583718) (lf 3326235)))) (node (node (node (node (lf 1409359877) (lf 3522857) (lf 1409359877) (lf 1409359877)) (lf 55528894275619) (lf 876621) (lf 128108608430249)) (node (node (lf 5436088337) (lf 3424599) (lf 5436088337) (lf 5436088337)) (lf 3959808043) (lf 14564368581) (lf 140203907735783)) (node (node (lf 2080579607) (lf 3473791) (lf 2080579607) (lf 2080579607)) (lf 3959857203) (lf 16980336853) (lf 2056315)) (node (lf 6936696433977169445004) (lf 139650796044446) (lf 13060772241828668530722) (lf 3293443))) (node (node (node (lf 7231862348606289805445) (lf 3408183) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 15906513101) (lf 16846266603)) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (lf 7315267621) (lf 9076798002144061571270) (lf 13577312604388730732592)) (node (node (lf 18143619768329) (lf 1867876) (lf 18143619768329) (lf 18143619768329)) (lf 169328347856916) (lf 1826911) (lf 17114816699)) (node (lf 14966579351) (lf 55531042021381) (lf 130307497681093) (lf 3178765))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (lf 127005338427555) (lf 12396716465226405969936) (lf 8389533805)) (node (node (lf 29139004497941) (lf 3539303) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 53332287234073) (lf 1007735)) (node (lf 7969822190145161576584) (lf 170432221560854) (lf 140202833862815) (lf 69827243663455)) (node (lf 6509830161) (lf 179226167279687) (lf 108203214755541699262988326) (lf 3227927))) (node (node (node (lf 112160656171140) (lf 3342667) (lf 112160656171140) (lf 112160656171140)) (lf 97318121824393) (lf 12470404365078758055954) (lf 1957999)) (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (lf 401449) (lf 1794139) (lf 2056403)) (node (lf 120409073868947) (lf 9224227824150620029098) (lf 15101321425) (lf 9445881518900173848766)) (node (lf 87650737709102135901454371) (lf 114912455614661) (lf 62129454243941) (lf 3473693)))) (node (node (node (node (lf 4630618117) (lf 3391789) (lf 4630618117) (lf 4630618117)) (lf 29139809902597) (lf 1925325) (lf 132506789159081)) (node (node (lf 10805715081) (lf 3211609) (lf 10805715081) (lf 10805715081)) (lf 10994736881380318601250) (lf 972894631594852500) (lf 140203773485231)) (node (node (lf 5838725143) (lf 123155772080156) (lf 5838725143) (lf 5838725143)) (lf 417827) (lf 16980386005) (lf 8389615675)) (node (lf 6375612447) (lf 2621472) (lf 15772475619) (lf 3416479))) (node (node (node (lf 40133315338245) (lf 3522871) (lf 40133315338245) (lf 40133315338245)) (lf 1026919682161262724) (lf 1679501) (lf 9224444023324234498218)) (node (node (lf 12013723795) (lf 3228003) (lf 12013723795) (lf 12013723795)) (lf 11068532859376584917004) (lf 9076798002144061472918) (lf 132507192107185)) (node (node (lf 10330573015638421454868) (lf 138554572243056) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103915996995749) (lf 69825498701911) (lf 208915598884972)) (node (lf 18144022470681) (lf 125907840344261) (lf 1062977070778040516) (lf 3244303))) (node (node (node (lf 110512261177481) (lf 3227975) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 132506252353737) (lf 7315693645)) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 119311441764553) (lf 1007715)) (node (lf 32437539397651) (lf 101716973658265) (lf 1008928926708973726) (lf 1720444884563640414)) (node (lf 123705863954585) (lf 14362935495) (lf 128108608413863) (lf 3408153))) (node (node (node (lf 148437157003280) (lf 3178833) (lf 148437157003280) (lf 148437157003280)) (lf 101716168319113) (lf 14698602707) (lf 69826572574823)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (lf 925745) (lf 12765696389844703002650) (lf 1728691)) (node (lf 15944730714125) (lf 9224227823600260169882) (lf 15101272273) (lf 141304358904033)) (node (lf 15235063971) (lf 128107668906183) (lf 62129454243881) (lf 3490079))))) (node (node (node (node (node (lf 141839281831940) (lf 3309863) (lf 141839281831940) (lf 141839281831940)) (lf 8338730055520019054755) (lf 119311039013001) (lf 62129453998121)) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (lf 8560118009301034123428) (lf 46734814781461) (lf 69826438291503)) (node (node (lf 117108525670533) (lf 3473789) (lf 117108525670533) (lf 117108525670533)) (lf 132503030800529) (lf 14967070931) (lf 1040503)) (node (lf 1279038238836817932) (lf 103916332548252) (lf 9445746397715736690848) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3375413) (lf 10000343173) (lf 10000343173)) (lf 6778298373) (lf 7315529805) (lf 1925227)) (node (node (lf 14027202705) (lf 3277151) (lf 14027202705) (lf 14027202705)) (lf 128654538793122) (lf 103367511405016791359471638) (lf 1974385)) (node (node (lf 86871620378770) (lf 1638472) (lf 86871620378770) (lf 86871620378770)) (lf 12148170899) (lf 16980287693) (lf 8255135803)) (node (lf 10805829787) (lf 46734412161093) (lf 59930430971941) (lf 3522821))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (lf 3154436131) (lf 53331750395921) (lf 68726792478821)) (node (node (lf 15944596496403) (lf 3506533) (lf 15944596496403) (lf 15944596496403)) (lf 3288719403) (lf 48934106603545) (lf 141303419117745)) (node (lf 101715094462601) (lf 846777897163571348) (lf 12913153249393756520478) (lf 16980598973)) (node (lf 53328528777241) (lf 125908377247941) (lf 1892455) (lf 3457297))) (node (node (node (lf 15944059559941) (lf 3424585) (lf 15944059559941) (lf 15944059559941)) (lf 57727649128485) (lf 1080978823225868432) (lf 139104396091621)) (node (node (lf 83417800140907063963435012) (lf 3441009) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 123709622493385) (lf 679987)) (node (lf 10404368998033204142098) (lf 1414162721943142426) (lf 1585320401457315920) (lf 141304358756543)) (node (lf 1008894837821505688) (lf 48933703852101) (lf 9076870068535266394310) (lf 3195163)))) (node (node (node (node (lf 10872832132) (lf 3424553) (lf 10872832132) (lf 10872832132)) (lf 55528088969251) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 3288473609) (lf 3539285) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034107016) (lf 1531270608053633044) (lf 132507192090855)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 131953274978448) (lf 15101288661) (lf 17114783975)) (node (lf 10537361557) (lf 140200551866527) (lf 6778806307) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3506485) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 12249124497688531337228) (lf 7449960491)) (node (node (lf 1812111379) (lf 3375457) (lf 1812111379) (lf 1812111379)) (lf 2885984269) (lf 122610110881991) (lf 111225344864161882050265136)) (node (node (lf 18143619768341) (lf 1753174) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 1008926177527169180) (lf 16980598971)) (node (lf 10671579287) (lf 55530236715013) (lf 13134550210374361710628) (lf 3211529))) (node (node (node (lf 9740205143287027277828) (lf 3473729) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 96218610196643) (lf 62127843385361) (lf 62129722662989)) (node (node (lf 46731190509587) (lf 3424615) (lf 46731190509587) (lf 46731190509587)) (lf 7449468971) (lf 53332287332425) (lf 9445818464107209818288)) (node (lf 7969714099905612644488) (lf 3422871575) (lf 140202833862875) (lf 16980484285)) (node (lf 2214797329) (lf 1026937276964839556) (lf 61029808136231) (lf 3227925))) (node (node (node (lf 5167620109) (lf 3195211) (lf 5167620109) (lf 5167620109)) (lf 10920940888539839889416) (lf 5704933395) (lf 1080994218402152652)) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (lf 401455) (lf 1008925627905638600) (lf 2023635)) (node (lf 120409073885339) (lf 105016045559979) (lf 12986944728738332016672) (lf 9445881521099734106302)) (node (lf 2617548835) (lf 99135754527527676485877828) (lf 9076870068535266164902) (lf 3375389)))) (node (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (lf 3557105701) (lf 876635) (lf 132506789388489)) (node (node (lf 5436219409) (lf 3473751) (lf 5436219409) (lf 5436219409)) (lf 3959775267) (lf 14564368533) (lf 132507192058031)) (node (node (lf 47830836387863) (lf 3506559) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 14698586269) (lf 8523849851)) (node (lf 1302559) (lf 139650795946142) (lf 15504023779) (lf 3326211))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 1679557) (lf 15906726059)) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (lf 7315169293) (lf 8191327264458147414166) (lf 132507192107241)) (node (node (lf 48930482233367) (lf 138553766936676) (lf 48930482233367) (lf 48930482233367)) (lf 1387137825643986964) (lf 53332690034775) (lf 16846250171)) (node (lf 14966841503) (lf 11953868503918762827780) (lf 130307766132901) (lf 3326221))) (node (node (node (lf 110512261111941) (lf 3178821) (lf 110512261111941) (lf 110512261111941)) (lf 95668787273890) (lf 123709085556937) (lf 7584194637)) (node (node (lf 46731190542357) (lf 3309929) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 12691760790363645214744) (lf 974947)) (node (lf 7969822190145161560200) (lf 1396180759026647062) (lf 140202699612375) (lf 1720444884832141422)) (node (lf 87046200935750735069642768) (lf 179227241021511) (lf 108203214782563847118569510) (lf 3277079))) (node (node (node (lf 253969) (lf 3440973) (lf 253969) (lf 253969)) (lf 101716168335497) (lf 14430150867) (lf 62129856929895)) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 3288670225) (lf 8255168603) (lf 2056371)) (node (lf 981871590655615122) (lf 9224227824150620029082) (lf 17248821471) (lf 9408965512754617893054)) (node (lf 11208532131) (lf 119310502125765) (lf 57731273498697) (lf 3490077)))) (node (node (node (node (lf 2483200005) (lf 3440941) (lf 2483200005) (lf 2483200005)) (lf 55528894308389) (lf 1925339) (lf 1080992019110461640)) (node (node (lf 11879456905) (lf 3227993) (lf 11879456905) (lf 11879456905)) (lf 102816082649251) (lf 1761367) (lf 140203773452463)) (node (node (lf 10256777031044749778962) (lf 1277980) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 417811) (lf 15101239453) (lf 8523833451)) (node (lf 2080595991) (lf 21475229728) (lf 15504007331) (lf 3424517))) (node (node (node (lf 22541666164741) (lf 3359035) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 1712209) (lf 1941613)) (node (node (lf 14161207443) (lf 3375461) (lf 14161207443) (lf 14161207443)) (lf 1351139265060618252) (lf 9076798001593970114710) (lf 132507192074417)) (node (node (lf 10330573015638421454856) (lf 2064508) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103915996995733) (lf 53332690001951) (lf 208915598884972)) (node (lf 2214846493) (lf 112713432342661) (lf 1062977070778040484) (lf 3260687))) (node (node (node (lf 110512261243017) (lf 3260743) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 123709085524113) (lf 8389501005)) (node (node (lf 29139004465157) (lf 3309935) (lf 29139004465157) (lf 29139004465157)) (lf 12819226795) (lf 119311441764505) (lf 1007699)) (node (lf 50029725442067) (lf 12416614568) (lf 1144037465621479582) (lf 14093884496544902529118)) (node (lf 88521223381137) (lf 15436677319) (lf 131407143526599) (lf 3424537))) (node (node (node (lf 1302673) (lf 3211601) (lf 1302673) (lf 1302673)) (lf 128105521160357) (lf 14430134419) (lf 62129856897071)) (node (node (lf 99516071190661) (lf 3375485) (lf 99516071190661) (lf 99516071190661)) (lf 3288670225) (lf 1827035) (lf 1126035161941164210)) (node (lf 18143888187405) (lf 103916399665309) (lf 17248821465) (lf 141304224686305)) (node (lf 11476983971) (lf 119310502125705) (lf 57731273269289) (lf 3178785))))) (node (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 8560262142083443769540) (lf 13282128667113555558440)) (node (node (lf 1140957193) (lf 3424597) (lf 1140957193) (lf 1140957193)) (lf 8560081976655523119240) (lf 1531272257522516036) (lf 13503521126143666995246)) (node (node (lf 117110136348821) (lf 3506557) (lf 117110136348821) (lf 117110136348821)) (lf 97318457376912) (lf 16846151899) (lf 7986798679)) (node (lf 1279039888305586188) (lf 138551150198940) (lf 1859683) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (lf 55528894275589) (lf 5436448781) (lf 7449976939)) (node (node (lf 7674638256168252833928) (lf 3293535) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128655344124075) (lf 103367511432038939215052822) (lf 62129856946257)) (node (node (lf 117658348617879) (lf 138551887888456) (lf 117658348617879) (lf 117658348617879)) (lf 12550824099) (lf 14295867549) (lf 17114833147)) (node (lf 10805829783) (lf 55530505183301) (lf 13134568226422340206660) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 40134926016521) (lf 40134926016521)) (lf 6912532515) (lf 62127843418129) (lf 7315742821)) (node (node (lf 29138736029715) (lf 3539301) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 53332287348809) (lf 9445818464107210014928)) (node (lf 119309428007063) (lf 828761849185206420) (lf 12913288357932669026334) (lf 17249050861)) (node (lf 2214830097) (lf 125908377182341) (lf 61029942616103) (lf 3490065))) (node (node (node (lf 1946296333) (lf 3457353) (lf 1946296333) (lf 1946296333)) (lf 57727649128457) (lf 1728595) (lf 132507057823949)) (node (node (lf 83418980732527781374738436) (lf 3457393) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715651750) (lf 123709622493337) (lf 13651140118577370775602)) (node (lf 10404369013426501148690) (lf 1414197357163462698) (lf 12986944728738332016672) (lf 140204310388927)) (node (lf 1008894837821505680) (lf 57729796874309) (lf 9076870068535266394278) (lf 3244315)))) (node (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (lf 3557072931) (lf 8560262142083443769480) (lf 132506789404873)) (node (node (lf 5435957257) (lf 3359063) (lf 5435957257) (lf 5435957257)) (lf 1400875) (lf 1531272257522401300) (lf 140203907735787)) (node (node (lf 1677910035) (lf 3408255) (lf 1677910035) (lf 1677910035)) (lf 1466419) (lf 16980386011) (lf 17114783959)) (node (lf 12684894365) (lf 105015844126878) (lf 7181492323) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3522869) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 14027432133) (lf 16040960235)) (node (node (lf 1812127763) (lf 3408225) (lf 1812127763) (lf 1812127763)) (lf 7315218469) (lf 122610110881943) (lf 13577312605488510795824)) (node (node (lf 13745439023113) (lf 139652339056726) (lf 13745439023113) (lf 13745439023113)) (lf 1387137825643986964) (lf 1135030266031079580) (lf 17114816747)) (node (lf 14966579355) (lf 55531042086981) (lf 13134568224772871192612) (lf 3227913))) (node (node (node (lf 9740205152083120300036) (lf 3506497) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 127004935774371) (lf 62128917192721) (lf 7584194661)) (node (node (lf 46732801122323) (lf 3457383) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 53332287332377) (lf 9445818464106941382832)) (node (lf 7969822190145161576596) (lf 170427658059798) (lf 140202833862871) (lf 1153060609606910140)) (node (lf 53328528744465) (lf 1630279) (lf 108203214782563847118798918) (lf 3277077))) (node (node (node (lf 9887797112474236461060) (lf 3244363) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940892388331929608) (lf 6107619411) (lf 1135039063399416012)) (node (node (lf 117108257235091) (lf 3391859) (lf 117108257235091) (lf 117108257235091)) (lf 3288719401) (lf 977398781112287384) (lf 2023603)) (node (lf 102815008776339) (lf 103916399583387) (lf 1585320401054597152) (lf 9445881521099733975230)) (node (lf 2886000675) (lf 99135754527527676485877768) (lf 9076870067985174806694) (lf 3391773)))) (node (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (lf 2751766533) (lf 181426532859980) (lf 132506789388457)) (node (node (lf 82209907429036952849055752) (lf 3490135) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7181131819) (lf 119311307415701) (lf 140203907735727)) (node (node (lf 5838675991) (lf 3539327) (lf 5838675991) (lf 5838675991)) (lf 3557187603) (lf 16980336797) (lf 8389615723)) (node (lf 2214846491) (lf 21475229728) (lf 15772459235) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 3473719) (lf 13745036271621) (lf 13745036271621)) (lf 810740302977712260) (lf 15906480325) (lf 16040943787)) (node (node (lf 12013707411) (lf 3539297) (lf 12013707411) (lf 12013707411)) (lf 1351106279309082636) (lf 9076798002144061571222) (lf 141303419363565)) (node (node (lf 48929945346057) (lf 1884262) (lf 48929945346057) (lf 48929945346057)) (lf 1387137825643986964) (lf 69825498701915) (lf 16846119099)) (node (lf 8191210140627843104918) (lf 11953940561512800755716) (lf 128108474179749) (lf 3162383))) (node (node (node (lf 92919001391241) (lf 3227973) (lf 92919001391241) (lf 92919001391241)) (lf 126455515512999) (lf 132505178579145) (lf 68726792429645)) (node (node (lf 29138736029701) (lf 3211631) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 12691792317210438467608) (lf 974931)) (node (lf 1269787) (lf 170432221462550) (lf 140202699612319) (lf 1720444884832141406)) (node (lf 88521357631641) (lf 179227241136199) (lf 108203214782563297027211302) (lf 3326231))) (node (node (node (lf 385041) (lf 3457357) (lf 385041) (lf 385041)) (lf 101716705222821) (lf 14698586323) (lf 69826572574827)) (node (node (lf 86321931657349) (lf 3449251) (lf 86321931657349) (lf 86321931657349)) (lf 7583703081) (lf 6376087579) (lf 1859795)) (node (lf 1286173) (lf 9224227824150619963546) (lf 15101321377) (lf 141304359002353)) (node (lf 11476967587) (lf 119311039013063) (lf 57731273498665) (lf 3522845)))) (node (node (node (node (lf 4630683653) (lf 3457325) (lf 4630683653) (lf 4630683653)) (lf 55528088969221) (lf 15705260236) (lf 1049465172316979368)) (node (node (lf 14026940553) (lf 3539291) (lf 14026940553) (lf 14026940553)) (lf 129205167055019) (lf 52232775720983) (lf 1080995317913796782)) (node (node (lf 87421443301523) (lf 1376296) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 16980385997) (lf 8523833435)) (node (lf 6375596059) (lf 21475229728) (lf 15772442787) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 3391803) (lf 40133852209157) (lf 40133852209157)) (lf 2751782947) (lf 53331750395977) (lf 62129722712165)) (node (node (lf 14161240211) (lf 3391845) (lf 14161240211) (lf 14161240211)) (lf 1351139264657915916) (lf 1777753) (lf 132507191877809)) (node (node (lf 10330573015638421438472) (lf 2080894) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 99517816152213) (lf 69825498701855) (lf 25502392442)) (node (lf 2214846489) (lf 125908377215173) (lf 1044961022799544484) (lf 3293455))) (node (node (node (lf 756688309946753156) (lf 3342663) (lf 756688309946753156) (lf 756688309946753156)) (lf 57727112241189) (lf 132505178546321) (lf 132507057873125)) (node (node (lf 46731190509573) (lf 3342703) (lf 46731190509573) (lf 46731190509573)) (lf 16040452267) (lf 123709622509769) (lf 1007667)) (node (lf 50031738724379) (lf 12416614552) (lf 1843297) (lf 141304358985967)) (node (lf 123705863938201) (lf 15436792007) (lf 127008828350631) (lf 3473689))) (node (node (node (lf 1433745) (lf 3342673) (lf 1433745) (lf 1433745)) (lf 128104447385737) (lf 14698569875) (lf 69826572574767)) (node (node (lf 117108257235077) (lf 3391869) (lf 117108257235077) (lf 117108257235077)) (lf 7583703081) (lf 1794259) (lf 2023543)) (node (lf 10477894764999764770828) (lf 139100906021045) (lf 17248821457) (lf 141304291786976)) (node (lf 12013854883) (lf 128106595147913) (lf 62129454227529) (lf 3359011))))) (node (node (node (node (node (lf 1335429) (lf 3375401) (lf 1335429) (lf 1335429)) (lf 2751766563) (lf 7969930299079227113608) (lf 132506789404901)) (node (node (lf 5435957261) (lf 3473749) (lf 5435957261) (lf 5435957261)) (lf 8560118005452542083208) (lf 1531272257522515988) (lf 13503584177088541573166)) (node (node (lf 117110136283269) (lf 3539325) (lf 117110136283269) (lf 117110136283269)) (lf 131953275027624) (lf 14967070875) (lf 974951)) (node (lf 103914654638235) (lf 138551150149788) (lf 6913040483) (lf 3219847))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (lf 99517145063587) (lf 7315497029) (lf 7315742763)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 3288686629) (lf 103367511432038389123694614) (lf 62129856913489)) (node (node (lf 117658348609682) (lf 1736788) (lf 117658348609682) (lf 117658348609682)) (lf 12550824083) (lf 16980287645) (lf 16980599019)) (node (lf 12819112095) (lf 55531042054213) (lf 13134568226422340206628) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (lf 6912598055) (lf 62128917192777) (lf 8389501035)) (node (node (lf 46730922074131) (lf 3359079) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 53332287348761) (lf 9445818464107210014896)) (node (lf 119309428007061) (lf 846776247694688404) (lf 12913288357382577635358) (lf 141304224653501)) (node (lf 53328528777233) (lf 954875284611965060) (lf 57731273252903) (lf 3178773))) (node (node (node (lf 42333143965709) (lf 3490121) (lf 42333143965709) (lf 42333143965709)) (lf 10920688686960707141640) (lf 5839167571) (lf 139104396091597)) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450033) (lf 119311307448473) (lf 2056439)) (node (lf 102815008792731) (lf 1414197357163462682) (lf 1585320401457315872) (lf 140204310257855)) (node (lf 1008894837687255184) (lf 44535120437257) (lf 8781695141208057757862) (lf 3277083)))) (node (node (node (node (lf 872488965) (lf 3506473) (lf 872488965) (lf 872488965)) (lf 6778298403) (lf 8560262142083443753096) (lf 132506789404841)) (node (node (lf 3288604689) (lf 3408215) (lf 3288604689) (lf 3288604689)) (lf 3154468899) (lf 14295916741) (lf 132507192090799)) (node (node (lf 47830433718291) (lf 3441023) (lf 47830433718291) (lf 47830433718291)) (lf 434227) (lf 15101288605) (lf 16577781975)) (node (lf 12684861581) (lf 139650796044462) (lf 6913024035) (lf 3285391))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 1712333) (lf 15906726115)) (node (node (lf 5570224147) (lf 3440993) (lf 5570224147) (lf 5570224147)) (lf 3288637453) (lf 119311441649815) (lf 13577312605488242360368)) (node (node (lf 48929945346069) (lf 1835104) (lf 48929945346069) (lf 48929945346069)) (lf 169328347856932) (lf 1135026967093543068) (lf 17114816731)) (node (lf 12819095703) (lf 46734412128261) (lf 13134568226422339960868) (lf 3326217))) (node (node (node (lf 92919001325701) (lf 3522881) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 12396644407632368042000) (lf 68727060930637)) (node (node (lf 15944596496389) (lf 3506535) (lf 15944596496389) (lf 15944596496389)) (lf 11142328842871013457958) (lf 48933972287513) (lf 9445818463007429755056)) (node (lf 7969822186296669536392) (lf 170432221560870) (lf 123710025162911) (lf 2089087)) (node (lf 6509830169) (lf 56630687899719) (lf 108203214782563847118798886) (lf 3211543))) (node (node (node (lf 112159850864772) (lf 3260747) (lf 112159850864772) (lf 112159850864772)) (lf 10920940892388331913224) (lf 5839151123) (lf 1135037413930598604)) (node (node (lf 99516339626131) (lf 3424627) (lf 99516339626131) (lf 99516339626131)) (lf 7583703087) (lf 1008925627771322520) (lf 2056419)) (node (lf 120409073901723) (lf 7010609527555859234970) (lf 15101321433) (lf 9445881521099197104318)) (node (lf 6644129827) (lf 99135754527527676485861384) (lf 1908841) (lf 3440925)))) (node (node (node (node (lf 2483134469) (lf 3309867) (lf 2483134469) (lf 2483134469)) (lf 6778331173) (lf 1794253) (lf 128108474212521)) (node (node (lf 10805715085) (lf 3539287) (lf 10805715085) (lf 10805715085)) (lf 58827026554915) (lf 14295802005) (lf 140203773485287)) (node (node (lf 5838659603) (lf 1245208) (lf 5838659603) (lf 5838659603)) (lf 483379) (lf 15101239501) (lf 8389615707)) (node (lf 2214846487) (lf 2621488) (lf 15369789603) (lf 3391749))) (node (node (node (lf 22541129293829) (lf 3506487) (lf 22541129293829) (lf 22541129293829)) (lf 1026913085091496068) (lf 1941709) (lf 15772442795)) (node (node (lf 10403111059) (lf 3195235) (lf 10403111059) (lf 10403111059)) (lf 1351139265060618276) (lf 9076770979996205891734) (lf 132507192107217)) (node (node (lf 10330320810210796666888) (lf 1966192) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 169328347742228) (lf 53332690034719) (lf 2072701)) (node (lf 1318945) (lf 117111747322053) (lf 130307497435301) (lf 3211535))) (node (node (node (lf 110511187435657) (lf 3211591) (lf 110511187435657) (lf 110511187435657)) (lf 126455515504802) (lf 132506252353741) (lf 8389501029)) (node (node (lf 46730922074117) (lf 3244399) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 123709622509781) (lf 974899)) (node (lf 32437673631771) (lf 1396180759026647062) (lf 140202699579551) (lf 1720444884832075870)) (node (lf 123705863954589) (lf 127008023060679) (lf 131407277777095) (lf 3375385))) (node (node (node (lf 385055) (lf 3490125) (lf 385055) (lf 385055)) (lf 97318121808009) (lf 14295916691) (lf 62129856929839)) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (lf 401425) (lf 6107586587) (lf 1859763)) (node (lf 18143888236565) (lf 9224218816401005428890) (lf 123710025113761) (lf 141304359002337)) (node (lf 12013838499) (lf 128107132035271) (lf 62129454243913) (lf 3359007)))) (node (node (node (node (lf 4630814725) (lf 3522861) (lf 4630814725) (lf 4630814725)) (lf 3557072901) (lf 1679437) (lf 1080992019110232232)) (node (node (lf 11879587985) (lf 3211615) (lf 11879587985) (lf 11879587985)) (lf 129205167022243) (lf 103367511432038939215151174) (lf 1144046262788374702)) (node (node (lf 118207768879251) (lf 1474612) (lf 118207768879251) (lf 118207768879251)) (lf 12550840499) (lf 15101173917) (lf 8523833403)) (node (lf 6375596055) (lf 21475229728) (lf 1053968771944571042) (lf 3482023))) (node (node (node (lf 40134925950981) (lf 3440955) (lf 40134925950981) (lf 40134925950981)) (lf 3154452519) (lf 62127843418185) (lf 68727060930667)) (node (node (lf 7748434236364146507923) (lf 3424613) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1351139265060569100) (lf 53332287348821) (lf 141303419347153)) (node (lf 88520954929289) (lf 103915996881045) (lf 69825364451415) (lf 208915598884972)) (node (lf 6509830175) (lf 117111478853765) (lf 1062975421309026468) (lf 3326223))) (node (node (node (lf 900803498022609028) (lf 3375433) (lf 900803498022609028) (lf 900803498022609028)) (lf 57727649128487) (lf 132506252353681) (lf 139104396091627)) (node (node (lf 46732801187861) (lf 3375473) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 123709622509721) (lf 811091)) (node (lf 50031738740763) (lf 12416516248) (lf 53332690018385) (lf 141304358887647)) (node (lf 123705863938193) (lf 1646665) (lf 131407143297191) (lf 3490073))) (node (node (node (lf 1433759) (lf 3227987) (lf 1433759) (lf 1433759)) (lf 101716705222793) (lf 981902380739747986) (lf 69826438324327)) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (lf 7583703057) (lf 2056411) (lf 8523800679)) (node (lf 1279039888305635348) (lf 139100906021021) (lf 15101206689) (lf 141304157569248)) (node (lf 15235080355) (lf 119311039013061) (lf 62129454227497) (lf 3211559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe5a49fc2270015 0x250e49b894185f2 0x15b24a2c5330acd 0x1b8c1a849478882) (w 0x46429d89498942 0x91c33d85ce9297 0x1454294841c929b 0x25461d38484929f)) (q (w 0x89c4a9c22d0015 0x77c0eb808092ab 0x77e47f882483af 0x1b324abc82f06a1) (w 0x1cea4acc45f0606 0x1e74413495b8e32 0x1e24479886c92bb 0xd1a4afc003082a))) (q (q (w 0x1f41c649618182 0x147420e496380f6 0x23fc44149658a1a 0x25a6085835092cf) (w 0x14444b5c5230839 0x25be3d2884e92db 0x23024b8c30f0661 0x25d6414897391ce)) (q (w 0x1e2c3c449778b4e 0x1eda3c5c0030f13 0xc03c878511f2 0x1a40ac815712f3) (w 0x21224bdc18502fe 0x7e42cf497d91ea 0x14004823692ff 0x260e485882e9303)))) (q (q (q (w 0x261e1a78985908a 0x1c1c1788241072a 0x231e48588c69313 0x11f437d498b9176) (w 0x263e47f88fc931b 0x264e39e8991908e 0x23fc42349958732 0x26664c88398932f)) (q (w 0xcc24cdc1cf1329 0x1e84444499d8622 0x26864ae8900933f 0x268e188873f0662) (w 0x95a4d2c21b065d 0x88419749a783f6 0x26ae109832e9353 0x1efe03c87950f7d))) (q (q (w 0x4141a349ad90ba 0x1ed447b87a8935f 0x1b924d8c079009a 0x78404049b391d6) (w 0x26de4cf882a936b 0x23ac4dcc90b11f5 0x1f62475c6e50e7a 0x209641289bb91fe)) (q (w 0x20b24dec4730961 0x242c422482d8f4a 0x270647a8890937f 0x23d441949c3921e) (w 0x12d24e2c90f1067 0x1e9448a49c788e6 0x8ac119800a9393 0x27360e0839e9397))))) (q (q (q (q (w 0x273e0d580b70245 0xc8c4e8c3210015 0x164c30585e493a7 0x275e23b86fa93ab) (w 0x24224ecc72b0df5 0x7242b349db9216 0x20e63d2883893bb 0x1d52465c8f51195)) (q (w 0x2422427c84f1392 0x26fe3a98909937e 0x272619180f30685 0x238246fc9db11bd) (w 0x11cc25b49df931e 0x278e423839e93c3 0x23f647e88ff1159 0x22cc45849e58ace))) (q (q (w 0x159c4f3c84d1163 0x261e4c3839693d3 0x21aa4f5c991073d 0x10543db89ed91f2) (w 0x19ec33989ef80f2 0x20bc48587d693e3 0x27ce4c18806905f 0xe5a4fac9db1155)) (q (w 0x8bc14349bf937e 0x24aa4fbc61706b2 0xd6448e49f989c2 0x278e3cc89e293f7) (w 0x27f607f84e7029d 0x22fa4f1c9e30fd9 0x206e40d88bf91ea 0x16a24ffc2bf0b5a)))) (q (q (q (w 0x19342f882bf1036 0x11dc05f45a98b0e 0x280e076800a9403 0x24ba502c4e7124d) (w 0xd6448f4a0789d2 0x282e22c840c9413 0x249a506c619126d 0x2052507c91f13fa)) (q (w 0x77c423481591f2 0xcb61ca832d1423 0x284e3ce87ef0309 0xd0a4cbc9971179) (w 0x280250ac32301d6 0x23fc40c4a1781e6 0x1f8a50cc8471033 0x286e3e787e391f2))) (q (q (w 0x153450ec70d0969 0x207447387f0943f 0x119c24447f1830a 0x165c50184989443) (w 0x1c9c4b64a038dea 0x1e763ce88ae9447 0x165c00580eb017d 0xf2a512c6f50dee)) (q (w 0x289e206840b085a 0x2212514c3210681 0x1194515c4891426 0x1fc63f882be945b) (w 0xc5c1a74a2f8cae 0xafc40d85ae9463 0x16a449a481b8cae 0x89c1a045a9926e)))))) (q (q (q (q (q (w 0xcdc50988269467 0x2240098011001e 0x28d6114800a9427 0x238445ec8ff1179) (w 0x28e635885af146f 0x240c40ec8e71039 0x1fd63d287f49477 0x20251ec79f1051)) (q (w 0x221a51fc2d5034e 0x15b2520c8c111ce 0x25d42d54a43915a 0x291e1258284948b) (w 0x240a524c3bd0b79 0x28ec39d4a4b91ce 0x18ec3f84a3b857e 0x24c448f8a250b76))) (q (q (w 0x289c25e8a2a8fe3 0x46c24d846707ba 0x105443587870f9e 0x161c4ff86590c8a) (w 0x2484126815d126a 0xd04075837d0016 0x274c4fe893b068a 0x168448f8a0f145e)) (q (w 0x4c00082870fe2 0x2824045803500e6 0x44044810b02aa 0x34019800f002a) (w 0x2fc25e8a2c8003 0x274c4aa80eb029e 0x2824000891f141e 0x44044810b02aa)))) (q (q (q (w 0x34019800f002a 0x1cf2000c0391246 0x28844fc47878db6 0x16a449847f1897a) (w 0x16a630c86110c2e 0x248a4ffc7190e79 0x5400780010b52 0x604580390026)) (q (w 0x1c4c2d4c6570e75 0xf5c38784b6941f 0x216e46c885a944b 0xcd2000ca130001) (w 0x1a443b54a13861e 0x28b633185ba9457 0x601a8001122d 0xe7c517ca11066d))) (q (q (w 0x1fb647f87ec949b 0x601b80011239 0xe7a527c5930b71 0xb6c0404a519422) (w 0xc9c192800a94a7 0x295e07c891a94ab 0x284a52cc3010511 0x222644487a11056)) (q (w 0x4c0088a4d123d 0x1222509c08b0112 0x7cc1454a5b936e 0x276c47d4a5d8512) (w 0x1072530c75514bf 0x290a394c7270e52 0x24bc3f888830f32 0x77425e8923140a))))) (q (q (q (q (w 0x246c07b8149029e 0x54019879986b2 0x23404480390022 0x245c50980010216) (w 0x3e40a54001806a 0x448e40f989ce 0x278c0be4001806e 0x5d43cc417d9236)) (q (w 0x3c0198a1302fa 0x22401c8011002a 0x4085808d0116 0xddc0d38a528003) (w 0x14e43aa401186e6 0x10543ca88708073 0x1c343b6417d8faa 0x1e663bb87958a9a))) (q (q (w 0x1fc61c4838b0101 0xd9a3d0c7a10fe5 0x21ac20a47f3862e 0x284e51b86b093c7) (w 0x245a521c5970b75 0x12ea000c0350002 0x11a4245403587ae 0x298e1de85b894a7)) (q (w 0x2472532c2df0511 0x1cf2000c0370002 0x119425a4a678dba 0x29ae381835094d3) (w 0x2404442c8f51109 0x1c644f5873c94db 0x1a5418086cc94df 0x247c10d893094e3)))) (q (q (q (w 0x29d64ba832e94e7 0x29de36b86dd0ea9 0x1d5a53cc71f06c9 0x12223abc7590da2) (w 0x36426783310dc6 0x29ee23384a08eb3 0x29f60d685070ab5 0x78e0f1807b03cd)) (q (w 0x28940f3c6f50bd1 0x23d44804a7f87ae 0x2a0e4d0873a9503 0xf62542c7130e75) (w 0x1ac2543c3dd0c22 0x25e2544c2ff089a 0xd3c08b8247048a 0xc441974a8b86a2))) (q (q (w 0x1e0c4348414951b 0x28ae3928a2a8f07 0x1262547c6ef0ed5 0x16542dc4a9181fa) (w 0x1d4a54ac65d1527 0xc040404a978b8a 0x2a6e11485ba9533 0x1da24dcc9b91075)) (q (w 0x11e42584a9d8a96 0x16642f14a9f8a92 0x197c3624aa18d16 0x16f2552c68d1547) (w 0x1072553c231078a 0x18242de4aa98786 0x1f1a555c593077a 0xc072878111ee))))))) (q (q (q (q (q (q (w 0x2ab604f80808f8f 0x8c41434aaf8352 0x2cc28081729563 0x2236485888c8167) (w 0x1ec2559c0d9066d 0x1054036886911ee 0x1cea434c441089a 0x10cc3944ab593d6)) (q (w 0x17ec13547298e9a 0xc3c4c34ab78482 0x1b7436b89be9573 0x17d41208268937f) (w 0x169c36c873a9577 0x2afe4c88396957b 0x1cea560c7190e76 0x19445604a6194c2))) (q (q (w 0x9041a74ac385f2 0x18242f44ac58e0e 0x2b1e2c9870f07ae 0xf1a4dac1d91369) (w 0x16ec2de8435004e 0x2a9c1188ac9850e 0x164c3058a9a9597 0x2b3618889aa9537)) (q (w 0x16f2567c97d0fb5 0x16544b24ad18782 0x1f7e45987de95a7 0x1e3e20a878f10dd) (w 0x1222437c6190d9d 0x182c2dd4ad581b2 0x2b66023813c95af 0x70c56c4adb899e)))) (q (q (q (w 0x2b7617c839e95b3 0x288256fc3a70919 0x132c56f4ae1874e 0x13340e7813895bf) (w 0xe9c2fe85ae95c7 0x2b9e392893c95cb 0x2022574c5870b49 0x26ec4414aeb917a)) (q (w 0x26ee0e083989107 0x15b2436c86d0829 0x25f44054aed888e 0x9bc577c39d12fb) (w 0x2b144f9826c95e3 0x15b2579c3170482 0x34c56c4af593ce 0x2bde30385ba95b3))) (q (q (w 0x257a405c8f51015 0x23dc3da4af98526 0x203257dc07910f2 0x20cc562479f8f3e) (w 0x4544ab4afd9092 0x4f23d3c7a70e12 0x1edc03c4957904a 0x1e963d287e08f6f)) (q (w 0x1cea3edc8f50fb5 0x292c46047e18c92 0x292e0e1856c9183 0xd4257fc8c10b49) (w 0x1ac2580c1150e12 0x2c1639d8b0393be 0x1cfc583ca6d090d 0x203651e880c9613))))) (q (q (q (q (w 0x2ba251ec6e3090d 0x4344bc4ae9874e 0xc3c1974b0b8222 0x2c3e36d8486961b) (w 0xe54588c9851601 0x163c4af4b13862e 0x19cc4af458d8b1a 0x16342e885cd048a)) (q (w 0x102a58ac5f70752 0x23042d34b1780b6 0x1b7458cc6e10e7e 0xd1437c84989637) (w 0x2c7e536873c963b 0xd4a590c6350d91 0x20941984b23861e 0x169a592c13d104b))) (q (q (w 0x161c2fa8abb15d6 0x4ec567839e964f 0x86c2ff826e9653 0x133406c8b249657) (w 0x2cbe4c28398965b 0x21c420a4b319602 0x2cce0688b2490e3 0xcc459ac9b7090d)) (q (w 0x24b6384892c966f 0x178a3cec79d1121 0x1eb2448c70b0d22 0x16c14447ad91e6) (w 0x215647988549673 0x1e0647b87810005 0x127a59dc7130ea9 0xa2259ec46d0a66)))) (q (q (q (w 0x16ea59fc30300b2 0x18d41514b418462 0x42c29884b49687 0x209c540873c968b) (w 0x2a062c98890904f 0xcc25a3c10b0969 0x1b5459b4b49904e 0x14c5584b4b8dae)) (q (w 0x2d3630985b89563 0x128a5a7c4470d61 0x1b6c2424b5188ce 0x1dba5aac73d16a7) (w 0x160a3b7c7710dce 0xc3c4d5477188b6 0x10cc217840496af 0x13f427d84b096b3))) (q (q (w 0x2d76085814896b7 0x10dc5afc62d0839 0x209a5b0c6cd0d9e 0x119c2434b638e26) (w 0x2d9e08f84b496cb 0x120e36f84830b55 0x14ba5b4c3d70961 0x1a443664b6b82ea)) (q (w 0xc3c5624b6d8c1a 0x2dc6102828496df 0xdbe1ba86f306dd 0xdd63488a8f1121) (w 0x12e23ddc8d90f75 0xd3a547c70f07ae 0x1c4c39e4b738476 0x12cc37584b896eb)))))) (q (q (q (q (q (w 0x12e606f8b488967 0x1fea5bbc70f13a9 0x17b23fdc7b511ee 0xf8424f4b798ce2) (w 0x1fec03c43e18ac6 0x2dee24184848ff7 0x2df62a0853f13dd 0x1b2a5bfc1fd0df5)) (q (w 0x54a5c0c42f086e 0x2c1c39e4b8380b6 0x2e162a68772960f 0x2e1e39e89a1066d) (w 0x12c251eca3d0661 0x23e446a4b898a62 0x21ae20a868510d6 0xe3e1c8807f071d))) (q (q (w 0x58c00187890fc9 0x1e2648589b28723 0x17924d9c6e10b4d 0x27c51f4b8b8dde) (w 0x20ee485883a947f 0x9aa420c8511081 0x1e140014b8d8482 0x10544f6889e8f0b)) (q (w 0x16fa4f6c543082b 0x1eec03c4b8f8dd2 0x2c5a5c8c7d30f77 0x4542504b1787ae) (w 0xf5c2f14b9388ce 0x2c3c39e4b958e1e 0x2ce0c580b2972f 0x269a0c5c2dd1685)))) (q (q (q (w 0x16c4fb49a785b2 0x29ae18b8a6a93ef 0x2cfa552c7751549 0x1c1c4a64b3f8c32) (w 0x29fe3878a7e929b 0x2b625a1c4c31725 0x1c244a54ad98996 0x2ae63818ab89297)) (q (w 0x2a2a1f0c4c507c1 0xe8c58a4a8b8e0a 0x1e4e3c98002962b 0xa3c6c78d0005) (w 0x1e5c01040038f22 0x1e5e3cd80208f23 0x1e2010c7a30041 0x1ed403c479b8f72))) (q (q (w 0x1e63de80788f47 0x2523dac7c50129 0x1f0404a47b98f86 0x1ef63fc81a0812b) (w 0x7c20d0c7f70341 0x208416741f18ffa 0x1f0643b842a859f 0x10aa3e1c8750855)) (q (w 0x21fc238442b90e6 0x13e644e84f888e3 0x16423e2c8b70b21 0x23b437245919172) (w 0x1fe647786e48fef 0x682372c8f10dc9 0x242c0f841a19216 0x1ff6473886483e3))))) (q (q (q (q (w 0x2392410c8e71199 0x239c3dc486591ce 0x1f0e47387c28f73 0x2252433c8b310cd) (w 0x22cc3da48739166 0x1ef645987bc8f6b 0x20f23e0c8b30f81 0x23fc3c8483d91fe)) (q (w 0x1fde47f87f68f23 0x1e5a431c8f510c5 0x23d43fc479791ea 0x207e428881e8ff3) (w 0x82408c8511021 0x23dc409402190a2 0x1e8e47b87a29027 0x1e123e4c8f90f91))) (q (q (w 0x23e44f1478591f2 0x1f1647c87c490a3 0x1f2a42cc8f310b1 0x23cc3e847cb91e6) (w 0x200647988008fa3 0x11c243ac8f31135 0x23cc2c8447191e6 0x1e3646c878c8b23)) (q (w 0xa43bc8a71149 0x229c03c4003914e 0x1ebe42187ae80f3 0x1f523d9c8430f65) (w 0x210c3f447d59086 0x201642188048fd3 0x2d0a3c9c8430f25 0xc5c4c448438e12)))) (q (q (q (w 0x22563838b1490ff 0x17aa44dc1710015 0xdda2f3c5e70dd2 0x1cd4005889b064e) (w 0x2296187834e913b 0x1262453c30f06a1 0xc941bb48b38de2 0x140439a889d116f)) (q (w 0x22e61938a00913b 0xdca466c5890f11 0x1e2a46cc7351136 0x1bea472c313062a) (w 0x1c3c1ed48e78b2a 0x20c2476c4b3096a 0x229c19888ef83be 0x166431c48f1861e))) (q (q (w 0x9cc0a648f38d2e 0xd4c08582738296 0x1de436748f58476 0x18fc4f748f788be) (w 0x2dc09348f985de 0x1a5c2f141ab8356 0x1b441b248ff8e16 0xc5c11f8291069e)) (q (w 0x278e381834e9217 0x1ed258ac21704dd 0xf1a5a1c0650892 0x2e4e2de85bb086a) (w 0xf525ccc2f90d61 0x81c13549ad935a 0xbd43584b9b847a 0x8fc11e8b0a973b)))))))) (q (q (q (q (q (q (q (w 0xfc10a8790973f 0x1e4606e80690752 0xc5c5358b9f069d 0xbc41cb4ba18e06) (w 0x258610289609747 0x2bb25d2c9831589 0x1bd42584ba7899a 0x2eae1eb85e31753)) (q (w 0x286e0b18a1b0235 0x27ba5d3c1cf174d 0x3bc1a14bad8882 0x1bd42f14baf8646) (w 0x1f763fe87dc9763 0x18ac03c88db0d09 0x12dc3af8bb08ffb 0x1934572475f8966))) (q (q (w 0x2ece06c83309763 0x2ed642381df1355 0x3be08080ef0015 0x4060ef88471745) (w 0x19f41a789c50ea5 0x121a5dbc703047e 0x19415f4bb988d6 0x73409e4bbb85e6)) (q (w 0x14f44f74bbd8082 0x42c1a64bbf8a6a 0x1bfc33c87529783 0xe638080389787) (w 0x2f16224843d177d 0x28e25e3c3a70b55 0x28e617a864d088e 0x94c31681f30b75)))) (q (q (q (w 0x2b1c2f182e10d3e 0x2e9a34fc3d70b26 0x2f0a5d3c84d1162 0x1c7c01c4bc98e3e) (w 0x2ee05d86fa9797 0x2f3626680d3090d 0x123251bca370d51 0x22343eb4bcf92ce)) (q (w 0x2f4e4be826897a3 0x24660e781c11231 0x10725eac2170b4d 0x2b7a5ebc6690cc2) (w 0x16aa5ecc7d912ce 0x22f44304bdb918a 0x34c5ec8ad897bb 0x11443c1887895b3))) (q (q (w 0x2f7e1098a4c97b3 0x2b525f0ca110731 0x20b44cf83330dc6 0x2f8e2d588c51186) (w 0x1aa25f2ca11065d 0x18242dc48df91be 0xee45a64be78772 0x2fa62348486969b)) (q (w 0x18f631e85890b4d 0xbf40e78ba7073d 0x2de611d8b78974f 0x1d4a5f5c3b10f09) (w 0x1d525f6c71f0cfa 0x1d525f7c71f0a7a 0x67c3aa4bf18332 0x3644ce4bf38e3e))))) (q (q (q (q (w 0x6f40cf813897eb 0x2fe6176839697ef 0x1a7e38786090d3d 0x158a5fdcbe90a85) (w 0x10842464bfd8882 0x30061af834897ff 0x1e2c3db867710d9 0x4c13646778f0a)) (q (w 0x7241cc4c0384d2 0x301e1028268980b 0x9ba604c1c70ad9 0x73c1cc4c0b85e6) (w 0x303e3388b94981b 0x113a608c5310ea9 0x1aa435882cd15f6 0x3056102826e9827))) (q (q (w 0x305e01d821d04dd 0x2a60cc613078d 0x72c3cd4c1b8b2e 0xd3c5cf8350983b) (w 0x81c11e8268973f 0xd63878034983f 0x16ea610c4790df5 0xe7a611c5930c12)) (q (w 0x1a043a94c258396 0x309e18b8ac48d03 0xf42614c2090f09 0x21b442c89ef0a82) (w 0x21b42c5878a90b3 0x1a3439687689857 0x30be36f85d0985b 0x30c618b811106a1)))) (q (q (q (w 0x30ce1cc819506cd 0x30d60cb819f0acd 0x122261bc58917a9 0x22142424c3988d6) (w 0x263c39e4c3b9202 0x11f419186fa987b 0x30fe266848688fb 0x1aa4226844113e1)) (q (w 0x6e40bf49f18d62 0x130c5b241b982ae 0x273617e89cc9883 0x20da510c4c31441) (w 0x30ec39e4c4390e6 0x70456d4c4588d2 0x1fa44384adb81a6 0xd9c3138163188f))) (q (q (w 0x1b7c242462786ca 0xb841294c498b4a 0x313632b8bd49897 0x2c2a627c9a113fd) (w 0x9b410a82f385e6 0x90455b8b9b06a6 0x314602385fb0e0e 0x12345f483a313dd)) (q (w 0x26841974c538996 0x192410d8c558e76 0x3166120826c98af 0x1daa62dc9df0d51) (w 0x27ac3a04c5d8d32 0x317e37a849893d7 0x127a630c3bd0b7a 0x20e44398ac50dc6)))))) (q (q (q (q (q (w 0x9042e888d1119e 0x310c24f4c638e0e 0x318c37086df158a 0x2c9a631c7070bf6) (w 0xc6c3c24c65842e 0x19345934c678632 0x80a634c21705ea 0x191461b4c6b853e)) (q (w 0x31b636e8752986f 0x31be01d80cf0279 0x94a459c4331165 0x178c2f6861103fa) (w 0x49a638c6ed0dee 0x208441a4c738172 0x90456285d318eb 0x31e622c840e98ef))) (q (q (w 0x22c409c8b450acd 0x86c5f14c7b8fbe 0x31f652d833297c7 0x86c5f186e10dbe) (w 0x77c4b3875897c7 0x28de51b85a48eb3 0x2a6263fc03d12f1 0x7ec1514a998606)) (q (w 0x2c0462188429903 0xc9c0b483729887 0x4c00a8c7c9907 0x5611283328027) (w 0x259c199801f15a9 0x4c09e87d903be 0xb64640433381aa 0xb7c170876a98fb)))) (q (q (q (w 0xbe43288ab49903 0x3216432884a956b 0xcc2596c1cf1659 0x6fc1cc4c87936e) (w 0x322e3fc89009913 0x1262646c3c50015 0x18545164c8f89ce 0x42c29888ec9923)) (q (w 0xc8c1908c8c9927 0x9b258ec345163a 0x21cc467497d92fa 0x2b144c2839c991b) (w 0x1ca437785b8930b 0x318a394c6630e9a 0x70c09c4c63879e 0x12845e88138992b))) (q (q (w 0xbf457e839697a3 0x121c4418138992f 0x3645f148838382 0x2906520848497c7) (w 0xbc46324c998b4a 0x326e06c88f098cb 0x223a64ec99f106d 0x119c243849f12ce)) (q (w 0x3286393874c993f 0xe72651c6710ed1 0x259c2434ca5839e 0x269618789a4994f) (w 0xcc2654c64d0d51 0x37c1cf8cab9422 0x180c3574cad8392 0x279c1ce46af888e))))) (q (q (q (q (w 0x32c601783c6995f 0x1b6c01c4cb38866 0x22344ed84a18942 0x131c65acc0d108a) (w 0x1b1416b86a0996f 0x1b7c2d646a18d9e 0x2eb62268bac9973 0x1bea65dc3bf1521)) (q (w 0x7441ce4cbd8b32 0x330638e89ee997f 0x2f0c3ab871b177d 0x119c24f4cc38cf2) (w 0x330638d8cc0998b 0x331e0a980b1024d 0x1ec63d187b100d9 0x1282658ccb10b71))) (q (q (w 0x20dc4198873121e 0x1c745d685628943 0xe40df867d0cea 0x22bc487839d0eae) (w 0x10cc1e54cc99092 0x32ae6558c0c9997 0x16f42dd8669078d 0x32342524ccd8b2e)) (q (w 0x33461d085a4999f 0x26645424cd3880e 0x1e763ce849e99ab 0xf8645883e10909) (w 0x22b263dc0c118f5 0xbc1434ca7994e 0x23f439e4cd7804e 0x336e4ed8b3a99b3)))) (q (q (q (w 0x27ba4f2c9e50e79 0x170266ec67d0cea 0x1c5439d4cdf877a 0xbbc47c89ef19c3) (w 0x18fe31f8ce091f3 0x338e2ff821b04d1 0x2cd25f1c3a717c5 0x299c39e8bb30db6)) (q (w 0x221451e4b3581b2 0x2cd44838901105a 0x2c0c3a04b3581b2 0x26ce4d9832e9607) (w 0x1e1447280c50661 0xcda672c7b70f36 0x255e06881c112ae 0x339e29d853313dd))) (q (q (w 0x223a3cec79d0ac5 0x6c40934ce9931e 0x19e417e89be8363 0xbec65f4ceb992e) (w 0x33b638b873c997f 0x33be2c9859704ad 0x1c5c59e8ce90e79 0x16945ee83ea967b)) (q (w 0x31c06b878497bb 0x9b44f9835499d3 0x28de3248a3699e3 0x23b246fc8df0ea5) (w 0x27141aa4cf38216 0x27d42b34cf58ea6 0x1b8c25149f58eaa 0x94a67cc35319ef))))))) (q (q (q (q (q (q (w 0x17ac2cd8cfb85be 0x33f634883751122 0x159a67fcc670f6d 0x1d7a680c1cf099a) (w 0x6bc3b6475f87ae 0x12cc378847b0246 0x1742681c54d0962 0x20e441083530dc2)) (q (w 0x224e38388971126 0x1b7c1a98c750ba1 0x224c2518c758dc6 0x1c1c08a84c9079e) (w 0x341e10285bc9a0b 0x25e2252c88d0949 0x3032684c23f047a 0x30f44184d0b9212))) (q (q (w 0x1c4c687cb011a1b 0x1e1c61f4d11861e 0x1cea3c3c98f12ce 0xcc261fc7150c8e) (w 0x4c6096813117c2 0x1214689c6db0e7d 0x173a68ac98f12ce 0x345e56282410dc2)) (q (w 0x1c2c3b481b30ed5 0x1de43b44d198d22 0x181c5404d1b8a9a 0x2b1c6258b949503) (w 0xf346624d1d8b26 0x1a2c2cc85e49a3f 0x1a2c2cc8b949a43 0x349610d85ae9a47)))) (q (q (q (w 0x16aa693c607149d 0xcc2694c32f0dc2 0x1c2c5154d2b8192 0x1c342584a2b8eea) (w 0x6940a74d2d8a9a 0x214c1d941a582a6 0x162461547818f02 0x30ae29a85668b13)) (q (w 0x1224697c6df0b49 0x1c54321873a9a63 0x28a61158a288c87 0x3086397870d1841) (w 0x34ce16d82df0405 0x34d602384d10279 0x1c3c30883d70bd5 0x34de32f841c8bd7))) (q (q (w 0x68c5564d398cce 0x34f617e83969a77 0xa1a69fc2311469 0x2f8a6a0c2830136) (w 0x2e5a5f1c4cf0c02 0x20ac4ae899f1202 0x350e2ec83da972f 0x343618b8d0d1589)) (q (w 0x35162cc868b0bd9 0x35606a803d0279 0xa2a69ac1cf1a69 0x17c42e74d4780b6) (w 0xc5c1ab4d498b0e 0x35364c789fe9a97 0x169a653cca70acd 0x29ea6a7c5870be2))))) (q (q (q (q (w 0xa8a6a8c8ab111a 0x19c42f34d5385b6 0x355e21a83ca9aab 0xd0a516c22f1459) (w 0xc845194d5986f6 0x356e46385d49467 0xa2a653c1c9194d 0x1a0c3a94d5d8462)) (q (w 0x8ec6a44d5f8dfe 0x358e3288a849ac3 0x128a6b2c20d0f15 0x1b6436d85d1191a) (w 0x23f43a04d678e0a 0xf226b4c56d11fb 0x1d021e4c4990866 0x12641d085a51182))) (q (q (w 0x1494289841c9ad7 0x35be55385951adb 0x2d564b3898f16a9 0xd126b4c1c91ad1) (w 0x35c623b89550df2 0x1a441ec84ab0ed1 0x88419a4d739122 0x221445f8c48866b)) (q (w 0x1732624c73f1202 0x1c1c1e78115199e 0x35d643988c2999f 0x12ea6bbc47f0df5) (w 0xb41e34d7994fa 0xe436d849e9af7 0xeac4af4d7d8a72 0x7442b64d7f874a)))) (q (q (q (w 0x9342f24d818892 0x18b43364d838b36 0x35864108d609b0b 0x361e110864d1a9d) (w 0xa1a6c4c6f90961 0x24ca02fcd4100be 0x19843a649338ca2 0x2a4e30b8a929a83)) (q (w 0x185c2dc4d8b877a 0x2ac630b8ab09b1b 0xfe625d83f90969 0x16ea081c1030015) (w 0x354c1bb4d8f8dd2 0x24002841b11b2 0x156a0b8c171064e 0x169a46cc1b30a06))) (q (q (w 0x24aa6a9c5870be6 0x2cd26c8c92708e6 0x209409c4d93899a 0x17ec68248258992) (w 0xeac11285aa9b2b 0x142c28b841c9b2f 0x366e09381509b33 0x1d026cec07b00aa)) (q (w 0x9046ca4d9f9342 0x368656781389b2b 0x3432460c8c10e7d 0x2cbc4524d0d8e32) (w 0x128c4108c2e9b47 0x30be1a98893106a 0x369622385f707d5 0x325608a84c71929)))))) (q (q (q (q (q (w 0x49a6d3c3bd0931 0x1f7409d4da9834a 0x1f7622481cd07da 0x36ae07d822d0689) (w 0x36926d6c81104d1 0x20ac4638867112a 0x203419748959046 0x1b926d7c2691b4b)) (q (w 0x9a2372cb011072 0x31e26d8c5f905fa 0xb8c31c4db389d2 0x36d637386e905b6) (w 0x23ca47fc59911fd 0x198c69348f38e5a 0x348e3068d229a4f 0x2f9a5a6c6651699))) (q (q (w 0xc946354be78b26 0x2bde2c98af698d7 0x352a68dc70d1a35 0x17cc5744d4b8e06) (w 0x361635c8d8495d3 0x31120b8c73502e1 0x182468e4c458e2e 0xdd638583749a3b)) (q (w 0x2d0a558cab11595 0x1c2c3af41c7838e 0x2b2e0038ccc8ebf 0x4a5a1c70b19f9) (w 0x1c1c63b401381c2 0x33363838d1698ef 0x35f24a4c7091291 0x13246674cfd8e02)))) (q (q (q (w 0x1f7626887dc999f 0x32da51cc6031471 0x1c2c6b94cb78a72 0x30be3848c2e9a2f) (w 0x23e244ac4cb1129 0x14e466448f985fe 0xc1c03e830a9993 0x23ec4ed8038860f)) (q (w 0x1072185c7130e7a 0x31aa6b9c72d0e5e 0x10c3ee4c6b8b3a 0x28e610b8a388fbb) (w 0x220a6bec701196d 0x139c62f488381a6 0x16e26dbca63077a 0x1bd42dc4db998be))) (q (q (w 0x1ccc31983789b77 0x119c25f8b369b7b 0x25842d54dbf81be 0x258644588c50912) (w 0x2c526e0c703114d 0x29dc5624b158c02 0x232c41c890f1b87 0x9042fa85d111a2)) (q (w 0x24826e2c5870e06 0x20bc1a84dc78e62 0x74e3fd81d2905f 0x1fee332865d0839) (w 0x82610c82090f15 0x1d0210cc0f71ab1 0x336c42246558caa 0x11ec5b34cdb981a))))) (q (q (q (q (w 0x356632f874c96cf 0x372639a816b06e5 0x22da6e5c65d0b75 0x10cc60c48b78e66) (w 0x312260cc5bf0b76 0x4ea624c657074e 0xd1a6e6c1cd0082 0x1a343654dcf8456)) (q (w 0xa7c45b4dd18cba 0x1b3421886c6916f 0x28e61d38a388863 0x121a6e9c0c71771) (w 0x36c4724dd581b2 0x376618f83429baf 0x77c4c78a670661 0x300c17e86869bb7))) (q (q (w 0x1edc03c878511b6 0x24bc3bc89369bbb 0x1b4439d4ddf927a 0x378e21b874c9bc3) (w 0x379606881c11499 0xe26f3c30f1601 0x192449d4de98e26 0x2dba6f5c931126e)) (q (w 0x1e126f6cabb13e6 0x2d143aa4def819a 0x2d164c189db1b82 0x37c637086d3069d) (w 0x2af26f9c09b00b9 0x20a44ae89731202 0xd5436b834c9beb 0xd565088970869b)))) (q (q (q (w 0x283a6fbc1b70739 0x261a6fcc3971322 0x88453a49878476 0x32aa6fdc30f1b0e) (w 0x111c5094cab861e 0x26445424a138bfa 0x7045894991872e 0xbac17b87b69bfb)) (q (w 0xc3c4f14dff90a2 0x380e07f8b1c9c03 0xd4a702c2f713dd 0x1c346814e078152) (w 0x382608584ba9a07 0x278a705c4db1379 0x9041a649e3862e 0x383e0e887be9c1b))) (q (q (w 0x17b2708c2f11949 0xbc455d4e139752 0x385e1be83429c2b 0x54a70cc213066d) (w 0x1bc425d4e1b84ee 0x387e1178c909c3b 0x94a0e1c1c31665 0x162c0f841fb83f6)) (q (w 0x1214536873883e3 0x29b61d386490b17 0x8cc710c4770015 0x1eb40254e238456) (w 0x389e104886c9c4b 0x39a6ebcdd7066d 0x1d02073c78d0f9a 0xf3c24f464f8c9e))))))))) (q (q (q (q (q (q (q (q (w 0x38a608a8c9a893f 0xe7a604c44d1811 0x38b60e88e2b85fe 0x2b52250c5390941) (w 0xe846834ad5874e 0x246c293893a9a0f 0x24c2718c9271c5f 0x24d44958923158e)) (q (w 0x1b4436b8c569c67 0x1b5c5f2839e98af 0x1b5c6d2826e97cb 0x183422c84049b4b) (w 0x38de1e0800a9c6b 0x1072599c1c11665 0x348c54f8e350866 0x24da71ac3d709ba))) (q (q (w 0x17fc5ea4e398c9a 0x17fc2d34e3b8c9a 0x38ee3698e3a9c7b 0x1bea5b1cb63065d) (w 0x13ec20e45058a0a 0x18341eb89bd16b2 0x28c1444e3f9a46 0x133c6ea4e41813a)) (q (w 0x2ac402f4dd58daa 0x169202fc5931a7e 0x11e45eb4ab192e6 0x391628d891a9c87) (w 0x3645714e4781a2 0x25de4bb832e95c7 0x15b2724c1cf17c1 0x392e223882b1162)))) (q (q (q (w 0x393637a848f0b7d 0x30f2494c7091251 0x1c1c4944e4f8da2 0x2cce36b8b329253) (w 0x27ba56ac4cf15a9 0x1a442f24e518592 0x84c1788da49ca7 0x395e17c8ca49cab)) (q (w 0x264a72cc1f304a5 0x1b5c0e14e5b8da2 0x1f8636887e08387 0x2f5a72ec7031279) (w 0x18242c98a630a22 0x73c17e8be49cbf 0x398e384892a9cc3 0x397c732c7071269))) (q (q (w 0xf5c3068b429cbf 0x29cc73089370eea 0x24bc732832b1cbe 0x1b125a1ce5d1cc6) (w 0x2472730c66708aa 0x70c7184b439686 0x134402387370902 0x24745a1892f1246)) (q (w 0x81431d8c548387 0x18242c98aab14c6 0x2d225a1c6d10dae 0x364426c84990182) (w 0x2d0c49a87051256 0x120436886d7077a 0x24bc4cd893a9687 0x22420e1c1c30da2))))) (q (q (q (q (w 0x1b5c0984b498c1a 0x2cb441587df15c6 0x4c649386d71766 0x2d2a0e1c1c3125e) (w 0x14644938ae381b2 0x2d2e1eb8d02965b 0x3994491892b0eee 0x2cb425e84c3099e)) (q (w 0x39740948519124e 0x18343624b2d8386 0x391c4934c558d22 0x153426b84b09c8f) (w 0xf6c382892b1b22 0x399e49386fd126a 0x248c02386031ca9 0x39125a1c9271686))) (q (q (w 0x31e40198b339666 0x2cca72ac4e3077a 0x2cce4938923008e 0x24dc59986131ca9) (w 0x24740e189271686 0x34f2599cb2d1276 0x2ecc5a1c95d1092 0x115c20e4e558dae)) (q (w 0x2cce5718b329cd3 0x24d462a863b0e7d 0x116448e86d10bea 0x39ae48e86d3189a) (w 0x35143778a9d0839 0x115c1f683cd0bda 0x8ec31d86cb0876 0x369413585a705ce)))) (q (q (q (w 0x399c02386010d22 0x1b4c37e8e6b1246 0x315c6ef89371cba 0x70c2ae87031262) (w 0x25cc3cf882b10ce 0xcbc4ae89011052 0xcac48e8b3314e6 0x2b8c596893b0dae)) (q (w 0x393c4238d3c84d7 0x2db40128df287db 0x2c40844a9d9556 0x146c24c8a1d0046) (w 0x2a741ee84730a9a 0x1164309840f080a 0x6bc1c64a9d877a 0x1cc43b782df15c7))) (q (q (w 0x179468d854d143a 0x1a44303892b1b22 0x248c73384c90b26 0x12f409486fd153a) (w 0x39a43654a9d924e 0xb9c31d872d0e5e 0x36942d3892b1a36 0x11c30084c90d22)) (q (w 0x240473589231cce 0xcbc414895d12e6 0x377c54e893114e6 0x1b4c36b83ed126e) (w 0x157472e832b0e06 0x2cb449d891d0386 0x38d473243ed84d6 0x24ac4918e55126e)))))) (q (q (q (q (q (w 0x9ac1f684c3099e 0x70e0e186fd123a 0x346a135cdf5065d 0x144420e43ed8d22) (w 0x1bea54ecde314e7 0x13742c14b2d8b2e 0x351623d86fa9667 0x369611082f917c9)) (q (w 0x12c447f855312d5 0x13641eb861112d7 0x3447184df388e6 0x73c2408e4b12e2) (w 0x24ec6f9892309a2 0x397473186fd0386 0x154c7314df3925e 0x1da454c86c71a72))) (q (q (w 0x183c3ba86911a32 0x70c37e8df3126e 0x399472e893b0e4a 0x2d665ac841c9be7) (w 0x184425888ff0aa6 0x11cc37e84d907ae 0x24dc72d8e569beb 0x2aa26f9c92f1be6)) (q (w 0x2bdc2de865d0a26 0x24c271ac60f0b26 0x81448d8e351352 0x3924198832f01a2) (w 0x24bc0e186d71be6 0x38d655485bc9be7 0x33663688cd915d9 0x239a6f9cdf31cc9)))) (q (q (q (w 0x19842df4e498e5a 0x26a432b8a829c97 0x24bc6f981309507 0x3c607881028263) (w 0x18441eb8ba90bd1 0x2e2c68d410389ba 0x17b454385e49717 0x2e2e3078b8a9753)) (q (w 0x308439688b30839 0x2c05c80b10df6 0x153426b8a1d154e 0x22ce2408d911256) (w 0x241c4168e470661 0x2b8a6f9c1310dae 0x377c68d876f0e62 0x24c46f987e1126e))) (q (q (w 0x9342ec85dd1166 0x12c42ae81c3049e 0x287428c893b0dfa 0x4c4495854d09ae) (w 0x1c246c88703127a 0x37cc3f04ae38902 0x27545c58931126e 0x146449d81c315c6)) (q (w 0x4c4381893d0902 0x2b8e384892b0dfa 0xf5c02f80091165 0x15342408d910962) (w 0xa0a02fc92b09ae 0x2c34354820505ce 0x241c481882d10ca 0x24c46f585fd0fc2))))) (q (q (q (q (w 0x176c2eb893700be 0x2b8c33886910bbe 0x12c449d83d71246 0x36442a6851909ae) (w 0x70c37e87091256 0xcac094835d0262 0x17e2408703127a 0x175e39287770ed1)) (q (w 0x248a2edc6511bc1 0x20ac4cf8b951baa 0x70c30586d71766 0x11e470441c38b26) (w 0x153428e841d069a 0x22cc2ed893a9167 0x1a5c34885df126e 0x1c2449586fd0386))) (q (q (w 0x240441189830262 0x8ec36b8bb312ba 0x1ddc3f0893a8387 0x13741eb8d031bbe) (w 0x4a436a8ad51246 0x24ac381893d0aba 0x375471945db8e12 0x24042ed89310386)) (q (w 0x2ecc415895d133e 0x4c436b89270e12 0x17c381893d0b86 0x13745a5405f9cca) (w 0x70e3008bc68263 0x176e11d83cd1aa9 0x70a2efc98f16e9 0x1c0c49641c38da6)))) (q (q (q (w 0xe9c26584849167 0x341c242492d8daa 0x1abe17e86ae95ab 0x202571cc5b0e75) (w 0x3346144b4b80ae 0x1b5c198832f0036 0x30a64738aa89717 0x2c7e3688b1f1259)) (q (w 0x2d0e36b8b43065d 0x1b1462dc0a30d8d 0x10a400c87b09a0f 0x375614989789aab) (w 0xe726f9c6d10e79 0x1144d68e09837e 0x338c59583eb047e 0x230c4b7881110ce))) (q (q (w 0xe9c0e184cb118a 0x111c10d82fd0c06 0x219e00188da8387 0xcba4d6c1210719) (w 0x209e36886d7104e 0xe5a595c47b0015 0x1540404e4785de 0x393e0a681530242)) (q (w 0x2d0a72ac3b90b79 0x396e49b8b438426 0x398e48e8e5d0eea 0x26aa72dce5b1239) (w 0x1b5c39e8907105a 0x398c49d891d0da2 0x93408f8e369357 0x16c563875f0816))))))) (q (q (q (q (q (q (w 0x1d7e30584e107ae 0x2b1e10287450b75 0x2c3271bc7751285 0x38dc42381df158e) (w 0x1c1c49a85930c16 0x23b2563ce5d1356 0x10742a984791782 0x81457b86650cba)) (q (w 0x260c416823b161a 0x1a4447d890713aa 0x1bf42ae877f0e7a 0x26ac3af86d10dae) (w 0x1c1c49a87091256 0x24ec72e805f122e 0x25bc4a0475f958e 0x1dfe328873b120e))) (q (q (w 0x1d3c368875f1bbe 0x1d7e563893b1cba 0x20b44428ad51619 0x249c6f989071202) (w 0x1b543af84bd09b6 0x1c24495805f122e 0x1c1c49a860b0b26 0x1d7e563893b1356)) (q (w 0x3552563c20d1bdd 0x212415f85ad1c8e 0x20a44ae881d12e6 0xcbc0df81d10392) (w 0x8843268da505f2 0x24dc56ac6d30dae 0x39743af89310eea 0x48412780809783)))) (q (q (q (w 0x1b5c541893a9aab 0x2f043af89310da2 0x2f0608f814e9507 0x23fc51383bb0839) (w 0x16c6fa8b17153e 0x17c48b86fd07ae 0x1c244958707126a 0x2a0c497875f1356)) (q (w 0x364424c43bb9cba 0x16941d083a7124e 0xeea369c6d30bfa 0x26ac38389350c22) (w 0xeec36989228777 0x20b445f83310182 0x37ac3f089071202 0x377c3bb87791276))) (q (q (w 0x1d3c36b8a83125e 0x1d7c49887091cba 0x1ebc6c080488777 0xfbc1ea801310ba) (w 0x1b5c43088ad07d6 0x1212009c05f0daa 0x17f4223801312ce 0x2c7c49d8775126e)) (q (w 0x249c491892f074e 0x12f426d84e109be 0x9643af89310776 0x245c72e86d51356) (w 0x1c24495870700be 0x1ab42a98ca28093 0x16ec432863b17ae 0x2f941cf82051096))))) (q (q (q (q (w 0x111c48e860b05f2 0x246c49181c91686 0x24ac37e85271cbe 0x397439280490e12) (w 0xeee38389350b26 0xf5c30488ff129d 0x2d0429483c687ab 0x182c28a8bd7149e)) (q (w 0x246c1ea8b43123a 0xeec49382f9195a 0x24d472e86d70b26 0xeee384892b0e0e) (w 0x24c21eac94f1235 0x11821ddc3bb15aa 0x1b1c21980a38146 0x181c6938b950d8a))) (q (q (w 0xdac15043ef8b26 0x23cc37d82db0402 0x1d34239896d0b32 0x18345ac42018e4a) (w 0x24b449183d71a46 0x884197882b133e 0xfbc4988201124e 0x28ac3b485531a72)) (q (w 0x1bf41dd89370d22 0x24ac38389350dae 0x1c942ae80490e12 0x1b443bf42019cba) (w 0x2b1a1ddc2011276 0x1da2356c7b70036 0x2bda3afc72f0aa6 0x20b458682050ff6)))) (q (q (q (w 0x1d7c368873d120e 0x12438389350d22 0x1bf472e87091256 0x26ae41689a88eff) (w 0x1dfc4988df3120e 0x24dc100893b0dae 0x1a5c4b242018776 0x396a1ddc54d0bae)) (q (w 0x48404082df13aa 0x1bc439884b512c6 0x1a8c2a687690ede 0x24ac0248201125e) (w 0x245c38389350e12 0x28ae37e8e5d00be 0x142c48d84b9124d 0x160c217841d0a1e))) (q (q (w 0x28ac34b869b136a 0x24ec2a686d10dae 0x124100892f0776 0x1c1c49a87091256) (w 0x1bf472e805f122e 0xb7c4d684b49457 0x1dbc2f286f10e62 0x24dc34886071a36)) (q (w 0x245c37e85931456 0x124383893500be 0x3974100892f0a9a 0x35524d6c7091256) (w 0x248c0818a8f08b6 0x6dc06085830da6 0x20b445f83990662 0x2474483890112de)))))) (q (q (q (q (q (w 0x1b5c62b86490fc2 0x24bc1dd893b0a9a 0x1c2449580490402 0x17c48b8707126a) (w 0x26b449886fd1cba 0x20416a8b808207 0x12d44b1841d0242 0x1dbc37887310e5a)) (q (w 0x15343488d1b0ebe 0xeec08189368777 0x397437e8201125e 0x1c1c49a805f122e) (w 0x40e02487091256 0x8063b484ab0bc5 0x246c1008697129d 0x247430582f9195a))) (q (q (w 0x1b5c37e87251686 0x24bc26d89271cba 0x1c24495810309be 0x24d42c9805f122e) (w 0x2472100c0490e0e 0xe845c585bd0c16 0x221472384850f6e 0x6fc0e8896f105a)) (q (w 0x33644838901040a 0x80449d8df3104e 0x1c1c49a86d50b26 0x248c26d8927097a) (w 0x40c26f892f09c2 0x17c48b87091256 0x4c4b3892c8403 0x24c42fe83a70386)))) (q (q (q (w 0x12f438384470402 0x138449184db124e 0x24ac08184df125e 0x4e02f89170e12) (w 0x1dfc68b87251275 0x24d472e85930c0e 0x40c27080490e0e 0x17c48b87091256)) (q (w 0x222a009c013126e 0x4c498892d1356 0x248c26d89270dae 0x40c26f892f09c2) (w 0x17c48b87091256 0xcc06081488027 0x1cbc2a987728093 0x40e015800a80bf))) (q (q (w 0x10720e1c0df1235 0xf1454842018862 0xfbe33183ee8777 0x2fa369c02d0b79) (w 0x41c005477f82d2 0xbc20447e181e6 0x1c9c65e4827804a 0xd0c0818340925b)) (q (w 0x8b41e441039466 0xbc45ef49ab868a 0x30144848bca935b 0x259c43983e09457) (w 0xf86233890d1226 0x14e45e589c314f5 0x2a0e6578aec9387 0x24bc0e4893705fa))))) (q (q (q (q (w 0x3ac07d800a9523 0xf1c0178af6958f 0x159a56acd270cc6 0x2dec56f4b1f837e) (w 0x2d0e1d388bd12ce 0xcba5acc43315a9 0x14e46624b7b9bae 0x8261048b7a9717)) (q (w 0x2dee0dd81c50f35 0x2d925efc0a90f8d 0xbc41cf4b6581be 0x315e0e489e497cb) (w 0x328e33186130b75 0x74a044c08903a5 0x32f61cb839905f6 0x33663c2853d0f6d))) (q (q (w 0x28f60ef89671479 0x161c1d38a410b55 0x1b643a885ce9483 0x357c33f8bbe8ea3) (w 0x2b1c1a24bbf8ea6 0x23c17581d29a2f 0x128a6aac399072e 0x24c2237c46f0152)) (q (w 0x1fe441f4da58b0e 0xe6451e88469baf 0x29a42434deb81be 0x37d6213878094d3) (w 0xd026dbc6131b6d 0x17d46264e3786fa 0x2dec1cc4e5b8b0e 0xc546954e5d97f2)))) (q (q (q (w 0x23641b942098412 0x1426284847e91b3 0xcba695c45d0819 0x211c4ed81df14ee) (w 0x277272fc399108a 0x165431c4e63897e 0x1b7436c89769ccb 0x399e1788df892ef)) (q (w 0x34aa734c0fd0015 0x185c2054d2b8c32 0x27ba735c05b077a 0x3ec5c94e6d85de) (w 0x39be1178615068a 0x24fa738c4bf124d 0x24fe07f83451b56 0x89c1178e210791))) (q (q (w 0x16c02780ff068a 0x39d611083369ce7 0x1f1a73bc7ab0095 0xd1a73cc01b03d6) (w 0x2124186880b180e 0x301e120839d130a 0x2fa3bfc47b0efd 0x2c6bcc47b1af2)) (q (w 0x39ee1a382330456 0x300a5d2c30d1749 0x336273ec7bb05f6 0x29dc341803f008a) (w 0x333455b83190636 0x231c4ed8811158a 0x16ac45d88c51306 0x249c49883a70b0e)))))))) (q (q (q (q (q (q (q (w 0x343449d403f8bf6 0x2ade1bd83811242 0x21145d14cd99cf6 0x2e9666c8ba51cf7) (w 0x2f4e1028bd3072d 0x90455b834705e2 0x24742fd8ba50dda 0x85c4984ab786b6)) (q (w 0xf6c55b891d007e 0x5140a383df09d6 0x2e964fc8922956f 0x370a55bc935156e) (w 0x211466cc98313b6 0x14e417883971b87 0x12a55bcab7123a 0x24d273fc7ad0762))) (q (q (w 0xec42d54ab7956e 0x3a0e633834e9d03 0x20ec0aa87110fe5 0x211405f86fb1242) (w 0x2c1cb847b0efe 0xd1c119822b05e2 0x1c7c4c98ba29d0b 0xdec1c089211276)) (q (w 0x1c3c2c98e849d0f 0xe5c5a188469d0b 0x3a2630082f1042e 0x3a1c7428e8b9262) (w 0x27e4493892b1246 0xd6c0a28147097a 0x36046844145956e 0xd441b38bef015a)))) (q (q (q (w 0x20ec4ed88b1069e 0x2e8c422884d1306 0x2484491800d0e3e 0xc3418f89f913a6) (w 0x5161ad84bd028a 0x3a16338823b0bcd 0x29dc3ab83cd069e 0x260c44689db1716)) (q (w 0x18241788397108a 0x45c6844e8d8a72 0x1f32747c34f06a2 0x2e2c07183d310b6) (w 0x259c4398117090e 0x119c41888370942 0xf4c0718c9e90b7 0x1e143c688570f9a))) (q (q (w 0xd3c1a8823d022e 0x259c071848687a7 0x29dc3c6890d0f9a 0x216c1e983190636) (w 0x119c29c8175001a 0xf4c1d8848490b7 0xd2c53d4e9188ce 0x22144e082691d22)) (q (w 0x17fc664880b1066 0x253c31c8d39126e 0x5ac0b3839305c6 0x5d4395837706e2) (w 0x37e449d82170a72 0x24245d149c185e2 0x3a464908bcb1993 0x8dc2cd81f51382))))) (q (q (q (q (w 0x170c195834710b6 0x3a3442dc9311d0e 0x3a3a746c3df0252 0x24544b78839197e) (w 0x344e18bcb0232 0xc3418f89d31242 0x51c25e8a051d1a 0x126c2758ab706b6)) (q (w 0x2ac20a2c91d028a 0x1e120a3c8870db2 0x46c3e787d31cfa 0xc6418d819f0d06) (w 0x2b1466c8e0d199a 0x270e46389830482 0x74a4ecc31f13b1 0x7cc62540918122))) (q (q (w 0x24ba558c5e90bc6 0x17ec4914145828a 0x38a625c935156f 0x874235878d0f9a) (w 0x2d0c56f84850416 0xe4a3e6c3a712ce 0x2ed45d14e7d834e 0x247c746c30f176b)) (q (w 0x274c1198e8a9d27 0x47c3bf4e8b924e 0x248c74583429d2b 0x3dc7438349097a) (w 0x3a4618f8e909d17 0xd0a74bc30b1275 0x3a1c74589f91d22 0x5160a28e9301ee)))) (q (q (q (w 0x3a52745c31f1c2d 0x51448e4e91864e 0x241c4b78ba2828b 0x5160a2892e9d2b) (w 0x51274cc4db1255 0x33246f44e9b8a4e 0x247474c893b1d3b 0x51649781451d36)) (q (w 0x247c48d81c91bd5 0x3a0a6f5c4bd124e 0x3a0e06e80cb1a12 0x2f925a9cb530ea5) (w 0x29c6844e998392 0x8ac119800b04d2 0x270c49a8af7040a 0x342413349c38cc6))) (q (q (w 0x2bdc242820508d6 0x270c62583e507d2 0xfa649189270cc6 0x24c430082171685) (w 0x249c178879107d2 0x14f41f4c9671246 0x22c44ee856d1b02 0x211c424884d1016)) (q (w 0x12f40948e99108a 0x1384491849b0392 0x12f427089231522 0x270e0a2891b1bd6) (w 0xe7406e82fb1d1d 0x22344b78ca71296 0x22ac45a86dd1306 0x14e42338e6313ea)))))) (q (q (q (q (q (w 0x246c0e489c31256 0x270e0a284bd124e 0x724653c99916e9 0x270c49d891b1bd7) (w 0x6fc70749c3828a 0x3a6606f89709c1f 0x270e49789c31239 0x85c5d889971745)) (q (w 0x14e44f48ba29d37 0x246c49584bd0392 0x24744e184db028a 0x3a47484145925e) (w 0x36263768d889387 0x2ac46514e91868e 0x1c3c30485930d3e 0x2342b6469f87ae))) (q (q (w 0x29f437c88d89d3f 0x384a46cca8f144a 0x29dc3a985310ce2 0xd341a8823b0dba) (w 0x2de41a74a7d8e1e 0x14c437a8a770eae 0x384e749891c96f3 0xc7c750c9cb068d)) (q (w 0xe044e1c0f71386 0x3a960858a7c9d47 0xd42753c3d7151e 0x2d1e18686f9168e) (w 0x3a9e4ed89831d4d 0x248438f884f1745 0x1dfc4e5484f9d46 0xc340858921068e)))) (q (q (q (w 0x9045628e0d13c6 0x3a8c4c18e7a9d47 0x2caa73dc0f7126a 0xd1c25a822b0466) (w 0x260c5358b470216 0x39ec3878ba3108a 0x213c29889c31242 0x213e74380f7028a)) (q (w 0x2b144e1c7cd1061 0xfc1028347061a 0x2cae2fa832b0996 0x301a73dc21d1d01) (w 0x173c3418e0f05e2 0x319c56288351042 0xf4442b885d1cf6 0x33646e288bb1656))) (q (q (w 0xf4612085f50b0e 0xe743428e0f11b9 0x25844b782f11472 0xd3c490823f063e) (w 0x1b6436d871f0e36 0x3a1c3aa8a770eae 0x215e1d386010996 0x132c30089c31992)) (q (w 0x17bc513485d8656 0x744684800d1cf6 0x25bc45e839d037e 0x1b8418d8915121a) (w 0xbc41a88a7d069a 0x236470b810b0286 0x3a1c07b872b063e 0x25861eb8931124e))))) (q (q (q (q (w 0x25bc4e1c60d1285 0x8ec085891514fe 0x1c7c4f18a6b0eaa 0x102a4b0c9611242) (w 0x2f5253eca27005e 0x29f42f7860d1c72 0x236470b83470286 0x1b6438f8921063e)) (q (w 0x22f448787550e22 0xf5c4b088311066 0xf4449a885d1246 0x3a1c24d80f70252) (w 0x3a420a1c931124e 0xfc1ed83d1840a 0x262c73d403f87be 0x1f3c1e68c670ba2))) (q (q (w 0xc6c085811b0966 0x90424d8ac51c1a 0x216242ec5870bea 0x16ac134842705f6) (w 0x19fc1e683d10b4e 0x1d442e785d11abe 0x22f43cf8821121e 0x217441888351066)) (q (w 0x9042fa8587007e 0x14c44988927126a 0x3a2201fc53d0a6a 0x270c55843d18996) (w 0x12c442283470dea 0x248c1eb8ea71b12 0x14c401f870f07a2 0x4a442789310286)))) (q (q (q (w 0x384c74380f7028a 0x3a545ba403f924e 0xfc1e8c93b0287 0x173e17b839c807f) (w 0xfc48e475183a2 0x1ec0378190807f 0x5a464183931cfa 0x198431c800b053a)) (q (w 0x253c11582330b2a 0x19c418f83470a52 0xe43ab89210e22 0x1be29c83811796) (w 0x2b1425f83e107a5 0x1ba1c9c9151072 0x624008406f9992 0x216a0c4c1db0023))) (q (q (w 0x4a4562893510ae 0x3dc25f806f1262 0x248418f853914ee 0x2aec4e043d39796) (w 0xbc458a81f903ea 0x52c0198025046e 0x20d4250879f0216 0xd1c102818907a6)) (q (w 0xe44908711063e 0xcac0a281291796 0x12fc03789310702 0xbec67f402581ee) (w 0x33343418abb1cf6 0x6262fa8587158a 0x216a0fcc6010f99 0x62449a81f9097e))))))) (q (q (q (q (q (q (w 0xcac0948347040a 0x3dc03789310702 0x208448688bd1022 0x244c439894b1222) (w 0x12fc01289151072 0x274c006839280df 0x14e4012806f061a 0x384c19581291256)) (q (w 0x24aa012c927007e 0xfc012806f9d2e 0xe62012c91b123a 0x247c06f803f86aa) (w 0x10840be4189924e 0x26fc242811b0cfe 0x2b1470686e30636 0x211c4b388451306))) (q (q (w 0x2a446c083e882fb 0x5f449a8ea71246 0x624653893b05e2 0x21244058847108a) (w 0x7242b68c2b1256 0x249c4ee853d0a62 0x4a40bec84d1162 0x7e601281451746)) (q (w 0x19c17d80370f71 0x1f544388c670f76 0x46c33f87cf0fa6 0x1b7418d87531abe) (w 0x383429a853d0abe 0x1a7c49a8cd9158a 0x24ac0fc84cb1246 0x276c4c1884b0252)))) (q (q (q (w 0x329c49d8ba3108a 0xde01289270392 0xdc0fcc5391cc5 0x249c5d1884d1162) (w 0xeb44354037804a 0x33644b38757090a 0x1b6c38d871d13b6 0x27744fa88ab115a)) (q (w 0x8de17e82ed0392 0x23620bec17d1745 0xd44490810b06fa 0x29dc49a87110e3e) (w 0x276c4c18cd90eaa 0x3a9c42e89348727 0x260c1c985310a7a 0x132c4918ba3108a))) (q (q (w 0x24ec094892b02fa 0x5140c48927194e 0xdc49880250392 0x7e411b8cae82fb) (w 0x24c40be8539097e 0x940e48927006e 0x11ac59b4025923a 0x2e2c2ed8756806f)) (q (w 0x2fac2d7417d914a 0x17fc10b864d183e 0x1d3428a8d3683f3 0xc7c10c42379bc6) (w 0xe4e193898c8433 0x1c7c4f189c50ea9 0xf8609084b287a7 0xc6c08d43e987b6))))) (q (q (q (q (w 0x1a0e2658aec8bb7 0x46a3e6c0cd1771 0x33723eac46708d6 0x213e3ab87550e3a) (w 0x215e66e8cc10ea5 0x2f2242cc46512a1 0x5f242dcc051212 0x12fc4c1888d13b6)) (q (w 0x128625088a682fb 0x247242ec3c10b81 0x144455448d99d1a 0x301c1be89209213) (w 0x312c487c2f110fe 0x274c473870f126a 0x1c9c24c83bb077a 0x244623980ff12da))) (q (q (w 0x72407f85f5121d 0x30445a349519236 0x3014422898313b6 0x24b44ec89210e3e) (w 0x254449a870f0b32 0x7244b689111262 0x149c239891f1236 0x2474012814511b2)) (q (w 0x244618d8d08828b 0x3a92051c0a30d8d 0x2cea4a8ca2507ae 0x260c4ed83511926) (w 0x24740a283d092c3 0x237422187be828b 0x262e5d6868510d6 0xd441a78119047e)))) (q (q (q (w 0x29dc2b486230e3a 0x276c4b680390eae 0x211442689831162 0x246c0e485391746) (w 0x14e45d18dc30a4e 0x960a280251256 0x262e16685cb1315 0x24aa012c0251239)) (q (w 0x9448e893b1d3a 0x156c4764025828a 0x26366498754828b 0x2b124e0c3d90bcd) (w 0x9449749c394ce 0x53c02d88ec804b 0xd64075847b023e 0x362430c8d4294fb))) (q (q (w 0x13c6d5828b0502 0x284c5d84a7f86b2 0x284e110864d05f2 0x8a408d80a70015) (w 0xa143e882311523 0x91c17382f70f36 0x380464483970476 0x25744c188491b82)) (q (w 0x16544a74abb9046 0x2dc25a3c5bb1657 0x1f445484b7185ce 0x246c17b879b168e) (w 0x30146448397048e 0x21240278dc11c02 0x208c4ae8abb1306 0x1854331849b0252)))))) (q (q (q (q (q (w 0x246c5958c909523 0x25c458680df040a 0xb145c84a919522 0x32241cb811b05ee) (w 0x260c4248dc11c02 0x29c586882312ba 0x2a6c5a0800b040a 0x2a4449a859315ee)) (q (w 0x126c09486630c2a 0x9245fe8cc29523 0x46c03b80730a7a 0xc3c688030fa6) (w 0x2c3407080cd041a 0x77c4588dc112e2 0x213455c898313b6 0x250417c8845108e))) (q (q (w 0x9640948a91126e 0x1222039c49b097a 0x1f4c08d87d5019a 0xe5c17b82c50f76) (w 0x21246e08e011912 0x20ac4ae8983133e 0x8841d38b0d1046 0x12f409480731262)) (q (w 0x1ce27089230936 0x1d5c03bc5cb1269 0x276c0be8e011716 0x5f629c8983111a) (w 0x83417b82eb12f1 0x25c4586839701c2 0x1da548c823108a 0x38045c587570c22)))) (q (q (q (w 0x260c44689db02fa 0x128408c81171522 0x1cc27589f90a72 0x1f1a039c025097a) (w 0x249a03bc20d043e 0x7240c4407380e6 0x1f4c61a811a8313 0x33461c478d8f1a)) (q (w 0xb3400e8b528f8f 0x1f4c3e487bb01c6 0x38e054811b0f9e 0x1d4c3e982cd0f75) (w 0x121c36d87c98faa 0x25541a440e381c6 0x2ae61c080f7175e 0x324456586f71a2d))) (q (q (w 0xd42565c22f0c2a 0x1b8c36d834f0f92 0x2b2c49883a7090a 0x1a0c6c0853d126e) (w 0x276c4b388b113ba 0x2114423884d1306 0x2ae448d81c9180a 0x13844918a09123e)) (q (w 0x1cc25e80250252 0x30144f38e628f93 0x247c29c8ab91236 0x1f2427589f91412) (w 0x2a0a039c073004a 0xc8c4aa47c985f2 0x28cc56383490686 0x2cae4e983449597))))) (q (q (q (q (w 0x249a5a9c3591595 0x38400a407380e6 0xe74049856c802b 0x90c5c84bb983a2) (w 0xda5f5c78d0236 0x36047194037819a 0x30d43c68beb048a 0x2e4408d478d8476)) (q (w 0xe5c64482f705d6 0x22c4070878c9723 0x2e44423884d147a 0xdc4c18dc11c02) (w 0x3224548478d861e 0xc3c01b878d108a 0x2fae24d85a10f1b 0x21246e087cd1721))) (q (q (w 0x20ac4ae8983133e 0x24c41108b0d1046 0x2c7a3e6c49b17d6 0x296c00a4b1f8a7a) (w 0x1f3200ac0e10762 0x19e43ab47cd8252 0x46c54c853d126e 0x1e140a587cf03aa)) (q (w 0x87c06080cd050a 0x9145868971040a 0x168430b8e331576 0x276c491805b0252) (w 0x380411d8dc10216 0xeb46604a5b9306 0x33423587550916 0x2e4417b82eb0ac2)))) (q (q (q (w 0x21241cb83991912 0x2c34415895d133e 0x370452d89310442 0x132c094898313b6) (w 0x32240668a9094b7 0x296c411884512e2 0x2b427a8a1a94b7 0x37041b38bef0eaa)) (q (w 0xc3c4c1883b13b6 0x296c3e64a1b8e3e 0x246c03980250936 0x284c49b41898312) (w 0x184430789311246 0x1d5c2e589350c16 0x276c0be8e011716 0x14e45488983111a))) (q (q (w 0x128408b8119097e 0x940c4892b097e 0xd3c071835082fb 0x5f60be891e81c7) (w 0xfa20c4c3db0965 0x15402d80810c1e 0xa0414182e5126e 0xa1a1f4c2e705f2)) (q (w 0x248c49b805b0c32 0x22c42b68bc5175a 0x14c41f4839b109a 0x14e4495853d0a6a) (w 0x110c5e7809487d3 0xebc06e800105ee 0x21443c287bb00d6 0x352c08d87cf0fa6)))))))))) (q (q (q (q (w 0xa5433883e90476 0x56414682910526 0x276c1b38a790ea6 0x14d418b81291076) (w 0x7244fa85390a7a 0x3044bd40958e3e 0x274c005834503d2 0xbac17c893714fe)) (q (w 0x21141cd82e705ee 0xfa64aa83590fd6 0x25541f489830129 0x14c429c892b14fa) (w 0x1c7c0e4835913ea 0x18645e18936812b 0xfa62f58287126a 0xbdc3da884d0735))) (q (q (w 0x1e143dd80690002 0x352c08d87cf0fa6 0x29f44aa83e90476 0xa4c298855f0ce2) (w 0x1d543a981590522 0x276c1b38a7917de 0x7241ac81291076 0x16c49583170e3e)) (q (w 0x255419f8bc087d3 0x2834145455f86b2 0xfa22f5c2e705f2 0x17ac1cd88451306) (w 0x24ac491805b0abe 0x248404a84bf0996 0x246c1be81c9071e 0x5f41ac8ab91596)))) (w 0x28b2039c073004a 0x958b26 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(1,222653386473476),(8,75564800543957035869511824),(9,974901),(10,30528623955077411402825733),(16,130868728892618215167950853),(18,9371954888130228641910),(26,8523395679382683590806),(27,396363500009963539),(28,1720444884831969367),(31,3557031956),(36,6789122479188200300553),(47,9408947493956786774206),(55,138552827437153),(57,5152358504695070697128757312626773),(59,25389397733427606867582994),(60,222654191878160),(68,29015916919841163728584713),(72,29017208250474767954706456),(74,76473450466230945816420521),(81,5192893617573557357054497390166216),(89,10604470421),(93,9224480046619869503635),(106,84628054328772927114387461),(113,285877396602308986863501749126161267458884762306019344),(115,25389360826428660365017092),(119,99516675235989),(120,117108861280405),(124,64382716206258897103798408),(128,2531369),(129,6936804533563976654994),(152,77380661335269082463281304),(161,8523849769),(162,5152286702359551268872271210725526),(163,12581233460404688822340),(184,120409141239955),(196,8486502191785355837590),(197,16040419490),(208,15237433960843329093654),(210,7969822189595405746312),(213,14362566807),(216,122609909031058),(220,10478016363289416769556),(225,85767611654165),(227,129660873150808441663660040),(233,29015916919841163728584720),(235,123706736386205),(239,3416373),(241,123156108116120),(243,9076843046386403950758),(248,124825317342716425280978979),(252,7971868477007757737920510048935954),(253,95668988608679),(256,77380144857965164930744496),(260,1788098380413870109),(268,842274297536028825),(283,9445872513900143411357),(309,37782916828106973113630756),(313,65288230010875998232559764),(359,15495760444266467639334),(377,14811038575400266766671876),(387,16107577512),(389,69827377766487),(406,1955580078185276243988),(409,217903139613398485610763853829),(410,1387164214124494868),(422,20804059158),(426,21542379540),(439,855787295844155546),(442,77380661380308928101400766),(455,17047216314),(456,27202085455049552476389380),(457,9224480046622621261971),(477,8449581680390569140357),(484,68916741670855888258367620),(488,16912474153),(489,572022030170808358),(490,16980459548),(496,8191327264457341788313),(502,9408965510005369086167),(503,633901773564607953291932598487),(508,74357535088955371766227094),(522,192971404951628),(533,15495751454661412421644),(536,9445818464106941358256),(567,103367511405016790553763859),(568,14647120165776485146642),(574,9224480046622621212819),(577,107598235323379625314517013),(591,846786653983331405525146026057),(592,38387748641263419956568086),(594,124825944730198607066087446),(601,999917878962077846),(604,4612235504314728464413),(636,15938536370522745880602),(642,9076816020391130185906),(644,963886882651070610),(708,3726688208735562776580),(709,37783433354948290812723268),(710,3800475185030400983044),(712,14647192232167689969698),(724,208915598884965),(743,21475098641),(747,9408979023553500029150),(749,10256777042590024531991),(751,27985436797),(755,1071984270166769830),(787,52174673558427725714591216836771282962),(798,13134590746069945851940),(799,208915598811243),(801,208915598762085),(807,208915598811213),(810,208915598712909),(827,2292187135104995111894308496736260),(832,14093884496544902504495),(833,12987016787981436002336),(847,76776124638487672060977320),(848,633902075796053851399440351440),(854,25691629228868609012572176),(855,13577312605487772540969),(873,8560320698771720806533),(882,36876591371248183024173081),(916,9445872508951737442492),(936,21475631121),(939,210015244632158),(940,15384967403578830790681),(943,9445881518900173824215),(951,1153061708313116862),(952,77379554490087314501664913),(959,64986662688296940915032211),(960,25390246441303525124358148),(961,213862125879372),(962,216056316706820),(963,15385147560759205765140),(964,15237560108916392214578),(965,218255339962372),(966,314466996703041669905311506456),(967,220459195646028),(968,15384967403577018654725),(969,224852409729028),(970,9445881521098324631742),(971,127241951433774327643832325),(972,9408979025751650787518),(973,217706389553168),(974,292183169190859650092543639622),(975,3481897),(976,3514653),(977,213858098855952),(978,3547417),(979,227054990016537),(982,3252489),(983,3350793),(984,22971287808256118655918084),(985,3350797),(986,129660245848911147956273160),(987,215507366297616),(988,128451320029296518781566984),(989,220455168622608),(990,15827729771202034745366),(991,224853215133712),(992,15827792847988184350732),(993,15680218895398507937804),(994,14499618279578013556770),(995,12544182333623511719955),(996,508960090112991264),(997,3252501),(1000,3252503),(1002,10256772556582583205911),(1005,3449113),(1006,31435650307131915578294289),(1007,3514649),(1008,117110136389781),(1009,3219739),(1012,3350811),(1014,3416349),(1016,140200551866512),(1017,172631513325594),(1018,3547421),(1019,15385134061506068627506),(1020,15532708014095745040434),(1021,132507057823962),(1022,33854018585786434057388048),(1024,3252519),(1026,3350823),(1029,3449129),(1030,2531625),(1032,3547433),(1033,3186987),(1034,3219755),(1036,3416365),(1037,37782769240625442277589004),(1038,3481901),(1039,3547437),(1040,3481959),(1042,215423631687444204203330945044),(1043,8560226109437932511365),(1046,3547445),(1047,154489302958102),(1049,3449143),(1052,3547447),(1053,3383611),(1054,3416379),(1056,3547451),(1057,1540282755446382617),(1063,945824577762743854334721900560),(1064,216061149134924),(1066,3252549),(1067,7748194941032397636695644373762064),(1068,12544736285175113752649),(1069,4685981958111477850141),(1070,8707908163812029923461),(1073,3449161),(1074,3481969),(1075,201762665545732),(1076,279806488991789448598548226052),(1077,33854018603831622046941230),(1078,217710416576588),(1079,77380144848943669944123561),(1080,224307486343244),(1081,3514711),(1082,3252569),(1083,3318111),(1087,56628808589344),(1089,3247009808023130677270),(1090,3449173),(1092,187470289600532),(1094,3383639),(1096,9408924972660920434886),(1097,12654934865555545702422),(1098,6267544373110663585739529358196754),(1101,986391133604241540),(1102,986391685037899908),(1106,170432221585446),(1107,170432221585430),(1112,3514721),(1113,17047404663),(1115,1058449279075770522),(1116,7859155233203050152083),(1118,3416421),(1119,3449189),(1120,196271215165548),(1123,3383655),(1125,3449191),(1126,124826092412248034099478578),(1132,1376309),(1135,314473646569925404647941275696),(1138,218256615301124),(1139,9224480051571094864050),(1141,4612235522459690483762),(1142,8191327264458147430550),(1143,2548021),(1144,64874742988820),(1145,1148547663124029610),(1146,6288081818312266927601168893788210),(1147,77077913394053208400593041),(1148,114852565058364440001781790),(1150,23690453100),(1151,1148547113166889158),(1156,1139539363954860229),(1157,1414300711256449065),(1159,76471236478569904525877280),(1160,1881752564545586593796),(1164,123155771564057),(1172,15436791927),(1174,9335160516013486391474),(1177,1135032458007126116),(1183,64382089111547529099681938),(1184,2621553),(1185,2621680),(1186,12986944727089064632352),(1187,12987016787981637361696),(1188,12618969113984770957334),(1189,12618969115634038399007),(1190,13208377720715449483311),(1191,16980459677),(1192,7748648061242731082292346909352054),(1193,815244452360896658),(1194,99517145063570),(1195,3246865667546287382536),(1196,77380144857964064948953233),(1197,208915598770235),(1198,3449141),(1199,3911115109376611991556),(1200,8377170021392622506956000206962738),(1201,12819316881),(1202,16980459745),(1203,3416405),(1204,170434436710450),(1205,42374274424410542870739510228634190022),(1206,16980459733),(1207,3547457),(1208,20669964308),(1209,3481957),(1210,2924853),(1211,4538385488073688784932),(1212,1697253593662491852804),(1213,703167775667188906685771186192),(1214,11843278096073809510408),(1215,1053968771944571045),(1216,125355601207443),(1217,3383607),(1218,463898252631416864),(1219,91817140174896),(1220,56628204609568),(1221,274854728834647927501837623326),(1222,7748415323679420723813635215769623),(1223,3416445),(1224,69827377856560),(1225,21542969466),(1226,8389607456),(1227,2924865),(1228,3121184),(1229,68727664812057),(1230,169328750534676),(1231,3514709),(1232,3121461),(1233,4612235516959514861588),(1234,169331569106985),(1235,15436439719),(1236,169331569106994),(1237,37887379407770423859198230295972487316),(1238,29139809861652),(1239,7859159751647963676829),(1240,21762362033678585266511876),(1241,107605761626497342771732516),(1242,123706736386201),(1243,2793781),(1244,3121467),(1245,21475074073),(1246,9076798002144061595846),(1247,69826370756656),(1248,8781695141207252467878),(1249,1711538291092545577),(1250,3137847),(1251,9076798002144061595798),(1252,959370087072440467),(1253,125906229436562),(1254,1441214005917229081),(1255,10403119255),(1256,99517815996548),(1257,12148170884),(1258,9076870067985375895718),(1259,9224480046622218535059),(1260,9335160511064274591925),(1261,3383679),(1262,1585320401457315869),(1263,3121521),(1264,9076770979996407218326),(1265,170432825614374),(1266,4612235510914550005792),(1267,2892097),(1268,1445708813008830496),(1269,68726724886560),(1270,32040076422541273759055902),(1271,3911115109377417396240),(1272,7464206541237527728241128952430622),(1273,2548009),(1274,38387896309796550080135200),(1275,8449514108801221181593),(1276,119310501748822),(1277,101716973527080),(1278,64382716314358482300223624),(1279,25502392379),(1280,7859114700806403817619),(1281,69219378967641615043338372),(1282,119310501748820),(1283,119310501748832),(1284,101716168220724),(1285,72846340934460285912662152),(1287,208915733127269),(1288,2629941),(1290,846777897163366547),(1291,7859128224799693914259),(1292,2629933),(1293,8376949638745009106003906569404440),(1294,9408839395470833500310),(1295,9408852906269715611798),(1296,12544177830023884120084),(1297,16980598997),(1298,8523368657784919367830),(1299,574473094970082794893887996036),(1300,1031427681110368419),(1301,572010484828954653),(1303,176475173322772),(1304,170432221634598),(1305,846777897163497635),(1306,1031417234474549380),(1307,309519166034501308108228821040),(1308,4169419077552741883945),(1309,4612235516958776524812),(1310,1878049428829806612),(1311,12819243169),(1312,257522661737852840271552258084),(1313,1062977070777532579),(1314,11400556267445663858724),(1315,70124191579785292424700040),(1316,8560320698775009566884),(1317,12986944725439259844633),(1318,238717170945884180),(1319,1062977070912282820),(1320,20737032224),(1321,1531273906789842964),(1322,12550824068),(1323,117108257234972),(1324,72846340749790159054356616),(1326,8560118009301034098824),(1327,3137917),(1328,4686036011753776447582),(1329,8707908163813708046537),(1330,70124745022643749386526856),(1331,25502392371),(1332,6896628398844249301645466691870740),(1333,170432825614358),(1334,309521886228262387519549227081),(1335,68723436552224),(1336,77380661380308926557708457),(1337,139103926132940),(1338,196266382737444),(1339,210015244501043),(1340,1414200105942532138),(1341,103367511432038939215175702),(1342,67103352950425198752112787),(1344,1148550411634647238),(1345,4169401058205624565792),(1346,208915733127276),(1347,128107467563177),(1348,13577312604388730871825),(1349,93695551441253602592686084),(1350,169328750534692),(1351,8523395679932774949014),(1353,8707921674610912297129),(1354,1085496718383685828),(1355,115457101795695841183064103),(1356,132503030800542),(1357,1062976521021759651),(1358,9445872513899673854140),(1359,9076811514592278274246),(1360,9076883580983483097286),(1361,77380587593335932066791632),(1362,9408979020804519690448),(1363,8560320698775009304709),(1364,1053968221517553861),(1365,1040457422299799716),(1366,97318457319582),(1367,122607426191521),(1368,74357498236005667501834405),(1369,1387155418031357977),(1370,68727664943136),(1371,109958210052137),(1374,114861087508179586827198500),(1375,3121200),(1376,68726724976688),(1377,8389533755),(1378,170431214927913),(1379,99516675203221),(1380,4706086072897311371056559204647076),(1381,846777897163497625),(1382,169328750534697),(1383,2629913),(1384,8560320698774203957381),(1385,139103590703329),(1386,76473450461726245536760008),(1387,8707903660214080315556),(1388,30528955996465789566951449),(1389,10330559527380601511961),(1390,21475762208),(1391,12544240887016878317588),(1392,102762421305910970848714772),(1393,37783433377478385121165360),(1394,107598567396306945705582628),(1395,16980598910),(1396,13134568225872584286281),(1397,2924841),(1398,12987016787981637328928),(1399,19931725856),(1400,3837138962656105070600),(1401,3837386670532020477960),(1402,1445708812606111776),(1403,1085497268072390820),(1404,32039854976026951008010244),(1405,185270796533776),(1406,176478528880681),(1407,14056905430107817787460),(1408,170430141186073),(1409,4612194984565888647216),(1410,37783433377477285340905520),(1411,4612235505966143651860),(1412,37783433354948290812723220),(1413,1697253590914048327684),(1414,20669964324),(1415,1531291499177353236),(1416,176477455138841),(1417,391845606395740185),(1418,10920927395333814951944),(1419,574474001664461016664517189785),(1420,37783433354957087979233316),(1421,4612172464368526975012),(1422,69218973125745250625945748),(1423,1585336894333059103),(1424,72846488553457668425384107),(1425,1396180759227973654),(1426,26598323611591230288461832),(1427,3984960646211441074212),(1428,3246843147348858814472),(1429,828761848245551236),(1430,9224480048271284650147),(1431,2547744),(1432,47832111513625),(1433,77379554490086765215948960),(1434,562998337637621785),(1435,3247009808024741494804),(1436,70125113957525223174881433),(1437,1720444885033467998),(1438,37783285731457754704044102),(1439,8892235968219517862033),(1440,8707908163813707686021),(1441,1032473428561996330061812801572),(1442,8377244298097395597152884615987253),(1443,9335115478367810650269),(1444,9408924972110828871878),(1445,905319193217540233),(1446,1085493419445952713),(1447,111225344855152483302449200),(1448,103367511405016791560798230),(1449,103366241099929),(1450,1878069769996509252),(1451,20669964329),(1452,76473450461726245536727237),(1453,1108005919353659590),(1454,6789122479188067024919),(1455,131407546106060),(1456,9445818460807466975408),(1457,572025875709968420),(1458,12544182334724164198429),(1459,9076798002144061104275),(1460,74357461301979627019452617),(1461,1135026967093542941),(1462,77380661380308376802107568),(1463,170431214952489),(1464,8560050449806849876005),(1465,170435510452274),(1466,25502408829),(1467,8781690636508180324518),(1468,7748648065776756344198764174499958),(1469,217706389577757),(1470,38387305910397901178519568),(1471,9224480046622017118371),(1472,1153054011731583152),(1473,65289410679062857581273236),(1474,77078245480485829981429950),(1475,563017027187671060),(1476,9076770979996205891679),(1478,10920940922624901677064),(1479,1112518865702125732),(1481,70126147164364328548991108),(1482,8781695141208057897161),(1483,1391681010240495636),(1484,1657386792527921232),(1485,1333122667058061320),(1486,13577312604388730732585),(1487,93696104676937679528656900),(1488,93696436758863402946920452),(1489,2621481),(1490,119307279974472),(1491,4169401056556357066777),(1492,74357719596934553090203814),(1493,609138438975003869461706629321),(1495,846777897163399315),(1496,13134590742770135670820),(1497,1387155418031472665),(1498,3557179433),(1499,4686022496002528108585),(1500,1585442997205139473),(1501,11068532855527891509265),(1502,84628386437713650757304337),(1503,7748194942241507982309353960603664),(1504,65289927187888124550340744),(1505,1720444884832100455),(1506,38387305919409498815537198),(1507,107598235323386772274618404),(1508,1720444884228038715),(1509,1720444883154165819),(1510,12544222866021097381913),(1512,2393557092557860895820887300947988),(1513,743151116342337574),(1514,13134568226422340206633),(1515,139104127590618),(1516,33853834064321745101848592),(1517,15938455309578213556260),(1518,2190757759251544668352068463411268),(1519,25388696716618210167922692),(1520,2531360),(1521,3726625148993387438105),(1522,21475172384),(1523,1062976521022054601),(1524,1531273906991308820),(1526,14093884494345543311407),(1527,14093884494344469569567),(1528,14093884496544901898271),(1529,14093884494341919203351),(1530,1387155418434150425),(1531,10330604571622541303828),(1532,21475221545),(1533,7099685189522523655457626275430420),(1535,12544182333624384331796),(1536,6936791015617329299604),(1537,10920940892388331929605),(1538,21475631133),(1540,12987016787981636968465),(1541,10920940888539705516040),(1542,21475631129),(1543,8560329705974398525551),(1545,500914421643819637894367853433639535886352),(1546,10921215642752396894216),(1547,89464348029139843910148101),(1548,72846488526432772394614916),(1549,125909316288644),(1550,1783450743420993561),(1551,1333122667527872547),(1552,1148542164492017842),(1553,1062976521022021796),(1554,175925081874449),(1555,170431215001641),(1556,619044377030187124733630783666),(1557,12987079838376621965344),(1558,9445881518900375281886),(1559,257522661258232982506991566870),(1560,1396180759630569497),(1561,11807330404531276496927),(1562,1585320401054195735),(1563,1603340298196131881),(1565,1715919842244706372),(1566,27985420410),(1567,25502392427),(1568,1531271707766235156),(1569,423386199433297945),(1570,562999987106652228),(1571,155588009607244),(1572,37783433336941039330173001),(1574,13134644787616005505065),(1575,20737663035),(1576,767612288667945322444228993049),(1577,6896281737849483845695695740895248),(1578,77380661380311127124738249),(1579,4612235510914550005789),(1580,10920940922625371480072),(1581,77380144857966264442298513),(1582,77380661420849021597499567),(1583,1022435876964696212),(1584,70126147119328882098208916),(1585,3800452665933491150889),(1586,59380540940329),(1587,26374201348),(1588,62129320009769),(1589,1058448727910678691),(1590,1720444884563640371),(1591,84628054184646193965113349),(1592,8781690621113876766894),(1593,117659757953175),(1594,35667149065315288290213910),(1595,4058752127206894747689),(1596,72846340934460285912645768),(1597,71284841281583696477783110340621631513),(1598,15704875175),(1599,180753149637104807116955320329),(1600,9445881521099733590183),(1602,3023169),(1603,187470289715220),(1604,21475631135),(1605,14056968488198980911154),(1606,2941271),(1607,7859258841836089974932),(1608,9335137994716478775460),(1610,10330613578271906013204),(1611,62129319591977),(1612,267426484283635823773781475396),(1613,531471488830873622),(1614,2793783),(1615,35666780062882019718774804),(1616,1153060608667377852),(1617,9335137994716479037604),(1618,175928370397209),(1619,8523849760),(1620,13577312605488242532400),(1621,53329870921748),(1622,3579051185408393478173),(1624,584377824689863854081204355237),(1625,116561655931045),(1626,314472436869256958434007523350),(1627,4686004472810408452118),(1628,13134568224771864559652),(1629,7969952822025367265413),(1630,96717607551220611071311896),(1631,175928370339857),(1632,4686026979260921790480),(1634,103367511432038939215175750),(1635,534854781291756143354450206856),(1637,125358554259588),(1638,13209264933140643504169),(1639,272378244514564324466885206041),(1640,13134969048988400787554),(1641,59155027327946957275708018381730652258),(1642,69827377856544),(1643,8560176560494236450949),(1644,1860056472005361705),(1645,4686036009553343791129),(1646,38387564236874176417480720),(1647,8707908163812835532964),(1648,208915598770283),(1649,89464680070535919931039782),(1650,762587084164157736837386993668),(1651,32040113316027771239383056),(1652,1769961385082691605),(1653,69826572509225),(1654,25502392411),(1655,125909316518055),(1656,35667148817594216893038600),(1657,8191327264458147430423),(1658,4686022498755333636118),(1659,103367511405016790554009622),(1660,846844682976048207788157222934),(1661,105014636109986),(1662,115465033918153988414038086),(1664,1585320401457291289),(1665,77380661308242536896708760),(1666,3837386685926860963865),(1667,9445818464107210014865),(1668,1512808670923533189124),(1669,25703489561),(1670,68726389432361),(1671,563017029469487129),(1672,572025877991694361),(1673,208915598770259),(1674,15385147566806721536068),(1676,9445881521099398504607),(1677,9408965510005838848215),(1678,8523427204579470934178),(1679,103370499912668569821438037),(1680,9076883580983483097254),(1681,1085496718316462281),(1682,107598382910851808959569961),(1683,1139543212379906244),(1684,107605761608481292780216356),(1685,72845750530553638397550728),(1686,9408852906269715611846),(1687,13134568226422340083780),(1688,7221379650771543236786418746949652),(1689,8338788606713825362083),(1690,10330613570576129925140),(1692,139104396091610),(1693,97318457319579),(1694,21475762217),(1695,125905424130194),(1696,9445872513899741094076),(1698,9224480046622352752787),(1699,70125113957525223174865049),(1700,108203214796077944535818278),(1701,1396185707432951830),(1702,27985420347),(1703,13134590746619634556964),(1704,106692057435979169445617686),(1705,13134568225872584187940),(1706,1441204659330187288),(1707,1067478470241067140),(1708,9445872513900143796412),(1709,124825944802264448179421222),(1710,70126146975193350909526149),(1711,1720444884832018479),(1712,128454530078061854622277733),(1713,208915733127281),(1714,1787958191607398404),(1715,304564685535939171768556896278),(1716,4612172460519364100125),(1717,4381527900319562712592897033412706),(1718,15705219229),(1719,8560320691625230835845),(1720,7859263336088862007444),(1721,17114816716),(1722,2924887),(1723,619044376919506660841263349906),(1724,5152341173534631584959373908279443),(1725,954875284611965077),(1726,572010484828676118),(1727,32040260867454665727688722),(1728,1585320401054539793),(1729,9076870068535265927331),(1730,1135038513643356337),(1731,1603343596663906357),(1732,999917878962077875),(1733,8707921674611717644457),(1734,8707894651363880632489),(1735,1112518865903722660),(1736,14160674900),(1737,563003285439946777),(1738,463918595274252313),(1739,107598235323386771469148165),(1740,15705317589),(1741,534854781291756143354450165896),(1742,534854781291796676850608128145),(1743,20737663084),(1744,11843206029682604687380),(1745,64874743119904),(1746,15301664867),(1747,8449581680390569533588),(1748,534854781291724614308432330888),(1749,6789217068525546578053),(1750,15975348768584749072420),(1751,31434026890058544154198052),(1752,10920981455021548027940),(1753,72846340934452039239540872),(1754,1112518866104737967),(1755,72846488526425624830746772),(1756,71335183677956398759051412),(1757,1062977070777917636),(1758,8744815141316914987162),(1759,3579060210200035606557),(1760,170432825565206),(1763,17114816570),(1764,8080529691580627828893),(1765,8892389116999154548900),(1766,84628386437713650757320721),(1767,8449455562006669320340),(1768,77380661380310577234706608),(1769,1531272257522049043),(1770,17833353133441839465103364),(1771,11621998270469320097842),(1772,846779546632364180),(1773,229256563433492),(1774,3300681810140649012371998989848199422351130640),(1775,141295700803680),(1776,208915598860396),(1777,1153060609606656188),(1778,238717170945859609),(1779,170430141210649),(1780,1720444885033295959),(1781,69827377766429),(1782,3800484171886811750436),(1783,14499523677043374071812),(1784,20804558886),(1785,25502392439),(1786,32946327961800136819097604),(1787,21476155440),(1788,69827377799216),(1789,62129320009781),(1790,391845606395715609),(1791,477431043625197598),(1792,170432825565222),(1793,69218973125745250625945753),(1794,3911115109377618853918),(1795,11437512777946292723731),(1796,175928370397215),(1797,9076798001594171441305),(1798,170431214854166),(1799,224856637816865),(1800,175928370339865),(1801,1474728),(1802,1333122121328828452),(1804,169328347783188),(1805,534845714089895152849112998036),(1806,9261373532570748764310),(1807,9335137994716478873769),(1808,117112149655684),(1809,1031441426817654949),(1810,14647039066893768007684),(1811,32039854976023652339064850),(1812,531472590490214425),(1813,175929444007953),(1814,175929444540433),(1815,14295203868),(1816,8322187292),(1817,747653619948109896),(1818,70730720768154582065520804),(1819,9334894775594569318564),(1821,1603346895869878313),(1822,107598567396306946577735716),(1823,74357830277393497856843977),(1824,8560230603689764896913),(1825,1139541013222318291),(1826,15101239324),(1827,21475762223),(1828,9408947492308190380210),(1829,9335110973118714773668),(1830,1062975420436734116),(1831,534855083523274103454310801556),(1832,32039854976018154646650896),(1833,77078097884011944036024486),(1834,8560320698774472695972),(1835,175929444540441),(1836,95668787273893),(1837,1603350193733673001),(1838,217724777472029),(1839,572008833279623200),(1840,77380587593335931865243849),(1842,9224444023324234522794),(1843,69827377799209),(1844,959355791340642450),(1845,69218973125754597615673497),(1846,34156065519222651804172304),(1847,40047638604432805108712122545159348377),(1848,116554742833239),(1849,534854479060395826285521346697),(1850,169331569106964),(1851,14462571626156672491524),(1852,25388881224593543000137746),(1853,107598235323386772274356229),(1855,982954919705807997295122317321),(1857,7971754532725911222169877832966160),(1858,1044962120431427623),(1861,1139513522411446420),(1863,767558490878573073346943123460),(1865,1474601),(1866,3121193),(1868,169330495365149),(1869,508962288934920233),(1871,12986944725436038520841),(1872,8449455562006669197458),(1873,51512230040835769392213514480981434409),(1875,1022608296107134116359058743414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2488221,get4 s2488221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2488221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e62039c073124d 0x5f62fe864d088e 0x7241f4c9e91809 0x2d8c110878c8abf) (w 0x24ec185830f1276 0x247c5048aca8bd7 0x1f3608f89548f1b 0x25bc59d85610731)) (q (w 0x2dd447d890713b6 0x32e424245619276 0x1212506c8bf110a 0x1b8c6338487003a) (w 0x2ee416380e30f6e 0x241c4b78983072e 0x1c4c47d89db0ea6 0x22c458f8901110a))) (q (q (w 0x2402071cb75120a 0x15842f54a13941a 0x183c49a45eb8252 0x79252dc6cd145b) (w 0x29fe0a981a5013e 0x37ac185812901c5 0x1cc2b085eb1276 0x2a473c4073924e)) (q (w 0xc2e39b8e3081c7 0x17ae03985618902 0x24ac2f585390abd 0x157e03984bd09b6) (w 0x1e143e78b1f0235 0x25c40f5801b0192 0x22c442381df161a 0x21144c18dc1109a)))) (q (q (q (w 0x246c0e48da3180a 0x6e094849b0a4e 0x25142b5871b1315 0x22c401c8cfd0eae) (w 0x2114426888d13b6 0x15840e48c051b46 0x24ac29c84a10232 0x25c200dc0730036)) (q (w 0x38e7008dc101c6 0x134c0c983df0289 0x14443e788990236 0x7ac06480db0f0a) (w 0x126c2408b0d12e2 0x77c6e0810b08e6 0x368c42288471306 0x149c48d81c9180a))) (q (q (w 0x6c2af80730252 0x59403381808037 0x1e2c3db87e510da 0x25c40f580db0f0a) (w 0x1c6c38e82cd1cbe 0xe43ab81170232 0x276c3f681df1b82 0x368c42288471306)) (q (w 0x15840e48a2b180a 0x1cc00d892b0a72 0xe630780948037 0x247a033c4370839) (w 0x47c4e8401b8036 0x54c0a6804f1ce6 0x26aa04ac35901fe 0x156a0a2c345045e))))) (q (q (q (q (w 0xd6449f44d38352 0xf6c2ec828a8ab7 0x8b465d8a7f0502 0x362425a800b027e) (w 0x29f42ad86ed0642 0x149c288809509a6 0x4fe1ac80ff08e6 0x42c144823b1a95)) (q (w 0x248c02d89fd0c32 0xbe449b8567098a 0x20e4458839b05ce 0x2f2c48a891312de) (w 0x246c49085390392 0x4fc74585271256 0x157c00d80ff06b2 0x51200dc073004a))) (q (q (w 0x4fe07f893f08ee 0x2c341988e791c01 0x245408b882d1072 0x24ac6f58de90942) (w 0x1204094830f1276 0x51648f84db097a 0x128638988fb0e79 0x3e40ed818d0021)) (q (w 0x16c37686e70216 0x25845a28dc11242 0x246c25089831436 0xc3c49d87131bd6) (w 0x6c0a280250252 0x247c03984730936 0x20e40718b0c8023 0x37ac6f48915105a)))) (q (q (q (w 0x1204094893b1256 0x6c0398011123e 0x272451989528023 0xc7c1c240e38692) (w 0x14b427d8a7d0ab6 0x25421980e3031a 0x3fc26d84730932 0x182c49a409586b2)) (q (w 0x2c7207cc3cf01c7 0x2540374145845e 0x1cc012801b0022 0x6e30585bc8023) (w 0x392a008c011125d 0xb9c4c3406f8b2a 0x8b4027828b050e 0xc8c075834480e7))) (q (q (w 0x2fc44e28dc0812b 0x134e1cc8d55032e 0x260c4ed8a971c01 0x38042e487528ab7) (w 0xc3c4c189db0f12 0x157c42284d28abf 0x134e389830f0972 0x2a2a2afc6f70689)) (q (w 0x37424545c998ce 0x28944b045eb875e 0x195c66a46e788e6 0x46008893c8fcb) (w 0x2c3244cc2411b61 0x321c3e34913948a 0x3f450147c7819a 0x14ec2528844927f)))))) (q (q (q (q (q (w 0x1262252cc890232 0x254e1de8aab1c46 0x261e4d486571b3d 0x262e6448dff072d) (w 0x303201bc315006d 0x133406c8a3d108e 0x4448b892f124e 0x26ae12b82849353)) (q (w 0x33724fec299056d 0x11ac0b14a1b8a7a 0x2d64693416388d2 0x1cac1bf82369457) (w 0x29165df8a76947b 0x381201dc03b0279 0x286c3aa4a7f987e 0x1ebc43e4a1b8ea6))) (q (q (w 0x21f600889168f5f 0x2c82548c9a9123d 0x384443e4a978cbe 0x2aee1788b149573) (w 0xf6c2948ad51262 0x14c429c892b0966 0x11245cf4acb87be 0x42c565856b14ee)) (q (w 0x34d4277813b01ae 0x133400883df008e 0x1c6c3404449839e 0x21ec43c88510f46) (w 0x108c15f456b88a2 0x3a8c7194681884a 0x10406082670476 0x1684340856b177a)))) (q (q (q (w 0x211c40c8c2b0d46 0x276c3ed880b0892 0x2c7c54888451306 0x159c29c892b0ada) (w 0x2ae442484cd039e 0x108c506468190fa 0x79c01a4acb8842 0x8ec49a870f07ae)) (q (w 0x99c08585ef0bea 0x15ac0208dcd04de 0x1a8c34089311596 0x202c22489231856) (w 0x21144c189db0fb6 0x24ac298856d163e 0x13340e785670a72 0xbc443e8ab91092))) (q (q (w 0x79e3008b42806b 0xd445a896f17c9 0xd648e887d039e 0xe9c1a3822f1261) (w 0x1b6c24384850182 0x24b442c89308893 0x2efc49a80390e1e 0x1454294841d0892)) (q (w 0x112629c892b063e 0x121450686e30c4d 0xe44988dd3074e 0x248438f8bbf126a) (w 0x212441d89670892 0x10f46068845108e 0x2c7c2b3856d1b02 0x5d42668a911856))))) (q (q (q (q (w 0xe643e81cf006a 0x112645a896f1819 0xd1a01cc87d0072 0x189e18f877f12aa) (w 0xafc15a862515f1 0x189c490871f0ea6 0x30406b80c70216 0x24c043813d0276)) (q (w 0x73c266856b011a 0x2a5c4e783768c4b 0x189c1a3841d04ea 0x1cac18f85151d16) (w 0xaf41638dd48c4f 0x248438f8753057e 0x30406b80c70c4e 0x110c212842317fe))) (q (q (w 0x24ac30c8625083e 0x20644b387db1246 0x10ec60688471092 0x2c7c2b3856d0a72) (w 0x1a8c26680111856 0x2a4401c8449039e 0x21f4685887d006a 0x1b414782b8806b)) (q (w 0x18ec06b87b30f26 0x374c3a6848710e2 0x286c38886db0e36 0x2c7c2b6844d10ae) (w 0x206442289db05f2 0x251c615884712ce 0x13340e7884d1162 0xbe40ba81cf073a)))) (q (q (q (w 0x21f401a877d126e 0xf9c50d856a806b 0x15b421480650073 0x2c3c09e8c2b163e) (w 0x1f6c4588185091a 0x21344ed87ed12ce 0x301442288471092 0xa3e06981cf099a)) (q (w 0xd601a891b10fa 0xe215ec00f0f61 0x4f42468b0f17fe 0x276c4b387db099a) (w 0x30ac42288471092 0x2c3a01cc4cd0ada 0x2c7c4fa88ad12ce 0x2bd41ce441f8a7a))) (q (q (w 0x4f2221c2ff089a 0x21343ed88b11d3e 0x107c01c44499092 0x213445881cf099a) (w 0xa3c48d40398892 0xd443e841f8702 0xe7201ac92f1522 0x21dc401453d9b42)) (q (w 0x1c4c4cd456b8a86 0xd448b893b0c4b 0x284c39c40358022 0x297c39c4627874e) (w 0x1dfe30a89308d03 0x2fba01dc0d70075 0x1d4a3d8cc31138a 0x1b3c338863b0d02))))))) (q (q (q (q (q (q (w 0x33d2340c7130d9a 0xd242cc2c5058e 0x21f201ac74f0902 0x189631288778e9e) (w 0xe243ec31f1c6d 0x21dc60684cd039e 0x4341c840398182 0xd3c1b38c2b03d6)) (q (w 0x260c41d88b106a2 0x1ec46068845109a 0x2484006871f051e 0xc340e784cd13a6) (w 0xe443b8347063e 0x24ec20f8035040a 0x26a448f862510ee 0x290a006c74f0902))) (q (q (w 0x3449740358456 0x7ae0e587b68073 0x263c53c82a90e75 0x31e2147c713107a) (w 0x2472011c023005a 0x32342e9441f92aa 0x189626083cf16a2 0x32420b6c16d0101)) (q (w 0x130424f47b195a6 0x17ec48e487788ce 0x24b629f892a916b 0x24dc56385971cdd) (w 0x282a4e2c22f068a 0x1ba431c49f58c32 0x284e2868d389417 0x1c7c490837d0e9a)))) (q (q (q (w 0x173a50dc77b0e22 0xeb424245cf838a 0x21f450a89ca9487 0x36ac005487d86fa) (w 0x2b4c2dc4a158b36 0x1a8252fc6150cc6 0x2d041e3841908ae 0x1dec3318a5f15a6)) (q (w 0x17cc2fb8931126e 0x2a4649a83df0bde 0x358a55cc2f91951 0x22fc5744acb931e) (w 0x2b5650786571202 0x2bd657482ad0b55 0x2a644da812102a1 0x13a4143828b05a6))) (q (q (w 0x1a8257cc61900b6 0x8b46ab83cb0832 0x1dec6d983dd15f2 0x13a430c845913ea) (w 0x34bc2454b1f80b6 0x2d0e3878baa9643 0x2d160ee80f702a5 0x674225843f19b9)) (q (w 0xd9c3aa86b102ba 0x212c41d89db10ca 0x237e38f88df108a 0x32825acc3cb080d) (w 0x1474286841d1a72 0x2e2e16a86cc96eb 0x20f445e8af506c9 0x1ec257ac3a70b0e))))) (q (q (q (q (w 0x845ed4b91845e 0x860348223007a 0x2ca25ccc1c1194d 0x32f25d5c1cb0086) (w 0x2eb65fc83990332 0x23925dcc7131325 0x22145d98a53003e 0x1cf44838901105a)) (q (w 0x2e1e06c8b8701b2 0x9225dec04704d9 0x2f3e1b28bbf83da 0x276c4b78bad1675) (w 0x19da5edc8fb120e 0x1ac410e844b087e 0x13d4056864d15ca 0x1d4c3aa823d17e6))) (q (q (w 0x21944f18a6b06ce 0x260c41d89db117a 0xe5c42288471096 0x87618b871f05fa) (w 0x3072225c6e1173d 0x6640e94677837a 0x2e7e6f885d095cb 0x260c4468b7d1291)) (q (w 0x211432d8647047e 0x2e8c4c88cf11756 0x264608a804705e2 0x2c041a683190491) (w 0x2eae3cd89831002 0x283c42c82f711f6 0x2fae08a87131bf2 0x283a5d6c8451759)))) (q (q (q (w 0x257a5fec8851202 0x180c46f87910ca6 0x1c7c3a98675108e 0x122a33ac84513b6) (w 0x65c0e9879181be 0xbc458a8395008a 0x2b3c4dd48df874e 0x1ebc2274bff95b6)) (q (w 0x1ac403484250096 0x21945dd82bf04de 0x212442588191016 0x17fc3268ba3108e) (w 0x2b82212c21705e2 0xc3c5d9444f8982 0x7ae0de81ea8f5f 0x169406380d70b11))) (q (q (w 0x133c1d385fd1a62 0x2fac0de8cd4818f 0x18bc2cf40d78cae 0x704069853c97d7) (w 0x25c44db8ae08a7b 0x2b2c4234ae18982 0x16c5a24acb872e 0x2b2e17c8aca968b)) (q (w 0x27ba603c1cb1c55 0x24da5fbcbf717d2 0x13a45a24c119596 0x7040698138968b) (w 0x30e66338350983b 0xcc2625cc111275 0x122a198c0cd062a 0xb640fd4c838dbe)))))) (q (q (q (q (q (w 0x1d7e386875e83f7 0x229202fc70d00bd 0x4c45348a58026 0x321e1ac8daa914f) (w 0x32ea646c0591a55 0x1c1443b4c9389ce 0x6e2c9801a90ef 0x23c264dc0131935)) (q (w 0x1c2471448f18026 0x2c5e2708b169943 0x2dd23e3c3150f8d 0xd6409f4b758ef6) (w 0xaf604282bc827f 0x38fa312c7050c49 0x4c2ad4caf8e1e 0x7360e684488ab7))) (q (q (w 0x82224c7090949 0x1c2437240218756 0x1b963818ea6894b 0x2bd265dc7091d1d) (w 0xd640394af58be6 0x2c5e3088b1680e7 0xf4a5b2c4bf16c9 0x136465743d38e06)) (q (w 0x29062f98a40995f 0x2852221c1d10885 0x3846f74a1586b2 0x860678020997b) (w 0x29fa0fcc2f503f1 0x23c5724a7f85d6 0x245a572c399072e 0x330e48e878d8f1a)))) (q (q (q (w 0x192e1d6864b1641 0x193410b8c3713f9 0x1fdc1d48c6693fb 0x2fa42c8848b09aa) (w 0x215c20984690a7e 0x1edc42389671982 0x21144ed879b10ea 0x1ac14c82ba8753)) (q (w 0xea2208c4110ca6 0x211c45e881913fa 0x276c4278079102e 0x1e440b8411108a) (w 0x211c40c83610aba 0x8fc4df834e8753 0xea2208c2fd0cfa 0xea6424880b183e))) (q (q (w 0x16f45eb81711395 0x13562c9837d149e 0x119c26a83a10915 0x248c498869f1256) (w 0xea42f786030bfe 0x2d4c42389670e9e 0x3a0c49a837d122e 0xea642289830f6e)) (q (w 0xa341bb81550301 0x3041a38205056a 0x1cac0e28065030a 0xd4226ac37d063e) (w 0x260c0ce819b14ee 0x4640d0453f93b6 0x35144e541a18a82 0x9ba2c8c70f0b26))))) (q (q (q (q (w 0x17fc74d81f91cee 0xd1c10285911262 0x5fc06080cb01ba 0x6ec29f81a11256) (w 0x1cac01c84d50752 0x211c45e88190fda 0xbf418f88491016 0x330c2088ceb126a)) (q (w 0x260c625891f06fa 0x3a643518941108a 0x6864a0884703be 0xe42ae821d0849) (w 0x12320fcc1a11242 0x20c6848b7d075e 0x12744da81b50102 0x19d41838e3305ca))) (q (q (w 0x259c12c83170d46 0x42c11e823b108e 0x19c43aa853117e6 0x1c7c42289db0ea6) (w 0x6d42ff81f8836b 0x245c3a7838f0072 0x2b44f18bb719d6 0x18ac146898314d6)) (q (w 0xd9c0ae815506ca 0x276c3a983171076 0x1c7c17e8397108a 0x2eea0dac1a11242) (w 0x11143dc865304b6 0x5dc684879310e2 0x5740da80dd02f2 0x8f45f980ad0c56)))) (q (q (q (w 0x29ac1b283670ea6 0x20ec4ed881913c6 0x2114423884b1306 0x1c7c18b82fd072e) (w 0x6120bbc1a11242 0x1e145bd806901ba 0x2b412487ff1002 0xd9c5f68bc903da)) (q (w 0x1fb44f18a6b06ca 0x211c4c1883b13b6 0x1c7c0bb8941108a 0x5de0d08921062e) (w 0xc5c38f8bcf13c5 0x686290891a82f3 0x65c5f886dd06a1 0x1a8c0d08c4a836b))) (q (q (w 0x74a0bbc1770072 0x279c34141b5836a 0x5da0fcc1c90736 0x1a8c62541778e06) (w 0x96e3698b92843b 0x68205ec0bd0a11 0x87426181150a7a 0x2542172c17705fa)) (q (w 0xf5c26e86e516f2 0x276c3ed8adb1246 0xe7442288491306 0x1c3c0bb82fd0382) (w 0x24ac0d08ceb126a 0xb96381821d05ca 0xb94183c7030071 0x276c6368b0085cb)))))))) (q (q (q (q (q (q (q (w 0xd221c7c7031306 0x28cc5d780ef083e 0x30740d043a9923a 0x24d433c838f0fae) (w 0xe40bb81150986 0xebe495821d0e06 0xbbc3eb85411755 0x14f460e8bd105fe)) (q (w 0x130c38181c101a6 0xbbe0bb811508ce 0x10464c188451285 0xebc2e182ef0341) (w 0xe4172821d1256 0x2c3c5e142ef8e06 0x211442389db12ce 0x5dc06981c1073a))) (q (q (w 0x10964178c1c875f 0xebe49a82f9075d 0x12764c1884515b9 0xbfc60387b51099) (w 0x21443dd8063088a 0x228444f88a30f16 0x4d412282470a86 0xd441a78111021a)) (q (w 0x1b7438d871d093a 0xe42ae8bc30eae 0x19e4177849b0e06 0x2b72031c1770382) (w 0xebc031891512de 0x6840bb81c1126a 0x18e10e87030072 0x31c45087ad0099)))) (q (q (q (w 0x1a44278be917f6 0xb940c2806500d6 0x126c38180390aba 0x1fb429e811105de) (w 0x4f442388bd12ce 0x34c1ce88490fb6 0x31e31d81770382 0x1d342b9857b14d1)) (q (w 0x42c4238967018e 0x1c0c01c853d073a 0x70417780630e1e 0xdf4395817701a6) (w 0x390c2dd40c7843a 0x164c305822f13b2 0x303c3ab41358e1e 0x1b944a885310dea))) (q (q (w 0x12f426789230c22 0x276c09a8931018e 0xbe41ce88451306 0x1c0c172891d043a) (w 0x5dc0e0806305de 0x5742b58178818f 0x30c41b38bed0eaa 0x21144c1883b13b6)) (q (w 0x248418b871f1376 0x15740bb82e5018e 0xbbc24d87030072 0xe40d080630b86) (w 0x2a3a031c21d0e06 0x70456e40c789ba 0x247c4d6891c826b 0x3641aa894085cb))))) (q (q (q (q (w 0x18e0318177123e 0x5de56a89c51261 0x119c2e485eb16f9 0x176c70643558f6e) (w 0x5dc491439d958a 0x29f420f8af902ef 0x24ac26f839d123a 0x14c45bd87d106aa)) (q (w 0x1d4c3aa8d5f0cfe 0x24044c189db110a 0x1cf40dd81c511f6 0x24dc01c8481194e) (w 0xe76389891700c6 0xe7410cc2191235 0xebe18f8917126a 0x37424580190305))) (q (q (w 0x23ac18d8c6702ca 0x104c314854308ce 0x228c3f388db0d0a 0xb1c3dd80790f6e) (w 0x22143a98755072e 0x24044ed896f0fea 0x6ec0e288fb120e 0x15740318ca70e7a)) (q (w 0x8640c1c7130072 0xd8448b83af0b86 0x1f441aa811a8433 0x357c72e831b0cfe) (w 0x22145628e0d0ea6 0x260c4ed8cd912de 0x71447d89071202 0x1c4c653873d0376)))) (q (q (q (w 0xd565ed873c858f 0xb1c1d7c7130aba 0x245c10c89fb0072 0x107c0c183ae883f) (w 0xe41b0821913f6 0x29aa0c1c917123e 0x260c563804f16ba 0x23ec19089d3123a)) (q (w 0x1cf41ce82c7036e 0x8663898917194e 0x2b141e989831759 0x5da1cec3170482) (w 0x1ca0bbc0630902 0x2b544e989310c2a 0x24745a2892302ee 0x157410c891b073a))) (q (q (w 0x247c03189370072 0x60c4908317122e 0xe5c16287fc82ef 0x25bc4f18a790ea6) (w 0x241c4c1883b13b6 0x1cf40dd81c511f6 0xc5c3898063194e 0xe7601c83af0433)) (q (w 0x74c423883b1865 0xbdc175828f11f6 0x195c6fc8a0f19aa 0x1cc4e989c51262) (w 0xe7448e860f168a 0x5dc49a82191236 0x24dc01c855d0902 0x1c4c48b891f00c6)))))) (q (q (q (q (q (w 0x1ce0c18921062e 0x27ec1aa82c70431 0x1c4c0c1892100e6 0x245c48f80390aba) (w 0xc5c57e8ba280e7 0x2ba415885aa82ef 0x1f443ea87891176 0x29ac6af8bf116f6)) (q (w 0x20c44868399072e 0x2bd42f983a7108e 0x2c7c49889230b0e 0x170c0bb891d1722) (w 0x286c48b874f0902 0x248418b83811236 0x18c49b8b7506fa 0x7140c241838072))) (q (q (w 0x1ac3c587bf01ba 0x1a1443588d711ba 0x8f4315815902ba 0xd9c3a98755033e) (w 0x29ac4f1890b14f2 0x260c41d89db0fda 0x18c5d18845108e 0x201446e41d3862e)) (q (w 0xb3431581790d0a 0x276c4f18a790ea6 0x86618b89831076 0x150c53c84671bad) (w 0x1a14209862b0c52 0x5e211ec7530eaa 0x8f448a88391082 0x1e445488dd1006)))) (q (q (q (w 0xe5c0dd82eb0f7e 0x86442285cf0732 0x246c50d855d03a6 0xdf449083170702) (w 0xe4031893716ea 0x5dc4fd818283a7 0x2dd41be892103a6 0x24dc01c80731276)) (q (w 0x1ce48b891f00c6 0x88c1d880010f2d 0x1e1403c80dd00d2 0x29ac0bc87ff1006) (w 0xa4442288491306 0x618b8a790526 0x92039c70300e5 0x1d3c26d84e51166))) (q (q (w 0x9bc1f386b0804b 0x22f440588650b5e 0x85c42388491096 0x13c1e441798c9a) (w 0x8ec4e0418380b6 0x2b141a78961126a 0x263c3a98a670ce2 0xef42da898313b6)) (q (w 0x2e8c24c8845108e 0x24c458e89cb08ee 0x1c0c00884e51cce 0x249c07f87130e9e) (w 0x74e48b832b00e6 0x35aa11ec7131569 0x183c49a863b0b0e 0x24dc34086cb0bde))))) (q (q (q (q (w 0xe6c33882e7047a 0x241c4ed896f0ea6 0x6dc2c0857f11f6 0x24c40c181530e7a) (w 0x3fc48e8d710e26 0x5143a7801109ca 0x139407f81d3123a 0x249c3a787030022)) (q (w 0x74e48b832b00e6 0x74c11ec5191275 0x245c49387030022 0x74e19580730e9e) (w 0x1d02158c9970b5d 0x211c4c782c78ca2 0xbf41cec39706ab 0x1c0c008823d075f))) (q (q (w 0xb8412a423d8e9e 0xb8614f8c6b0c72 0x24d443586e71259 0xd44562823f0216) (w 0x1d04533865b069e 0x276c4c78b3b0ea6 0x2e8c42288471306 0x107431187130e06)) (q (w 0x146449d850b0a2e 0x1d3c3818011047a 0xd644fd8927004a 0xcac03981d3122e) (w 0x26944778b6e804b 0x74e5088b0c80e7 0x37c0d0423d9282 0x1cc48e43d3866e)))) (q (q (q (w 0x107e012891f07cf 0x11164988ad51245 0x161c24ec2211225 0x2c342d18a8489ab) (w 0x13542ad882311f6 0x16c30c8c790742 0x119c49584df088a 0x442ae871309a6)) (q (w 0x247c009874f122e 0x249c0318937004a 0xf4a222c931083e 0x1272269c5ab12ea) (w 0x12764918a91074e 0x4c008892709d2 0x107c24e801089ab 0x4c49385c30b0e))) (q (q (w 0x1d3c012891f122e 0x26d4011814a893b 0x1a8420c868f0796 0x16b4085863b0d8a) (w 0x20a44c189731b82 0xe841108b0d1046 0x16c30c845918f2 0x24ec3bd84d5093a)) (q (w 0x170c2c3841f088a 0x4c3a789170022 0x18c49b8025123e 0x24c2011c931124e) (w 0x8fc46f441f9cce 0x134c36f88a51b82 0x260c2ae8601074e 0x1e7c415899f1046))))))) (q (q (q (q (q (q (w 0xf4c4ae88491052 0x24c410d841f1276 0x4c3a78011124e 0x1116012891f122e) (w 0x1b1224ec68b12c9 0x1834269c49d1426 0x1dec222892308b2 0x245c008841f1276)) (q (w 0x9448f80130e9e 0x24d44938063126e 0xc3c5b1441f8046 0x247c49d8221088b) (w 0x148426ac931004a 0x245c009874f0022 0x1212284c025123e 0x12f426f892b08ce))) (q (q (w 0x267c4988923074e 0x4426a83d31056 0x4c49389170e9e 0x70a29ec025123e) (w 0x24c44918ae10a12 0x70e012891f124e 0x107454c86710861 0x14c42a4854f0eb6)) (q (w 0x14fe23286db11da 0x14fc28487911235 0x70c495870f1a42 0xe9c3bd89350c1e) (w 0x267c4ed89311246 0x42c452823b1056 0x8c20f891d1b82 0x13541e988231306)))) (q (q (q (w 0x444938063126e 0x247c48b80130e9e 0x12120e1c53d004a 0x8840e145098982) (w 0x70e012891f1262 0x1dec0e1845909a5 0x107c48e860f09aa 0x245c0088023126a)) (q (w 0x9448f80130e9e 0x8e4938063126e 0x229404782c50369 0x20c448683970732) (w 0x12e461e8013108e 0x442ae8713061e 0x247c009874f122e 0x24d2047c927004a))) (q (q (w 0x24745b781b59456 0xf4c41189830046 0x18c49b808f1276 0x4c3a78011124e) (w 0x70e012891f122e 0x115c362849d0d41 0x297c5a083c70832 0x198c56981c30c2a)) (q (w 0x1d3c48b80110ef6 0x24dc012891f0026 0x24ec011892700c6 0x1b6c3ad41c3811e) (w 0x14c448d80df0916 0x19c44da85830a42 0x1b3c36283a105ae 0x13a430984590b72))))) (q (q (q (q (w 0x20ac4ed899f0386 0x198c56983d31046 0x1d3c48b80110ef6 0x24dc012891f0026) (w 0x24ec011892700c6 0x84c48e41c3811e 0x24ec0e182050f62 0x18c49b8023011e)) (q (w 0x1d3c48b8011124e 0x8e012891f0026 0x24ea017c02f0015 0x23e012891f088a) (w 0x70e30c8a9914b9 0x23a16bc0251c25 0x1d3c00880230a32 0x245c012891f0026))) (q (q (w 0x247c1108930811f 0x107e047802507a7 0x4c3a785190021 0x8c48f821d122e) (w 0x24fc630421d804a 0xef430b849d9492 0x134e0768e688973 0x229226ac1270295)) (q (w 0x16546e544e99306 0x14fe30a8d990a7b 0x4401182d7083e 0x9448f80130e9e) (w 0x24dc0478205122e 0x3a141a64023843a 0x9608a8983071e 0x35f2047c37b1241)))) (q (q (q (w 0x33dc580421d822a 0x107e1788af085af 0x260c38f898d14d5 0x28bc1cc454193b6) (w 0xfa2a4c1c101a2 0x303201fc1c101a2 0x223416b41d383a6 0x16e216bc1151306)) (q (w 0xdec4d7454f8cca 0x15ae10b841e8ab7 0x24744988e671275 0x249c10289ae8ae7) (w 0x22fc32b8ad51aa6 0x150a2bdca0f1202 0x15ec06b86850826 0x1d4c1bd88db1146))) (q (q (w 0x246c03c87bb1676 0x6f40e582eb13b6 0x2b2c6fc88fb0382 0x8c3898a0f0fca) (w 0x24ec498831f0e06 0x2fea03cc2590aba 0x1e145fe8b3b113e 0x4441128211121a)) (q (w 0x36422287590f8e 0x1c0c26783a71936 0x216467244459a22 0x84409581bd0396) (w 0x25c41cc8397044a 0x25844118845161a 0x11144938d9109ae 0x247c688830f1256)))))) (q (q (q (q (q (w 0x8c2b9870300f2 0x24ec49887131246 0x26ec48d40798aba 0x283a095c51b108a) (w 0x1c4c56a821911f6 0x24ec491870300c6 0x2724081421184b2 0x8962ef88308207)) (q (w 0x364426b85410255 0xc5c1128b011256 0x15cc10889270e06 0x24ec01180791242) (w 0x73c3f240799262 0x24c403c812b925e 0x2c1a03cc93b0046 0x191c438421188d2))) (q (q (w 0x17bc4c842258cb6 0x1c0c5d18845004a 0x24746ca89350992 0x24d2222c0231276) (w 0x1c0c16b8025079e 0xc7c2ad40258992 0x185401284a08ab7 0x12860118acb126e)) (q (w 0x1c0c16b80f90049 0x128422240258992 0x1e4491892b07b2 0x50c48e40f99276) (w 0x19942e041439276 0x311420e83a1088b 0x150c53044a189e2 0x1eec3df88a3044a)))) (q (q (q (w 0xe5c0de81cb05d6 0x15ce389899b0732 0x150c1a38c31011d 0xd445186f701de) (w 0x18ec32d878f0b76 0x263c59d8a85187e 0x2114423898313b6 0x8bc29e84a10ae6)) (q (w 0x246c389899b0e06 0x23e30a80231732 0x30440478b35123d 0x1286011893b099e) (w 0x24bc2a1c1c11c89 0x15ee0118c0d0732 0x50c25089271772 0x1e407c89230936))) (q (q (w 0x8846f240799276 0xc9c00540f985f2 0xbc45778b148287 0x164610d8a8c8943) (w 0xfaa2d1cd0b1795 0x15aa2e4cbc51afe 0xd1a2b5c601008e 0x146449345db84f6)) (q (w 0x2dd449b82ef0bbf 0x2c02177c07906fa 0x24ac01183170822 0x31fa208c2ef1242) (w 0x4e414981570156 0x1f7c53c83670276 0xbdc4198837107e 0x4545898b0105d6))))) (q (q (q (q (w 0xe0448d81c1062e 0x248438f841116ea 0x8c49584c905de 0x32d2208c0791246) (w 0x24bc29c8023022a 0x13243a788b30822 0x104649180231256 0x20ac3ef81150271)) (q (w 0x8840e080d1066e 0x248c264837f1236 0x25022f5c0790046 0xc3c5808983108a) (w 0x1e42f58b75126e 0x104448f80231256 0x1e9c41145eb9262 0x24841888221151a))) (q (q (w 0x17ac4958931123e 0x397a2f5c0230822 0x104448f89310442 0x24bc29c8023039e) (w 0x21122f5c92b0bd6 0xb941cc8025804a 0x17ac1ec892b1246 0x247c01180d10382)) (q (w 0xbbc03c837f1236 0x24dc03185de85df 0x1e4177860b96ea 0x18a64b78c0485df) (w 0x73c29c83e91c61 0x1cdc177892f001a 0x13243a788b300f2 0x3649180231256)))) (q (q (q (w 0x8c48e8b111745 0x104448f83111256 0x2502177c00d1242 0x24ac4918023004a) (w 0x9617785eb07b2 0x3403c85210705 0x9449b42ef8822 0x168c49782ef16ea)) (q (w 0x8c495800d1242 0x2fcc000400d80f2 0x1b8c36a846b15ea 0x34c5ff8c1d0912) (w 0x248c49384cf074e 0x276c41d89310e3e 0x1f6c4238967108a 0x146401189bb1092))) (q (q (w 0xe0448d837d1242 0x2e4448e400180f2 0x8c0318bff126e 0x1e41c0891b1246) (w 0x182c03c85df0002 0x4342e4400180f2 0x357c2e5867f048a 0x8644f18a6b0be6)) (q (w 0x1d4c3aa898309a2 0x1c0c012c71f13b6 0x21944588c2b02fa 0x2124425884d10c6) (w 0x24c4602856b108a 0x449784d1039e 0xdf449080231246 0x86603c83811236))))))))) (q (q (q (q (q (q (q (q (w 0xbbe0008307124d 0xbc463781c71741 0x213426881cf008e 0x211442487db1306) (w 0x1ba470f41c7980a 0xf6c42d84bb126e 0x14c43388b77126a 0x1d543a9823b0216)) (q (w 0x247438189e314d6 0x21144c189db038e 0x8641778473180a 0xe04490891b0e3e) (w 0x24bc03c800d06fa 0x86601189230002 0x24bc0e784a11261 0x8c48e80470002))) (q (q (w 0x272c1a043079246 0xfa618f835f1392 0xfa449081c70ac1 0x4a448e82ef060e) (w 0x24bc011892300f2 0x4e20e3c2190002 0x11cc060849319e6 0x2940b68376860f)) (q (w 0x9d413c8071152e 0xd1c116895504f6 0x10ec5e282c1060e 0x159c2b686230a62) (w 0x5f449b852312da 0x21343ed88651162 0x30140f188491096 0x73c006812902ea)))) (q (q (q (w 0x248c000892f09a2 0x40c03c872b0046 0x71c10c82ef063e 0xbbc03c87371c5e) (w 0x5f429a80248207 0x276c43188650eaa 0x15ec42288491096 0x449789230046)) (q (w 0x71c177870304b2 0x9608189210e3e 0xd1c4b6849700dd 0x2f142b64103863e) (w 0x1d543a982c90c56 0x276c45889e306ca 0x211442689831076 0x1c7c18b89bb02db))) (q (q (w 0x158411781031242 0xbbc38180251262 0x73c2688219038e 0x1e40118001125e) (w 0x84c4ab40019246 0x1e22012c37f1236 0x31443f187c502c6 0xa54148829303d6)) (q (w 0x20ec3cf836506ce 0x20a40e081bd1306 0xc445fa8b251046 0x2f8c01289210e3e) (w 0x133c0098079008e 0x8c49380d91246 0x1232012c001123e 0xe9c19b882b133e))))) (q (q (q (q (w 0x40e06c84cf0442 0x24c452f8cb30f61 0x24dc49180230206 0x1d3c4d4892700c6) (w 0x1e4000891f0026 0xb92012c025123a 0xdfc48d80d10382 0x448f802300f2)) (q (w 0x14640e9892e8207 0x940e3c9310442 0x448f802300f2 0x1e428c802483a7) (w 0x24bc26887c88433 0xdfc48d81c10432 0x9e6491802300f2 0x2c4f084951af1))) (q (q (w 0x1bdc2cb83c507b6 0x32446c785c115ee 0x9e449b86150cc6 0x8143ed81390216) (w 0x134460685491092 0x40c0e98219125e 0xdfc48d81c101a2 0x247c00689230e9e)) (q (w 0x1e401280230002 0x25042a08844804b 0x2b409c41038026 0x5d41c841d3818a) (w 0x14d40e982930706 0x29e45f7875501aa 0x20ec4ed87db06ce 0x134460688451092)))) (q (q (q (w 0xc4410c892f039e 0x248c01289210e3e 0x8c000891f0026 0x3565ba8936804b) (w 0x1d3c49389a900c6 0x448f801300f2 0x1e40e381d3804a 0x71e000891f0046)) (q (w 0x1df464882050a91 0x1654068874d05ca 0x14444b68e3117ae 0x247c39b874f038e) (w 0x24bc0e7872b0902 0x401281d30a32 0x40a0e3c02300f2 0x247c0e3892108e6))) (q (q (w 0x24dc00684d70002 0x1e40e9802516ea 0x13440b68c0c801b 0xc44006892f039e) (w 0x4c0e389210e3e 0x8c4918001123e 0x361db841c8003 0x966528a19056d)) (q (w 0xd4203cc115196d 0x263c085810394ce 0x211442384b51306 0x5b666d8c0d0a62) (w 0xd320e3ce671239 0x260c1c782d70b96 0x45450780d711f6 0x130c0e382590046)))))) (q (q (q (q (q (w 0x1d3c45980231256 0xec452940d79276 0x23ac18c8c6719d2 0x104c23486850b0e) (w 0x221446e87530ae6 0x24043df89db12de 0x72c0f588fb120e 0x283c6fc82eb037a)) (q (w 0x8c03187130fca 0x24ec06b849b0e06 0x107206bc9271262 0x165c1158b4d0a7a) (w 0x130c59a41c78c26 0xbac5c3879a83a7 0xe5c2b981bd0396 0x1c4c0e980130732))) (q (q (w 0x376c42341d38046 0x74e01180d903a6 0xd44e5885d0015 0xd045d789ca8433) (w 0x15ca13cc37b063e 0x24044b788851442 0x13c41d0873b120e 0xd40e385bd0c76)) (q (w 0xd1c06080ef0b2e 0xdec13c835f045e 0x184c3898129063e 0x1c0c0008063126e) (w 0x3be0118b991236 0x29ac5808133011d 0xe5c1cc828f1062 0xc5c0118063126e)))) (q (q (q (w 0x24745dc80ef1242 0x35c49d892707a2 0x23c0e9891e811f 0x1f92047c93b124e) (w 0x24ec04780230a86 0x24d46c88b6881af 0x1bfc38088b30a62 0x1d3c3a987570dfa)) (q (w 0x35e06b893081df 0x16f463085970fc1 0x4ce1de8617045e 0x36620e3c9cb1555) (w 0x19746cc41d38b2a 0x74e0e9861314c6 0x24ec13cc2f90739 0x23c06b81d3126e))) (q (q (w 0x32bc49a40d78002 0x8c06b812a83a7 0x2472095c9311276 0x1ba431d8ac51b1a) (w 0x24d40b6874114ce 0x13644c1898f0dca 0x364442288470a62 0x8746068cdb1256)) (q (w 0x24bc09583bd0e06 0x24ec047848101ae 0x27b2047c0010046 0x10740ae806b0c46) (w 0x31040dc817f030a 0x1574069851d0a1a 0x247206bc9670fda 0xb9c17886cf0c32))))) (q (q (q (q (w 0x211c3a583950257 0x11643bd81c101ae 0x109408a892a81af 0x24d20b6c4bd09ba) (w 0x183448e828f90fe 0x1d6c33886c50c32 0x4ac1ca884513b6 0xdf449080d70e96)) (q (w 0x23c3bd8a1b16ea 0x4381803908b2 0x8c0e08063126e 0x1dec509812a81af) (w 0xf4c187832d08b2 0x70406980d7123e 0x1c0c01c808f0046 0x68403189370002))) (q (q (w 0x249c04787030072 0x2acc06b891e8583 0x7041ca884703be 0x328c48d82e7040a) (w 0x116456985210d9e 0x184c38180390ef6 0x18c49b82c10cc6 0x23c0008023124e)) (q (w 0x18e02c891c8073 0x25b206bc6e10b59 0x1ba425a42c180de 0xa3433885310c72) (w 0x29e43a987550216 0x260c41d89db14d6 0x24ac6c8884509b2 0x1d2c497821d181a)))) (q (q (q (w 0xc5c4b685190e86 0x41be89210e3e 0x8c01c8481011e 0xfc718421d8e06) (w 0x1cdc011821d123e 0xfe01c8481011e 0x1c0c4958d9112a1 0xb96110823c843b)) (q (w 0xd3436e85c501dd 0x3852077c70306a2 0x91458542ef842e 0xc1e1a78351048e) (w 0x1ac18386dd1489 0x87449a806500d2 0x3014422898313b6 0x24ac26c87371c62))) (q (q (w 0x23c28c892f00f2 0xe424080230e06 0x3bc2d543118002 0x8144aa80bf0216) (w 0x3be2c389d3068e 0xefc07780d1123d 0x3040aa84990742 0x247418881850302)) (q (w 0x202c10e893505de 0x260c4ed87ed117a 0x301442288471092 0x246439b8e31007e) (w 0x13642408d910a4e 0x146449780791256 0x40118703011e 0x202c44c403f8072))))))) (q (q (q (q (q (q (w 0x212449b893500f3 0x24741cc86130c12 0x362c48c8a63040a 0x149c5eb859500de) (w 0x23c288896d0a32 0xfc49883bd0046 0x1b32000c0390002 0x37c19b40238c32)) (q (w 0xfe1dc84448073 0x1e2c472820d065d 0x38410f8336811f 0x16ea10ec08f01df) (w 0x92c10142ef9962 0x1c54213878e8497 0x33b439e874116aa 0x19544f74311931e))) (q (q (w 0x24f2196cced0c86 0xdec48d438f8e62 0xede32d8740873b 0x377c1e8c7951255) (w 0x24ac3868b8487a7 0x10542a243e9925e 0x104e31a8c7c8823 0xaec15b801700d9)) (q (w 0x1b61198346802f 0x220a15dc35f0685 0x119c2618343822a 0x109e6748486882b) (w 0x18c05244458526 0x3092031c2e705e2 0x18fc32789ef11f2 0x85c6d688c48913)))) (q (q (q (w 0x24ba249c5f51cb6 0x122224ac91f1b26 0x1072244c8491202 0x1cbc48d84a18a3e) (w 0x33b424445278e5a 0x1a3420e44899202 0x17fc10b82688a6b 0x7fc0048d768a73)) (q (w 0x8de3ba82368a83 0x140c23f45438702 0x7fe00481ff0df6 0xe043a6862d129d) (w 0x378c5af874c8a93 0x1136226856c8ae7 0x24ba2bdc5f113e1 0x19a452740d581aa))) (q (q (w 0xbc44d845a38866 0x449e408b8116 0x704069817e8b8b 0x24ec3c3892e8b93) (w 0x24bc29885668b97 0x24ac38687950eda 0x17ae1cc884d1162 0x29fa305c795125d)) (q (w 0x24aa321c3b719da 0x17ae2f581cf0c16 0x19440408083002d 0xfa46ef82dd05f2) (w 0x30d41a8460b851a 0x34046f98a670a8e 0x21c444f87b30c16 0xedc6768c3f10a2))))) (q (q (q (q (w 0x20644c788b11276 0x2114423884d1306 0xbe46ef460b8002 0x193c67688f88cab) (w 0xe5c0e786548ceb 0x42f5860b0732 0xc7c1b9816706e2 0x1de4063869c82cf)) (q (w 0xb7431a87950a9a 0x24ac1f4892f1246 0x246c0b384cd099e 0x4a41b98371139e) (w 0x147c29a40c7863e 0x263c3a041678a1e 0x9e449b42dd908e 0x246c2a6876902ce))) (q (q (w 0x151a13cc92b0e1a 0xd444518d010222 0x21344c183111162 0x1b4438b8845108e) (w 0x73c4cd83990dba 0x413c892f0623 0x44472842799276 0x1ecc1a8834f002e)) (q (w 0x18fc39d88710dba 0x263c6f08ced0c9e 0x211442389831032 0x20c17c8651072e) (w 0x15740008ddf0fe2 0x24bc0008310802f 0x9e613c893b002e 0x15340eb80170ee1)))) (q (q (q (w 0x24ac49789230fe2 0x1334267893b1236 0x31c1c48279097a 0x31e266892e802f) (w 0x5e6e380171241 0x111213cc7191329 0xb0c3db87e302c6 0x20ec442836706ca)) (q (w 0x1cf438c88fb1202 0xb241a641638e32 0x1c644c983968587 0xc5c13c81cb02c6) (w 0x2a4c6d287f882c7 0x1c1c480891d0c5a 0x24d439e8d0d083a 0xf5c28f850f08ca))) (q (q (w 0x160c25a892307e2 0x58c25e84cf1a06 0xe340eb8193035e 0x1c342a6876905c6) (w 0xd84094891b1256 0x346a0b1c3170e32 0x58c1e8416782ce 0x24da0b1c527002e)) (q (w 0x58c49741cb9586 0x24ec00b87191336 0x45618dde82c7 0x5c38c899b02c6) (w 0x18d425040179276 0x6f432141638ede 0x263c0ebc399072e 0xc4644b888f12de)))))) (q (q (q (q (q (w 0x1cc41b88dc902c5 0x22a4108854482c7 0xb140f587bf19d2 0xe641cb8319037a) (w 0x260c4b78b01069a 0x130c00088fb120e 0x157439e81eb822a 0x21140eb42118106)) (q (w 0x2c044188983131e 0x58c3f882110dba 0x246c18888430a62 0x1b745884163863e) (w 0x75e0e7899b0732 0x241c0f5896f180d 0x19d20f5c73b03ae 0x21141cc8397037a))) (q (q (w 0x2c044188983131e 0x377c32881eb0dba 0x248418881631086 0x58e0eb892f0002) (w 0x58c38c83171a1d 0x109c44f4017802e 0x13d40ce81ef0a8a 0x20f44b3836706ca)) (q (w 0x310c58084a51062 0x5e00b893a82c7 0x1cbc0dec72d0941 0x24dc48d892b02ce) (w 0x1c644cd892f1586 0x130c0b141d79242 0xc5c4cd81d708ce 0x246c1bd89210e32)))) (q (q (q (w 0x266439d41638002 0x58e0b1893a83af 0x7ae33286130d89 0xe5200bc163002d) (w 0x1046ee416392fa 0xc6408886730cf6 0x383466681630636 0x412085f9158a)) (q (w 0x3734488416385fa 0x454580894b069a 0x10c01e830683df 0x208c5928983007b) (w 0x4c06c87af061e 0x84648f8923126a 0x326c0858e1d02cd 0xf6c386854d123e))) (q (q (w 0xc66650891e8623 0x1d7c0de437b9256 0x246c188869107da 0x12220dec37b0ef2) (w 0x24dc3d78e4712ba 0x1ebc48f4311923e 0x12d4378816687a3 0x42c386854d09ba)) (q (w 0x247c18c8c9b1256 0x212418841679236 0xf4464d895d0222 0x59c0de4311923e) (w 0xe320b3c4950622 0x5c0b341bd9a32 0x11642a68b32802f 0x16420441678ef2))))) (q (q (q (q (w 0x5e00b893a8623 0x14cc2bd41a18342 0x1c2c49589351296 0x159c29887690e1a) (w 0x260c44688651162 0xbe4422884b109a 0x2f5c0e789310732 0x31c4978549126e)) (q (w 0x1d3431d85150a86 0x5c0008ae70702 0xfa60d3838c8633 0x2d1a213c1cf15d9) (w 0x109c49186170e8a 0xe6442688b1045e 0x2b9c2a18937039e 0xd1a213c0170002))) (q (q (w 0x88c0608307061a 0x19ec3838d4f17ee 0x184413d8ab9126a 0x1e6a13dc64d0bde) (w 0x83c3c5895f0a6e 0x17c46a7894d0446 0xb5a222c64d0b0e 0xf5c49584898e12)) (q (w 0x111449a88ff079a 0x188c463898304f6 0x253c2218dd30ace 0x9641d481cf128e) (w 0x24c40be89230702 0x150c49b80c7084e 0x259c422800115ce 0x21243ed8847117a)))) (q (q (q (w 0x2134458884b10ca 0x5c49781cf0732 0x347213dc1a10632 0x112c5ea43199452) (w 0x113432685ff1c76 0x24d449583191262 0xec0b1892303de 0x9ec48e835f174e)) (q (w 0x22f43ed880b1162 0x21344c1888d118e 0xe6442288471092 0x31c4978937039e) (w 0x457381290a86 0x246c00b83810342 0x1184365403b923e 0x4573823682c7))) (q (q (w 0x7be08588f08343 0x11841fb8401096e 0xe3416a86cb0d8e 0x30b43b5855712c6) (w 0xdec386841d0d1a 0x1d2c1878b3708ca 0x14a428a81a106fe 0x246c29080c7126e)) (q (w 0xcac000801715ce 0x24ba06cc03b01b2 0x2ecc4ae88491cae 0x246c29081a1861e) (w 0x36601d801701b2 0x1ddc0d08775126d 0x5e00b803b01b2 0x1b8c25d810b0849)))))))) (q (q (q (q (q (w 0x1dfc47b403b88ca 0x287206cc63b0cae 0x10941ed810b02da 0x1c3423286e30076) (w 0x5b649a87070a9a 0x1b740d0c069060d 0x1c1c04180d91612 0x34c24388811306)) (q (w 0x121c44587f5030a 0x1fc449a8a9902da 0x7043ca83ed0716 0x366398893701a6) (w 0x36449584670685 0x355c0038bea81b3 0x2e461042378b62 0x13f450e82370246))) (q (q (w 0x2645b086cf081e 0x15341c587f1147e 0x11640b381310c32 0x130c491892b07a6) (w 0x1cc406c84bd099e 0x5c00084810252 0x1b1204cc9370aba 0x115c348860f086e)) (q (w 0x26413c89208173 0x26649d80170382 0x33341ca82650279 0x260c463896f0f4a) (w 0x5b424388811116 0x36649a80d30382 0xe543708d5b1089 0x90438382f11312)))) (q (q (q (w 0x36425e8d03079a 0x346c1f68671126a 0x247400b81c10e62 0x36649b81290132) (w 0x5b45628c9d090d 0x2b6a0b3c0d3126a 0xbc44918395159e 0x70409481670262)) (q (w 0xa3a098c921062e 0x133c681892307ae 0x3644908131097a 0x247400b81c10252) (w 0x105449540998132 0x26600b809901b3 0xccc4118983060d 0x247c1e88083061e))) (q (q (w 0x4c6383837d0fe2 0x1c342a68c2d12c9 0x248418b842482cf 0xdf426181150e12) (w 0x3540b3837b1256 0x157400b89370132 0x35632f88f28133 0x4440868c4702c9)) (q (w 0x263c1a885c90c9e 0x1c5c38c89830fda 0x211c36e86d10e2a 0x24ec1cc8995108a) (w 0xbe452841678382 0x14342b9837d07a2 0x26c20b6c00115ce 0x91c0428019007a))))) (q (q (q (w 0xd3c0c2848d027a 0x260c3f689670fb6 0xe5442288471092 0x34c0e0887f05f2) (w 0x39b201ec935062e 0xe54325872305fe 0x25bc4b388bd0fee 0x161c2e688d11192)) (q (w 0x11946dd89310be2 0x248c1e683f707e2 0x133c6818583143a 0x704094803d097a) (w 0x59c2eb867101a6 0x24d418b870d0a9a 0x18b434b89350e0e 0x64c0d7841d0c46))) (q (w 0xfa41c6851d0a1a 0xb8c0e0816d1242 0x1e64386854d0bae 0x5c04c816715ce) (w 0xf600b80d90002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127),(1,222653386473476),(6,1053962173867958469),(8,139653010366582),(9,974901),(10,30528623955077411402825733),(11,140193437024281),(13,1040457421158686884),(16,31435797993676145474871301),(17,77380144857950869198864553),(18,3984933595476216021017),(23,108312969625746),(26,1062977070777671843),(27,48384216309779),(28,1387155418031357981),(29,40878264097692236837238590641654702105),(30,1153061707439579161),(31,8892375604549394178212),(36,6789122479188200300553),(47,1148548761561784510),(49,7674750846158937096241),(51,15906717914),(54,8449455562006669197445),(55,1139539913710534820),(57,56631627259945),(59,25389397733427606867582994),(60,1896077572442497060),(68,29015916919841163728584713),(69,2656551848286697365508),(71,1788098380413681668),(72,29017208250474767954706456),(74,828761848245592211),(81,5192893617573557357054497390166216),(89,10604470421),(92,77380661380308377942991017),(93,9224480046619869503635),(94,117661972979867),(99,123151275696153),(106,9408979020804519682218),(107,13134568224770857787428),(108,117653448663065),(113,128108473950310),(115,25389360826428660365017092),(119,169330495365125),(120,117108861280405),(124,508962286787076121),(128,2531369),(129,1711538291092668438),(149,9445818463005819084849),(152,347130054969132162850524099823121847287833),(153,8449581680389965389993),(154,175929443983385),(159,65289853472984818926297241),(161,102816351010948),(162,69218973125745250625986708),(163,12581233460404688822340),(177,5192893617573557321014704650715280),(179,1134969234208825369),(184,120409141239955),(187,6912696361),(188,97020466456664541111910441),(190,1657386792058101833),(193,564565947767651419570452988041),(196,8486502191785355837590),(197,16040419490),(208,767558491468868877108243464205),(210,7969822189595405746312),(213,14362566807),(216,122609909031058),(218,9335137994715539505254),(220,10478016363289416769556),(222,633902378359572664729623543982),(225,72845197051654290124554376),(227,8523427203479959412882),(229,16107151419),(230,11843246592865576583185),(233,1085485721992110182),(235,68727664902176),(239,3416373),(241,123156108116120),(243,1032472521720017132453536014372),(245,77380144857962414540955849),(247,10133872660),(248,124825317342716425280978979),(252,4169401056556357124125),(253,11476992167),(255,619044376808808180898703138979),(256,77380144857965164930744496),(260,1788098380413870109),(264,69520614136166978509078553),(268,8707908163812030062738),(270,1788098382561452050),(274,224308761567322),(286,7583735844),(293,68310876637340193592213667),(301,70126147164364328548991125),(309,37782916828106973113630756),(313,65288230010875998232559764),(344,11843296141262671347748),(349,6936791021115155873940),(350,2804112281281264459785),(352,1139536614101909668),(353,170427456774166),(355,25502392433),(359,15495760444266467639334),(363,15237542078024470020121),(366,21542969452),(368,5071186779644338728026267014430883),(370,7584129077),(375,71335183677961896250147016),(377,14811038575400266766671876),(387,93696104915633407581618180),(389,16979230748),(392,70125372288515545213771921),(406,14020088501501104996368),(408,169330495365139),(410,1387164214124494868),(422,20804059158),(426,21542969457),(439,855787295844155546),(442,77380661380308928101400766),(455,16845856894),(456,27202085455049552476389380),(457,9224480046622621261971),(462,103916399665180),(471,8389533737),(475,25502392397),(477,8449581680390569140357),(484,68916741670855888258367620),(488,169336870969369),(490,16980459548),(496,8191327264457341788313),(499,92365889773621),(500,105015844126881),(503,633901773564607953291932598487),(508,74357535088955371766227094),(520,38085074460002242498494494),(521,16040419495),(527,468396903651082248),(533,15495751454661412421644),(536,9445818464106941358256),(545,62128917250065),(548,436897548205604895),(550,12987016787981636993041),(551,12544240881519320178708),(567,103367511405016790553763859),(568,14647120165776485146642),(574,9224480046622621212819),(577,107598235323379625314517013),(580,1860035030454681625),(585,4612149944717565829158),(590,574473397201542202150675054745),(591,846786653983331405525146026057),(601,999917878962077846),(604,69218973125754595669475481),(617,117108861247637),(618,534854780406303417868022333576),(628,27716395046),(636,15938536370522745880602),(642,9076816020391130185906),(644,12544177830024824037444),(668,10920981453922506186790),(670,1085496718383685796),(671,8892362091552025419940),(672,619044376624340740161607622819),(679,8892375604550803497156),(685,959369537115160733),(687,1022418282630906004),(688,16980287516),(693,454903697290559513),(708,3726688208735562776580),(709,37783433354948290812723268),(710,3800475185030400983044),(712,1387164214527172649),(721,1139538264577581261),(724,208915598884965),(738,254),(741,15385719587730870181908),(743,21475074065),(749,70426865801589313030660244),(751,16980385876),(755,1071984270166769830),(786,272378244514514779922241994774),(787,309521886043794946782453637156),(788,29058932765),(798,13134590746069945851940),(799,208915598811243),(807,208915598811213),(827,217706389577753),(833,12987016787981436002336),(854,25691629228868609012572176),(855,13577312605487772540969),(916,9445872508951737442492),(936,21475631121),(943,1153061708313092311),(951,1153061708313116862),(960,25390246441303525124358148),(961,213862125879372),(962,216056316706820),(964,15237560108916392214578),(965,218255339962372),(966,103365434834968),(969,224852409729028),(973,217706389553168),(974,292183169190859650092543639622),(975,3481897),(976,3514653),(977,213858098855952),(982,3252489),(987,215507366297616),(989,220455168622608),(990,15827729771202034745366),(991,224853215133712),(992,15827792847988184350732),(993,15680218895398507937804),(996,508960090112991264),(997,3252501),(998,7932915196147468017815),(1000,3252503),(1002,10256772556582583205911),(1005,3449113),(1006,31435650307131915578294289),(1007,3514649),(1008,117110136389781),(1012,3350811),(1014,3416349),(1016,140200551866512),(1017,172631513325594),(1018,3547421),(1020,15532708014095745040434),(1021,132507057823962),(1024,3252519),(1029,3449129),(1030,2531625),(1032,3547433),(1033,3186987),(1034,3219755),(1036,3416365),(1037,37782769240625442277589004),(1038,3481901),(1039,3547437),(1040,3481959),(1042,215423631687444204203330945044),(1043,8560226109437932511365),(1046,3547445),(1049,3449143),(1052,3547447),(1053,3383611),(1054,3416379),(1064,216061149134924),(1066,3252549),(1074,3481969),(1075,201762665545732),(1076,279806488991789448598548226052),(1078,217710416576588),(1079,77380144848943669944123561),(1080,224307486343244),(1081,3514711),(1083,12618036868861838139465),(1086,9335083928428387672217),(1087,56628808589344),(1090,3449173),(1092,187470289600532),(1094,3383639),(1096,9408924972660920434886),(1097,12654934865555545702422),(1098,6267544373110663585739529358196754),(1100,1333127619021185060),(1101,986391133604241540),(1102,986391685037899908),(1106,20804182054),(1107,20804182038),(1112,3514721),(1114,92366024007753),(1115,1058449279075770522),(1116,7859155233203050152083),(1118,3416421),(1119,3449189),(1120,196271215165548),(1123,3383655),(1125,3449191),(1126,124826092412248034099478578),(1132,1376309),(1139,9224480051571094864050),(1141,4612235522459690483762),(1142,8191327264458147430550),(1144,3556950036),(1145,1148547663124029610),(1146,6288081818312266927601168893788210),(1148,114852565058364440001781790),(1150,23690453100),(1151,1148547113166889158),(1156,1139539363954860229),(1157,1414300711256449065),(1159,76471236478569904525877280),(1161,3837377684774584754212),(1172,15436791927),(1177,1135032458007126116),(1184,2621553),(1185,2621680),(1186,12986944727089064632352),(1187,12987016787981637361696),(1188,12618969113984770957334),(1189,12618969115634038399007),(1190,13208377720715449483311),(1193,69823915664425224804671636),(1194,99517145063570),(1196,77380144857964064948953233),(1197,208915598770235),(1198,3449141),(1199,3911115109376611991556),(1201,12819316881),(1203,3416405),(1204,170434436710450),(1205,42374274424410542870739510228634190022),(1206,16980459733),(1207,3547457),(1208,20669964308),(1209,3481957),(1210,2924853),(1211,4538385488073688784932),(1212,1697253593662491852804),(1213,703167775667188906685771186192),(1215,1053968771944571045),(1216,125355601207443),(1217,3383607),(1218,463898252631416864),(1219,68726255165490),(1221,1441210161385128012),(1223,3416445),(1230,169328750534676),(1231,3514709),(1232,3121461),(1233,4612235516959514861588),(1234,169331569106985),(1235,15436439719),(1237,574473697957081921931403608200),(1240,21762362033678585266511876),(1241,107605761626497342771732516),(1243,2793781),(1244,3121467),(1245,21475074073),(1246,9076798002144061595846),(1249,1711538291092545577),(1251,9076798002144061595798),(1253,125906229436562),(1254,1441214005917229081),(1256,99517815996548),(1257,12148170884),(1258,9076870067985375895718),(1259,9224480046622218535059),(1262,1585320401457315869),(1263,3121521),(1264,9076770979996407218326),(1266,4612235510914550005792),(1268,1445708813008830496),(1269,68726724886560),(1271,3911115109377417396240),(1272,7464206541237527728241128952430622),(1273,2548009),(1274,72846082639502610793832584),(1275,8449514108801221181593),(1276,119310501748822),(1277,101716973527080),(1279,25502392379),(1280,7859114700806403817619),(1281,69219378967641615043338372),(1282,119310501748820),(1283,119310501748832),(1284,101716168220724),(1285,9224484556820459643050),(1286,127243427466071588481826852),(1290,69823841719803699407298706),(1291,7859128224799693914259),(1295,9408852906269715611798),(1297,16980598997),(1298,8523368657784919367830),(1299,574473094970082794893887996036),(1302,132506788896870),(1304,170432221634598),(1306,1031417234474549380),(1307,309519166034501308108228821040),(1308,4169419077552741883945),(1309,4612235516958776524812),(1310,1153060609002528925),(1311,12819243169),(1312,31133566493743092534419492),(1313,12544240882069076066381),(1315,70124191579785292424700040),(1316,8560320698775009566884),(1317,12986944725439259844633),(1318,238717170945884180),(1319,1062977070912282820),(1320,20737032224),(1322,12550824068),(1323,117108257234972),(1324,72846340749790159054356616),(1325,77380144857950867521085542),(1326,8560118009301034098824),(1329,8707908163813708046537),(1330,70124745022643749386526856),(1331,25502392371),(1334,309521886228262387519549227081),(1335,68723436552224),(1336,77380661380308926557708457),(1337,139103926132940),(1338,196266382737444),(1341,103367511432038939215175702),(1344,1148550411634647238),(1345,4169401058205624565792),(1347,128107467563177),(1348,13577312604388730871825),(1349,93695551441253602592686084),(1350,169328750534692),(1351,8523395679932774949014),(1353,8707921674610912297129),(1354,1085496718383685828),(1356,132503030800542),(1357,1062976521021759651),(1358,9445872513899673854140),(1359,9076811514592278274246),(1360,9076883580983483097286),(1361,77380587593335932066791632),(1362,9408979020804519690448),(1363,8560320698775009304709),(1364,1053968221517553861),(1365,1040457422299799716),(1366,97318457319582),(1367,122607426191521),(1368,74357498236005667501834405),(1370,68727664943136),(1371,109958210052137),(1372,1657386792662138981),(1373,1333121019938152456),(1374,114861087508179586827198500),(1375,3121200),(1376,68726724976688),(1377,8389533755),(1378,170431214927913),(1379,99516675203221),(1380,4706086072897311371056559204647076),(1382,169328750534697),(1384,8560320698774203957381),(1387,8707903660214080315556),(1388,30528955996465789566951449),(1391,12544240887016878317588),(1393,37783433377478385121165360),(1394,11806348604968230158360),(1395,16980598910),(1396,13134568225872584286281),(1397,2924841),(1398,12987016787981637328928),(1400,3837138962656105070600),(1401,3837386670532020477960),(1403,1085497268072390820),(1405,185270796533776),(1407,14056905430107817787460),(1408,170430141186073),(1409,4612194984565888647216),(1410,37783433377477285340905520),(1412,37783433354948290812723220),(1414,20669964324),(1415,1531291499177353236),(1417,391845606395740185),(1418,10920927395333814951944),(1419,8523364146487770816665),(1420,37783433354957087979233316),(1421,4612172464368526975012),(1425,1396180759227973654),(1426,26598323611591230288461832),(1427,3984960646211441074212),(1428,3246843147348858814472),(1429,828761848245551236),(1430,9224480048271284650147),(1431,2547744),(1432,47832111513625),(1435,3247009808024741494804),(1436,70125113957525223174881433),(1438,37783285731457754704044102),(1439,8892235968219517862033),(1441,71939646596774211337511113),(1444,9408924972110828871878),(1445,905319193217540233),(1446,1085493419445952713),(1447,111225344855152483302449200),(1448,103367511405016791560798230),(1449,103366241099929),(1450,1878069769996509252),(1451,20669964329),(1452,4624924243810295344893577338617988),(1453,1108005919353659590),(1456,9445818460807466975408),(1458,12544222867120810532893),(1459,9076798002144061104275),(1461,1135026967093542941),(1462,77380661380308376802107568),(1463,170431214952489),(1464,8560050449806849876005),(1465,170435510452274),(1469,217706389577757),(1471,9224480046622017118371),(1472,1153054011731583152),(1473,65289410679062857581273236),(1476,9076770979996205891679),(1477,77380144857964063808282799),(1478,10920940922624901677064),(1479,1112518865702125732),(1481,70126147164364328548991108),(1482,8781695141208057897161),(1483,1391681010240495636),(1485,1333122667058061320),(1486,13577312604388730732585),(1487,108210298368316948605354022),(1489,2621481),(1490,119307279974472),(1492,74357719596934553090203814),(1496,13134590742770135670820),(1498,3557179433),(1501,11068532855527891509265),(1502,89464347903039054343880729),(1503,10847144907794861588519),(1504,65289927187888124550340744),(1507,107598235323386772274618404),(1510,12544222866021097381913),(1512,2393557092557860895820887300947988),(1513,743151116342337574),(1515,139104127590618),(1516,33853834064321745101848592),(1518,2190757759251544668352068463411268),(1519,25388696716618210167922692),(1520,2531360),(1522,21475172384),(1523,1062976521022054601),(1532,21475221545),(1536,6936791015617329299604),(1537,10920940892388331929605),(1538,21475631133),(1540,12987016787981636968465),(1541,10920940888539705516040),(1545,500914421643819637894367853433639535886352),(1546,10921215642752396894216),(1547,89464348029139843910148101),(1548,72846488526432772394614916),(1549,125909316288644),(1550,10330573044775748050966),(1551,1333122667527872547),(1553,1062976521022021796),(1555,170431215001641),(1556,619044377030187124733630783666),(1558,9445881518900375281886),(1559,257522661258232982506991566870),(1562,1585320401054195735),(1564,1770085085777936388),(1565,1715919842244706372),(1567,25502392427),(1570,562999987106652228),(1572,37783433336941039330173001),(1574,13134644787616005505065),(1575,20737663035),(1577,6896281737849483845695695740895248),(1578,77380661380311127124738249),(1579,4612235510914550005789),(1580,10920940922625371480072),(1581,77380144857966264442298513),(1582,77380661420849021597499567),(1583,1022435876964696212),(1585,3800452665933491150889),(1586,59380540940329),(1587,26374201348),(1588,62129320009769),(1589,1058448727910678691),(1591,84628054184646193965113349),(1592,8781690621113876766894),(1593,117659757953175),(1594,35667149065315288290213910),(1595,4058752127206894747689),(1597,71284841281583696477783110340621631513),(1600,9445881521099733590183),(1601,1531278304836354068),(1602,3023169),(1603,815249400431583365),(1604,21475631135),(1605,14056968488198980911154),(1606,8892303531561723437201),(1607,7859258841836089974932),(1608,9335137994716478775460),(1609,959382182840967301),(1610,10330613578271906013204),(1611,62129319591977),(1612,267426484283635823773781475396),(1615,35666780062882019718774804),(1618,175928370397209),(1620,13577312605488242532400),(1621,53329870921748),(1622,3579051185408393478173),(1628,13134568224771864559652),(1629,93694960978805109872001028),(1630,1769961386357833749),(1631,175928370339857),(1633,103357582999576),(1634,103367511432038939215175750),(1635,534854781291756143354450206856),(1637,125358554259588),(1638,13209264933140643504169),(1639,272378244514564324466885206041),(1640,13134969048988400787554),(1641,59155027327946957275708018381730652258),(1643,8560176560494236450949),(1647,8707908163812835532964),(1648,208915598770283),(1649,89464680070535919931039782),(1650,762587084164157736837386993668),(1651,32040113316027771239383056),(1654,25502392411),(1655,125909316518055),(1660,846844682976048207788157222934),(1661,105014636109986),(1666,3837386685926860963865),(1667,9445818464107210014865),(1673,208915598770259),(1674,15385147566806721536068),(1676,9445881521099398504607),(1678,8523427204579470934178),(1679,103370499912668569821438037),(1680,9076883580983483097254),(1681,1085496718316462281),(1682,107598382910851808959569961),(1683,1139543212379906244),(1684,107605761608481292780216356),(1686,9408852906269715611846),(1689,8338788606713825362083),(1690,10330613570576129925140),(1692,139104396091610),(1693,97318457319579),(1694,21475762217),(1695,125905424130194),(1696,9445872513899741094076),(1698,9224480046622352752787),(1699,70125113957525223174865049),(1700,108203214796077944535818278),(1702,27985420347),(1703,13134590746619634556964),(1704,106692057435979169445617686),(1705,13134568225872584187940),(1708,9445872513900143796412),(1710,70126146975193350909526149),(1712,128454530078061854622277733),(1714,1787958191607398404),(1715,304564685535939171768556896278),(1716,4612172460519364100125),(1718,15705219229),(1719,8560320691625230835845),(1720,7859263336088862007444),(1721,17114816716),(1722,2924887),(1725,954875284611965077),(1727,32040260867454665727688722),(1728,1585320401054539793),(1729,9076870068535265927331),(1730,1135038513643356337),(1731,1603343596663906357),(1734,8707894651363880632489),(1736,14160674900),(1738,463918595274252313),(1739,107598235323386771469148165),(1740,15705317589),(1741,534854781291756143354450165896),(1742,534854781291796676850608128145),(1743,20737663084),(1747,8449581680390569533588),(1748,534854781291724614308432330888),(1751,31434026890058544154198052),(1752,10920981455021548027940),(1754,1112518866104737967),(1755,72846488526425624830746772),(1756,71335183677956398759051412),(1758,8744815141316914987162),(1759,3579060210200035606557),(1767,8449455562006669320340),(1768,77380661380310577234706608),(1772,846779546632364180),(1773,229256563433492),(1775,141295700803680),(1777,1153060609606656188),(1778,238717170945859609),(1779,170430141210649),(1782,3800484171886811750436),(1784,20804558886),(1786,32946327961800136819097604),(1787,21476155440),(1789,62129320009781),(1790,391845606395715609),(1793,69218973125745250625945753),(1795,11437512777946292723731),(1796,175928370397215),(1797,9076798001594171441305),(1798,170431214854166),(1799,224856637816865),(1800,175928370339865),(1801,1474728),(1804,169328347783188),(1805,534845714089895152849112998036),(1807,9335137994716478873769),(1808,117112149655684),(1809,1031441426817654949),(1810,14647039066893768007684),(1811,32039854976023652339064850),(1814,175929444540433),(1815,14295203868),(1816,8322187292),(1817,747653619948109896),(1818,70730720768154582065520804),(1822,107598567396306946577735716),(1824,8560230603689764896913),(1827,21475762223),(1828,9408947492308190380210),(1830,1062975420436734116),(1831,534855083523274103454310801556),(1833,77078097884011944036024486),(1834,8560320698774472695972),(1835,175929444540441),(1836,95668787273893),(1837,1603350193733673001),(1840,77380587593335931865243849),(1842,9224444023324234522794),(1845,69218973125754597615673497),(1848,116554742833239),(1850,169331569106964),(1853,107598235323386772274356229),(1855,982954919705807997295122317321),(1861,1139513522411446420),(1865,1474601),(1866,3121193),(1868,169330495365149),(1872,8449455562006669197458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2488221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26625d83f907b5 0x34c2e588471809 0xc5c183416d925e 0x27a44dd42379242) (w 0x14c449780c70382 0x842132c017007a 0xdf401d80a507fa 0x1c340e081310fe2)) (q (w 0x62201dc9350e0e 0xe340d7812b09de 0x120417386cf0076 0x5d409481e3018e) (w 0x2b9c3b486950eda 0xee386800102da 0x3c042837d046d 0x1f6c0c283d1027a))) (q (q (w 0x21244c187ed03be 0xec1ca8845108e 0x378c333842f0872 0x36406380d30382) (w 0xf40b6800115ce 0x24d41328707002e 0x84422e812a8077 0x31c0e0874d06fa)) (q (w 0x2b9c132876d0fe2 0x5b406c870d0002 0x26aa052c017007a 0x18c03880070052) (w 0x12ec25a83db07f6 0x5c41788123123a 0x2943a586b70d66 0x4a40f187f10716)))) (q (q (q (w 0x1da434a876d02ea 0x107423c800115ce 0x1c341328c2d0076 0x5c01e816d01b2) (w 0x28343f7402985ce 0x91411183b112f6 0x1c1c069834f060e 0x9142ea4063862e)) (q (w 0x20d43f6882112f6 0xbdc2c380631062 0x18ec331893105d6 0xf341ed83f50d9e) (w 0x6bc25d8099096a 0xb9c0148921071a 0x1c1c06380d30382 0x1da434a86710eda))) (q (q (w 0x107423c800115ce 0x24d41328c2d0076 0xf40b680d90e1a 0x1b8c5e64029802e) (w 0x4f40078085060e 0x1fb44b387db030a 0x211442388491306 0x24d43838029072a)) (q (w 0x24bc06380d30382 0x2472014c017007a 0x315454c892315b2 0x34e4295842f1702) (w 0x34641f7875f1262 0x5d424080290d22 0x3640008ae7125e 0xa600b803d02da))))) (q (q (q (q (w 0xa5c121820b03e1 0x21443dd83b5009a 0x21543d6878b18ce 0xee450889f1146) (w 0x3c08684f50a8e 0x2bb42b38c35128e 0x6142468c1d027a 0x259c3ed88b102fe)) (q (w 0x211c424884d0fda 0x24dc2218399108a 0x406c849b0052 0x24bc06380d30382) (w 0x21ba014c017007a 0x1de42e5403d88ba 0x6401d40638eea 0x2bb424684f50a8e))) (q (q (w 0x5fc056819f030a 0x27744a38c95039a 0x31c4978c1d027a 0x18c49b81670eee) (w 0x1fb44b387db1162 0x21144238849109a 0x34c0e080010732 0xe6200bc029002e)) (q (w 0x19244f5401993d2 0xee4468d1e8053 0x5e00080171279 0x24ac6c884d7143d) (w 0x18e493810b022a 0xbe455c89330d51 0x1cbc03385ba80e3 0x87c67240858dde)))) (q (q (q (w 0x29544eb40a5961a 0x146c49340c78016 0x292069c017125e 0x354a052cb0d041a) (w 0xe6206cc6570442 0x8bc498865705ba 0x25a2086c91d0ab6 0x2c49a8a010e0e)) (q (w 0x274c37d85970b26 0x185429e8d6f010a 0x24da042c22f020a 0x263c4938085058e) (w 0x55400b8d91108e 0x1c3438c883b06ce 0x21144c18b011256 0x21618b81cf0732))) (q (q (w 0x263c04285a91261 0x248438c8399108e 0x249c48e81cf021a 0x8944f54085802e) (w 0x3143c9873d0e2e 0x2c344b8820d043e 0x329442381df131e 0x77c05240c5839e)) (q (w 0xd441cc8111108e 0x31417b82eb165e 0x247c052c013061e 0x34c0e7893b010a) (w 0x5c0ba830a810b 0x43600b830a818b 0x212088c2211619 0x33b44364085818a)))))) (q (q (q (q (q (w 0x249c117853e818b 0x48e49b892f002e 0x12f426881331245 0x4c631489068257) (w 0x4f609181338e82 0x4f40b3c2f913d5 0x9143c5413d8382 0x42c09c8353019e)) (q (w 0x1f6c44d8a671402 0x21241c28983131e 0x262c1a38845108e 0x29c079812b10da) (w 0x2c37b870709e2 0x16ec49a83c51552 0x14f457b85c1006a 0x196c49b81230c2a))) (q (q (w 0x4f431d86510c8e 0x246c0e0893b045e 0xd42091c017124e 0x4c00b892f00c6) (w 0x25c44118983061e 0x2124602412b81a2 0x25c40b6c95d027b 0x4ac0c4c0d102e3)) (q (w 0x21448d8123123e 0x364426b8d2c8247 0x1a1a095c9271256 0x6020e6cccf19c2) (w 0x23543db81cd033a 0x30c02182af0f0a 0x4e409d83951aa6 0x1fac42288bb11f6)))) (q (q (q (w 0x195c0e082d70fae 0x5c49780630e9e 0xf3c2c380210e0e 0x17bc6828245048e) (w 0x248c1ed812b0992 0x24dc3078619126a 0x2dc20cec017125e 0x4ec1ca8d530066)) (q (w 0xb5c3eb88451176 0x8ec1e784c90e0e 0xf6c09585f31a0a 0x18c32b81c107be) (w 0x4ae2e18017125e 0x1c342a68c2d1b31 0x78e13b8b2a839b 0x125c5b0805304fe))) (q (q (w 0xf744fa84050a16 0x248c22c84e3039a 0x5c49385c30256 0x1d3c6ef892f126e) (w 0x1072029c91b033a 0x15343af8c2d0172 0x6f205cc6910e16 0x179c3f886ef1902)) (q (w 0x1a4438583751122 0x36643968d188257 0xf6422c8a710102 0x1a444ac80b90256) (w 0x377c0ce8053126a 0x5c493874f125e 0x246c09989371236 0x48c4988657010a))))) (q (q (q (q (w 0x7040b340539276 0x18c45340b98cae 0x624411892f1306 0x2e4029891f0222) (w 0x246c49d81231262 0x395a029c085002e 0x19b2031c65105ba 0x146449740b9886e)) (q (w 0x4ae00b89270247 0xdf44b18a9902c5 0x30b43a6876b0aae 0x14444b68d390d1a) (w 0x1dd4392870d0a46 0xfac1d28ce68267 0x217c455843b0aca 0x37f417384890d96))) (q (q (w 0x1a343a6837d1242 0x14444b68d390c46 0x34141e782470fba 0x1344099892b022a) (w 0x186449889351246 0x1c942f786150c1e 0x246c0e08017124e 0x2a62099c55d0eea)) (q (w 0x1a3461686c70aae 0x1c34288896d1a72 0x1a3405141638eea 0x14444b68d39154a) (w 0x1ef2051c7750a46 0x33c045853b02ae 0x20dc3ef8c950276 0x37f418b82eb06a2)))) (q (q (q (w 0x131c08a87090382 0x59e6ac8a9c8117 0x24ac05183df0115 0x4cc1be81631242) (w 0x59c48d812b0aba 0x5c49389370eea 0x10c183408b8e4a 0x208c0108b251306)) (q (w 0x248c088858709a2 0x183c30c8931126a 0x4c0e085ef0c2a 0x337a021c0d1061e) (w 0x24c410289230cc6 0x77c0888337104a 0x24ac08a8c950fb2 0xc3c068804302c6))) (q (q (w 0x24dc095808b123e 0x246c0e08017124e 0x22e00b85de8087 0x248c051c4d115d9) (w 0x612099c6170257 0x4bc0b1c34b0342 0x14c41e685670ba2 0x17bc085809913c2)) (q (w 0x1eaa04cc70708e6 0x614034804d1872 0x1262026c1c1026e 0x134097c0c119a2) (w 0x24d438385870132 0x2a24491861109b2 0x4cc498864d02fa 0x5c49384730e1a))))))) (q (q (q (q (q (q (w 0x211446389830382 0x1f6c42388bd0fda 0x22c442588651092 0x2662f78e57109a) (w 0xdf418f85db1d15 0x325458980c11242 0xbe40e080991256 0x26672b88490fb6)) (q (w 0x213445881c10255 0xb02095c92f1cae 0x8bc0958133877a 0x58a095c017124e) (w 0x17c42c385d11512 0x28941e689350e0e 0x260c0e0810b13c2 0x211c3f68845118e))) (q (q (w 0x248c26c864d08e6 0x395c425886502fa 0x1320b1c017124e 0x260c38385f11512) (w 0x1f6c42387ed108a 0x21940be864d1092 0x25aa026ce571096 0x1364386847307ae)) (q (w 0x4bc0b1804c8313 0x62449a85f10b0e 0x19340be892309b2 0x11cc386812b1262) (w 0x211c45e8017124e 0x26472b884b10ca 0x26c2026c08b125e 0x9415f80650586)))) (q (q (q (w 0x8bc498864d02fa 0xdf418f8347040a 0x2ca406080cf1242 0x131c64a8b131296) (w 0x704026892b022a 0x2114446898305f2 0x21243ed88471032 0x24bc72b884b10ca)) (q (w 0x70405140258116 0x13672b884d1162 0x24c402681331245 0x247c6f280f9040a) (w 0xbe4045892f004a 0x5c493891b0086 0x9648e8053010a 0x10e4ff89a11339))) (q (q (w 0x27fa026caa90a9d 0xbac1cb40538262 0x22e10d826e810b 0x16ba04cc19f114d) (w 0x195c58a80a395d6 0x33e30082f1042e 0x2af207ccda9029d 0xbd429c412b8cae)) (q (w 0x8e40758148825f 0x3ae0028009023a 0xa82098c70b1ca5 0xdc2099c36b05b6) (w 0x9448b4163853e 0x6760e4839e8313 0xe5c1cc81bb11f1 0x195c313419f99da))))) (q (q (q (q (w 0xc3c1208dae8343 0x1ccc37d41bd8426 0x7c622e86cc839b 0x260c4c78a67069d) (w 0x1ce2105c845108e 0x322c39f421195fe 0x8e62fd8bbc846f 0xf62121c6130e51)) (q (w 0x1c643c442658956 0x9ee16d863884f3 0x2c6213fc3cf185d 0x24f2135c26b12ee) (w 0x10a42d7428f804a 0x28d214bc659057e 0xa7e25c8617154e 0x3062157c72d18b9))) (q (q (w 0x2302160c0070456 0x288c0b342c38cae 0xb0e1618e5a82cf 0xf14119855f0b7d) (w 0x11ec08f84b685af 0x81c10a895e85bb 0x2a7c2a9801085ff 0x4600984790962)) (q (w 0xc1e61f83b70189 0x52a185c59315ad 0x17f42d243198242 0x85c09543338c92) (w 0xe5a095c98f117a 0x26e439d434392de 0x1e2a1bac36706a7 0x55c1b3437b8762)))) (q (q (q (w 0x1ec04d8d9a82af 0xd0437b825a8753 0x19445ce425b8692 0xf4e1918a1687a3) (w 0x27aa1f6c61314c5 0x12721f7c65705e2 0x35721f8c3bd09ce 0xbf465243f7809e)) (q (w 0xfee17e819c87f3 0x25c21fec4e71cd5 0x125c0a94401972e 0x7bc25944058922) (w 0x10560238b8c83df 0x2cda212c65d0d89 0x10a6187842781be 0x29b40a3c1470909))) (q (q (w 0x187a21cc3a70996 0x181c49a44438b86 0xf6e2e183da888b 0xf72225c5c30c35) (w 0x164c49a43dd8b86 0x12562cc89348923 0x25fa24ec5c30b3d 0x177449a44a18b86)) (q (w 0x12ae3488934894b 0x24d2259c5e31269 0x179449a44b78bd2 0x13362f389348977) (w 0x95a267c5ed1269 0x170c34e42578b86 0x9562e1825489bb 0x24d2277c5c3134d)))))) (q (q (q (q (q (w 0x182449a44f58c1a 0x149e2e1861c8a33 0x24d229ac6111269 0x1c2c49a45378e1e) (w 0x14fe2f089348a73 0x24d22a1c59b1269 0x1a5c49a45458d16 0x152634d89348a8f)) (q (w 0x24d22a7c6931269 0x93449a43d787ae 0x156e2ec8934849b 0x24d2127c24f1269) (w 0x2aac49a425184a2 0x15ce54d89348abf 0x24d22bdcb6d1269 0x23cc49a459391fe))) (q (q (w 0x166e61189348b33 0x24d22cfcbe71269 0x2a0449a45a998e2 0x172668c89348b63) (w 0x24d22e5cd271269 0x348c49a45d79a42 0x176e68e89348bb3 0x24d22eeca4f1269)) (q (w 0x2a3c49a45df972a 0x178e5d489348bc3 0x24d22f2cb171269 0x315449a45e79692) (w 0x17ae4ea89348bd3 0x24d22f6c5c31251 0x6c49a46079562 0x18264a989348037)))) (q (q (q (w 0x24d2305ca151269 0x170c170460d9b06 0x170e5a1893485c3 0x24d2307caa11269) (w 0x35449a45a38b46 0x4c6098893481ab 0x24d20e3c1c71269 0x1b7c108430b8616)) (q (w 0xe9c32484390db6 0x2c3c39f42118bfa 0x186422e83108873 0x184616982528623) (w 0x186e23985370df5 0x92e192829b0495 0x202084c02b0211 0x27cc6d8429b849e))) (q (q (w 0x226230ec241158a 0x187e1098b57101a 0xe32313c0830101 0x341c0d987f105aa) (w 0x18a63b587690d8e 0x18e214fc4e7053d 0x18d639384950a8a 0x1da2321ca2d0999)) (q (w 0x3ec036464b8956 0x19561eb82dc80db 0x1822333c2171761 0x4ea079c1c701e6) (w 0x344c245413b8fae 0x230c45f899f1202 0x19d61d386010b5e 0x4c233cc4910df5))))) (q (q (q (q (w 0x126233ec4450922 0xf74005847301da 0x12e41fe82290462 0x10bc20743fd877a) (w 0x15414544b98866 0x1a0627386088cff 0x2b4213cc31704f1 0x184c52446858c2e)) (q (w 0x263c4b384388d17 0x1a4e30c8d468d23 0xcca34bc8670d0d 0x1a6e1d3848b0dbe) (w 0x221c36c89730665 0x193c31f8e268667 0x263c1988b0d19da 0x86c135469d83be))) (q (q (w 0x280a135c6490bfe 0x107a324c3bd09ce 0x24c673441f8426 0x12da049c56d0ace) (w 0x167a25bc53707ae 0x1984531459f8cd2 0x1a863ba85c48d3f 0x24ba271c4e3125d)) (q (w 0x1dec49746b18eee 0x1396272892e8da7 0x24ba2b7c56f125d 0x77449745218a42) (w 0x146e28d892e83bb 0x24ba36ac779125d 0x1474497445388a6 0x147e28f892e8a3b)))) (q (q (q (w 0x24ba28bc517125d 0x1534497445788ae 0x152e2a5892e8a9b 0x24ba2a8c551125d) (w 0x15d449745718ae2 0x116622c892e8aeb 0x24ba22dc45b125d 0x117c49745778aee)) (q (w 0x15e62bc892e88bf 0x24ba2bfc57f125d 0x137c497457d8afa 0x135e26b892e89bf) (w 0x24ba285c50b125d 0x143449745818b02 0x143e287892e8a1b 0x24ba0ecc1d9125d))) (q (q (w 0x160c49741e183c2 0x15662ae85588b07 0x14aa230c55d08c1 0x1574296452b8aba) (w 0x7962ae81e48a5b 0x7aa275c55d09d5 0x138432a41eb88aa 0x127e382849e8abb)) (q (w 0x1321fec4e707f9 0x17ec20a404d882e 0x5e62fe8178882b 0x1da21bac71906e9) (w 0x10b420e46558a9a 0x30b236dc40d0816 0x298a36fc70d0a9a 0x3ca371c5190922)))))))) (q (q (q (q (q (q (q (w 0x8bc04a40f389c6 0x140e281850489c7 0x1416370834b0ba1 0x8d2372c00115cd) (w 0x29ca373c0050012 0x14e4325469f8d3e 0x10962a284248c97 0xba37fc53d1c69)) (q (w 0x1ccc31c86e703ea 0x151429e8a950cba 0x2a64366465d8922 0x1c0602c82848dcf) (w 0x362381c7191345 0xba417940d992ea 0x105411c8b9b042a 0x160a11cc241008e))) (q (q (w 0x116420642e988be 0x38c4fb8ac885e7 0x188220ac491045e 0x1534258462187ae) (w 0x1c3e18b8c968e17 0x12ca297c4330a5d 0x5744af471387b2 0x32141cd415d82b2)) (q (w 0x10bc2c1471b82fa 0xb4450582ae885f 0x186453842af85aa 0x143428e841c8e3b) (w 0x192c2e485588e3f 0x2a6433f80808b93 0x1ca62a5864a8cff 0x1cae372837d0e99)))) (q (q (q (w 0x10b436247398cc6 0xb4c556442d8b72 0xfdc20a8153034a 0x16f4013802d06b2) (w 0x1cee24880e3045e 0x322465f8bf90f35 0x876198821c8e87 0xcda271c35909c5)) (q (w 0x95a00ec01f003a 0x13c1fb82870602 0x7e1178359000e 0x120c3a9c20f12bd) (w 0x1234234846b01ba 0x120e4b388bd090a 0x334a3aac24f14b1 0x14f23abc43b0d4a))) (q (q (w 0xc5c5984759845e 0x1dc632b87408eb7 0x2c8a3bbc8fd0acd 0x136c1dd47798026) (w 0x1df61d6895e8ef7 0x3741d88c831cf5 0x1e1e34486aa8eff 0x31623c7c3231a89)) (q (w 0xbec045479185f6 0xa444f742fb808a 0x139c0a94795852a 0x12442dd479780b6) (w 0x1a1611886848f33 0x2e0a3d2c4590d89 0x1e2c5bd47a7940e 0x150c12684b68f5b))))) (q (q (q (q (w 0xbdc175879a896f 0x78422d85828f5f 0x263c10e83068f63 0x7840ec8080843b) (w 0x11cc386870a8f67 0x134c493470b89ae 0x1ed627d855889a7 0x1ee602d8a0702a1)) (q (w 0x1ef62c385f3178d 0x1f161e78b511aea 0x1f1e1d2865917b9 0xd8e1b186dd06d1) (w 0xda637086d906cd 0x25ea36ecc3b13fd 0xc23ecc78b01ba 0xbca118c3c50462))) (q (q (w 0x133a179c05b140e 0x4c425584f507b2 0x1f7e01681528fbb 0x13b2179c61905e5) (w 0xf22276c5830246 0x1ac0ae47e3800a 0x1f9e35081668fcb 0x6140bf80690fc9)) (q (w 0x103c26c83dc8fcb 0x1fbe30b828a8fd7 0xd4c1b384f7046d 0x2bc08a8470846f) (w 0xd4e7078a82815f 0x1ed2238c1c90d05 0x12540e644f78366 0x12de29a84b6839b)))) (q (q (q (w 0xc4c18a801d1be9 0x761978d291366 0x21b2189c6d50af5 0x193c67682090c7e) (w 0xc5637286788413 0x21b218dc31b1c0d 0x16622bdc7150e2e 0xc9437d459983f6)) (q (w 0x16c3f7463f8b2e 0xd643cb467986b2 0xdac3b5468381fe 0x11323f7c68d0c72) (w 0x91c6f8444d83a2 0x1fde4638983129a 0x1b7a3fec7b10fe1 0x1c5c6bf46df8daa))) (q (q (w 0x141c0d685588fff 0xefc0838498835b 0x11dc2398126877f 0x1ccc19281628a0f) (w 0xc96268891682c7 0x1182399c7271a81 0x11a4242480598b6 0x14e4255862888d3)) (q (w 0x6fc0e887b6901b 0x208626b89bc902f 0x20963c581190f35 0x11b43c484f3093d) (w 0xb6425d446d911a 0x121224fc18b0542 0xb543b544f3897e 0x1db216ac6950d9a)))))) (q (q (q (q (q (w 0x7244f547fd8ffa 0x102c05087de905f 0x2112206c40d144e 0x82a3efce470fee) (w 0x270a105ce47047e 0x21144238983131e 0x124e1788492906f 0xe9c242833314d9)) (q (w 0x2e7a199c4c108ce 0x20fe3838983118e 0x1fc639887f10ee5 0x2522420c7b30b05) (w 0x1d020cbc199032e 0x66632883d113be 0x2741e8ca5d04ad 0x10c42308e4100fa))) (q (q (w 0x1bbc406409d8d9a 0x152c033480d8262 0x263c65f832c9087 0x213e44b888f12de) (w 0x20c423898f0659 0x331429887f1072e 0x23ac38c8921109e 0x14e412f823f0892)) (q (w 0x1c241e681310b0a 0xf5c49584bf08ce 0x8ec2f784ab099a 0x24ec12086011246) (w 0x1d3c6ef89370eea 0x2d42196c9310bfe 0x1124196884f0696 0x377c3ba84bf1276)))) (q (q (q (w 0x1c241e6874f047e 0x12ac26683d71256 0x17fc49b86011246 0x90411d85ef1262) (w 0x205c6338cba865b 0xe5411f81d1037e 0x22f42d683b104be 0x225c447896f1072)) (q (w 0x18ec42184bf198a 0xcb43b4880d0a62 0x161429c85d704ba 0x1c241e681310dde) (w 0x12ac26683d71256 0x8ec2f785ff126e 0x90449886011246 0x260c4c7810284bb))) (q (q (w 0x42c6028845108e 0x144c280891b1402 0x2c006893b0a16 0x28146498c5f12da) (w 0x175c12e892709a6 0x150c37b86f50a72 0xf5c49587090262 0x17fc49b84ab099a)) (q (w 0x1804491823b0bde 0x2ca2081c2411262 0x1d3c6ef84c7039e 0x122409d425d922e) (w 0x4ee08a84c7039e 0x152c196c5170839 0x1da400b89270276 0x40c48b811504ba))))) (q (q (q (q (w 0x13341e683d71256 0x4c425585d70dde 0x17fc30089371246 0x97c2f7823b1262) (w 0x40e120853904c2 0x4ee2c185511695 0x2c3212ecc4f1519 0x862130c6511b3e)) (q (w 0x11d4033434b88fa 0x1d0449d480d9b4e 0xe7c423898f12da 0x20e6289891b0392) (w 0x73c08a84c71651 0x18ec41c8066909f 0x8cc4e948398dc6 0x246c37d8429123e))) (q (q (w 0x168c20e851509fa 0x39c449384670e4a 0x12ec2a389231072 0x16843018e3304be) (w 0x24dc29c85ef0922 0x8ec12081030cfa 0xebe1d7893690af 0x904081823b0cfa)) (q (w 0xd0c445848490b3 0x24ec42b85bd0742 0x249c738846710b2 0x12ec2a3825f1072) (w 0x248c2f785390922 0x19f449b86031c66 0x8ec08185a10482 0x168c286841c8687)))) (q (q (q (w 0x24846a688469073 0x281c2a587fd1a7a 0x103a3fec017122e 0x1ecc1dc84530276) (w 0x1cbc3fe413b940e 0x5c48b813b083a 0x1ff642383968277 0xd2a12fc25f0d3a)) (q (w 0x105c12f891f0cda 0x20e449d813b0eba 0x24dc30189230686 0x12ec2a385490cfa) (w 0x14e411d81030922 0x177209dc5ef0482 0x4ec20e83b9086e 0x19f449b86031246))) (q (q (w 0x8ec24884bb0a8e 0x40c12085ef0a72 0x142c03386e28277 0x248c1a1813b124e) (w 0x12ec2a389370c06 0x14e408184910cfa 0x19e2f782410476 0x151429b83d90999)) (q (w 0x19c2e241038bae 0x172c48481b480cf 0x133c31084ba8277 0x125429b865f0c5a) (w 0x97e22c8840836b 0xd0e22e8057081d 0x2b421a5c8371809 0x192a2e5c2330a32))))))) (q (q (q (q (q (q (w 0x1dba310c6d50a9a 0x10b233ec6d50a9a 0x8bc72a442d8cca 0x1a7630a82ee8ccb) (w 0x32a23aec64d1739 0xc846e7483985ea 0x8264c782089083 0xb443b785711ba1)) (q (w 0x1ce416082a10266 0x1b4c573868d0c72 0x324c32442c18b2a 0x184c36746498dea) (w 0x2c40a946cf88b2 0x300c3c540b182a2 0xaa4134485796f6 0x1e7c1b2873f055a))) (q (q (w 0x20c441a883d131e 0x1c6418b8241158a 0x216616688a48553 0xa04141805b0895) (w 0x8bc18f83448507 0x182e37b860a8897 0x160a26ec2e309b9 0x104605446388c6)) (q (w 0x195638686548083 0x121a014c2fd0051 0x332a235c46b0196 0x14f2016c497005a) (w 0xf4414444978c2a 0x91c08b869687a3 0x20fc1a885cd048a 0x208c1d58983118e)))) (q (q (q (w 0x1d3c11081111226 0xf3c18785870026 0x17364248ba28757 0x1a5e1a280f70709) (w 0xd420d0c4cb0341 0x35c19a483f8232 0x222c443882d12e6 0x124a06bc2210cae)) (q (w 0x22f400e43358482 0x43c0618138803b 0x11c0ef801c821f 0xbf41fc8af1108e) (w 0x86c2ff81cf002e 0xfe639088cc803b 0x124e07d804f02a5 0x1c8625b855d0015))) (q (q (w 0x2cb242dc0830fe1 0x18640f8485d8642 0x1aa416288a483e3 0x6e414c42c590b2) (w 0x1e0440987a30186 0xb340f6862b10a6 0x20e415b8bbb0766 0x305c14b85af025e)) (q (w 0x85c2ff864d02fa 0x22f440c87ed002e 0x2194424880b108e 0x6e617a819d1096) (w 0x662104c1df0411 0x146c48d42cd888e 0x1e0629b87208767 0x323a409c229148d))))) (q (q (q (q (w 0xef414f80ed08ee 0xf061e085e4853f 0x2124480864f033d 0xdbc0d78c72833f) (w 0x36721b7c1ab06ee 0x246a327c0550162 0x2c41d441dd83ba 0x20e606f8e748753)) (q (w 0x14dc1eb80110db5 0x138402d86190bb2 0x2166394893c8db7 0xd12189c4590625) (w 0x22b44ee485f9396 0x30456f48639a2a 0x11cc26c8da690d7 0xeec42e800a90db))) (q (q (w 0xfc2437c4730e1a 0xfc607f8da71c46 0x6c2082c1051235 0x6c60a98149095a) (w 0x24aa10ec1df0439 0x21d636987250caa 0x326423686590821 0x327c1d385871102)) (q (w 0x24844988317090e 0x30641ac83450182 0x7d41c18193060a 0x14841c68963000e) (w 0x18e4276836b0542 0xf3c37486ed147e 0x1da43b7874d0bda 0x19543a784810c96)))) (q (q (q (w 0x21d426083df08ce 0xabc55285ef0c46 0x1c94369865f0d96 0x11b63f7838c8327) (w 0x245c276c017124d 0x1dac236874c8bdb 0x15c43658725055e 0x1544369868d0cbe)) (q (w 0x2d64293446d8c6e 0x195600381f51832 0xd6c1d481230bd9 0xf7432a82a106fa) (w 0x18dc23685390e9a 0x2a9409186df0832 0x20404d8aaf1532 0x1b2c2a88725055e))) (q (q (w 0x1b4c346865f0ae2 0x52c2f6435b8ade 0x140168aaf024e 0x2a6429384071996) (w 0x20404d856f154a 0x15c43658551055e 0x1b7c06a83dd0da6 0xd6c31c85950246)) (q (w 0xb632f87250d1a 0x218206ac017122d 0x17cc3e383eb0906 0xb0449883a70b0e) (w 0x188c3a78429123e 0x119c21d85211236 0x116449183cf0982 0x21d46da83e90b06)))))) (q (q (q (q (q (w 0x1ba431c836b124e 0x48c3b7874d0ed2 0xb4325868d0cbe 0x248a157c7250da6) (w 0x249c18281930c32 0x15e455286cb12c6 0x36d431c836b055e 0x1da43b7874d0dd2)) (q (w 0x1a3432f8123005a 0xb638f87250da6 0x8141098c911239 0x10642ca869c8327) (w 0x1a3c13d42af8cbe 0x1ecc26f8e4e84f7 0xb601685c48583 0xd6e149829512bd))) (q (q (w 0x32e21d4c72f0e51 0x35c414848b12e6 0x37c32b82211072 0xb449d850f1236) (w 0x246a06bc923074e 0x46ef43eb8a1e 0x142c493446d8d46 0xf9a06bc0d70907)) (q (w 0x152c503825f0e3a 0x449e846d0752 0x5c24143e788b2 0x35c1f38483922e) (w 0x208c4c18de681af 0x34436f83371256 0x146c28b891b083a 0x62400b821b124e)))) (q (q (q (w 0x35c000893d122e 0x8ec24a87dc8313 0x208c4c188a500e6 0x2dbc29c4337934a) (w 0x26944118983066e 0x3640884337927a 0xf7406cc2f31246 0xcdc48e893d0a72)) (q (w 0xb449d80010312 0x248c2f983aa87cf 0x188c35183dd05e6 0x6244958337123a) (w 0x1c4a1d5c001127a 0xeac51684950626 0xf9c61685511532 0x11b43468337123a))) (q (q (w 0x32ea19bc001127a 0x17bc48e8d9705f6 0x248c1ec84cd0c86 0x4c187892b107e) (w 0x17a217dc8a50476 0x1bbc32582fb1086 0x229411d87dd0b0a 0x20a44c1879f12e6)) (q (w 0x14e425581111046 0x115c000893d08da 0xbee06b8337083a 0x24ec03980d91239) (w 0xbec1ee8189005a 0x1b2c51f867c80e7 0x160c3d984370d2a 0x137c2a6841d08ae))))) (q (q (q (q (w 0x35c0c480730dbe 0x1ce2368001127a 0x35e03982e5126d 0x246a06cc3db0961) (w 0x145448d42fb8a26 0x248c3008930866f 0xadc03587948757 0x7ec31c43e7857e)) (q (w 0x248c301893688af 0x2d419e81088a1f 0x292205ac1f701e2 0x246a078c5970456) (w 0x1fac20441099ada 0x116e22d840e867b 0x1332289cafb08a1 0x52a28ac54f05be))) (q (q (w 0x281c0db87310176 0xcc41789eb1242 0x81413386511586 0x81c15f426785fa) (w 0x3740bd881f0f16 0x27ac245890716f6 0x16f431d83a10e82 0x202c44282670f32)) (q (w 0x17bc233819f0416 0xbf424885c50a72 0x82e38480a700ce 0x82c4938a050c11) (w 0x2b1c00585db1256 0x12442e589d304b2 0x82e49b85ff1262 0x391c06580dd0f59)))) (q (q (q (w 0x22144b784650916 0x35cc0cf890710ba 0xe841dc874113d6 0xd42de89270c76) (w 0x82c0f4822b01e2 0x17fc498849105fa 0x171429c85ef126e 0x377c178882e8417)) (q (w 0x1fec6b985030c96 0x17bc01a8b4d0c76 0x150c35185390e9e 0xdea133c5c50642) (w 0x39c43a18a0d08d6 0xe5c17382630626 0x241c480896f110a 0x177c49581e90e82))) (q (q (w 0x12ac24085ef0a86 0x99c49886570b8a 0x7241f742638416 0x15445a584d484cf) (w 0x99c23687b304be 0x281407880ff1262 0x177c1288263124e 0x17bc00485430262)) (q (w 0x9462e2820b0956 0x4c42eb800d18bd 0xc4c28586110a72 0x99c4938a05158e) (w 0x249c1f8893104b2 0x17141058251140a 0x216c5ec400d8bde 0x5d439b852e84c7))))))))) (q (q (q (q (q (q (q (q (w 0x39c443142678902 0x192c495863b0a62 0x14e41d4875f0c52 0xdee39784810956) (w 0x14c438a842304c5 0x27742b6873d0e82 0x221445689211202 0x39c42428b550dba)) (q (w 0x98e0e4848108ce 0x24ac1f7c5530b85 0x13c41bd8ddf04c6 0x14e43a783a104ce) (w 0x99e25586a307be 0xde41e682d90999 0x22344908cc5063e 0x20445586d10e32))) (q (q (w 0x1d8c2aa89dd13ca 0x7243978531035a 0x1fc40298920835b 0x377c73881ad05b3) (w 0x1a8c29c874f0bde 0x24ac2e284810956 0x39c42988018835b 0x6b41d4864b0392)) (q (w 0x17bc39783ef1256 0x6624085c50956 0x1724738871113c9 0x1bbc098437b8392) (w 0x116418282d505a6 0x14c429c837b0626 0xc4e308843085ab 0x133216ac2d51255)))) (q (q (q (w 0x1b4412988ab0076 0x156462b807f13ba 0x14c416a8ddf1ce2 0x120425586a30e9e) (w 0x14c6ef403b9256 0x1fc449086a30e9e 0xd0c29c80190076 0x964128800d04ce)) (q (w 0x171410584ab0bde 0x1074189813080a7 0x14c3258c2d0dde 0x6425585390076) (w 0x171412882670686 0x82c00685ef04b2 0x102c028800a8033 0x99c00c83d70aba))) (q (q (w 0x82c2e285390bde 0x18a200cc00d04a2 0x10740d68d690c76 0x1bbc21d845d08aa) (w 0x17bc2f385930812 0x14e2e284ab0a72 0x17a4173863b105d 0x24c2133c4ab0d9a)) (q (w 0x1b0441786570bba 0xe6a16ac5ef05ce 0x114443c87a305da 0x12144ee84210a76) (w 0x24144b788851162 0x1d046b489071202 0x20c16a86c90c76 0x119c25586a30bde))))) (q (q (q (q (w 0xb6216ac5c50392 0xb5401dc1ad0076 0x9641fa83f304ce 0x12ac1ef85390bde) (w 0x3412885c50416 0x281c27089f9097a 0x96401d41ad8032 0x94425585390bde)) (q (w 0x6450384e1001a 0x98a01dc5c50416 0xec1334251988a 0xe84029840300ae) (w 0x138450381ad04a2 0x3400c84bd13f2 0x17bc10586a30956 0x361ef85c50a72))) (q (q (w 0x121424380dd0769 0x60406581648033 0x14ec2288087030a 0x1fd445789dd0ada) (w 0x21ec00c888b110a 0x215443888510fd2 0xb1c61f8307076e 0x660e4846719da)) (q (w 0x1e0c3d78647105d 0x10841da885310aa 0x15b44a280dd0a76 0x22c4242848713ba) (w 0x644808905110a 0x661b084670392 0x119c38483170ff1 0xee4908719140a)))) (q (q (q (w 0x14e2fa800d0755 0x15e17881790339 0x1ff2043c8050d89 0x335a0b2c2f10256) (w 0x69420687210536 0x16c1ac89f90bca 0xf5c29b8535158e 0x38620bcc92b096e)) (q (w 0x153449e418181a2 0x184c54a832c835b 0x24f2105c50b077a 0x82442342518daa) (w 0x16c431083d88413 0xcc46b2832e84c7 0x192455b426781de 0x1064026429b8922))) (q (q (w 0xf6426d886e809b 0x2adc29c85b108fa 0xb562e2872f0536 0xb662408a0507e1) (w 0x4c420e87fb0b31 0x171412c804d05aa 0x17bc16c8ab70536 0xa6e2f782d90a1e)) (q (w 0x10dc34f8e490cd9 0x172c3718e2113a6 0x17e407884910a72 0x17142f789370a1e) (w 0x1adc35f876e85ab 0x1ec0d7805d067a 0x11f41e98539024a 0xfb434589cb0466)))))) (q (q (q (q (q (w 0x140427d872f10da 0xbb607887e1077a 0x10245ec808300b9 0x10ec29985c1104e) (w 0x159c31d86470cb6 0x263c45887410ada 0x73c7088847109a 0x12f44b6893b04b2)) (q (w 0xef46d3892b07ba 0x22d455b886d0416 0x12442cb85950fc2 0x245c2f782590dea) (w 0x1fea02ec2d50d46 0x272a041c3ed05da 0x107437f872d0f1e 0x217467d42ed809a))) (q (q (w 0x11cc176872f00be 0x14e425585b107b2 0x1740418ab70262 0x17142f7825905aa) (w 0x2d5c274882280bb 0xa6c02e405f923e 0x2d202ec06700be 0x17e0fb848109a6)) (q (w 0xeac1d380a304d1 0x24ea041c9311246 0x28e31d86570e9a 0xa2c1a2802713a5) (w 0x614034815c804f 0x4b445340b582fe 0x4c6358893c825b 0x7de4988ded1239)))) (q (q (q (w 0x24f214dc4c515d9 0x8244e642d58a96 0x826000893d004a 0xf6c3858d951255) (w 0x24c4105892304c6 0x1cc409489370312 0x62410483b28313 0x9400b89271956)) (q (w 0x6264908001127a 0x62406880d31235 0x2960e780a481a7 0x34402140d381a6) (w 0x5c49383b301a6 0x602021c93b014a 0x94178891b14a2 0x2960e78001127a))) (q (q (w 0x249c02e812d083d 0xbc41098a4d002e 0x945f288451306 0x3460e78001127a) (w 0x24f4012801d1261 0x248200ec0d10002 0x24c43508a3d0b22 0x77c068801d126e)) (q (w 0x73c0528be5108e 0x449e8043004a 0x10c00b89270246 0x960228790803b) (w 0x3a64021c95d033d 0xd445ef8970808b 0x211c4c181df043a 0x4c1068941108a))))) (q (q (q (q (w 0x249a052c30f003a 0x346285870301be 0x1f12069c649053d 0x14d459c412d8982) (w 0x31cc05d41819412 0x198473240bb824e 0x62630b8664824f 0x18d2104c2c9177d)) (q (w 0x184c01f42638cbe 0x49e3938126807f 0xb5a01ec3030079 0x28b43aa4107820e) (w 0xb5e30a8758853f 0x1ec2176c4450849 0x8bc33c4313940e 0xcf624885ca865b))) (q (q (w 0x7c21a1c3590925 0x1cd41c941f18606 0xa3e000828e8607 0x10521b0c6d70a09) (w 0x185400f437b86b2 0xe4e37c8ea0803f 0x97a096c7050259 0x17fc3ae425f940e)) (q (w 0xfbe384883e8753 0x79a1f8c4bf1289 0x7f40ff41e78996 0x7f60fe854083ff) (w 0x6d21f9c4450cb9 0x167417041b58cc2 0x8e62fd823885c3 0x1d5a11bc717046d)))) (q (q (q (w 0x13644e343f58d4e 0x102e386893c8807 0x24f2206c72d1279 0x14e449e44158e5e) (w 0x107e3ba893c8833 0x24f2210c7651279 0x12ac49e44238ec2 0x1146346893c884b)) (q (w 0x24f2249c6951279 0x152449e44ab8ece 0x134e2ab893c899b 0x24f226ac5531279) (w 0xe2449e438b8716 0x13a634c893c8713 0x24f2280c5551279 0x154449e45038a8e))) (q (q (w 0x143e3b7893c8a0b 0x24f228dc76b1279 0x1da449e45278eda 0x14e63b9893c8a5f) (w 0x246a0b4c1691235 0x5ac48d4187830e 0x14a6294891a82d7 0x246a292c5251235)) (q (w 0x3a448d40f781ee 0xe061c0891a81d3 0x246a1bfc37f1235 0x3d448d41db83b6) (w 0x6360c6891a81eb 0x246a0c7c18f1235 0x147c48d41d583aa 0x1486290891a8a3f))))))) (q (q (q (q (q (q (w 0x5ca0c8c1911235 0x5d4296417382ea 0x14ae0ba852a8a5b 0xe120f2c17503c9) (w 0x5d41c1438582ea 0x5d60ba83868707 0x146a1c3c4510d95 0x2a6401145418926)) (q (w 0x14bc26e85268047 0x133c0d683d889bb 0x151e24a85030a5e 0x13ca2a4c0bd06e5) (w 0x152437d44f388ce 0x260c4468cf88a93 0x153616a84dc8a97 0x34922a7c38904a5))) (q (q (w 0xc122a8c21b14ea 0x13d43d242d185a2 0xa8c0fa87008aa7 0x13841ee41f58826) (w 0xe84188840f0827 0x44441489730b5a 0x16422e891f06ba 0x11f44aa43118b0e)) (q (w 0x168410284a10622 0x11761be889c86bb 0x117448f82210621 0xd743808257000e) (w 0x198c0fa83d11262 0x18b4212863b1a72 0x1640f8803d0842 0x2a641c48081071e)))) (q (q (q (w 0x100c47640598716 0x11cc26b840b035a 0xc46212864283eb 0x11142d18545010d) (w 0x4ee016813b0cc6 0x196403583a50f85 0x100e2a18b7e86bb 0x105620a840d0839)) (q (w 0x117649584c3122d 0x130e22c84f5081d 0x94420a88590839 0x15c40d986e689af) (w 0x28b420c852f0a36 0x7642bf86e68a87 0x1516117866e83b3 0x380a2aacc1b1725))) (q (q (w 0x254027855509ca 0xb42a2828b0d26 0x151635c862d0d66 0x2044348804904d9) (w 0x174c08588d11192 0x22d412082f10c4a 0x24ac1e78545123a 0x160c49184bd09be)) (q (w 0x10943d9825f0e0e 0x249c00080d50926 0x24ec20e84fb0a16 0x1adc35a86710c76) (w 0x18b401684370cde 0x1516285841c8093 0x18b421b84830839 0xe8c38a82fe8907))))) (q (q (q (q (w 0x263c68a82690e7e 0x174c46888c91022 0x24ac31283cf022e 0x248c55b84bd09be) (w 0x1ecc12f82410b06 0x13ec24984250e0e 0x107400082f109e2 0x10dc31d892713f6)) (q (w 0x1adc31686b50ce2 0x151449d80490906 0x1263168437005a 0x120e41888c9173d) (w 0x359c08cc1190821 0x345439f83a30e2a 0x9046318483131e 0x13041e7891d116a))) (q (q (w 0x8bc00f8b928823 0x24ec49184110c2a 0x2e2a208c927005a 0x104422c825f0c26) (w 0x1ba437e840b1256 0x18ec024850f0a5e 0x249c06a84fb09e2 0x19bc00088590a16)) (q (w 0x11b420d802d086e 0x97c491441189fe 0x10a449084c10712 0x104448f80d501a2) (w 0x11b4016893b0c76 0x249c23383eb09f6 0x1ecc22e40d18a16 0xc3c21384bd0b06)))) (q (q (q (w 0x1adc0248493123e 0x126c1f584fb08da 0x1046285892708ce 0x11b420880d10a1d) (w 0x12f421c40d189f6 0x42c4cf8901096a 0x3a64478882b12ba 0x14bc024891f01be)) (q (w 0x18ec068892b0816 0x13f427f84fb08da 0x24ec285892707d6 0x24c2024c001005a) (w 0x34602487fb00e6 0x1064134823b0a8d 0xb0c1d5821705e2 0x2b41d2895e8823))) (q (q (w 0x83c111823706a2 0x1c1c18b87f30b4a 0x150c2f985871aa6 0x11b44918411123a) (w 0x107431686310c46 0x20ec4c18001086e 0x22fc483881111f6 0x24c438c873f1202)) (q (w 0xb449d80490ff6 0x2bc33b40ad8c76 0x91c1ca891701aa 0x9e412f823706a2) (w 0x1c1c18b8a3105ce 0x1b342c3807f0a0a 0x247430c85430046 0x1074316863108da)))))) (q (q (q (q (q (w 0x23ec4c18001086e 0x1c6439f890712de 0x24ec02487fb1262 0x2b422c863b005a) (w 0xb4c282838c815f 0x1b34297851b0976 0x2bc16184f50832 0x248438c80ad08b2)) (q (w 0x18bc316863108da 0x1fec4988437083a 0xb449d80490002 0xf2c24781cc815b) (w 0xc14003809b0986 0x12ec169856f0a9e 0x1064366852f0a36 0x319422c831f09ea))) (q (q (w 0x14bc2828023123a 0x1fec498862f0c76 0x405680d1123e 0x12420e86310c5a) (w 0x26e22c846d086e 0xe2c63280231239 0x8c19a891c815f 0x1064057850f0a0a)) (q (w 0x24ec31d84590136 0x2b43fd8931005a 0x12420e862d0002 0x5ca04dc46d086e) (w 0x2cc1ce8b6b0fc6 0xde41b8856f0a0a 0x2be375831f0a1e 0x43c2d287ff0e7d)))) (q (q (q (w 0x9143eb88bb11f6 0x1324059cd050912 0x160c09f81b7122e 0x8de1e785870be6) (w 0x139448b81c10165 0x17cc1d98237097a 0x3262059c3cf0b0e 0x8de1d384670982)) (q (w 0x247422f80b3124e 0xe242558c650102 0x161c49580af0716 0x18ec20c840b0be6) (w 0x1fec49886330c46 0x247c18f802d1276 0x18b400080ad01a2 0x10dc024841d0c62))) (q (q (w 0x2be04d892308da 0x52c4fd80331575 0x34541b78809029a 0x354260839d01ee) (w 0x24ec4938b6b074e 0x20c45b940b39256 0x31940958b1b0a8e 0x219a0a6c3ab042e)) (q (w 0x91412386870186 0x4546828ccf17a2 0x245c0e080210992 0x150c09f85f30b0e) (w 0x1bec232814d123a 0x24ac38480b30766 0x14c42ba856f035a 0x26c49180af0a5e))))) (q (q (q (q (w 0x34448f80ad063e 0x18bc31989310002 0x1fec31186310c5a 0x24ec2368049083a) (w 0x10dc31d802d0d46 0x6b420588208043 0x6b4205852e8093 0x257445f89b28137)) (q (w 0x1b1c2be86c8815b 0xe741a340af8042 0xc8411383468167 0x3461e087808187) (w 0x53623d86850015 0xf6213cc32104ad 0x133a161c4b30136 0x1064281840d08ae))) (q (q (w 0xdc6212851a866b 0x248a1e0c01d123d 0xf2e49b89310bfa 0x104638c865703ad) (w 0x248c49b83250f91 0x109e000841f064b 0x114428d81330c71 0x1bb437b8d3902ce)) (q (w 0x421383250de6 0x144420e8123039e 0x249c29181290642 0x24aa192c3c1002e) (w 0xc941df84d90eb6 0x2c09181cf0df2 0x5c49383210646 0xc961e0831f1242)))) (q (q (q (w 0x300420d86150171 0x16fc2de84370a5a 0xe1437b83c50466 0x18c49b4427863e) (w 0xbec3fd8e3100c7 0xf1411984270b7e 0x5c49387e10dee 0x4a419083230016)) (q (w 0x24ea213c3250782 0x104449d443780c6 0x24840e784271262 0x104619283c1063e) (w 0x146c31c827b0541 0x1bdc010846d08a2 0x146a213c6f30dda 0x1bb4150818b05b6))) (q (q (w 0x62e190831f0de6 0x107421381cb1275 0x249c208850b0a2e 0x24840008321002e) (w 0xa8619283c1063e 0x149a192c4510c71 0x1c8c1b343c1835a 0xd720aec95f02ba)) (q (w 0x1094297435d887a 0x137c28283e08823 0xd240c6834287c3 0x1272213c359045a) (w 0x10e637d851b08a2 0x121c21f88850855 0x52a035c06b0746 0x141412f436f86de)))))))) (q (q (q (q (q (q (w 0xe3c1c485408857 0x11761c58080887f 0x8fc15e445f85c6 0x24da15ec26f04d2) (w 0x17fc0b2449d84d6 0x65a255c93702cb 0x1c4439f41978982 0x2240cb892b0136)) (q (w 0x4a45938425072a 0x240415b82c908da 0x260c446896f103e 0x16bc45d88c5117e) (w 0x20c1d583a7019e 0xbc410b86571246 0x20e498891d0956 0x10742288b270aa5))) (q (q (w 0x195c1f5851f0042 0x12ac23682f1042e 0x33e1d989268113 0x24c448e80890106) (w 0x106420685468107 0x65e290893a8113 0xeae49885ff126d 0xcd2041c083032d)) (q (w 0x245a236c49507ae 0x106420844ab803a 0x20c06a80ce8823 0x33e03f842a8107) (w 0x26a215c3dd080d 0x151427fc40d08a2 0x2343c345418a2e 0x1eac46a804b00ea)))) (q (q (q (w 0xe9c0a38c4880eb 0x1cc24e408d8cae 0x39fc3cd4147923e 0xfbc11f85511776) (w 0x5c49b864d061e 0x113c40e88231306 0x9a4415899f01be 0x20a43cf82f10116)) (q (w 0xeac495821b0072 0x20c48f893100e6 0xe610d80388117 0x24c2045c08b124d) (w 0x320c2d5449d828e 0x20ac4cf80df074e 0xe441489730436 0x1434044841c8a87))) (q (q (w 0x150c4928d870a3a 0xbf4671823b12e6 0x247c01c88290f3e 0x151e281871e8a87) (w 0x248c57387bd0136 0x86c03985431272 0x247c01c882912e6 0x4840fb85e08073)) (q (w 0x26c29382e30102 0x137c205893b15ce 0x6b418989310436 0xeac01c893705fa) (w 0x20c498891f00e6 0xe6493808b093a 0x24ec48f826b1bbd 0xe649880390262))))) (q (q (q (q (w 0x9a414b86671825 0x2024470881f117e 0x7140dd89071202 0x17fc01482c70256) (w 0xa632b82f1042e 0x1ce23384c10119 0x175c2a984350cdd 0x106421284f50986)) (q (w 0x248c503808b8482 0x9bc11d803300e6 0x1cdc095880904d2 0x24c2046c931042e) (w 0x5ec1ca405380a6 0x85c1d386751036 0x4ac423865705e2 0x5ec045892282f7))) (q (q (w 0x9bc26f823b0066 0x234404892b04d2 0xa449b80530256 0x1cdc498821705e2) (w 0xe601c89270106 0x22e1d384670a11 0x1aac3d9843b0b05 0x26c293867105c6)) (q (w 0x24ac20581ad09be 0x22fc4cf88e30116 0x22e32686671186 0xafc5bd80691c49) (w 0x25bc40f83951776 0x56c27c408d85e2 0x1b641d688510f0a 0x18f471e85af00ea)))) (q (q (q (w 0x222c46288e90efe 0x9bc60f823f011a 0xbc410b8017025e 0x32ea03acc690c9a) (w 0x38f41ca86e10376 0x22f44248bbb0efe 0x202c4c1881912ce 0x14c403a88071012)) (q (w 0x193417882170a5e 0x151c634841908ce 0xb449b808b18d2 0x24ac49882f115ce) (w 0x1c7c634850280eb 0x24dc1d580750136 0x20c49d8ae7005a 0xe601c8931124e))) (q (q (w 0x94449b80291275 0x249c04180390262 0x249c00b89171262 0xe628b85448053) (w 0x37c462640758112 0x201c4048983117a 0x154a045c21704d2 0x22c11d80750042)) (q (w 0x195c10b8b27084a 0x14c49b8ddf05e2 0x20c4988165028e 0x48c49d40538052) (w 0x14e014805300eb 0x245a045c4ab123d 0x17fc0958847139a 0x1b840338c4c811b)))))) (q (q (q (q (q (w 0x260c45e8b01069a 0xe5408a8845108e 0xbc449b85411256 0xa404689170382) (w 0x377c04180531262 0x20c4988053011a 0xa648e802900ea 0xfa41c681af0f71)) (q (w 0x6b404d852705c6 0x117c29340538816 0x6b4205838f0136 0xfa44b1846280cf) (w 0x26c293851d05c6 0x2b9c20581ad09be 0xe32041c02d0262 0x106428d85e305be))) (q (q (w 0xe24274850e811b 0x784174412b8aea 0x56e1ed83e0828f 0x16c5038cc70f71) (w 0x35241fa8b0282cb 0x9342f78a870b0e 0xc24140828b0476 0x2b1c6ce895500fe)) (q (w 0x195c3d380b102ca 0x281c49587090d46 0x25bc45f8df700b6 0x241c4808923118e) (w 0x24ac3b8833311f6 0xbe406b891f1412 0x296a0bdc9310052 0x1c4420841e1884a)))) (q (q (q (w 0x195c039858b0be6 0x7de26083a708ce 0x10943078a990401 0x17cc28282d50832) (w 0x1cc0fb83d90bde 0x1092039c92b07be 0x33c179802307ba 0x377c039892308b2)) (q (w 0xa4498817b126e 0x1a5c5a940739276 0x28da0bdc6f3071e 0x2a0fbcae30db2) (w 0xd0c16089d31a66 0xe6c34d81b70182 0x24044b78885117e 0x255426f82c7120e))) (q (q (w 0x364305420185f2 0x14e206ccb670dea 0x17f410081f70ce2 0xe9c32b8b6705f2) (w 0x6b426f83df01b2 0x56c1c640d98816 0x149c0338493084a 0x24dc6ef81470136)) (q (w 0x6b420583df01b2 0x3dc3d340d989be 0x6ec609415b83ba 0xf342e8839b0b9e) (w 0x169403883ad07ea 0x231c4b788bf10ca 0x23ec48389011206 0xbe42f882c71606))))) (q (q (q (q (w 0x1c649885870cae 0x377c0a3806700a5 0x1c1c0ad8071126e 0x364491817900b6) (w 0x247c504895502f6 0x126c498893b01ae 0x137c0d68b670052 0x245c49380730816)) (q (w 0x146a038c927002e 0x10640988ae70a8e 0x7b408b897880e7 0x1941a783510592) (w 0xadc15f852100d2 0x20a44c1881d07de 0x884088830f1046 0x1c2417c89310c9a))) (q (q (w 0x45c06e858881b3 0x113c2348a430b4a 0x260c4b388bd06a2 0x1c242338845108e) (w 0x80a0bdc4c1074e 0x2b1c19f833b03fe 0xa9404080550292 0x23426685030176)) (q (w 0x14ba046c4190a0a 0x106404680bb8a8e 0x6dc11b85850b0e 0x24c4326813115ce) (w 0x330c48f837d1412 0x96449b892b01b2 0x5c48b83cb1246 0x1c40168029124e)))) (q (q (q (w 0x5ee0bd8394811b 0x1bd437b80bf0c15 0xf2c046817a83ef 0xbe4498864d1246) (w 0x248418b8737032e 0x364661891f06fa 0x96401689371256 0xa40388927002e)) (q (w 0x14142ba8164811b 0x24dc49580d91412 0x245c014808d005a 0x5ee493801700e2) (w 0x4c457384190175 0x45c111877c8177 0x1c8c6a785a5048a 0x1e2445e834f06a2))) (q (q (w 0x2114423898307f2 0xc5c38484670c9a 0x19c46b041978b0e 0xd442878283106a) (w 0xcfc08581af0612 0x5943d387b900fe 0x2ec0cb8395036e 0x4c4498817b0626)) (q (w 0xc5c504870905f2 0x330c48f837d1242 0xb449b892b01b2 0x249c00b891704b2) (w 0x5ee046802900e2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,222653386473476),(6,497706605331327126719353397277),(8,74357018553099709328859189),(9,974901),(10,30528623955077411402825733),(11,696345),(12,3793120111119408269427491461464093),(13,1031432078150107238),(14,434201),(15,72846230055811618306039911),(16,16175177824),(17,77380144857950869198807198),(18,10920940922627049201681),(19,574463724614249535466082959508),(20,125355600887904),(22,16980516960),(23,108312969625746),(26,1062977070777671843),(27,48384216309779),(28,15705219168),(29,1042411104720433156380750004311),(30,9445818463005349060753),(31,1085493418036633764),(32,10920940888539705581585),(33,169882936025117),(34,563012081532968989),(36,968391031161602144),(38,8892375604550803562701),(41,42540366999893193128694516734835540064),(43,4169419077551936315421),(44,5192923329041046857309745306738814),(46,125908376428585),(47,117110002196629),(49,131949784735769),(51,9445701342473176989792),(53,2292179706860628747397295614697492),(54,8449455562006669238405),(55,1139539913710534820),(56,1135032464651042912),(57,1139515167785926752),(58,14295203936),(59,25389397733427606867582994),(60,1896077572442497060),(65,76472491091399180731531360),(66,2621487),(67,633898146676459638310974324833),(68,77379923325862104066211936),(69,1474712),(70,8412679184493468172384),(71,1788098380413681668),(72,29017208250474767954706456),(73,7139670653093414634314393746522144),(74,828761848245592211),(76,170430678081567),(77,9445858996502446194784),(78,42540184515161371762399045144269348961),(81,1153058956177678437),(82,4612194954324822163460),(86,15532644956004581548068),(87,1085498367650693216),(88,7969822190145161552008),(89,6899897532967468302364),(90,703181981652486614091544371220),(92,138554573168874),(93,1139532759971971168),(94,117661972979867),(97,846776247090700436),(98,1783634368037470284),(99,75566940541929214843306116),(103,77380144691290741729640544),(104,8449577170191120539750),(105,1031441426146467993),(106,1245269),(107,6778781749),(108,9335079384140923723829),(113,128108473950310),(115,25389360826428660365017092),(116,84122639949852),(117,564556274589981885982011711624),(119,169330495365125),(120,8560320691627378516131),(121,8449568162992670687328),(122,84122639835164),(123,99516071190556),(124,65289890294399977131229320),(128,2531369),(129,8892389116997207900262),(130,117110136283164),(131,8707894644215914078341),(132,15705219100),(134,16978771993),(135,84628054391811776824156179),(136,20670357557),(140,311992929976338370548405469207),(145,16980287584),(147,1139541563380900010),(149,77379923267320259061727328),(150,31133566489239492302766102),(151,1333127618886967334),(152,141304223744096),(153,105016045428898),(154,175929443983385),(157,9445872508951535878246),(158,28186517533),(159,65289853472984818926297241),(161,102816351010948),(162,69218973125745250625986708),(163,77380144785897669985968224),(166,69219342069648768820912290),(171,11585104749883086331933),(173,60755311652698692699029532),(174,6368939081806720527415042577154052),(177,1058450378654703779),(178,529899092125741408206529437792),(179,1153060609002741948),(180,102814740275228),(181,120409073868828),(182,20737433629),(184,53329870954516),(185,981871590588432413),(186,138551150149661),(187,6912696361),(188,564564738398979342783054921814),(189,8412679184488501936224),(190,1657386792058101833),(192,60755016450748668550365236),(193,564565947767651419570452988041),(195,103914654621724),(196,8449626711988192583849),(197,1153021022423048318),(198,12684894236),(199,12684730396),(200,6936696432327499284508),(201,9335137994716477825061),(204,563012082808258601),(206,175928370397213),(207,230905831366685),(208,37783433323428041223381028),(210,7969822189595405746312),(213,14362566807),(214,122609975935072),(216,67404403565994764556976264),(218,76473302905780354835333222),(220,4169419077549788733465),(222,468430989652525097),(225,72845197051654290124554376),(227,8449568162992671047782),(229,16107151419),(230,9076856545638803193958),(233,1085485721992110182),(234,88521357598748),(235,68727664902176),(236,633898146676441589274962501728),(237,88520954880028),(238,88520954478620),(239,3416373),(240,77380144722825286043811942),(241,55617266220857677604528260),(242,725166411089715229),(243,126034243374023878790946852),(245,9445818464106740031689),(247,8191327264457340919828),(248,9445818464104860688529),(250,968391027940376672),(251,562079487964593342153508421734),(252,4169401056556357124125),(253,11476992167),(254,75566940505900969257918627),(260,1324114368425951271),(261,1085493418573504608),(264,4612194980717128228937),(268,8707908163812030062738),(270,229256563695669),(274,224308761567322),(280,69218862247102630803341445),(284,10920936402532599799831),(286,7583735844),(289,9445872508951535886524),(293,8338770590665645785251),(294,92919941062758),(295,96218610196582),(296,141303418437728),(298,95668787273831),(299,95668720124007),(301,574473397053909695618212077732),(302,68723436593188),(303,77380144785889425058111584),(304,68727060471844),(305,1139543212647858278),(306,122610110759111),(307,1788098382561452082),(313,65288230010875998232559764),(316,815249950523056231),(317,75566756119536571266883759),(319,257522661258232984156259008534),(327,327705),(331,107605466460576114031329316),(333,12987016787981570220064),(335,8892159402078049992806),(336,1466393),(340,563007134938652713),(343,76473450479740644046209193),(344,11843296141262671347748),(349,6936791021115155873940),(350,6003850757180427449361973779857421),(352,64986551989824697419333728),(353,42540367076656659825509152104693678176),(354,111232612894837722495492143),(355,25502392433),(358,4612194982366395572265),(359,15495760444266467639334),(360,97318256050320),(362,122610244370528),(363,1085496718181965993),(364,8560320691627378516121),(366,9076770979995400216723),(368,619041354936859380714661240935),(370,7584129077),(374,9445818462457472614502),(375,71335183677961896250147016),(381,14698586140),(383,3911115109377081909266),(385,1108009767845453971),(387,26578223229),(389,1062975417483559014),(392,8892222449174096887910),(393,9445732875367754113120),(394,9335160512713541959782),(396,65289927079805032363884680),(397,1396180758221201427),(402,75566756119536571266711678),(406,8449514108801690968217),(408,169330495365139),(410,71335294344900143509127270),(411,16980336668),(414,1031434827734229094),(421,563006584780038173),(425,123616834456654038738272302),(426,21542969457),(429,3320756239277878296580),(430,15680187379546965221405),(432,13208337187766832357399),(433,172627285327898),(436,172629969821722),(439,41542756398648173016568171943299285128),(440,77380476935391134193008742),(442,563009331009044506),(445,69218825407669225529745510),(447,139100906020892),(448,139100905971740),(449,103916332548125),(450,138551150198813),(451,77380144848958513820860542),(452,105015911243902),(453,105015911112830),(455,16845856894),(456,27202085455049552476389380),(457,8449559148646590742674),(462,103916399665180),(468,1657386792057962537),(471,16107151401),(473,14294974492),(475,25502392397),(477,8449581680390569140357),(479,7969952822025367494789),(480,77380476935376840541847648),(484,68916741670855888258367620),(485,131956697792617),(488,70124486732196820519288935),(489,959366236768223379),(490,16980459548),(491,118210990497894),(493,13423403111),(494,14362927207),(496,7932991751842769649760),(499,6084990303346994642645983091204112),(501,14697627676),(502,8892393618949313044681),(503,170430141186079),(504,12986944727088997507104),(505,72846451632923182351319142),(507,70126146975193350909665413),(508,124825944788752548711850034),(509,1441214009675423773),(510,8449568162991865798759),(512,562998337637621780),(513,9224480037823038382182),(514,7859200285692669403272),(517,16577650814),(518,16846250110),(521,977391633413906535),(522,16845996158),(524,16576921702),(527,141304224686206),(528,135805726613630),(529,141303284752510),(530,132507191197798),(531,65288672741737117890158620),(532,396363501956145181),(533,65289890402512759688331367),(534,77380144857964065217855693),(535,9445732883617581105248),(536,9445818464106941358256),(539,138554572021785),(540,348490687091978783721290525890907181400167),(543,9445840983751325507710),(545,1080992017096704103),(546,132506789388390),(548,436897548205604895),(549,8449451060056510767252),(550,1585329197751664657),(552,132507192090750),(553,114912724066400),(555,75566645439072129009385639),(556,132505178546272),(557,70125667436419621632147552),(558,860290344843083902),(560,941364485729419361),(565,1531272257522081811),(566,71335294295362196875493478),(567,103367511405016790553763859),(568,12987016787981436002333),(574,9224480046622621212819),(577,15348222551263894093862),(580,1860035030454681625),(584,15369789542),(585,132507191599230),(586,15772442726),(587,1085496718181867684),(591,74357498213465677320437862),(592,1053967672365326439),(594,124807925784678),(597,1245237),(601,9076870068534930620518),(603,968384432145981542),(604,1044953874564718728),(605,9076870068534930358374),(614,131403384602726),(615,9076870065234516426854),(617,122609976205438),(618,122610245099646),(619,8892384597999451160672),(622,633900867054719691905198702695),(623,119311441272928),(625,1031423831812808851),(626,119311307055200),(628,131407411535998),(629,977398781112287329),(630,1736729),(631,11476983911),(633,1531277205459083332),(634,132506789159014),(635,122609909358689),(639,9445818462456532418656),(640,122610244640894),(641,131407411134566),(642,122606217838688),(643,117112149622935),(645,14698586208),(646,16980336736),(647,1153052361390276734),(649,33852911664062715025145872),(650,8892375587506024210534),(651,14295867488),(652,128108474212454),(653,9445859000902036734078),(654,16980222048),(655,13758103580),(656,16979329052),(658,14295867420),(659,9445859000900962992254),(660,16980221980),(661,981901280690315293),(662,1135026966555795485),(663,9445859000902036996222),(666,128106594902118),(667,16577650790),(668,9224480053219892379774),(670,1085496718383685796),(671,135803042062438),(676,5071211535724450982639746474795186),(677,124825944703176458404937750),(678,5192915902912263716085738505035872),(679,7047498501657552240766),(684,1004422578033639521),(685,128106460668006),(687,1031441426146426982),(688,16980287516),(693,454903697290559513),(695,14967054432),(697,1062975417483550822),(699,122609573568608),(701,217711691915340),(704,17248297056),(710,3800475185030400983044),(717,1062975419631042662),(719,1139536613565079654),(724,8781555511474513100902),(742,3440681),(743,21475074065),(748,1085496717242605670),(749,8449577170191053504614),(750,1062977070777794662),(751,8781695138458540515430),(757,9076870066881837711462),(758,1736856),(771,74357498213472274188902502),(774,9076870068531105128550),(775,9076883580983482826854),(781,9224389968582357172326),(782,508963386097475620),(783,62129319616553),(787,11678236689),(798,13134590746069945851940),(799,9224480048271284723875),(807,65289890294408774029615249),(831,596757223422276479373527990425),(832,69218862391235961693569126),(833,7859218298442515480729),(834,1031448572972048517),(837,8892362092101781495972),(840,15385147566806721536020),(841,72845197051658138817953945),(848,17249050865),(854,25691629228868609012572176),(855,13577312605487772540969),(871,77380144848955214816215136),(877,72845713637049546985750581),(881,1062975420436652134),(882,2072827),(895,72846340952480183121256612),(903,62129319665705),(909,4169419077551936372768),(911,16980459616),(917,1153060608666984629),(921,1153060608600219836),(924,9445872508951535771829),(925,567041827809198087583638265958),(936,21475631121),(937,32040260867456312847515652),(952,25502392421),(955,4612172460519766818848),(956,170427859386390),(957,8449577176790941769861),(962,216056316706820),(965,218255339962372),(966,103365434834968),(967,9224480046622352777363),(969,224852409729028),(971,64382716314351885700243604),(973,217706389553168),(974,292183169190859650092543639622),(976,3514653),(977,213858098855952),(979,60755311598650549368684640),(983,26575511582),(985,95668317397088),(986,122609909088353),(987,215507366297616),(989,220455168622608),(990,13134545706773861965860),(991,224853215133712),(992,15827792847988184350732),(997,3252501),(998,7932915196147468017815),(1000,3252503),(1002,10256772556582583205911),(1004,65968699705621527298859383661697056784),(1005,3449113),(1007,62129387135023),(1008,117110136389781),(1010,85837644168113369689333780),(1011,139104395894972),(1014,3416349),(1017,172631513325594),(1018,3547421),(1019,1860048775491149871),(1021,132507057823962),(1024,3252519),(1029,3449129),(1030,71637488919836350890975380),(1032,3547433),(1033,70126146939164004134969480),(1034,3219755),(1035,215510788980769),(1036,3416365),(1042,26295833830207998751014916),(1046,3547445),(1047,563009333559164957),(1049,3449143),(1051,176480005709865),(1053,3383611),(1054,3416379),(1056,1031427680908894356),(1063,436896995832176648),(1064,216061149134924),(1066,3252549),(1067,49183545333496815002291195894267355154),(1070,9224480048271284674723),(1071,8449437547608159715474),(1074,3481969),(1076,279806488991789448598548226052),(1077,12544457061998820761673),(1078,1031442526463664276),(1081,3514711),(1083,12618036868861838139465),(1086,9335083928428387672217),(1087,56628808589344),(1090,3449173),(1092,187470289600532),(1094,3383639),(1097,12654934865555545702422),(1098,6267544373110663585739529358196754),(1100,1333127619021185060),(1106,20804182054),(1107,20804182038),(1112,3514721),(1114,92366024007753),(1115,1058449279075770522),(1116,7859155233203050152083),(1118,3416421),(1119,3449189),(1123,3383655),(1125,3449191),(1132,1376309),(1139,9224480051571094864050),(1141,4612235522459690483762),(1144,3556950036),(1146,6288081818312266927601168893788210),(1157,1414300711256449065),(1159,76471236478569904525877280),(1184,2621553),(1185,2621680),(1186,12986944727089064632352),(1187,12987016787981637361696),(1190,13208377720715449483311),(1194,99517145063570),(1197,208915598770235),(1198,3449141),(1199,3911115109376611991556),(1201,12819316881),(1203,3416405),(1206,16980459733),(1207,3547457),(1208,20669964308),(1209,3481957),(1213,703167775667188906685771186192),(1216,125355601207443),(1217,3383607),(1218,463898252631416864),(1219,68726255165490),(1221,1441210161385128012),(1223,3416445),(1231,3514709),(1243,2793781),(1245,21475074073),(1253,125906229436562),(1254,1441214005917229081),(1256,99517815996548),(1257,12148170884),(1269,68726724886560),(1271,3911115109377417396240),(1272,7464206541237527728241128952430622),(1275,8449514108801221181593),(1276,119310501748822),(1277,101716973527080),(1279,25502392379),(1282,119310501748820),(1283,119310501748832),(1284,101716168220724),(1286,127243427466071588481826852),(1302,132506788896870),(1304,170432221634598),(1308,4169419077552741883945),(1309,4612235516958776524812),(1311,12819243169),(1312,31133566493743092534419492),(1313,12544240882069076066381),(1317,12986944725439259844633),(1320,20737032224),(1322,12550824068),(1323,117108257234972),(1326,8560118009301034098824),(1330,70124745022643749386526856),(1335,68723436552224),(1341,103367511432038939215175702),(1345,4169401058205624565792),(1348,13577312604388730871825),(1349,93695551441253602592686084),(1353,8707921674610912297129),(1354,1085496718383685828),(1356,132503030800542),(1361,77380587593335932066791632),(1363,8560320698775009304709),(1364,1053968221517553861),(1367,122607426191521),(1370,68727664943136),(1371,109958210052137),(1372,1657386792662138981),(1375,3121200),(1376,68726724976688),(1377,8389533755),(1379,99516675203221),(1382,169328750534697),(1391,12544240887016878317588),(1393,37783433377478385121165360),(1394,11806348604968230158360),(1395,16980598910),(1396,13134568225872584286281),(1398,12987016787981637328928),(1400,3837138962656105070600),(1401,3837386670532020477960),(1409,4612194984565888647216),(1410,37783433377477285340905520),(1412,37783433354948290812723220),(1414,20669964324),(1427,3984960646211441074212),(1428,3246843147348858814472),(1438,37783285731457754704044102),(1439,8892235968219517862033),(1445,905319193217540233),(1447,111225344855152483302449200),(1448,103367511405016791560798230),(1449,103366241099929),(1450,1878069769996509252),(1453,1108005919353659590),(1458,12544222867120810532893),(1459,9076798002144061104275),(1461,1135026967093542941),(1465,170435510452274),(1469,217706389577757),(1476,9076770979996205891679),(1479,1112518865702125732),(1481,70126147164364328548991108),(1483,1391681010240495636),(1489,2621481),(1490,119307279974472),(1498,3557179433),(1501,11068532855527891509265),(1504,65289927187888124550340744),(1513,743151116342337574),(1515,139104127590618),(1516,33853834064321745101848592),(1520,2531360),(1537,10920940892388331929605),(1540,12987016787981636968465),(1546,10921215642752396894216),(1549,125909316288644),(1551,1333122667527872547),(1555,170431215001641),(1556,619044377030187124733630783666),(1562,1585320401054195735),(1567,25502392427),(1570,562999987106652228),(1577,6896281737849483845695695740895248),(1583,1022435876964696212),(1587,26374201348),(1588,62129320009769),(1589,1058448727910678691),(1591,84628054184646193965113349),(1594,35667149065315288290213910),(1595,4058752127206894747689),(1597,71284841281583696477783110340621631513),(1603,815249400431583365),(1604,21475631135),(1606,8892303531561723437201),(1607,7859258841836089974932),(1609,959382182840967301),(1615,35666780062882019718774804),(1622,3579051185408393478173),(1630,1769961386357833749),(1633,103357582999576),(1634,103367511432038939215175750),(1637,125358554259588),(1638,13209264933140643504169),(1651,32040113316027771239383056),(1654,25502392411),(1655,125909316518055),(1667,9445818464107210014865),(1690,10330613570576129925140),(1692,139104396091610),(1693,97318457319579),(1695,125905424130194),(1703,13134590746619634556964),(1704,106692057435979169445617686),(1705,13134568225872584187940),(1716,4612172460519364100125),(1720,7859263336088862007444),(1725,954875284611965077),(1728,1585320401054539793),(1730,1135038513643356337),(1734,8707894651363880632489),(1736,14160674900),(1738,463918595274252313),(1752,10920981455021548027940),(1755,72846488526425624830746772),(1756,71335183677956398759051412),(1758,8744815141316914987162),(1759,3579060210200035606557),(1772,846779546632364180),(1773,229256563433492),(1775,141295700803680),(1777,1153060609606656188),(1789,62129320009781),(1790,391845606395715609),(1796,175928370397215),(1797,9076798001594171441305),(1798,170431214854166),(1800,175928370339865),(1801,1474728),(1805,534845714089895152849112998036),(1807,9335137994716478873769),(1808,117112149655684),(1814,175929444540433),(1815,14295203868),(1816,8322187292),(1817,747653619948109896),(1822,107598567396306946577735716),(1827,21475762223),(1830,1062975420436734116),(1831,534855083523274103454310801556),(1835,175929444540441),(1836,95668787273893),(1840,77380587593335931865243849),(1848,116554742833239),(1861,1139513522411446420),(1865,1474601),(1866,3121193),(1868,169330495365149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2488221 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc1278a3f0511 0x65e3d9805b0a6a 0x1600280fb01f1 0x5942bb842b032d) (w 0x3e602d8a070a0a 0x3e405d85f102f5 0x281c02d80051996 0x36448f8a09011a)) (q (w 0xb449b89311256 0x1c44938017122e 0x14c041408d8052 0x247c5048cc306fa) (w 0x26c38f85031bf6 0x2b9c12c8931011a 0x245c01689370262 0xa40388927002e))) (q (q (w 0x1ecc2c0812a80a7 0x60c01c8405070a 0x2d4c6b884990766 0x35c48f8a0901fe) (w 0x14c014893109ca 0x20e147891680e3 0x1c4014808d84b2 0x24aa014c0530246)) (q (w 0x14e085811503ea 0x146a038c40d0071 0x2ee20c840d0a06 0x19aa06bc40b0781) (w 0x3663a68de30c5a 0x24ec1788abf0ee1 0x1bea07cc931123a 0x3ee2c285870832)))) (q (q (q (w 0x24da08ac4a10df5 0x9ec1c6412b883e 0x125405d852f0366 0x11444908c270832) (w 0x193405685cc82cb 0x592056c2170bfe 0x4441bf88231306 0x24dc69c841d0e9a)) (q (w 0x14a419b812b15ce 0x2b607c8931015a 0x59621284f51cc1 0xdc2056c0ad123d) (w 0x2944088417b8832 0x72449882f1123e 0xd1a056c0ad0052 0xf5c16f85a91cb2))) (q (q (w 0x14bc0d987b5036a 0x248c63484190176 0x2b9c1c0874d01ee 0x1d3406c866b122e) (w 0x2b9c01489311bc6 0x133a06cc6a30702 0x106421183891cb2 0xda40af88688307)) (q (w 0x9bc1d4800f057a 0xafc14b8e3d0c7a 0x206445e880b10ca 0x211c424884b1076) (w 0x85c1788397108a 0x11fa007c64d0bfe 0xcdc1ea81cd08da 0xc7c3a283471302))))) (q (q (q (q (w 0x31a420c800f1242 0x36448b892301ee 0xe0449889271472 0x158401480f9015a) (w 0x34e449b400f81f2 0x2b9c095874d066e 0x2b400780d98702 0x1c8c0ab400f81f2)) (q (w 0x21443d18299063a 0x1eac3d488150f0a 0x18ac03481ed0096 0xa5c09786a90596) (w 0x21945dd82b7057e 0x20ec40c88bd1016 0x211442388491096 0xbc41cf805715e2))) (q (q (w 0x19342ff81c9042e 0x15e0148931001e 0x10940bd84f70a5d 0x24841be80a280d3) (w 0x85c178887f164e 0x106457380688147 0x13542ec841c80d3 0x79c491816500d2)) (q (w 0x10942978395108e 0xbc457380a30832 0x24c44938937042e 0x3c01481c9015a) (w 0x1a607c80570256 0xe3416d826312d9 0x10940bd852f0366 0x2484573887f0832)))) (q (q (q (w 0x1a449b816706fa 0xa400781c9015a 0x3e07c80570256 0xaea02bc4cb1481) (w 0xa840948381020a 0x5c493801d123e 0xa407c89310372 0x74c4914069801e)) (q (w 0x37f443f892b0ad6 0xdf4490893705e2 0x4ac06c893702ce 0x73c48f892700d2) (w 0xa4498801d002e 0x3e48e800f01f2 0x1a62b1844d19cd 0x202051c4e10631))) (q (q (w 0x29ea056c1db03aa 0x156207ccc350a76 0x4be28d850f0816 0x3a607a80e90015) (w 0x12f46c88b891255 0x111c576829b0ad2 0x24aa07ac3db1246 0x3d414d815f8816)) (q (w 0xb9449840f59246 0x59e1c5837882cb 0x6420b2c165123d 0x28ec0aa81b700c2) (w 0x24ec38c837514de 0x8146ec8921062e 0x24c417c864d0692 0x3c12c89fb01ee)))))) (q (q (q (q (q (w 0x161c124419782ca 0x1c2401d83571002 0xa4c5d2810b0f36 0xd940a981490522) (w 0x6dc0e881bf00b6 0x29bc49189831076 0x84438c88fb1202 0x248418b893b12b6)) (q (w 0x27ec07b8197073a 0x1934014800f04b2 0x24c4493816505f2 0x65e4938017122e) (w 0x6dc0be87971245 0x1c644818ab510ca 0xe74490893b12b6 0x3c12c89fb16a6))) (q (q (w 0x414498864d0052 0x9640418165032e 0xc3c4c34083801e 0x24ec5a9817d923e) (w 0xe440df8a6e832f 0x31140558223054e 0x132c1d38adf0342 0x195c1ba8901110a)) (q (w 0xc5c38c83650526 0x2ae3b888fb1076 0x1c242c3820906ad 0x2e9401d810b1002) (w 0x6fc0a981490f36 0xc5c4fd81b703a2 0xeb4049403b9242 0x2f02049ce7109e6)))) (q (q (q (w 0x2554049892b174a 0xec53782e70516 0x2ac491805b0c32 0x1c641b28291052a) (w 0x65c1ce8921062e 0x260c41d88851162 0x1dc447d8901120a 0x3dc4fd8937124e)) (q (w 0xee49d825902fa 0xf6412784db1c9d 0xbec20e860f0206 0x354c20c8a2d0a4a) (w 0x10f41d287c08127 0xaac3c5816113de 0x6fc3cd80930446 0x27ec1cd81b703a2))) (q (q (w 0x25bc1ba890501ee 0xa4448088bf120e 0x20ec1b28293052a 0x1c6432b895b11f6) (w 0x2d4c1ce8921062e 0xf22049c25902fa 0x2ae07b84db084e 0x8ec0fb810b06ad)) (q (w 0xf6438483110966 0x28b421280ab1256 0x24c1538d530832 0x27ec6b889371246) (w 0x260c1ba815501ee 0x20ec1b28901117e 0x1c6432b895b11f6 0x2d4c1ce8921062e))))) (q (q (q (q (w 0x964498802902fa 0x6343414093801e 0x5f401d8b530126 0xa400780831276) (w 0x18dc151403b9262 0x1bec1b983770712 0x75a041c38f02d2 0xe2c09240938e32)) (q (w 0x22e404183730816 0x8b44aa8e2102d2 0xe3c1ce83470186 0x73c08280931242) (w 0x35448b89270542 0x24ec32b817d0076 0xee00780291262 0x52a049c165126d))) (q (q (w 0x1184050826500aa 0x8ec0f084310622 0x229c4528a990216 0x183429780e90366) (w 0x1064516842502f6 0x145202ac9230f7a 0x2047388cc5079a 0x7c449585310366)) (q (w 0x10940bd86db0a5e 0x186449380130832 0x24ac7388cc48143 0x34e42d384d50b8e) (w 0x6cc54c86c70c76 0x2b9c28d852f0a62 0xe52055c587083e 0x1e14061c7af102e)))) (q (q (q (w 0xfbc08b80150f16 0x21241878e7108ce 0x208c4c188a712ba 0xf404040158222) (w 0x107c26a84d31a72 0x2ac22883d481ab 0x91400a892b0816 0x15430c80a1048e)) (q (w 0x8840098ae7124e 0x20a44b9888d083e 0x4444118983114a 0x3c01480930ac2) (w 0x245c498891f0076 0x1e3200ac91f003a 0x5408683810656 0x149a00ac03b001e))) (q (q (w 0x2b9c02c843f01aa 0x32b200ec40b0c32 0x2f84586403b85f2 0x5448f82210392) (w 0x149a02ac9310052 0x6a40d380bf0dd6 0x255419c80eb0346 0xa241438a99067e)) (q (w 0x3c1ac805b0c32 0x28fc35d851a80b3 0x13c14381490502 0x2b9c1a286ed13a6) (w 0x24e095893706b2 0x10c4127818108c1 0x6cc54c808103c2 0x10940bd852f12c6))))))) (q (q (q (q (q (q (w 0xf42050c419145a 0x11841c340ab94ca 0x4ba06ac52312da 0x25b403d896308a2) (w 0x3a6573851101aa 0x34e2081c3ef1515 0x2d4c1be80e90a22 0xa400789370256)) (q (w 0xfe43fa87e481d3 0x7a424388811116 0x27e412b80c108ce 0x54402c8149097a) (w 0xc0454c8a3f035e 0x1541ac81c90156 0x186402d8707062e 0x540148931001e))) (q (q (w 0x42c6a88564821b 0x10ec29884bd13f2 0x8c28780b10292 0x1f403f849303ca) (w 0x1a4c1e8833f12aa 0x186402d870706b2 0xa1c08e89548047 0x186402d835900b2)) (q (w 0x104c2044059801e 0x14042954111881e 0x44422a86bd0a1e 0x16412b80071996) (w 0x43401183011532 0x248400a81c90902 0x4ac5a9837d0142 0xa402a832b15ce)))) (q (q (q (w 0x3c49b861900b6 0x34e401e81e4800f 0x3fc3418511034a 0x16c0038927140a) (w 0x1541ac80150052 0x1e095800f126e 0xf60d781a70291 0xb7c27587cd0501)) (q (w 0x7941c6814902a6 0x4364b18359007a 0x119422884210229 0x81413e8057013a) (w 0x43402789d3068a 0xdf405083591262 0x3c1958ae716a6 0x27600a80290902))) (q (q (w 0xd7457486450169 0x222c44387f512e6 0x304563886b03d2 0x9c413b8092816b) (w 0x2a64049c1af007a 0x3c49b8359013a 0x149a04ec9230256 0x694275840b09a6)) (q (w 0x4b408f892a821b 0x456085820512aa 0x4541a282790501 0x54c0a781e500fa) (w 0xce421c411586b2 0x2742092cae7044e 0x49404a83450062 0x10740a480970866))))) (q (q (q (q (w 0x135425484ad0102 0x146c293849308a2 0x43408a84eb0816 0x2841ac80151262) (w 0xcac5738b5306fa 0xc62408029001e 0x1194233815f0249 0xa4498820500ae)) (q (w 0x6c4557803080af 0x146c293804f0926 0x2541a286ed13a6 0x24c405a809d00ae) (w 0x24841ac80150392 0x4ac5a9837d0142 0x1541958ae7126e 0x1c4918029001e))) (q (q (w 0x2a641ac80928063 0x68c05f4057926e 0x255419c80eb023a 0x2abc0d8409386b2) (w 0x2541a286ed0a4e 0x2d4c1ac8ae70126 0x13c0f14093801e 0xc0454c80570126)) (q (w 0x249c07f8d7101d2 0x24dc09580070062 0x1e02a800f06b2 0x19cc4bd80cb02b9) (w 0x88c55c8a89075a 0x17c44a685a5041e 0xc5c32685871a9e 0x1fb442288c71076)))) (q (q (q (w 0x212c4328847117a 0xc617c81c90736 0xfe41d8875307cd 0xfc4604894708d6) (w 0x39c423380f909e6 0x22c401881790e12 0x2134446881912ce 0xc5c1cd8845108e)) (q (w 0x12045a9837d1242 0xbe4498864d0392 0xe6c2f882b08063 0xd144b182050176) (w 0x25b44e981e50742 0x6947458c8f0e92 0x2d4c6b88683077e 0xc44938a0501fe))) (q (q (w 0xd6400a81c900b6 0x24c43268055001e 0xc600382f90052 0xbe4018871b1245) (w 0xa40e48931000e 0x1e007808d002a 0x2b1c52e82e70735 0x1eba018c3590392)) (q (w 0xbdc14981590fb2 0xd943f9815705d6 0x15e38c8a6f062e 0x16c1ac80ab0045) (w 0x522011c9370c32 0x13841bc81ab1a76 0x16401e81a509de 0xd6401183011532)))))) (q (q (q (q (q (w 0x24dc30c896f0062 0x248418f838f00b6 0x20ec48387f500ae 0x24c432b874111f6) (w 0x72400780071276 0x8e02a80150052 0x5ec14f81f108b9 0x2d4a02cc38f084a)) (q (w 0x24dc1ac80590046 0x1fd402b892100b6 0x1d0447d883b120e 0x1c49d89310cae) (w 0x5401481c9001e 0x2dc0a4402380aa 0x1f403f837903ca 0xf44055895509de))) (q (q (w 0x16c1ac86930512 0x16618f89370c32 0x4444fc83a109e5 0x16454c86c3034a) (w 0x24dc30c805b06b2 0x173c175851280fb 0x35a407c8a430736 0x5e43848e7108ce)) (q (w 0x24841c7802300fa 0x724240803100ae 0x186402d83df00aa 0x23ec446883b126e) (w 0x221448387f512de 0x1d0448288b11202 0x3c49d8657002a 0x8e0148931000e)))) (q (q (q (w 0x2c252853f0605 0x2cfc646852d00b2 0x2a640e18c93071e 0x35c41c281e50972) (w 0x3fc5a98683034a 0x18640118927140a 0x1c00a8029126e 0x3c02d805506b2)) (q (w 0x7244f5893a8047 0x24c43268007002a 0x8e01182f90052 0x1d04483896f1375) (w 0x8c48b893b0cae 0x8e00380151262 0x14e41c583890cfd 0x24842988205071e))) (q (q (w 0x283420c8a2d084a 0xe9c57480570ace 0x23ec41d81c90996 0x240445f89070fea) (w 0x195c3a089051162 0x169c1f285ac8063 0x3ec25e82051ad2 0xe3c18f813f068a)) (q (w 0x3fc5a98d71070a 0x24dc1ac8031124e 0x1d0448088bf1246 0x245a018c93b0cae) (w 0x241c4b780311376 0xc649d86570e82 0x248c49d84471605 0x193417c86a30796))))) (q (q (q (q (w 0x24c400380230062 0x15400a8029001e 0x1bdc0c58638800f 0x125428184ba801f) (w 0x400340158832 0x8e08b8824800f 0x1a014c0a901cd 0xe3c30d40318b42)) (q (w 0x1560038491063e 0xf0c21285030cd9 0x8bc18585bd0966 0x1c20c849101c6) (w 0x13430784d680af 0x1c20c8491088a 0xf0c20a861a80b3 0x15c2de855f07b2))) (q (q (w 0x1c24880e3045e 0x1bec292841480af 0x4141a289cb08ee 0x1b8c1ec407d800e) (w 0x12cc3a0861b0c76 0x10944c7804d082a 0x384421b8847088a 0x1c15084190922)) (q (w 0x1644e689368127 0x1543ed83d91092 0xd040608385026e 0x248c02381c1068a) (w 0x106403e809301e6 0xa8402b891d0922 0x2bc202ac0070002 0x248c0238055040a)))) (q (q (q (w 0x70404980f300a6 0xd7c02e82f100fa 0x10641508057123a 0x4a42488001123e) (w 0x11dc0e34053800e 0x12cc30d86fb07b2 0x1114212804d082a 0x15600384190922)) (q (w 0xd12029c0531275 0xd6411784e313a2 0x3fc24880e3154e 0x1dec0054057800e) (w 0x1be4191832107b2 0x109402a82d90966 0x1c20c8491088a 0x1c07f868080ab))) (q (q (w 0x1f61d7891c80b3 0x245c02b800100aa 0x14e49d8053123e 0x1b8c2738a951019) (w 0x1560038445077a 0x1a049c617000d 0xee40034095877a 0x2761178006812f)) (q (w 0x1a050c663000d 0x165400340a98c2a 0x2d62cb80068157 0x1a05bc0310c09) (w 0x16fc00340bb8b82 0x39e2dd80068197 0x1a074c5b9000d 0x16d400340eb878a)))))))) (q (q (q (q (q (q (q (w 0x3e62db800681e7 0x1a07dc3c3000d 0xc41da410d8cd2 0x45630980068223) (w 0x1a08bc22b000d 0x8a4003411d8466 0x4b62d98006824b 0x1a097c5bd000d)) (q (w 0x27dc00341378cc2 0x5465538006827f 0x1a0a9c8e7000d 0x2f5c0034155971e) (w 0x57670f800682af 0x1a0b0cd8d000d 0x36e400341659526 0x5ee0188e3282f3))) (q (q (w 0x1a0becaa9000d 0xeec00341819c9a 0x1be03780068317 0x1a0cbcb93000d) (w 0xd400341a19b6e 0x68e4e58006806b 0x1a0d3c87d000d 0x86400341a98a7a)) (q (w 0x6ce17780068363 0x1a0dac1eb000d 0x41c00341b99852 0x6e00d8006820f) (w 0x1a0e0c445000d 0x157c00341c78bb6 0x74e28c8006839b 0x1a0eac59b000d)))) (q (q (q (w 0x96c00341d78ae6 0x7862ee800683b7 0x1a0f1c491000d 0x17ac00341e58616) (w 0x38e071800683cf 0x1a0f5c59f000d 0x1a2c00341ed8486 0x7d61f6800683e3)) (q (w 0x1a036c06d000d 0xff400341f7952a 0x8061fb800683ff 0x1a101c685000d) (w 0xfcc003420986f6 0x8462718006841f 0x1a10bc2d7000d 0x1bfc003421985da))) (q (q (w 0x7e00f80068437 0x1a110c739000d 0x1cec0034223885a 0x8a61188006844f) (w 0x1a115c733000d 0xc54003422d8dc6 0x8c61968006845f 0x1a119c393000d)) (q (w 0x34fc00342378c7e 0x90e19e8006847f 0x1a12dc80d000d 0x62400342638896) (w 0x9ae36780068313 0x1a137c7fb000d 0x204c0034145828a 0x9de42e800684e3))))) (q (q (q (q (w 0x1a13cc86d000d 0x217c00340d381a6 0x9f6420800684f7 0x1a140c497000d) (w 0xc400c40f181e2 0xc602e80068033 0x1a02ec127000d 0x82c00341278326)) (q (w 0x13602680068327 0x1a01fc03f000d 0x344003420b855e 0x5360a6800681a3) (w 0x1a141cc1b000d 0x33bc003413b8276 0x3ac08e812e800f 0x47613b800a81d7))) (q (q (w 0x19b211bc735046d 0x794097862d01f6 0x5213bc0e303c6 0x14a143c50308ae) (w 0x2a449b42898956 0xa2639b82888517 0x4ea041c3270105 0x14440ab428f883e)) (q (w 0x472116c22d0527 0x4dc0be847508fa 0x54404e81e50036 0x6e37281e301c6) (w 0x186c495884f0245 0x11c49b82f50542 0x6c491828f123a 0x10640f1891f045a)))) (q (q (q (w 0x24ec37289170002 0x55c0eb401b8512 0x38c0a884751c42 0x12ac00d411d83c6) (w 0x134107841c8037 0x186a107c1e30382 0x62c00541438286 0x8b623a8303046e)) (q (w 0xf62144c0fb0a59 0x34c0a8860d0286 0x50e0f184b30036 0x153c27382650a71) (w 0x83c23a8237045a 0x70425984bb0286 0x106400d81e3084a 0x494063420f871e))) (q (q (w 0x38c0a8814304ee 0x31e1c7841903c6 0x86c20e80f90c71 0x3b45b3849909aa) (w 0x186c201849f0652 0x10541ec84db08e6 0x70402684b30976 0x106400d81e3084a)) (q (w 0x3e65da891c809b 0xc3c000820f018e 0x8d2063c0530656 0x73402a81f30056) (w 0x70402684bb01a6 0x106400d81e3084a 0xcac06389210396 0xae000893b00a6)))))) (q (q (q (q (q (w 0x52026c2130479 0x79a029c08903a6 0x2b0c4904055849e 0x31e350813a8113) (w 0x78c07181d7093d 0x78c09b833481a7 0x50e288802a8277 0xc9c28180d30c71)) (q (w 0x784117823f02fa 0x78c071811d03ca 0xac0ab84190dca 0xc3c000814301f2) (w 0x62c4e940d3923e 0x78c26d84730c36 0x47601586e50036 0x4741ec813b12d9))) (q (q (w 0x6c02c80570002 0x75200dc0d30056 0x78c0e983d70c0e 0x2740f2402b8a6e) (w 0x166193822e80af 0x15620c84cd00a9 0x12ca069c8550221 0x2b40a48d85095e)) (q (w 0x78c097843501ee 0x76c18f83848223 0x8042758111190e 0x2c1218227009e) (w 0xd641048211049a 0x38c04e80570036 0x153c00a82a28223 0x5a42a483770712)))) (q (q (q (w 0x47613e823308f6 0x78c21281c10975 0x7b414741438832 0x60c3a64149883e) (w 0x11f41ec854902ae 0x1b41a3800b0f1e 0x106400d81e3063e 0x22920a8c27d0dca)) (q (w 0x1ab20c1c1430476 0x21464482611c5a 0x60c49b41cb8802 0x20c442384bf0396) (w 0x6c493891f043a 0x75e5d1891c839b 0x211c0e6892b01a2 0x245c49d8001043a))) (q (q (w 0x247c00d8927002e 0x24dc5b9814281a3 0x87442388310396 0xc3c06889230996) (w 0x249c000891f0026 0x442068c93b0036 0x472088c41900aa 0x1bec00d80f7073a)) (q (w 0x47620c81e3071e 0xac49584bf0031 0x24ec08e882f0c76 0x245c088891d05e2) (w 0x6c49380170002 0x90c4e981d307be 0x3a544ff401981a2 0x70416689368287))))) (q (q (q (q (w 0xe8407441cb8bde 0x20bc423863b16aa 0x132c0e5811d033a 0x248418f80191246) (w 0x44448e82f10286 0x400b891701a2 0x6c49381e31276 0x78421981b28033)) (q (w 0x2a068c01b03c6 0x14dc25b814d00b2 0x13ca02cc1e30406 0x8141d08b0d136e) (w 0x3a60f181e502c2 0x3a4088c33702ad 0x247c49380591256 0xf52074c0190036))) (q (q (w 0x6437281e3050e 0x3a407c41438002 0x10a2074c91f061e 0x1644958467097e) (w 0x249c074891f0032 0x22245b240598036 0xac0ea892b040a 0x6c49380e901be)) (q (w 0x100a015c91f00b2 0x24ac0bd81c708f2 0x16401581571b7e 0x1b9400d892701d2) (w 0xc3c00084190032 0x250a015c3df123e 0x25744c188490306 0xb1412440599046)))) (q (q (q (w 0x212c4c188651462 0x234c4a080b7108a 0x24dc001863b1006 0x814093820d03aa) (w 0x164586833101de 0x6449381e304b2 0x247c009801b0002 0xe015892107be)) (q (w 0xc48e81011599 0xe0158921123e 0xc00c811101a1 0x6c493803b01c6) (w 0xc0638937061e 0xf52001c019123e 0x2362015c37f0456 0x330a001c91f0006))) (q (q (w 0xcac00d825909da 0x11f40ab403b8006 0x74c12181430016 0xec20c86e503c6) (w 0x5c48b80f704fa 0xe0400d89270002 0x237202cc0030032 0x2d3c320868906a6)) (q (w 0x20ec432890b0d5e 0xe5c422884b1306 0x54426586031242 0x245c07b80591246) (w 0xec48e801705fa 0x249c1c08149126e 0xc00080190036 0x248c121800a8077))))))) (q (q (q (q (q (q (w 0x245c10481f9049a 0x55c00b82f908fa 0x78c0ae8057126e 0x64372801b124e) (w 0xec00180010832 0x8bc27e852a80b3 0x1064001824313a6 0xec00c81eb0002)) (q (w 0x2a0c49b40038036 0xc491828f0996 0x16448e81c905e2 0x249c00c80010076) (w 0x94416140038036 0x6620c81e3084a 0x109412882230829 0x135a00cc01903c6))) (q (q (w 0x6422c81b50432 0x6621281c104a2 0x107201dcd850965 0x11f41ec851f066a) (w 0x474005812d0f1e 0xe3c18f806d068e 0x3dc13e841903c6 0xc7c1ce811d03a6)) (q (w 0x2de286815680b3 0x7ec02e40c78e56 0x156c068c503002a 0x14e098813b00a6) (w 0x2482074c00307d5 0x247a02cc0591582 0x25bc0eb4045808a 0xb1c336890700ae)))) (q (q (q (w 0x105c20d80e9008a 0x6400d8927126e 0x3a649d80030002 0x247c11e821f0149) (w 0x24ec0008019126e 0x16448b40a58006 0x29417c893b0ca2 0x24dc00d8927002e)) (q (w 0x16600180010032 0x9c1ec84350075 0x154160812f0f4e 0x38c04e805706b2) (w 0x77405280f700b2 0x420c800303c6 0x6c4938017122e 0xb7c6de8920804f))) (q (q (w 0x7ec1298ac10c72 0x1bec00580bd0422 0x177c00a89d303fa 0x10640f181d30486) (w 0x11417c8651122e 0x249c00b893b004e 0xc00c89370036 0x3a420e8503082a)) (q (w 0x321c0cb40158002 0x6c0f180e3013a 0x400c807c8077 0x98a02ac93b0006) (w 0xd6401d83850676 0x245c00a805516a6 0x24dc49d8027008a 0x5c00180010032))))) (q (q (q (q (w 0x305200ac01b124e 0x103c097800d0066 0x62404b8453123a 0x245c0f181d3140e) (w 0xb1c483881105f2 0x9c49b8017008a 0x400c801b124e 0x3600a893b0006)) (q (w 0x245c18f803b03ad 0x114163890712de 0x249c0138937002e 0xc00080190036) (w 0x24ec044800d1276 0xc0008019126e 0x494099805c801b 0x1d340ea850301a2))) (q (q (w 0x1cc2868157083a 0x4c428e86e503a6 0x56001800d0002 0x5e001850d0019) (w 0x10740d980e300a5 0x78c00a801702ae 0x34000851d0036 0x116c04040038006)) (q (w 0x1d32006ca071696 0x107200ac6e5016e 0x7dc12d40178156 0x2542738a570342) (w 0x34c1834019822a 0x136463d401b876e 0x9e23982790816 0x25b4037805f02a5)))) (q (q (q (w 0x1b9423982790816 0x5f405d4033812a 0x13ec144403b84de 0x1162058e0b0932) (w 0x14e001867b18ed 0x35a02ac1250435 0x102c26f84b10de2 0x2d6c5b54057835a)) (q (w 0x6b420584df085e 0x1c5c08c8b5080b3 0x2c2464f888f0e2a 0xf3c328869100d6) (w 0x17600184c108ce 0x153202fc4670851 0x162035c0030836 0x41405940598092))) (q (q (w 0x8140204073863e 0x45404a8bd90176 0x5c073404187be 0x1474372806b02ae) (w 0x25404980ba802f 0x1de237807680d7 0x145c20e841502a5 0x1f6000840b08e6)) (q (w 0x25408a81f70211 0x2a417d803a8103 0x226045809d042e 0x81c10a80291a69) (w 0x21245788b290fb6 0x22d41788e11008e 0x2044918089123a 0x22c0e784810656)))))) (q (q (q (q (q (w 0x158449d80630006 0x191c32d80408053 0x1d0452589450c76 0x21344c7880b1162) (w 0x24ec70888471092 0x23448e803112da 0x7dc3f082791256 0x22c351811501e2)) (q (w 0x10604a8029039e 0x22c04e829300d5 0x5dc745892080c7 0xc045891d06be) (w 0x257c32089f080d7 0x1f8409c81e90226 0xc4637806b0182 0x43c4a28063123a))) (q (q (w 0xb1c4a3892b1276 0x1f6c43288b1004e 0x2124425884d131e 0x24dc17c8e57108e) (w 0x73c04580010082 0x8e2013c0030052 0x384459488491016 0xc02382f1039e)) (q (w 0x9c491808d123a 0x45c0f88436804f 0xcc13c87e1016a 0x22c00089231256) (w 0x245c01384c709a2 0xd5409a40278bda 0xa60c983b3126e 0x142c01d4033804e)))) (q (q (q (w 0x247404e828b042e 0x365401389370116 0x9c1ed80491256 0xc01989230002) (w 0x122442283968083 0xf6c024892b079e 0x10417c8001004e 0xce00180331246)) (q (w 0x245a020c1b90931 0xa449140338066 0x142c03e892b0992 0xa601382a10066) (w 0x245a019c355073d 0x17b401380750052 0x2a014c129004f 0xb7417d828300aa))) (q (q (w 0x102c23984db0316 0xc013801907b6 0x87c23780e4808f 0x22340ef8b0d12e2) (w 0x262c3e58845108e 0x30fc0098b3d018a 0x25c202ac3b70052 0x22344168b0d00ee)) (q (w 0xf3c02a88fb120e 0x4c14580471256 0x6448f891d1246 0xa400089370902) (w 0x1eba00cc0270006 0x89441787770132 0xa043c9803b09e2 0x324102820d011e))))) (q (q (q (q (w 0x20cc4b8832f01b6 0xa2c187813d12ba 0x640e4891f123a 0x442964019926e) (w 0x1264205804701f6 0x248c262892b1b22 0x247414581ff07b6 0x6425e891f0002)) (q (w 0x9c39b8481126e 0x136c02240118006 0x4240892b1b22 0x3a4c0084019804e) (w 0x295c0b8891e8023 0x4601380110182 0xee32882f91605 0x7fc49185f7088e))) (q (q (w 0xc0138011123a 0x4648f8011009a 0x9ea021c04312e1 0x84400f835913a2) (w 0x1160018027126e 0x274c027818f0451 0x2741318345070a 0x3fc48e89fb16a6)) (q (w 0x2f4c0394047804e 0xc412081771242 0xc39b804705e2 0xbfc262894480ab) (w 0xf6c491831b0032 0x196c15981a1030a 0x9a449b863b0c8e 0x202c45882c70e82)))) (q (q (q (w 0x21344c187ed131e 0x72442288471092 0x1c1c1208055033a 0x3fc023803105e2) (w 0x9c00187370022 0x1ec18280d48023 0x146c287840b0ab2 0xa2c1c1836b053a)) (q (w 0x11440fa8639010e 0x38c44b685230156 0x4ac3f380a10a22 0x1b940008481126e) (w 0x38ba00cc0111276 0x22c407a40638022 0x24740ff819d109a 0x6417c80010902))) (q (q (w 0x9c00180630392 0x84c03c884880d7 0x64031806b07f6 0x24ea00cc003123e) (w 0xd640a240118022 0x274c3a5810680d7 0x27ec661821104f6 0x6407f832b123a)) (q (w 0x1ce01480270022 0x7240398031121d 0x6407f80630022 0x317a008c0270006) (w 0x1394140821b02fa 0x6601380110a16 0x1aa031c0110245 0x9c07f801109ca))))))))) (q (q (q (q (q (q (q (w 0x1fc0b98dbc80d7 0x1ce635825505be 0x2bc0ec82751c35 0x640bc817d08a2) (w 0x46ef84e50516 0x44285893704de 0xbc40de4019804e 0x248c00c891d116a)) (q (w 0x4448f89370326 0xe2c0b940198006 0x107400588b702c6 0xecc28b818b02ea) (w 0x9c000801109ca 0x141c0d78dbc80eb 0x2e463582730356 0x139412587b30302))) (q (q (w 0x440ff83db0092 0x9c37c86f50002 0x6dc1b740778006 0x13c4f581750c66) (w 0x38841d981810172 0x139411f807500ee 0x194417c86a30a16 0x1245618921071e)) (q (w 0x187c48e81ff07b6 0x4448f893b0032 0x1d600180270002 0x257406d808f16f5) (w 0xecc0cf804313d6 0x17dc3ef8075014e 0x194448e81ff1246 0x247c00882f90c3e)))) (q (q (q (w 0xc013893b0032 0x9040ef84828033 0x24ac1e7801312e2 0x248c00083db0092) (w 0xc00889370326 0x8fc285821a80eb 0x3f407682830516 0x1de01389370022)) (q (w 0x24740608075123d 0x248c00c8077116a 0xc00889370326 0x640608a570086) (w 0x66013891f1276 0x2c1708385068d 0x145c0c5841d13a6 0x403884e50766))) (q (q (w 0x3fc03580110a16 0xc03180190346 0x68c0c08043804e 0x64285893704de) (w 0x129a03ac01100c6 0x14c4085889318ea 0x4cc1b6850f07a6 0x9043838031070a)) (q (w 0x24ac1e78ddf008e 0x64c49183db0092 0xc9422883b30012 0xc8c02086e90072) (w 0x1c4272807508ee 0x6407f850b04de 0x449b801100c6 0xb42004c0270006))))) (q (q (q (q (w 0xd1c07986c71a0e 0x1ba422883250012 0x11dc02084990072 0x24dc13780750646) (w 0x1c403584e51bbe 0x6407f850b0002 0x26013801100c6 0x10c33680730015)) (q (w 0x142c27285170316 0xc7c02a86a30022 0x11c004870f1242 0x640d1806b1276) (w 0xe6013800300c6 0x110c21d8051080d 0x388424780eb0332 0xc4035801109ca))) (q (q (w 0x243518019008e 0xf7437a80631276 0x106001802708e6 0x1c406582e102f9) (w 0x2484008850b0002 0x1ac02380090e1e 0x1bd403180190346 0x10e00180390082)) (q (w 0x10402180730171 0x4428581a30072 0x248418f80550d46 0x24ec02380090e1e) (w 0xc031801900d6 0xe7c60f88568023 0x1d04483896f1022 0x1f7c02a8011014e)))) (q (q (q (w 0xbc412080090ca2 0x24ec00c80470062 0x249c004c00300c6 0x2a64010826a8023) (w 0x660138251019e 0x494017814d0105 0x2ac049816501ce 0x1c1c001402f8816)) (q (w 0xe622180028063 0x46a020c0df0021 0x17dc00140438052 0x1261e78002808f) (w 0xa028c2410005 0x17e4001405587b6 0x1ae2e8800280c7 0x9a038c5d50005))) (q (q (w 0x52c0134073829e 0x1de242801080eb 0x4203cc48b0021 0x1234008407b890e) (w 0x1fe070801080fb 0x42040c0cd0021 0xa4025408781ba 0x16e02d80268097)) (q (w 0xf1a044c4c10021 0x13c013408b8012 0x2362658010809f 0x9a047c4bf0021) (w 0x174c0014095823e 0x2a633d8002814b 0xa057c2450005 0x50401340b3848e)))))) (q (q (q (q (q (w 0x2de0908026816b 0xa05cc4670021 0xe8c00840bb8b1e 0x31643f8002817b) (w 0x9a064c9fb004d 0x4fc01340cd93f2 0x34e579800281a3 0x9a06ac58d0005)) (q (w 0x261400140d791ea 0x376629801081b7 0x9a06fcccd0005 0x2e5c00840e1834a) (w 0x4444a800281c7 0x3a66d8800281cb 0x9a075ccbd0021 0x321c01340ed958e))) (q (q (w 0x3ce706800281e3 0x3d600188770021 0x9a07dc8990005 0xdc00840fd96a6) (w 0xa43ea8010806f 0x4060d3802681ff 0x242082c1f90021 0x331400840918052)) (q (w 0x4261988010820f 0x42085c27f0005 0x10a4008410f8802 0x44e27780028223) (w 0xa08bcab70005 0x1a4c013411984ae 0x1b603680268237 0x4208ec3610005)))) (q (q (q (w 0x1874001411f9d32 0x48e26f80268243 0xa093c1770005 0x8440134129984e) (w 0x4ce1898026825b 0x7e013801f0005 0xa077c0ef0021 0x8c401341358fbe)) (q (w 0x4ee3fb80028273 0xa09fc4710021 0xaa400141418696 0x51641b80028287) (w 0x9a014c02915c9 0x2c4013414984be 0x52e6df80108163 0x420a6ccad0021))) (q (q (w 0x874008414f88d6 0x54e133801082a3 0xa0b0c1dd004d 0x245b5416389ba) (w 0x96012800282e3 0x82a07bc0f7004d 0x51c01341738012 0x160028026828f)) (q (w 0x9a0bac64f004d 0x13cc008415b82b6 0x5e6004819682ef 0x9a0bdc3e1004d) (w 0x120c00140cf819e 0xe081800282fb 0x9a051c0a3004d 0x2b4013403d807a))))) (q (q (q (q (w 0x260048d7a815b 0x9a006c00d004d 0x164013405780ae 0x16602e8010804f) (w 0x19a008c05f0021 0x57202ec1ad028e 0x17e096801f0506 0x544142883101ad)) (q (w 0x12d405a80b71532 0xfc20e847909aa 0x247c18780130352 0x126c066805b0816) (w 0x2bc1a740678002 0x2146c087b70f0a 0x211c41888ad1912 0xdc187801302a2))) (q (q (w 0x247c046810f00fe 0x61c05f40b59246 0x1d409e8083064e 0x25423d895d1242) (w 0x81411f8b0d04ba 0x16c205891f00ce 0x2d4000849b019a 0x2a6411f811a80cf)) (q (w 0x33403980e1012a 0x1ce05a849b00b6 0x9c414280ad01ad 0x2b40514075824a) (w 0x16c03a83011532 0x47a03ac49b019a 0x544418807502da 0x19c48f830f0026)))) (q (q (q (w 0xa2c49b80b500e6 0x1c5432d898a80cf 0x2404676873d0e82 0x376c4b8884712ba) (w 0x80c52a4073923e 0x24840b583790dee 0x44c08c8a3105be 0xb9c1cb40758476)) (q (w 0x6a420e8075050a 0x105402d891f0026 0x5da01fc001007e 0x25744cf89010036) (w 0xfc1028b0d1056 0xf7c0a888471062 0x247c039804100fe 0x1c54343401b9256))) (q (q (w 0x2bc46e88eb00e2 0x360401187bf0176 0x223c45680850946 0x11240a888471192) (w 0xc3c00989230092 0x2e448f807300fe 0x30a01fc001011e 0x1e143c58c89010a)) (q (w 0x6c0a881e9108e 0x204033892b007e 0xa2c03980c100fe 0x24ec7098937123e) (w 0x107426a81628037 0xfe000840b082a 0x391c41681530f35 0x211c4838e2d1912))))))) (q (q (q (q (q (q (w 0x247c1878151058e 0x107200dc01b1276 0x6b427f83eb085e 0x58449b8ddf0246) (w 0x189c00140678002 0xe000838b0712 0x19c495802901e9 0x223c49b80191246)) (q (w 0x247c0a88847010a 0x6dc01340298002 0x38c04483991256 0x211c0148041023e) (w 0x377c49d891f02a2 0x24dc00c892300aa 0xc3c07c801b0002 0x211c4a04019923e))) (q (q (w 0x247c49d801902a2 0xffc13a80b08033 0x16c55186c7047e 0x5cc228828102ca) (w 0x2843a683d5031a 0xa2c09586e5126e 0x1f443d7401b8002 0x23c41ca819b01fe)) (q (w 0x5fc491808d0222 0x24ac3d08849003a 0x7241c1882b12ba 0x6c020811f0296) (w 0x1d34016891f061e 0x4ac37289370142 0xc3c07c80010032 0x1d14017401b923e)))) (q (q (q (w 0x76000837f07aa 0xd8c220872306b5 0x2640cd856906ce 0x1e143e788170086) (w 0x42407780af0166 0x77c4588a3106a2 0x211c42689831076 0xc3c0098941108a)) (q (w 0xaa013c01b123e 0x126c0138921003a 0x534026891d0032 0x6c48f830f05f2) (w 0x5dc4db8b0c803b 0x59407383a1040a 0xac1ea87450156 0xc3c17c814d0032))) (q (q (w 0x247c026891d0126 0x9e00e892b0036 0x2bc059844d0045 0x22c4518835101de) (w 0x211c426898303be 0x9c4908941108a 0x4c00e892b011e 0x7600d891f061e)) (q (w 0x1de406e80af01d5 0x208c4158983133e 0x1e6c3e981530086 0x6fc0e888170f76) (w 0xf5401b8a830c46 0xbe40a680190936 0x11c09a808d061e 0x247c00d801d1246))))) (q (q (q (q (w 0x1e6c0728152804f 0x2a0c3ce81d10a66 0x2e40248449006e 0xc3c00980271256) (w 0x4d4046844705f2 0x6c00e8923008e 0x57c37d4013923e 0x1e419384650172)) (q (w 0x59407383a1047e 0x24c38f874b0156 0x13448e80150dca 0x20ac4cf80410036) (w 0x4c098802b023e 0x6e000891f0032 0x4c401580890021 0x248c48f80190026))) (q (q (w 0x7ba008c0010036 0x444958123035a 0xac020801b00aa 0x640098131123e) (w 0xe0c29040118002 0x4c09880150022 0x2e8a008c0010032 0x3f448e8013828a)) (q (w 0x247200ac011073a 0x49c00cc011008a 0x36449d80151242 0x56000801101ee) (w 0x23c32986a500d1 0x1f4403080430572 0x2b4311879b0322 0x38243a880f301be)))) (q (q (q (w 0x21241c4828d0546 0x231c09d88191162 0x202c1b983771306 0x5a44038809101e) (w 0x68c03180fb014e 0x9f41a3891d040a 0xc7c1c7839d01fa 0x400a82f901ee)) (q (w 0x21945a7401b8022 0x27fc4918903008e 0x274c49d82030ca2 0x3f413d83810dee) (w 0x3dc48e80c9025a 0x6c490801505f2 0x6c49081270022 0x44c0b781668037))) (q (q (w 0x9bc068805b0386 0x3b4141803502f2 0x4b404e828b003e 0x24dc48e80c90032) (w 0x44000838f063e 0x760a0801a8033 0x7449d812b0441 0x400889370032)) (q (w 0x9e1c280fc803f 0x2484062891d00be 0x24dc00d81c9003e 0xcc49d401f8022) (w 0x6c0e480c90202 0xa6008801f05f2 0x12c3d58c6701b5 0xd1c060818500ca)))))) (q (q (q (q (q (w 0x300c136813f040a 0x1fb440588b101d2 0x211c424884d06fa 0x14400e819d1276) (w 0x72418f802900c6 0x4400f82f90036 0x12f4060807c803b 0x27c0ba827b0742)) (q (w 0xc2401f8321025e 0x4343a38119000e 0xe140d882d3026e 0x24c068813912ce) (w 0x211c096809d01fa 0xe6c48e80c91246 0x7449080c5020a 0xbe4351801b0392))) (q (q (w 0xad2003c011003e 0x202414680611032 0x5a413483770322 0x9f41a3800b040a) (w 0xc7c1c7839d00da 0x44178816101ee 0x2482005c0070002 0x64013401b8286)) (q (w 0x5449b802d123a 0x24da00cc0070022 0x5c200ec0070042 0x340a4809705aa) (w 0x33c00e86c50926 0xb46ef811508b2 0x360008007126e 0x377c49b812300b9)))) (q (q (q (w 0x5f200ec001000e 0x124028803112ce 0x19c415682ce803f 0x14c42bd852f0e7e) (w 0x128c08380230f16 0x21cc60f8269004a 0x233c4658811131e 0x161403588d11192)) (q (w 0xbc401881550196 0x12404480b900a2 0x1c544af40218002 0x20444c78c1f0e7e) (w 0x35403588d11192 0xc431d826f09e2 0x144178802d1276 0xc2874025800e))) (q (q (w 0x29408e85310ce2 0x2234463854b020e 0x81413488071306 0xe8405e80250042) (w 0x53c03d8077010e 0x2e40448049003e 0xc41c7801d1256 0x24dc016893b1bbe)) (q (w 0x45c491805105e2 0x6c0038001001a 0x5400c800d022e 0x1c49b802d1276) (w 0x2a40ca80908007 0x2ad45718375160a 0x24ec38c80470ca2 0xe044908923061a))))) (q (q (q (q (w 0x3f4131815b04f6 0xbe448e80c9025a 0x4400380f70006 0x2c0938920801b) (w 0xc006806300a2 0x19b420d81708017 0x1a8c04981890362 0x324080800b0006)) (q (w 0x4b418f80f10506 0x1e2006c011123a 0x12c4232807b07c6 0x24ac09181ad0816) (w 0x248c02380590076 0x2404442800d00aa 0x98c49d80c1058e 0x2c00180310202))) (q (q (w 0x1c00080c9123a 0xb54099400d8022 0x6c4169830902ae 0x4b404980d10272) (w 0x4400080070262 0xfc274838c802b 0x1b9404d817b00ae 0x5402a81310a3a)) (q (w 0x3f4005800d070a 0x400186a3123a 0xe3200cc011000e 0x15bc29384e9007a) (w 0x13c00286ed001e 0x1bc004808b04f6 0x27409680c90e3e 0x54098851d0dca)))) (q (q (q (w 0x3f4005800d070a 0x6400186a3123a 0x1d2c00880070002 0x247407e800d070a) (w 0x31a002c0110016 0x400880070262 0x3600980048013 0x1e8c0ac829106c5)) (q (w 0x6ec3d587a90f0a 0x20f400580c5038a 0x81c10a81291062 0x248418b80030242) (w 0x14006893b0012 0x4c42058016801f 0x12c1ef8039040a 0x18c17c80d3001e))) (q (q (w 0x71418b8121042a 0x24ec0048921018a 0x1412c800b001a 0x1c00080030d46) (w 0x42c02980228003 0x449580890092 0x854103800f0096 0xc5c06981c50242)) (q (w 0x24ec0048921018a 0x140318051001a 0x182f90016 0x0) (w 0x0 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h3 h22 h28 h30 h31 h32 h33 h58 h60 h64 h91 h110 h122 h124
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488221 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z854 65),Z1861,Z2663⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3707,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1017,Z2117,Z2821⟩,⟨⟨Z483,Z3876,Z483,Z483⟩,Z1215,(R u110 (R u101 Z2311 101) 110),(R u57 Z3011 57)⟩,⟨(R (R Z676 u30 30) u46 46),Z1545,(R u110 Z2477 110),Z3317⟩⟩,⟨⟨⟨Z61,Z3539,Z61,Z61⟩,(R u22 Z882 22),(R u37 Z1906 37),(R Z2699 u124 124)⟩,⟨⟨(R u71 Z369 71),Z3753,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1070 u69 69) u86 86),Z2193,(R Z2858 u103 103)⟩,⟨⟨Z526,(R (R Z4062 u60 60) u124 124),Z526,Z526⟩,(R u121 Z1270 121),(R u110 Z2371 110),(R u57 Z3123 57)⟩,⟨(R Z728 u31 31),Z1712,Z2541,Z3337⟩⟩,⟨⟨⟨Z158,Z3596,Z158,Z158⟩,(R u27 Z926 27),Z2025,(R u22 Z2757 22)⟩,⟨⟨Z440,Z3780,Z440,Z440⟩,Z1129,Z2225,Z2900⟩,⟨Z578,(R Z1336 u122 122),Z2401,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨(R u32 Z770 32),Z1754,(R Z2593 u122 122),Z3393⟩⟩,⟨⟨⟨Z247,Z3653,Z247,Z247⟩,Z980,(R Z2059 u103 103),Z2784⟩,⟨⟨Z460,Z3827,Z460,Z460⟩,(R u71 Z1174 71),Z2258,(R u57 Z2927 57)⟩,⟨Z618,Z1447,Z2442,Z3246⟩,⟨Z802,Z1819,Z2640,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,Z866,Z1867,Z2676⟩,⟨⟨(R u7 Z339 7),Z3713,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1021,(R Z2141 u58 58),(R Z2832 u39 39)⟩,⟨⟨Z487,Z3880,Z487,Z487⟩,(R (R Z1232 u86 86) u96 96),(R u101 Z2320 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨(R u110 Z682 110),Z1594,(R u57 Z2493 57),Z3321⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,Z894,(R u37 Z1912 37),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z389 1),Z3757,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u22 Z1080 22),Z2197,(R Z2881 u64 64)⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,(R Z1282 u91 91),(R u110 Z2375 110),(R u121 Z3137 121)⟩,⟨(R u71 Z740 71),Z1727,Z2564,Z3351⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3616,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z940 u3 3),Z2029,Z2764⟩,⟨⟨Z446,Z3786,Z446,Z446⟩,(R u7 Z1141 7),Z2232,Z2908⟩,⟨Z593,(R Z1340 u122 122),Z2409,(R u110 Z3200 110)⟩,⟨(R u32 Z774 32),(R Z1761 u97 97),Z2607,Z3413⟩⟩,⟨⟨⟨(R u22 Z264 22),Z3661,(R u22 Z264 22),(R u22 Z264 22)⟩,(R Z992 u28 28),(R u57 Z2070 57),Z2796⟩,⟨⟨Z467,Z3832,Z467,Z467⟩,(R u22 Z1183 22),Z2267,(R u121 Z2936 121)⟩,⟨Z631,(R (R Z1471 u30 30) u31 31),(R (R Z2459 u46 46) u64 64),Z3258⟩,⟨Z811,Z1837,Z2644,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3515,(R u1 Z37 1),(R u1 Z37 1)⟩,Z873,(R u37 Z1876 37),Z2683⟩,⟨⟨(R u7 Z343 7),Z3719,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u22 Z1025 22),(R u110 Z2154 110),Z2837⟩,⟨⟨(R u27 Z499 27),Z3884,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u57 Z1242 57),(R u110 Z2361 110),Z3105⟩,⟨Z699,(R (R Z1602 u91 91) u96 96),(R Z2511 u33 33),Z3325⟩⟩,⟨⟨⟨Z87,Z3574,Z87,Z87⟩,Z906,(R u101 Z1934 101),(R u101 Z2734 101)⟩,⟨⟨(R u65 Z415 65),Z3762,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u22 Z1089 22),Z2217,(R Z2885 u64 64)⟩,⟨⟨Z551,(R (R Z4155 u60 60) u124 124),Z551,Z551⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2382,(R u121 Z3144 121)⟩,⟨(R u71 Z749 71),Z1732,Z2573,Z3372⟩⟩,⟨⟨⟨Z182,Z3620,Z182,Z182⟩,Z956,(R Z2034 u39 39),(R u22 Z2768 22)⟩,⟨⟨Z452,Z3792,Z452,Z452⟩,(R u71 Z1158 71),Z2241,(R u57 Z2919 57)⟩,⟨Z597,(R (R (R u27 Z1364 27) u28 28) u31 31),Z2418,Z3225⟩,⟨(R u32 Z778 32),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2618,Z3425⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z3670,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,Z1002,(R Z2086 u33 33),Z2806⟩,⟨⟨Z473,Z3841,Z473,Z473⟩,(R u32 (R u22 Z1193 22) 32),Z2276,(R u121 Z2940 121)⟩,⟨Z644,Z1495,(R u110 Z2463 110),Z3262⟩,⟨Z833,Z1845,Z2648,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3528,(R u1 Z42 1),(R u1 Z42 1)⟩,Z878,(R u101 Z1892 101),Z2692⟩,⟨⟨(R u71 Z365 71),Z3726,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1049 u5 5),(R Z2167 u122 122),Z2847⟩,⟨⟨(R u27 Z512 27),Z3973,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u57 (R u27 Z1250 27) 57),(R u110 Z2367 110),(R u57 Z3112 57)⟩,⟨(R u7 Z714 7),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R u121 Z2525 121),Z3331⟩⟩,⟨⟨⟨Z154,Z3579,Z154,Z154⟩,(R Z915 u86 86),(R u110 (R u101 Z1940 101) 110),Z2748⟩,⟨⟨(R u65 Z427 65),Z3769,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u22 Z1099 22),Z2221,Z2889⟩,⟨⟨(R Z569 u28 28),Z4163,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1319,Z2388,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨Z759,Z1750,(R Z2588 u122 122),Z3385⟩⟩,⟨⟨⟨Z186,Z3645,Z186,Z186⟩,Z970,Z2054,(R u22 Z2772 22)⟩,⟨⟨Z456,Z3823,Z456,Z456⟩,(R u71 Z1167 71),Z2251,(R u57 Z2923 57)⟩,⟨Z605,Z1434,(R Z2430 u103 103),(R (R Z3236 u31 31) u64 64)⟩,⟨Z791,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2630,Z3433⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3689,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1010,(R u121 Z2102 121),Z2811⟩,⟨⟨Z479,Z3868,Z479,Z479⟩,(R u32 (R u22 Z1197 22) 32),(R Z2299 u46 46),(R u121 Z2944 121)⟩,⟨Z657,Z1499,(R u110 Z2472 110),Z3298⟩,⟨(R u65 Z847 65),Z1852,Z2654,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3505,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z859,Z1862,Z2666⟩,⟨⟨Z334,Z3708,Z334,Z334⟩,Z1018,Z2126,Z2824⟩,⟨⟨Z484,Z3877,Z484,Z484⟩,Z1227,(R u101 Z2313 101),(R u57 (R u27 Z3012 27) 57)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z1547 u86 86) u96 96),Z2486,Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u22 Z883 22),(R u37 Z1908 37),Z2700⟩,⟨⟨(R u71 Z370 71),Z3754,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1072 u69 69) u86 86),Z2194,Z2859⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z4111 u60 60) u124 124),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,(R u121 Z1271 121),(R u110 Z2372 110),(R u57 Z3124 57)⟩,⟨(R u71 Z733 71),Z1723,Z2554,Z3338⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,(R u27 Z928 27),Z2026,Z2758⟩,⟨⟨Z441,Z3782,Z441,Z441⟩,(R u7 Z1132 7),Z2227,Z2905⟩,⟨Z580,(R Z1337 u122 122),(R Z2404 u39 39),(R u110 Z3194 110)⟩,⟨Z771,Z1755,Z2594,Z3395⟩⟩,⟨⟨⟨Z258,Z3654,Z258,Z258⟩,Z983,(R Z2060 u103 103),Z2790⟩,⟨⟨Z461,Z3828,Z461,Z461⟩,(R u71 Z1175 71),Z2260,(R u57 Z2928 57)⟩,⟨(R Z621 u5 5),(R (R Z1468 u30 30) u31 31),(R (R Z2456 u46 46) u64 64),Z3247⟩,⟨(R Z807 u96 96),Z1829,Z2641,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3510,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z868,Z1868,Z2677⟩,⟨⟨(R u7 Z340 7),Z3715,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1022,(R (R Z2142 u46 46) u58 58),Z2833⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,(R (R Z1234 u86 86) u96 96),(R u110 Z2356 110),(R u121 Z3036 121)⟩,⟨(R u110 Z685 110),Z1595,(R u57 Z2497 57),Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,(R Z1931 u46 46),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z392 1),Z3758,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u22 Z1082 22),Z2201,Z2882⟩,⟨⟨Z547,(R (R Z4144 u60 60) u124 124),Z547,Z547⟩,Z1288,(R u110 Z2377 110),(R u121 Z3138 121)⟩,⟨(R u71 Z742 71),Z1728,(R Z2565 u58 58),Z3352⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3617,(R Z163 u3 3),(R Z163 u3 3)⟩,Z944,Z2030,Z2765⟩,⟨⟨Z447,Z3787,Z447,Z447⟩,(R u7 Z1145 7),Z2234,Z2909⟩,⟨Z594,(R u27 Z1355 27),Z2411,(R u110 Z3204 110)⟩,⟨(R u32 Z775 32),(R Z1763 u97 97),Z2613,Z3415⟩⟩,⟨⟨⟨(R u22 Z267 22),Z3663,(R u22 Z267 22),(R u22 Z267 22)⟩,(R Z994 u28 28),(R u57 Z2074 57),(R Z2802 u86 86)⟩,⟨⟨Z469,Z3833,Z469,Z469⟩,(R u32 (R u22 Z1184 22) 32),(R Z2270 u124 124),(R u121 Z2937 121)⟩,⟨Z635,Z1475,(R Z2460 u64 64),Z3259⟩,⟨(R u1 Z814 1),Z1839,Z2645,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z875 22),(R u37 Z1885 37),Z2685⟩,⟨⟨(R u7 Z344 7),Z3721,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u22 Z1028 22),(R u110 Z2156 110),Z2839⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,(R u57 Z1244 57),(R u110 Z2362 110),(R u57 Z3106 57)⟩,⟨Z705,(R (R Z1604 u91 91) u96 96),(R u121 Z2516 121),Z3327⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,Z910,(R u110 (R u101 Z1936 101) 110),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z418 65),Z3763,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u22 Z1095 22),Z2218,Z2886⟩,⟨⟨Z553,Z4156,Z553,Z553⟩,(R (R Z1312 u28 28) u58 58),Z2383,(R u121 Z3149 121)⟩,⟨(R u71 Z751 71),(R Z1734 u33 33),Z2580,Z3380⟩⟩,⟨⟨⟨Z183,Z3632,Z183,Z183⟩,(R (R Z964 u67 67) u91 91),Z2048,(R u22 Z2769 22)⟩,⟨⟨Z453,Z3799,Z453,Z453⟩,(R u71 Z1161 71),(R Z2247 u60 60),(R u57 Z2920 57)⟩,⟨Z598,(R (R u27 Z1365 27) u28 28),Z2420,(R (R Z3233 u31 31) u64 64)⟩,⟨Z780,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2619,Z3427⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3674,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1004,(R u121 Z2093 121),Z2807⟩,⟨⟨Z476,Z3854,Z476,Z476⟩,(R u22 Z1194 22),(R u37 Z2290 37),(R u121 Z2941 121)⟩,⟨(R Z647 u69 69),Z1496,(R u110 Z2464 110),Z3263⟩,⟨(R u65 Z840 65),Z1846,Z2650,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3530,(R u1 Z43 1),(R u1 Z43 1)⟩,Z879,(R u101 Z1901 101),(R Z2694 u124 124)⟩,⟨⟨(R u71 Z366 71),Z3727,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1060,Z2170,Z2850⟩,⟨⟨(R Z515 u3 3),(R (R Z3977 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 (R u27 Z1251 27) 57),(R u110 Z2368 110),(R u57 Z3116 57)⟩,⟨(R u7 Z716 7),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u121 Z2529 121),Z3332⟩⟩,⟨⟨⟨Z155,Z3589,Z155,Z155⟩,Z917,Z2011,Z2753⟩,⟨⟨(R u65 Z428 65),Z3775,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R u22 Z1100 22) u30 30),Z2222,Z2892⟩,⟨⟨(R Z571 u28 28),(R (R Z4165 u60 60) u124 124),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1320,Z2389,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u32 Z761 32),Z1751,(R Z2589 u122 122),Z3386⟩⟩,⟨⟨⟨Z187,Z3647,Z187,Z187⟩,Z973,Z2055,(R u22 Z2773 22)⟩,⟨⟨Z457,Z3824,Z457,Z457⟩,(R u71 Z1169 71),Z2253,(R u57 Z2924 57)⟩,⟨Z606,(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z2432 u103 103),(R Z3237 u31 31)⟩,⟨Z795,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2632,Z3434⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3690,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1011,(R u121 Z2106 121),Z2813⟩,⟨⟨Z480,Z3873,Z480,Z480⟩,(R u32 Z1199 32),(R u110 (R u101 Z2304 101) 110),(R (R u121 Z2945 121) u122 122)⟩,⟨Z663,Z1532,(R u110 Z2473 110),Z3304⟩,⟨(R u65 Z849 65),Z1853,Z2657,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,Z1865,(R Z2671 u60 60)⟩,⟨⟨(R u7 Z335 7),Z3710,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1019,(R (R Z2138 u46 46) u58 58),(R Z2829 u39 39)⟩,⟨⟨Z485,Z3878,Z485,Z485⟩,(R (R Z1229 u86 86) u96 96),(R u101 Z2316 101),(R u57 Z3013 57)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R Z1550 u86 86) u96 96),Z2488,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,Z884,(R u37 Z1909 37),(R u37 Z2703 37)⟩,⟨⟨Z386,Z3755,Z386,Z386⟩,(R (R Z1073 u69 69) u86 86),Z2195,Z2862⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z4112,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,(R u121 Z1279 121),(R u110 Z2373 110),(R u121 Z3132 121)⟩,⟨(R u71 Z736 71),Z1724,(R Z2562 u58 58),Z3339⟩⟩,⟨⟨⟨Z160,Z3614,Z160,Z160⟩,(R u27 Z932 27),Z2027,(R u22 Z2760 22)⟩,⟨⟨Z443,Z3783,Z443,Z443⟩,(R u7 Z1135 7),Z2228,Z2906⟩,⟨Z582,(R Z1338 u122 122),(R Z2406 u39 39),(R u110 Z3198 110)⟩,⟨(R u32 Z772 32),Z1758,Z2601,Z3397⟩⟩,⟨⟨⟨(R u22 Z261 22),Z3656,(R u22 Z261 22),(R u22 Z261 22)⟩,Z989,Z2064,Z2791⟩,⟨⟨Z462,Z3829,Z462,Z462⟩,Z1177,Z2262,(R (R u57 Z2929 57) u58 58)⟩,⟨(R Z625 u5 5),(R (R Z1469 u30 30) u31 31),(R Z2457 u46 46),Z3255⟩,⟨(R Z808 u96 96),Z1830,Z2642,Z3445⟩⟩⟩,⟨⟨⟨⟨Z35,Z3512,Z35,Z35⟩,(R u22 Z869 22),Z1869,Z2679⟩,⟨⟨(R u7 Z341 7),Z3716,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1023,(R (R Z2143 u46 46) u58 58),Z2834⟩,⟨⟨(R u27 Z496 27),Z3882,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1235,(R u110 Z2358 110),(R u121 Z3037 121)⟩,⟨(R u110 Z694 110),(R (R Z1600 u91 91) u96 96),(R u57 Z2499 57),Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,(R u101 Z1932 101),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z398 1),Z3759,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u22 Z1083 22),Z2203,(R Z2883 u64 64)⟩,⟨⟨Z548,Z4146,Z548,Z548⟩,(R (R Z1309 u28 28) u30 30),(R u110 Z2379 110),(R u121 Z3142 121)⟩,⟨(R u71 Z746 71),Z1729,(R Z2566 u58 58),Z3353⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3618,(R Z164 u3 3),(R Z164 u3 3)⟩,Z947,Z2031,(R u22 Z2766 22)⟩,⟨⟨Z450,Z3789,Z450,Z450⟩,(R u7 Z1148 7),Z2236,Z2910⟩,⟨Z595,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2414,(R Z3206 u122 122)⟩,⟨Z776,Z1765,Z2615,Z3417⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3665,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z995 u28 28),(R u57 Z2076 57),(R Z2803 u86 86)⟩,⟨⟨Z470,Z3835,Z470,Z470⟩,(R u32 Z1187 32),(R Z2273 u124 124),(R u121 Z2938 121)⟩,⟨Z637,Z1481,(R (R Z2461 u46 46) u64 64),Z3260⟩,⟨(R u1 Z823 1),Z1843,Z2646,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z876 22),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2686⟩,⟨⟨Z360,Z3722,Z360,Z360⟩,(R u22 Z1032 22),Z2158,Z2841⟩,⟨⟨(R u27 Z503 27),Z3886,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u57 Z1245 57),(R u110 Z2365 110),(R u57 Z3110 57)⟩,⟨(R u7 Z707 7),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u121 Z2519 121),Z3328⟩⟩,⟨⟨⟨Z152,Z3577,Z152,Z152⟩,(R Z911 u86 86),(R u101 Z1937 101),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z421 65),Z3764,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R u22 Z1097 22) u30 30),Z2219,Z2887⟩,⟨⟨Z555,(R (R Z4159 u60 60) u124 124),Z555,Z555⟩,(R (R Z1313 u30 30) u58 58),Z2385,(R u121 Z3150 121)⟩,⟨Z754,(R Z1735 u33 33),Z2583,Z3382⟩⟩,⟨⟨⟨Z184,Z3635,Z184,Z184⟩,(R (R Z968 u67 67) u91 91),Z2049,Z2770⟩,⟨⟨Z454,Z3820,Z454,Z454⟩,(R u71 Z1163 71),(R Z2248 u60 60),(R u57 Z2921 57)⟩,⟨Z599,(R (R (R u27 Z1366 27) u28 28) u31 31),Z2424,(R (R Z3234 u31 31) u64 64)⟩,⟨Z785,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2620,Z3430⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3675,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1007,(R u121 Z2096 121),Z2808⟩,⟨⟨Z477,Z3861,Z477,Z477⟩,(R u22 Z1195 22),(R u37 Z2291 37),(R u121 Z2942 121)⟩,⟨Z652,Z1497,(R u110 Z2465 110),Z3292⟩,⟨(R u65 Z843 65),Z1849,Z2651,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3531,(R u1 Z44 1),(R u1 Z44 1)⟩,Z880,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z367 71),Z3741,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1064,Z2177,(R Z2855 u103 103)⟩,⟨⟨Z520,(R (R Z3996 u60 60) u124 124),Z520,Z520⟩,(R u57 Z1254 57),(R u110 Z2369 110),(R u57 Z3117 57)⟩,⟨(R u7 Z720 7),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u121 Z2532 121),Z3333⟩⟩,⟨⟨⟨Z156,Z3591,Z156,Z156⟩,(R u27 Z919 27),Z2022,Z2754⟩,⟨⟨(R u65 Z431 65),Z3776,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u22 Z1101 22) u30 30),Z2223,Z2895⟩,⟨⟨(R Z572 u28 28),(R (R Z4166 u60 60) u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1322,Z2392,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨(R u32 Z764 32),Z1752,(R Z2591 u122 122),Z3388⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3651,(R Z188 u67 67),(R Z188 u67 67)⟩,Z974,Z2056,Z2780⟩,⟨⟨Z458,Z3825,Z458,Z458⟩,(R u71 Z1171 71),Z2254,(R u57 Z2925 57)⟩,⟨Z609,(R (R (R Z1443 u91 91) u96 96) u124 124),Z2435,Z3239⟩,⟨Z797,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2636,Z3436⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3696,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1012,(R u121 Z2109 121),Z2815⟩,⟨⟨Z481,Z3874,Z481,Z481⟩,(R u32 Z1200 32),(R u110 (R u101 Z2307 101) 110),Z2999⟩,⟨(R Z673 u30 30),Z1533,(R u110 Z2475 110),(R (R Z3315 u96 96) u124 124)⟩,⟨(R u65 Z851 65),Z1854,Z2659,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u22 Z865 22),Z1866,Z2674⟩,⟨⟨(R u7 Z338 7),Z3712,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1020,(R (R Z2140 u46 46) u58 58),(R Z2830 u39 39)⟩,⟨⟨Z486,Z3879,Z486,Z486⟩,(R (R Z1230 u86 86) u96 96),(R u101 Z2317 101),(R u57 (R u27 Z3014 27) 57)⟩,⟨Z681,(R (R Z1552 u86 86) u96 96),(R u57 Z2490 57),Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,Z892,(R u37 Z1911 37),(R u37 Z2710 37)⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,(R u22 Z1077 22),Z2196,Z2865⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R Z4137 u60 60) u124 124),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,(R u121 Z1280 121),(R u110 Z2374 110),(R u121 Z3136 121)⟩,⟨(R u71 Z739 71),Z1726,(R Z2563 u58 58),Z3341⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,(R u27 Z935 27),Z2028,(R u22 Z2762 22)⟩,⟨⟨Z444,Z3784,Z444,Z444⟩,(R u7 Z1139 7),Z2230,Z2907⟩,⟨Z588,(R Z1339 u122 122),(R Z2408 u39 39),Z3199⟩,⟨Z773,(R Z1760 u97 97),Z2604,Z3412⟩⟩,⟨⟨⟨Z262,Z3658,Z262,Z262⟩,(R Z991 u28 28),(R u57 Z2067 57),Z2793⟩,⟨⟨Z465,Z3830,Z465,Z465⟩,Z1182,Z2264,(R u121 Z2935 121)⟩,⟨Z628,(R (R Z1470 u30 30) u31 31),(R (R Z2458 u46 46) u64 64),Z3256⟩,⟨(R Z810 u96 96),Z1831,Z2643,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3514,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u22 Z871 22),Z1870,Z2680⟩,⟨⟨(R u7 Z342 7),Z3718,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u22 Z1024 22),(R u110 Z2148 110),Z2836⟩,⟨⟨Z497,Z3883,Z497,Z497⟩,(R u57 (R u27 Z1239 27) 57),(R u110 Z2359 110),(R u121 Z3039 121)⟩,⟨(R u110 Z698 110),(R (R Z1601 u91 91) u96 96),(R u57 Z2503 57),Z3324⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,Z905,(R u110 (R u101 Z1933 101) 110),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z402 1),Z3760,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u22 Z1088 22),Z2205,(R Z2884 u64 64)⟩,⟨⟨Z550,(R (R Z4150 u60 60) u124 124),Z550,Z550⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u110 Z2380 110),(R u121 Z3143 121)⟩,⟨(R u71 Z748 71),Z1730,(R Z2567 u58 58),Z3359⟩⟩,⟨⟨⟨Z181,Z3619,Z181,Z181⟩,Z950,(R Z2033 u39 39),Z2767⟩,⟨⟨Z451,Z3791,Z451,Z451⟩,(R Z1151 u31 31),Z2238,Z2911⟩,⟨Z596,(R (R (R u27 Z1363 27) u28 28) u31 31),Z2415,Z3211⟩,⟨(R u32 Z777 32),Z1773,Z2616,Z3424⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3666,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R Z996 u28 28),(R u57 Z2080 57),(R Z2804 u86 86)⟩,⟨⟨Z472,Z3837,Z472,Z472⟩,(R u32 Z1191 32),(R Z2275 u124 124),(R u121 Z2939 121)⟩,⟨Z641,Z1494,(R u110 Z2462 110),Z3261⟩,⟨(R u1 Z830 1),Z1844,Z2647,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3524,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u22 Z877 22),(R u101 Z1891 101),Z2689⟩,⟨⟨(R u71 Z362 71),Z3724,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1036,(R u110 Z2161 110),Z2843⟩,⟨⟨(R u27 Z509 27),(R (R Z3957 u60 60) u124 124),(R u27 Z509 27),(R u27 Z509 27)⟩,(R u57 (R u27 Z1248 27) 57),(R u110 Z2366 110),(R u57 Z3111 57)⟩,⟨(R u7 Z710 7),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R u121 Z2523 121),Z3330⟩⟩,⟨⟨⟨Z153,Z3578,Z153,Z153⟩,(R Z913 u86 86),(R u110 (R u101 Z1939 101) 110),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z424 65),Z3767,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R u22 Z1098 22) u30 30),Z2220,Z2888⟩,⟨⟨(R Z567 u28 28),(R (R Z4162 u60 60) u124 124),(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2386,Z3158⟩,⟨Z758,Z1749,Z2586,Z3384⟩⟩,⟨⟨⟨Z185,Z3644,Z185,Z185⟩,(R (R Z969 u67 67) u91 91),Z2051,(R u22 Z2771 22)⟩,⟨⟨Z455,Z3821,Z455,Z455⟩,(R u71 Z1165 71),Z2250,(R u57 Z2922 57)⟩,⟨Z602,(R (R u27 Z1367 27) u31 31),Z2427,(R (R Z3235 u31 31) u64 64)⟩,⟨Z788,Z1799,Z2626,Z3432⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3677,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1008,(R u121 Z2100 121),Z2810⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,(R u32 (R u22 Z1196 22) 32),(R u37 Z2294 37),(R u121 Z2943 121)⟩,⟨Z653,Z1498,Z2470,Z3293⟩,⟨(R u65 Z845 65),Z1850,Z2653,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3534,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u22 Z881 22),Z1905,(R Z2698 u124 124)⟩,⟨⟨(R u71 Z368 71),Z3752,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1067,Z2191,(R Z2856 u103 103)⟩,⟨⟨Z523,(R (R Z4031 u60 60) u124 124),Z523,Z523⟩,(R u121 Z1268 121),(R u110 Z2370 110),(R u57 Z3118 57)⟩,⟨(R u7 Z723 7),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2537 u97 97),Z3335⟩⟩,⟨⟨⟨Z157,Z3593,Z157,Z157⟩,(R u27 Z922 27),Z2023,Z2755⟩,⟨⟨Z436,Z3778,Z436,Z436⟩,(R (R u22 Z1102 22) u30 30),Z2224,Z2899⟩,⟨Z577,Z1331,Z2394,(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨(R u32 Z768 32),Z1753,(R Z2592 u122 122),Z3390⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3652,(R Z189 u67 67),(R Z189 u67 67)⟩,Z977,Z2057,Z2781⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,(R u71 Z1172 71),Z2256,(R u57 Z2926 57)⟩,⟨Z615,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2440,Z3245⟩,⟨Z799,Z1818,Z2639,Z3437⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3701,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1013,(R Z2112 u97 97),Z2817⟩,⟨⟨Z482,Z3875,Z482,Z482⟩,(R u32 Z1202 32),(R u110 (R u101 Z2310 101) 110),(R u57 Z3010 57)⟩,⟨(R (R Z675 u30 30) u46 46),Z1536,(R u110 Z2476 110),(R (R Z3316 u96 96) u124 124)⟩,⟨(R u65 Z853 65),Z1855,Z2660,Z3500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
