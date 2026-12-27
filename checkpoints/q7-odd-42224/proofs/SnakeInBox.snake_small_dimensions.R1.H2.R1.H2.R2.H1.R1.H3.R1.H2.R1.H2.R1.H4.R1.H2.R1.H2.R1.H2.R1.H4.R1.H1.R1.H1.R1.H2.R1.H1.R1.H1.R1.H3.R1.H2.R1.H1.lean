import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 828762948696850582) (lf 128108608430249) (lf 126455112319016)) (node (lf 14027071633) (lf 99135754527527676485861384) (lf 206716307046488) (lf 14362001487)) (node (lf 119857371898002) (lf 1761367) (lf 3522841) (lf 119857371898002)) (node (lf 127005875298467) (lf 1008928926708908190) (lf 3482023) (lf 127005875298467))) (node (node (lf 11074183301) (lf 1548474) (lf 15906726115) (lf 16643981364)) (node (lf 46732801155093) (lf 1053962173398220994) (lf 139105067049149) (lf 136353669906516)) (node (lf 6509830175) (lf 66526426882121) (lf 3473719) (lf 6509830175)) (node (lf 8560118009301034123400) (lf 1925347) (lf 3359103) (lf 8560118009301034123400))) (node (node (lf 22541666230281) (lf 175926021586976) (lf 1957999) (lf 109963645616186)) (node (lf 87421443301523) (lf 1827023) (lf 141304224751841) (lf 138555109113976)) (node (lf 11208532131) (lf 16846135515) (lf 3424585) (lf 11208532131)) (node (lf 16040452263) (lf 61029942616103) (lf 14227767303) (lf 16040452263))) (node (node (lf 9961593105864873607174) (lf 7822338331541218279556) (lf 8892402629997261095088) (lf 16107724912)) (node (lf 10330573015638421438472) (lf 14430150867) (lf 3547567) (lf 10330573015638421438472)) (node (lf 92370051022980) (lf 123709890928845) (lf 3375457) (lf 92370051022980)) (node (lf 12282388627) (lf 66527500755017) (lf 116558433779736) (lf 12282388627)))) (node (node (node (lf 1597573) (lf 136901614297257) (lf 16712016073) (lf 12214255668)) (node (lf 10134659219) (lf 1044945627757707400) (lf 17181909176) (lf 15435874383)) (node (lf 1279072873855746060) (lf 12617996333166656798742) (lf 3309863) (lf 1279072873855746060)) (node (lf 1384489) (lf 53332690018337) (lf 3375481) (lf 1384489))) (node (node (lf 73735) (lf 516155) (lf 1941613) (lf 13087719478)) (node (lf 83572884127876) (lf 14832771277) (lf 139104127525053) (lf 131955757547606)) (node (lf 6509830161) (lf 53332287332377) (lf 3391803) (lf 6509830161)) (node (lf 102816082649251) (lf 15906709731) (lf 3506559) (lf 102816082649251))) (node (node (lf 79791760605864921497911300) (lf 1614019) (lf 7449960551) (lf 123157785346106)) (node (lf 118208171548823) (lf 62128917192781) (lf 141303889133792) (lf 118208171548823)) (node (lf 15235080355) (lf 9224371956933029675162) (lf 3260747) (lf 15235080355)) (node (lf 3288719401) (lf 1612345848116068390) (lf 16107233392) (lf 3288719401))) (node (node (lf 1433735) (lf 98531217785703672605851654) (lf 2056403) (lf 16913031292)) (node (lf 101715631349911) (lf 14430134419) (lf 3211535) (lf 101715631349911)) (node (lf 56628003282983) (lf 1008927827197329612) (lf 3490145) (lf 56628003282983)) (node (lf 1499191) (lf 66528037642281) (lf 131951596797976) (lf 1499191)))) (node (node (node (lf 1597603) (lf 136351858475176) (lf 136905372803241) (lf 13422362676)) (node (lf 10403111059) (lf 1679555) (lf 16980599003) (lf 16643981391)) (node (lf 14966595743) (lf 118211594469526) (lf 3522857) (lf 14966595743)) (node (lf 10920940892388331929608) (lf 12986944727638820388896) (lf 3506553) (lf 10920940892388331929608))) (node (node (lf 1122439) (lf 4228341815) (lf 8389533805) (lf 116560447045686)) (node (lf 47830433718291) (lf 15906611405) (lf 1139548160517701820) (lf 131956428636256)) (node (lf 6509830161) (lf 53332287234073) (lf 3440961) (lf 6509830161)) (node (lf 128655344124075) (lf 15906709669) (lf 425991) (lf 128655344124075))) (node (node (lf 92919001391241) (lf 1613893) (lf 1080995317645164718) (lf 138550948364346)) (node (lf 6715326495144419672198) (lf 62128917192721) (lf 3285391) (lf 6715326495144419672198)) (node (lf 29139809902627) (lf 6510321755) (lf 3391829) (lf 29139809902627)) (node (lf 925745) (lf 1071984270166999206) (lf 16912539772) (lf 925745))) (node (node (lf 927837191354318982) (lf 8486430125394151096454) (lf 137454121795762) (lf 117661166649416)) (node (lf 828750302635278484) (lf 121510330785989) (lf 3457297) (lf 828750302635278484)) (node (lf 88858040197222780681601030) (lf 6510338139) (lf 3424615) (lf 88858040197222780681601030)) (node (lf 1396149973036613654) (lf 16712016103) (lf 100066832859176) (lf 1396149973036613654)))) (node (node (node (lf 4630814725) (lf 105016045559979) (lf 1925227) (lf 14362001460)) (node (lf 29138736029715) (lf 1925327) (lf 2072701) (lf 117661971955796)) (node (lf 12819095703) (lf 48934106603545) (lf 3506485) (lf 12819095703)) (node (lf 6789194545579406164104) (lf 1013431976714698912) (lf 3375485) (lf 6789194545579406164104))) (node (node (lf 1122313) (lf 105015911309471) (lf 16980517101) (lf 131953610063926)) (node (lf 47832446984211) (lf 778319) (lf 25636487230) (lf 136354877866086)) (node (lf 1335331) (lf 6376104027) (lf 3547567) (lf 1335331)) (node (lf 16040468655) (lf 127558517031076) (lf 12483354682) (lf 16040468655))) (node (node (lf 7379454313395251101828) (lf 117111478853765) (lf 13577312604388730732592) (lf 14362894422)) (node (lf 10330320810210796666888) (lf 132506252353737) (lf 3350935) (lf 10330320810210796666888)) (node (lf 29139809902597) (lf 8389402717) (lf 3490135) (lf 29139809902597)) (node (lf 132503030849705) (lf 1908841) (lf 102264782405656) (lf 132503030849705))) (node (node (lf 10805715081) (lf 44535120437257) (lf 1024085) (lf 136352864600136)) (node (lf 1269787) (lf 120960574963860) (lf 3293463) (lf 1269787)) (node (lf 100616656707747) (lf 6376087639) (lf 3285391) (lf 100616656707747)) (node (lf 105015642841255) (lf 132506789404873) (lf 13892911144) (lf 105015642841255))))) (node (node (node (node (lf 1106053) (lf 855785096552431766) (lf 16712081641) (lf 131952670539816)) (node (lf 14027202705) (lf 110514274869385) (lf 141303956185273) (lf 14362992726)) (node (lf 119859250970779) (lf 1540282755513507910) (lf 3391773) (lf 119859250970779)) (node (lf 127005875364007) (lf 1008928926440472734) (lf 3506545) (lf 127005875364007))) (node (node (lf 13221666949) (lf 2064573) (lf 15906726059) (lf 16912449588)) (node (lf 5704687637) (lf 5436448837) (lf 141304224653533) (lf 138552693194836)) (node (lf 270361) (lf 48934106505241) (lf 3506487) (lf 270361)) (node (lf 8560118009301034107016) (lf 1859747) (lf 3383707) (lf 8560118009301034107016))) (node (node (lf 40133852274697) (lf 175926021586976) (lf 7584211051) (lf 13893058618)) (node (lf 100615582834835) (lf 1958095) (lf 141304224686305) (lf 100615582834835)) (node (lf 11476967587) (lf 14832853147) (lf 3457353) (lf 11476967587)) (node (lf 16040583343) (lf 61029808136231) (lf 14362001415) (lf 16040583343))) (node (node (lf 1302673) (lf 1630279) (lf 9445818464106941382832) (lf 16643981379)) (node (lf 88520954929301) (lf 14698586323) (lf 3383707) (lf 88520954929301)) (node (lf 1368103) (lf 139103322218709) (lf 3408225) (lf 1368103)) (node (lf 12550824099) (lf 66527500754985) (lf 117657945423896) (lf 12550824099)))) (node (node (node (lf 1204359) (lf 136901614297241) (lf 16712016041) (lf 12482723892)) (node (lf 10403094675) (lf 1044949476249747592) (lf 16712007864) (lf 15436734566)) (node (lf 6375596055) (lf 1540282755446259734) (lf 3375401) (lf 6375596055)) (node (lf 57727649128487) (lf 12986944728738600517664) (lf 3424633) (lf 57727649128487))) (node (node (lf 188423) (lf 516151) (lf 68727060930667) (lf 109963377180726)) (node (lf 116558232961156) (lf 15906513101) (lf 1153060609606910172) (lf 136353804124246)) (node (lf 794657) (lf 48933972287513) (lf 3350935) (lf 794657)) (node (lf 129204361715875) (lf 15638225093) (lf 3539327) (lf 129204361715875))) (node (node (lf 92919001325701) (lf 1630403) (lf 7449927727) (lf 126456320278586)) (node (lf 118209782161559) (lf 62128917192777) (lf 3195139) (lf 118209782161559)) (node (lf 8338730055520019054755) (lf 1810525) (lf 3178833) (lf 8338730055520019054755)) (node (lf 401449) (lf 13208364209916567142438) (lf 16643981319) (lf 401449))) (node (node (lf 1433759) (lf 98531217821735768159698950) (lf 1859795) (lf 13422420040)) (node (lf 101715094446217) (lf 14698569875) (lf 3244303) (lf 101715094446217)) (node (lf 56628540153895) (lf 1135030266232520908) (lf 3514795) (lf 56628540153895)) (node (lf 170428463505446) (lf 62129453998121) (lf 136349643374616) (lf 170428463505446)))) (node (node (node (lf 873787397950718084) (lf 136351858360472) (lf 132506789159081) (lf 647220)) (node (lf 14161240211) (lf 1794253) (lf 16980598971) (lf 16644694136)) (node (lf 10671579287) (lf 122060220711062) (lf 3375413) (lf 10671579287)) (node (lf 10920940892388331913224) (lf 141302345490653) (lf 3539321) (lf 10920940892388331913224))) (node (node (lf 1237127) (lf 4228341807) (lf 16175177963) (lf 117659958689846)) (node (lf 30238650343447) (lf 8707854109071898083468) (lf 1153060608667254972) (lf 136354475212896)) (node (lf 123705863954585) (lf 66526963769369) (lf 3473729) (lf 123705863954585)) (node (lf 7449468971) (lf 15637979301) (lf 1105972) (lf 7449468971))) (node (node (lf 110512261177481) (lf 117111747322053) (lf 1974385) (lf 13422362691)) (node (lf 7895918115861830975622) (lf 101553310987325458780586000) (lf 3293443) (lf 7895918115861830975622)) (node (lf 3557072931) (lf 53332555767885) (lf 3359063) (lf 3557072931)) (node (lf 3288670225) (lf 1044962122311188646) (lf 92369177608216) (lf 3288670225))) (node (node (lf 1187857) (lf 8486466157489704943750) (lf 1024121) (lf 123158724870216)) (node (lf 828746454143238280) (lf 121510330785941) (lf 3490065) (lf 828746454143238280)) (node (lf 88859811084653856798556166) (lf 6510338135) (lf 3457383) (lf 88859811084653856798556166)) (node (lf 101717107957927) (lf 15638257865) (lf 102265856147496) (lf 101717107957927)))) (node (node (node (lf 10000343173) (lf 9224227824150620029098) (lf 7449976939) (lf 15033172020)) (node (lf 3556974613) (lf 1794243) (lf 208915598770268) (lf 123159530176596)) (node (lf 14966579351) (lf 53332287348809) (lf 3522869) (lf 14966579351)) (node (lf 8560118009301034123428) (lf 1153045214564843680) (lf 3391869) (lf 8560118009301034123428))) (node (node (lf 22541666164741) (lf 105015844126878) (lf 16175177933) (lf 136351656640566)) (node (lf 47832447049751) (lf 909391) (lf 25636356158) (lf 138553901154406)) (node (lf 2617548835) (lf 6376087579) (lf 3227975) (lf 2617548835)) (node (lf 11745452199) (lf 129757540286628) (lf 1597575) (lf 11745452199))) (node (node (lf 139277) (lf 13490495621) (lf 141303419363565) (lf 15033172035)) (node (lf 10330573015638421454868) (lf 132505178546321) (lf 3416479) (lf 10330573015638421454868)) (node (lf 3557072901) (lf 123709890978005) (lf 3539287) (lf 3557072901)) (node (lf 132503030800529) (lf 66528037642343) (lf 13087473688) (lf 132503030800529))) (node (node (lf 11879456905) (lf 57729796874249) (lf 1024053) (lf 138551887888456)) (node (lf 102815008776339) (lf 117112082825364) (lf 3375385) (lf 102815008776339)) (node (lf 127004935774371) (lf 6376054815) (lf 3375473) (lf 127004935774371)) (node (lf 7010591510958326464662) (lf 132506789404841) (lf 116559507521576) (lf 7010591510958326464662))))) (node (node (node (node (lf 1204357) (lf 855784546461073558) (lf 16175145161) (lf 136350717116456)) (node (lf 1204243) (lf 1044949476249747652) (lf 17181909224) (lf 15033172047)) (node (lf 1279072873855795220) (lf 1540282755513507862) (lf 3211559) (lf 1279072873855795220)) (node (lf 6715398561535624495238) (lf 1004422578034032798) (lf 3539313) (lf 6715398561535624495238))) (node (node (lf 13221798021) (lf 1564735) (lf 16040943787) (lf 102266795671606)) (node (lf 117108257235091) (lf 6241787981) (lf 141304224653501) (lf 123159664394326)) (node (lf 6509830169) (lf 66526426882073) (lf 3522871) (lf 6509830169)) (node (lf 1400875) (lf 15504007331) (lf 3408255) (lf 1400875))) (node (node (lf 40134926016521) (lf 21475229728) (lf 7584211047) (lf 116560715481146)) (node (lf 118207768879251) (lf 1712209) (lf 141303956250849) (lf 118207768879251)) (node (lf 12013838499) (lf 16846151899) (lf 3195211) (lf 12013838499)) (node (lf 1450033) (lf 1612349146718330950) (lf 14362402902) (lf 1450033))) (node (node (lf 1433745) (lf 56630687899719) (lf 9445818463007429755056) (lf 16644595832)) (node (lf 84122774184073) (lf 14295916691) (lf 3326217) (lf 84122774184073)) (node (lf 30239321546787) (lf 139103322218701) (lf 3440993) (lf 30239321546787)) (node (lf 12550824083) (lf 57731273269289) (lf 123155503644696) (lf 12550824083)))) (node (node (node (lf 1335443) (lf 136901614182553) (lf 15638012073) (lf 548916)) (node (lf 12013707411) (lf 1044949476249731208) (lf 140754200363192) (lf 16107044943)) (node (lf 10805829783) (lf 122060220809414) (lf 3408169) (lf 10805829783)) (node (lf 10920688686960707141640) (lf 12986944728738600452128) (lf 3449251) (lf 10920688686960707141640))) (node (node (lf 319495) (lf 516143) (lf 7584194667) (lf 12214460470)) (node (lf 1237015) (lf 14832738501) (lf 1153060609606910140) (lf 138552827412566)) (node (lf 2214797329) (lf 66526426865689) (lf 3375425) (lf 2214797329)) (node (lf 129205167022243) (lf 15235326117) (lf 10201653272) (lf 129205167022243))) (node (node (lf 110511187370117) (lf 1728707) (lf 132507192090855) (lf 131953878499386)) (node (lf 118209782145171) (lf 53331750363153) (lf 3227907) (lf 118209782145171)) (node (lf 1351717) (lf 53332555817045) (lf 3342673) (lf 1351717)) (node (lf 7583703081) (lf 128108608413863) (lf 16644104312) (lf 7583703081))) (node (node (lf 1695903) (lf 127008023060679) (lf 1859763) (lf 13893173320)) (node (lf 6789122479188201341064) (lf 1744981) (lf 3260687) (lf 6789122479188201341064)) (node (lf 56628540137507) (lf 1826911) (lf 3539297) (lf 56628540137507)) (node (lf 170428463505430) (lf 66527500509225) (lf 138548666662936) (lf 170428463505430)))) (node (node (node (lf 2483101701) (lf 172627486793770) (lf 136904835670185) (lf 1695796)) (node (lf 7748434236364146507923) (lf 1925325) (lf 16846250171) (lf 16912449615)) (node (lf 12819095707) (lf 999917328870719638) (lf 3391797) (lf 12819095707)) (node (lf 101716168335525) (lf 141302345474257) (lf 3187075) (lf 101716168335525))) (node (node (lf 1368199) (lf 4228341791) (lf 139104396091627) (lf 123157516910646)) (node (lf 47830836387863) (lf 663631) (lf 7449862207) (lf 138553498501216)) (node (lf 123705863905425) (lf 66526426767385) (lf 3506497) (lf 123705863905425)) (node (lf 11879702699) (lf 129757943185604) (lf 12214255623) (lf 11879702699))) (node (node (lf 110512261243017) (lf 13758963909) (lf 13577312605488510992432) (lf 13423370312)) (node (lf 7896026205551422750854) (lf 101553901283135817486237712) (lf 3318163) (lf 7896026205551422750854)) (node (lf 3557105701) (lf 6510321749) (lf 3424599) (lf 3557105701)) (node (lf 7583703081) (lf 1071984270166769830) (lf 10200973336) (lf 7583703081))) (node (node (lf 5435957257) (lf 1646665) (lf 991317) (lf 126457259802696)) (node (lf 828750302635278472) (lf 121510330671253) (lf 3227927) (lf 828750302635278472)) (node (lf 88859811120685952352403462) (lf 53332690001951) (lf 3506535) (lf 88859811120685952352403462)) (node (lf 105015777091751) (lf 15638257833) (lf 13087604776) (lf 105015777091751)))) (node (node (node (lf 11074084997) (lf 9224227824150620029082) (lf 7449960491) (lf 15435874356)) (node (lf 5704458261) (lf 1925315) (lf 141304224768237) (lf 126458065109076)) (node (lf 14966841503) (lf 66526963769431) (lf 3359031) (lf 14966841503)) (node (lf 8560081976655523119240) (lf 1153045214430625952) (lf 3416479) (lf 8560081976655523119240))) (node (node (lf 40133852209157) (lf 21475344432) (lf 139104396091597) (lf 138550679928886)) (node (lf 84023517438318590189256710) (lf 1712335) (lf 210014103650366) (lf 136355548954736)) (node (lf 2885984291) (lf 14967087323) (lf 3342663) (lf 2885984291)) (node (lf 12819226795) (lf 129757942939812) (lf 13422878792) (lf 12819226795))) (node (node (lf 9664831620) (lf 14295867589) (lf 141303419347153) (lf 15435874371)) (node (lf 10330573011789929414664) (lf 8855378520966094717072) (lf 3449251) (lf 10330573011789929414664)) (node (lf 11342749859) (lf 139103322218715) (lf 3277151) (lf 11342749859)) (node (lf 12550856883) (lf 62129454243913) (lf 109961363914776) (lf 12550856883))) (node (node (lf 14026940553) (lf 99135754527527676485877828) (lf 696373) (lf 14227767375)) (node (lf 120409073868947) (lf 990909030104334484) (lf 3424537) (lf 120409073868947)) (node (lf 100617059377319) (lf 105784551419033653416149022) (lf 3441009) (lf 100617059377319)) (node (lf 855785096552530086) (lf 136904835915977) (lf 117659019165736) (lf 855785096552530086))))) (node (node (node (node (lf 1335429) (lf 101717107875993) (lf 16175145129) (lf 138549740404776)) (node (lf 1812127763) (lf 8560226109437932765320) (lf 140754200363192) (lf 15034081376)) (node (lf 1279072873855795212) (lf 1540279456911376406) (lf 3227943) (lf 1279072873855795212)) (node (lf 8486285992611741450374) (lf 1843297) (lf 3252619) (lf 8486285992611741450374))) (node (node (lf 7231862348606289805445) (lf 4228341815) (lf 9224444023324234498218) (lf 12214362166)) (node (lf 117108257235077) (lf 7315529805) (lf 141304224522429) (lf 126458199326806)) (node (lf 270353) (lf 53332287332425) (lf 3359035) (lf 270353)) (node (lf 3959808043) (lf 15772442787) (lf 3441023) (lf 3959808043))) (node (node (lf 40134926082057) (lf 581699) (lf 7584210991) (lf 117660227125306)) (node (lf 100615985504407) (lf 53331750395977) (lf 141304157569248) (lf 100615985504407)) (node (lf 11476983971) (lf 14967070875) (lf 3244363) (lf 11476983971)) (node (lf 401455) (lf 1612349146718330918) (lf 16107044871) (lf 401455))) (node (node (lf 1302663) (lf 98530627489893313900199942) (lf 2056419) (lf 16912449603)) (node (lf 101715094462613) (lf 14698602707) (lf 3162383) (lf 101715094462613)) (node (lf 30239724216359) (lf 139103053717709) (lf 3473761) (lf 30239724216359)) (node (lf 169328347742228) (lf 66528037642313) (lf 126454038577176) (lf 169328347742228)))) (node (node (node (lf 1597587) (lf 101717040758936) (lf 136905372803273) (lf 1597492)) (node (lf 14161191059) (lf 12175328519692063703106) (lf 16980599019) (lf 16107823216)) (node (lf 12819112095) (lf 122060220809366) (lf 3424553) (lf 12819112095)) (node (lf 10920940892388331929636) (lf 12986944728738332016672) (lf 3473785) (lf 10920940892388331929636))) (node (node (lf 581639) (lf 516127) (lf 68727060930637) (lf 13893025846)) (node (lf 30238247673875) (lf 15906480325) (lf 1153060609606779068) (lf 126458870415456)) (node (lf 6509830169) (lf 66526963769417) (lf 3408193) (lf 6509830169)) (node (lf 128654538793122) (lf 15906709701) (lf 11275395112) (lf 128654538793122))) (node (node (lf 110512261111941) (lf 1859779) (lf 1080995317913600174) (lf 136351925076026)) (node (lf 118209782210711) (lf 62127843385361) (lf 3252619) (lf 118209782210711)) (node (lf 2751766563) (lf 68725987057755) (lf 3375445) (lf 2751766563)) (node (lf 401425) (lf 1071984270166999238) (lf 16912449543) (lf 401425))) (node (node (lf 1695919) (lf 7896134315035445444742) (lf 1728691) (lf 116561655005256)) (node (lf 720660063086346376) (lf 12544200349672429617172) (lf 3326223) (lf 720660063086346376)) (node (lf 56628540203047) (lf 53332690034775) (lf 3359079) (lf 56628540203047)) (node (lf 170427993604118) (lf 16175145191) (lf 11274715176) (lf 170427993604118)))) (node (node (node (lf 4630618117) (lf 172627486793754) (lf 9150666052579047833768) (lf 14227767348)) (node (lf 1220629) (lf 1794255) (lf 16846119099) (lf 16913129596)) (node (lf 14966579355) (lf 53332287348821) (lf 3424565) (lf 14966579355)) (node (lf 101716168319113) (lf 1153045214564942032) (lf 3219847) (lf 101716168319113))) (node (node (lf 1630343) (lf 105015911309487) (lf 16980484331) (lf 126456051843126)) (node (lf 47832447000599) (lf 647239) (lf 25636487262) (lf 131956831289446)) (node (lf 123156108132496) (lf 1794139) (lf 3522881) (lf 123156108132496)) (node (lf 12819243183) (lf 129757943185572) (lf 12214919222) (lf 12819243183))) (node (node (lf 6198790635083801870468) (lf 14295834821) (lf 13577312605488242360368) (lf 14362001475)) (node (lf 1253401) (lf 132505178579145) (lf 3326211) (lf 1253401)) (node (lf 2751766533) (lf 6510321741) (lf 3473751) (lf 2751766533)) (node (lf 62125695639569) (lf 1071983720075411622) (lf 100065759117336) (lf 62125695639569))) (node (node (lf 82209907429036952849055752) (lf 44535120453641) (lf 991285) (lf 131954818023496)) (node (lf 828750302635262088) (lf 120960574963908) (lf 3277079) (lf 828750302635262088)) (node (lf 96218610196643) (lf 6510338079) (lf 3539303) (lf 96218610196643)) (node (lf 101717107859607) (lf 136905372803303) (lf 109962437656616) (lf 101717107859607)))) (node (node (node (lf 13221568645) (lf 9224227823600260169882) (lf 16040960235) (lf 16107044916)) (node (lf 29138736029701) (lf 1925339) (lf 141304224768221) (lf 131955623329876)) (node (lf 1318945) (lf 53332287348761) (lf 3424567) (lf 1318945)) (node (lf 8560118005452542083208) (lf 1892579) (lf 3506557) (lf 8560118005452542083208))) (node (node (lf 40134925950981) (lf 21475344416) (lf 16980484301) (lf 13087752250)) (node (lf 84023517546408279781031942) (lf 1695943) (lf 141304224751857) (lf 138554572243056)) (node (lf 2886000675) (lf 14832853203) (lf 3375433) (lf 2886000675)) (node (lf 12819226791) (lf 1892455) (lf 1695879) (lf 12819226791))) (node (node (lf 13691388045) (lf 14295801989) (lf 9445818464107210014928) (lf 16107044931)) (node (lf 10330573015638421454856) (lf 8855446076609906966672) (lf 3514795) (lf 10330573015638421454856)) (node (lf 11342749829) (lf 139103053766869) (lf 3318163) (lf 11342749829)) (node (lf 12282388643) (lf 62129454243881) (lf 13892780056) (lf 12282388643))) (node (node (lf 11879587985) (lf 99135754527527676485877768) (lf 2039929) (lf 14228774996)) (node (lf 102265185853586) (lf 120960574849172) (lf 3473689) (lf 102265185853586)) (node (lf 127005875314855) (lf 123710025195735) (lf 3457393) (lf 127005875314855)) (node (lf 855785096552530070) (lf 136904835915945) (lf 123156577386536) (lf 855785096552530070))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc0f6450186621f0a27ec58d09f9138627085008fc3074438c44e989d201823efc33303a21f5a3eec26507891f6e1fe84848fb305fc0fe47d782561c6236cc6d90325143e2c6850e8fab0fbc1db47d3813a1f0a3e8c19304861b6636c850e85030b2c097828104861f3e36c85408f9b0b2c1c84547819a0802147c547051d1f2e06583108f930ca409780da8f8704943e147c7881212123e2c32b0f87011c07047c18196081c0ff47bf87ea0eda3dec17903f9152612e83ba82af055c0c944d1851e13442a446d188ce0e8436884aa8f77096c1dc47b98db213f23cec39f07ea1e72378c1330de11ede19784808f6b0fac165827e8f67032c10047b1873e09b41f983d28f1305ac0f5474b88e2087c171811302010ab63a584ad055a1e223d4c35f0f511ebe1b182fe8f5b11141b98457060615ec2a9c5a30aa51eae088807f00e11ea617182fc8f4f0e7c12b83f307711e960af825f07711e8e1bf82e706191e86115823c8f3f0b8c17b479d82ba0eda0ecc1d900e10f060f583c109711e6e219879987420ed23cbc0a705f51e56222837309791e4e139840104dd1d2e25984af086a10f43a54347888a0f7c3654117822e0d1c1c04791846207b23c7c257076915162a2828e8f1b1d8412245a186e612ea271c4e30b4212ea0fdc17d046e07ea3c5c40f09091e26247874b89220a822b7c74b0add1e1e0be80708f0b11f423d86a28f07188423e86a08f0305740cf477f88e6181a3bec39f07691dee12b82fe8ef311dc2f745038b3a140a3bbc439076d0abe15782ad09551dd60bf819e8ee709b41884771814a0b9417d476f88ea185a3b6c25707711dae0bc81df04011da6009824904960a223b3c17903be07ea0dbc1b70ecb043c03844f9857a0afc14544d589aa13e23b1c39109bb13742b2475788d60e8c3ab82fa8db71b6c121476183ce1b34297475f814a03ca3aec46b07711d6e25f848c8eb31304246439d85b20e723abc0a500251d5617280948c7f18fc2dc80128ea7101430f45bd8b7a08f23a8c40b0919137e3928560860b148c26f855906e60c123a7c52d0e9b048c11f46e3816e048c371474b8b4615ea371c22b0dc51d2606d851d8a3a168c27d474784521d161b9874389761d062d586d70dd91cfe030828f09d2165c2a247238e46147239ec6d704891cee1f884848dc708fc37181ec8e73100c242473786c60be239ac16b03961b9611586e504791cce29a85698ad615a2398c2e10621145628a867b08f61842397c123045608fa396c455096e1c9e392857a8a2b145430847038e4616822dec6f7097114562de85dd0a2a11dc33c84bf098219dc339848b025e11dc33c83f108161c0c39686750bee05ac11487270c560774320470586e61c12396c3f1081619d42fb844503aa12e412186f78dee1682395c23f0e1f0dcc29bc5370e1e12ea393c12f08ee19e4112822b0c5607f40b1848b0e0711dc33c83d907e2102c33a85f7088a07541e3856f09c614b412245bd8a2a1c0c33985bd044a184423b8679097e19dc11582290c5619040ee848b03fa07fc1ec83f102c6032c33a8671088a0dcc25b871f078d15c62c685708b7b1c0c2de86728e07130433c865588ee18422dec7270c2214542de866d0caa11dc23e86790cde12fc170867709160fc413886750622111405680cb09721c0c315452589c21492393c67106e612ec2d084e30a5a184423b87270cf11ca618b835502560e2a393c4bf0cee074409582408e4b168c2d0472389c61c86296823e8e3f15c42c685a68e3b124c23847198e32091238dc23d0e331b6c24047178b1a162a28ac5150c211c56296853109c6137428e85a10b1607ac25c83c109011c4e1cf83f507a11c461b9870d89c6154c182470986e60e2a37dc12304891b5623582f88a2b19b432a847708fa19e433784bf0982120c33b86730df61c24315820b041217742fb812f03aa1b542518437087e0a840aa82e3048a0be4297809709b7136c28a81e68dab16f433686550e1a11ac1d083a3073e1b5433a82f705f21114011825d048a004c150852d0116138c1a485a106da12da386c5bd0cda19541db83b5004a0974386847105c20b94171867100260a841b98143084e09142208537096e1c3e27085aa8e1b05140f080128df7119c24784910df51c2611584770cf21c242ee820d0bee075438684e30a5a08f2386c51d0b4207ac25c816302d6110433a870b873e0f42384c47d0cde08ac097823f0a5a138c28e85a103da12ec05680b706da19c4383c2e1061d1c1611580b709761c0e0f687018b4e147e2c6851e8df7127437d82a08dff169c37ec58d0aa91bee12e83b48df30b8c23846f78b4614b228dc4e10a351bd6170830c8de7029417282f88de304d403844ef8a7a136603084d909dd1bbe1ac838a8ddb04bc11f459b8b3a166a375c20b09111ba617584708dcf168c2b746e583d61b8e29686e18b46147236fc411090d1b7611f86db8b161b662c68530899f000403084cb0b2e13a2266c001099e133236bc4e10a6d1b561af836705411b4e05681ec8aa316742a846d186ba0d9415046cf86c612aa28bc4dd0a2d1b362ce851487f70fec0bf81a0853b0a7400946cb82d60f1a1bac0bb06ea0c12364c2c906ae0e42363c6c7063a0cbc33846c78d4a0c8433946c584ae0bda113c64f0d7a089c361c1d10479) (ReplayFast.packedGroup 6 0x1bee36b86fa87f30fe4434c3a503020f42433c36d07312196220818107ad218e0e9812d048921862c986d70e99055e09187e0807700ec0ab455d83d615740f6485f9062037a42ec3a30775216e23a86a28277064c09d81908a7314e41e84831906206422bfc69700220024007857e802710e421f868f00220024007801290b310e430f485782c60f1a42ac48f092217d2429c129072114e60b1814d031d13a622c853905a213a2428c12b047d0d361a6838a909f0ad415d845685470a9415182ee8db70fa40ea86db09012136126824f08e1141615a82b9071d132e265850490970894332480587e6201211ac041025a0382085c10b0469212615d82b9096d211e1bb82348a73116422a82c90a7108ce1198447097114ae2fc852a908b11041e84843897e121a295c0090022003c295484184521992243c403090d1c0e38188208f8b048c3e24583824a0d541658582907f141c0ba47f3888a12da11ac2350975095612a87f2907b10e4255483b8d2612cc2578435087a12442df483984aa0fcc1da472d87be111439647278e4e115241bc03901c120d62478437096120ce114874c9063058c0568204819f033c188426384c611041e7482f82aa1e32416c22d045e134a415c52d10531c94410482783aa1bea412c43f086e17d2411c619104308a42d047b583aa1ed22fac6150be9207e0fe820102320224069481d8c5e0044004800f0abd206e36b85c89033154c27d40cf819e0e0418645838b06115a40bc39f07e20eda40ac3f10915204e1b985370b91204639286650d5d203e2228229101b12e437b85c890170fc41cf866904da1ec41e7803503ee060c0c08773089e0ba414e841f04b60ed2404c2290b91201e1e783d30382113a402c26d073e1ec41e781c1089e061420f8141076d1fde37f83028fa704ac12247b5845208f23d5c429088211523c9c2290ecb08f43abc6f70cc918a616682c70c51160e2c1856907211b46204848a8a73110c29c466987fa122a332c44509711986269853b04d119662a0857c8b8b00242e245bf801216fa314c37106ee1cfa307c04707d6064a2fac011001e00242ac45db83d61c0425c4281808e07541f582808ba31b843c445c9839608f2059c12506aa0ca405986d08b8b0044007863e8b77011c19887b48abb059c2dd437d8aba0df22dfc011001e15aa2a7c54f0ac20bbc1c88251058a0a322ddc165015d148e2918543060d02ce16584fd016516de26087c68b5f1ee407045ad897e0fdc242459d88d20be20cec19d01d6066a060c0a50186030407681fb00a201c22cbc3a108e103ee0f281e3053503060f282e5018203ec04a459588d20bea2c6c46f05f903f607e829a8b17092417e4587865e162a009c5c9002515fe2e8857e8ae716b42b9456b8b9a15aa2afc5b70abd15662d985588a8b17142a2452b8b5e14aa2c0c4910b3914a615f8528854316fc150424b806e092a139c2bf04e509be15f826e84e30afc138426b856e09aa134c2b704d1099e15b826684d7091c1354269848e09a2133c24704cd0a862dd82a080230044150400980120a82007c00f0541004e33080128aff19a400945738bb6004a2b5c6650025157e31480128ab3183c00945458cb2004a295c5f500250a6e14d80128497092c009424d849a004a148c291002509261248012849f093c00944d78a56135a272c52b09c900062af80008a0f161c28344f58b0e13d229dc5870a7514e62cb85448997165c26540618b2a0182288c5390a2115062c6854089cf15ac27345438ad6156203bc58100ed13ce2c0857e89e316042b944eb8b02150a03bc4f100ed139e279807680c3139c03044d389d60182000c4d30001135e26b800088c7081c23142b18fee0ac2057c02b015d1b4619387d28b170f9c2c542ad84920ab22d2c24f0ead168e12786d08b3b0b8c3b2452984961e4a0fdc1dd03f505d6016817482e300b40b84173805a05ca16ac2b505a90df615c837c809300a4024426b805e09aa134c02f04d1099e017826685a70ad416940bf805602fa05ec02b01790aa615e82a884c30b043d5405984920982018c03100b1015e018805685bb0af416e42df857a0b7a069c03301a5035601980d481a300cc0684187806a061a0c2c03503090e061608380889f0b0c2274451858611421c2c2c107090e0e160838284e7092c139426f849609ba138c24b04e1045e160811686870d0c03044cb89960002293c5290b3a16920dbc5a30a4d01fe03f81b690070e8c0a544e386da138a400c49504351ffe39285888ffb033c0ff47fb81960c4a1bdc46b08d2109a1bcc37b06f21cfa2bcc16303d513b61368312868715e427642a985520b7a1a0c341068608723c3c64906e6191a158c7fb05610316062830e88cb032c187446383fe07f406387868563118c23282b1083e0a8219fc33f067a0c323fcc7f907da0f8430047fb8492092c14247f98bee0f8c33a47f785860af423147f5873e0f3a3f9c40507691fc6056830e8fdf02b43f6c36d061d14fe0af83b686df0dbc181427d87ba099413e83030aa614fa2aac38b09bb13742aa42e786220c4c17383808fd71b9c285475b88221d6a3f4c48b0912103c26347e78f7209123f2c2e105f11d961af83488ec708040ff81bf0ec9162e16584810ec6162a059c565072102be05980af099d1f8e0b181908f87)) (q (ReplayFast.packedGroup 6 0x10dc21f85be887b1a4c21e84350b7d22a624984970afd0bae175808b0691229e007800901511dd60aa85f086a30d441b8838a899f081c3ba410d81ee0434079439d87de1df21cdc26d10ed0b6629686ec8563112439f416582ce059426741ef816e0c8c0f7407b8e7a0e4c17c401f898a0b64142828b003e015c03c807b073a0e6c19e82b0914b13842d544df8976137c1c548a385c21bd4398873d02360be4450c33d0701227e26284848e4f1c9c25c45db87a60f3c0b184410bb52266205848a890f131424346df84121b7a3a8c2090ea1222e1168447845e1cfa221c44708861cfa442c23f0f72037a0cfc01b0042067a092c1250ddd21fe1ff83d490971054245471f85c21b1232cc045059e212c32c845682d3111411681690cca1c7c1e5484b87ba099413f44dd89ba0c0a0dfc30f040206fc08e823a87ef0fdc2454819888a0f123fec4bb0dfe0c223d7c1df030208123c3c2cb071d1d263a481ec8e7b0c44186811b0112034225ac331013612d2327c7250cc9193639e856c8c8b169c2d0464382aa064a320c733071d0b9e189831105ce11bc08e87fc8a1b205c28683b48c7f08ac0f545f385c20bda2e2c131048515d613287f68adf029c17d801f01e515962b885a7096d152612c87968a2f072c122450d804a01621e3c3c708ad13fe399824289b70b2c1f5845689670b2c1938390895b161436b87d2894304bc1224483825e090a1e3c56f07890ec61e285750a860c0a17ac48f095909460e887a0800f182c28b85f302aa2214327860b000e102432085170be60f1c2ec83b10c9a1e1c04b81cd0c1e136c28640078c1611f4322847b0ca2001c3c382f511160b8c248825108e2023431f825f00420ee2128c47d0c8a11ec32883c70bb22214128864e85eb182c23e8645078e1764003851705ea1e1a1d8c3c7076217621e3c0070f0e182c23e8645014e029431f43b19132145c442864f000e1e1c305847b0ca2100c21c82f585e60584305847b0ca222143278251076d0bce12f80210779001e2e28819000e0bcc204864085e70bcc2608649097e1934003848305960bd41f8864a868f0cc425a42f58a2e17cc0ea800707b2111422b857b0dce1c941a383c7097218940b1822503be07f2179c899000e1e1c1d183b1096613fc17982f509420eec0a2847089ff12ac234854907660bda259c00709520ebc3cf888a876312cc1d884370a921ebc25744b3895a12cc24787ae800f190c442864f0c1611ec32880070c9a12fc11082ac800f001c2ec85170be6221432781d50916082c31284ff0e76192c222889a89ff221432787870a2e17cc305847b0ca2075404b84c10c9204ac41744b5825e075402382cb07d6038427f84fd09e614c42b28457048612d41c7400781ae001c00680a90f0d2066328847b0c151cbe369830e8a2f145c2e2c8850c9d16e642587668a93190c248848f111615242e245178816122c106860b0bb211ec23e86510c8a094428b427d81b62064183425187421ebc3c3872f0c9a0e7c32583a308d616e424286c505ee1304320827104a2008c324824f06620224188827c8f5f190c1af887e8e5f12fc24245178916182c1048625041a17643c380970f5e05340f385170a621cba3d7c48b0c1611ec32882090c4a1ddc32681d104561b943d785bc913b11140e8889b845616f23c3c7871133191423e860a855b10e425682ad08ce0ed244bc22b0e031e243808664912b130424248938dc208ac3e147e783961f9c3e2489186c61304257428186620a02275c4eb0acd22360ea860e8f5b0b5c12247878c1611ec32887ad0c8f0b8c1af82f884fb191c32482cb0f0e09f23d6c7ad04ae190412e825f04a2182c23d8651110a193c32185b91116171424783a1111a0b8417282f10c8e09bc12484ab098212fc3c386490c9a0c6c165827d0c960fc440b814107a5223632187ad04ba17141d0860b08f6194444582570c82221432785b90e6e22341db88170806102c138864d0be60be41a586490596075409582450a6a15a41c8838d06360db41868646911b2214327860b08f6194439b87ad0766190c12e85c50742182c12b8641029a192423d8651090a12fc326812b111a17cc0e8878d01361764447c20d0915223632482cb07d6075412285310a66143c279818f08ae1ebe0b18441088a0f4432547ad8c1611ec32888850c9e1ebc3d48649111622341da83d907e2100c20584090c9619342f9864105f60b2c1708647063609940e687ac911b1ea4321846b074221fc17e488b8c8610dc21f85c483df09940f74889873e0f4a443c4c50e751b6636c824490e709941158872910b11dc305488388de0be2440c32f0fad21fe1b385c48eef101c3bb45af824208fa16bc4f30a650ace16b82b2802b027c3c68245002a16ba0edc1bb028e06ba0ecc1db03b121f6262848507ee103c138487b845607b213bc52d0a6214cc37384fd09e60f14070827708ad21e63e284fd0a62209a277c3c7078a05a4277826690ef032c3984875835a052a05ac1df03c20922058c0b50162133a439c3e502d60f242bb85250f1121c612b83b910df11ac17d486d87ca099413f82c508be11041e2484f86e612da131c5530e4a0c0c13184b6838307040c2439d898a0e723e2c09d0f89148e204848c83df148c0f742b5856a0adc427865904fd21ae2d087010f85) (ReplayFast.packedGroup 6 0x1fc0108198921b0ffc20a827091ff032c47f848a9217229c3be43cd879a0b9a47fc2e110ee15bc1e688b511fd14a61eb852907a100361ad800c921310dc1dd48c388da05fc1e988c31169241e1fa839f0f4a11c40bf8889116b078445a400d86c20034004800f04961bd2476c8a70be51516004800f00221512471c01102c123660048160914f097c12e88a58542003c0088248911f0e8c238487f86c61c7a0bac50902e91c660ea87188f83096417f47b183be23623b1c3ed07d219da38cc3e90e311c6e1f9839f0f1e22ac378c2e306be1b1234bc033006e0c42345c033006a080a343c1d109411a0e0fa83d28c8304bc320823e8cff0bfc336c3af0955110e12b84430d89003600688e28c5f003445342e7801a0b9a156c00d0559076600681d880130034004400f801a003a005c00d00150046006801080ff003403f4463801a118a212c00d0849168e00685a289af00343784071801a01c2135c4d704d5185608b830e8bbf006c17f4583873e09742388495092e16fa27ac2f700460be2262c1dd09260e7c238432b86be0d9c2df408d811a078c2af4039807209b439881f707a50b0e01a83d28583131439c42bd8d721aac3d88678854b0e2c152838e817f13d405f42998d5a1f943514297845208fa036c1dd040100e61d2846b04da1dcc37a80cf00660cf43b1400d921a242434b82bd0582003434384c10c2a0a5c33f400d801a00e4345806d057e177a036c0390d16160c317806d063e02dc14c42bf87fe223a14cc0390d16160c00682bf058621fc0b1806d060a1c6a01cc06d001a0a6415f82bd119e19b420a832b0bbe04bc18f828b09f200e431780b70456037c452879489f30824245432b801a105427c406d801a01b4189c20d113101b6341800d057e0b0403686830f820a64006884b0cda0c4c22283dd12121a5c2608687001a212c33685df057e0b0437a867f0532074419542d785ae090a3e0c00d057e0b04244806d841201b230ac47d0c291c6e31f862e8d27130424445878256161a347c1dd0f81135e26b853c8bf3164c36b8250801b00342fc4583801a17e40bf83ff0b0519360ea83e90e35003630a800d08ee1a4a0c2c12f01a307543268786801b003430a406f8dc21f0a036c30d057e01b416080d0801b0a640ea8313088a16f40c2862f044a08a400381dd00de062418983bf08f61a5c00688ed03fa082c2ef829908bf07540aa88f485af0b5c22b43138d160fc44854185831207a4189868b07e20612189c8970531034618982e901a10a6630a868f121a0b0c15e82990806117c25f8906921b1a4c23b86148faf030c100439783961f5a098c13109b10a5e1b18396801b0774249829700de01b410f8101012200340c38204830b0afc03782c3079e160c1d2818489f3015427c4299852e0a6448480130d2d242e15f82c30fe9242623d8614920f11ec34b490587fa0a323d7c1810f5e039c0fe49038dc21c9443d89018fde12ea47fc20b0f6520fe41f882c91fb187c0ea85ee91f717fc0ea86b08c1f175430f86110c1e17ba3fec5ff0bee17f42f886010ba60dcc13280b70ff923ce2ff85f70bfa23cc30048f98c3e199430e48f782c2007414648f58136048c3c648f3919e180a478c23103d523461af8367103920063fb85a08b1b097c2c6443388660eda27bc1e50abd108e2118800818b0ba40624343868613dc05f41bd823207f40a581bd047521d60ac8151099921be21d84330afd147606f851d03e11cde0b18844888711ac1da41d78f1e095c43740c183ae110a005c00b0181196617087368c530e9c43a4583857e0b0c1ea427787ba09da221c3eb0cb10cae195858285730ae431442bb8576110a0b2c02d02c902c601580b086f30ae41bc40c1840e03023b1c46b11a110964628762881f0fd4212401f881e007a43ec03710f9013e206804e8fab0e7c3ea487583c621d241cc39f1071095621d8254873b10e41ce48ef886e004a2dfc6930b7d22de01a88b6915312544544529806e14a2139c03704e509c601b827091db051c0c3418f87be07540c748eb815a00e404b80f291d315dc288818e821b043406a48e780f200c2472c25705f51c8e39181ea83df05ac0f748e386b60d84008427d84ca0c8c13e48e18c22233c30c48df8d420b8435548dd86620c6c19385eb0d5621dc35048db84ca154c18348d983c215aa46bc17f1111235620683b48f33095c206879891130fd444448d382be097c1de450d873e0f3c4038295083e1432137c03704dd234617b82f90046022412748578dce215c0fe48cf87ba11141d848cd874a05ec1e848cb8aa60c0a429c2cd10a52326166838e918f0dcc1814119840204640fe48c5806600d410048c3833600740d047bd83be1ef2460c2c500720a1a069c09101a522fe116844b0971013e02782df82be068a155c2ab05bd22f635a84bf0d610c6635184bf0d3d0c5e1a584de8227044c18b869b063e1a6218bc32906321a92089c5e10bca0c5c2f140d38226034a01ec09f007a038245dc1df0302080245cc0f1003603d245bc3cd04e122d60ef824a800b0034002816091671ad4458c47b0c35151e0f08546884b0e7c0af815d04960f4a049c1dd073e0fc41e98807079e060424a841f084a11c440b83b5043e024c012824c915f0ffc24548ad83aa08f21d8c26506360dcc1d848ab8d26))) (q (q (ReplayFast.packedGroup 6 0xf64357844504ca203c32481dd02aa16f411281fd02c6063c3f583ca822300dc105848b05ce044413841bf84ca0c6c18140d1806e082c375848b01a2100c26340d181a20f3401b40d1806e119437584bf01a206fc105848b081223ca068c037041611940df88150416122c20486eb097e09641b985150636131406886b6898b233c2e3865f0d1a1d4a12cc6eb097e1a9c354867103aa111425688c2837f082c06582e111fe09642b780a5029206fa1fbc3f7098d119601b820b091600dc232820b0806131c2444465806e11941e6c20b102904461fe820b01960f341738111116e22e4101806d026d1196232884f0416122425f848b0932102428a88e108fa0c64467869888cb082c24582e7081209c2173c20b04c7032c1734037806e19820ebc09703cd03be23b86b2806f00dc07786b90c0a18840eb82ed025611ec3608263000e08a414b852d0e4a208425d86ab11be0db4232426385da098c46f84c484c71c6c33c831b04c5075e07781d70c0912be0aa87610b91075e49f86a0837711ec30340ef81de1de2088c0cb05ce22ec12540ef9256075c0778477000e044411481ba81df075c077803703ba12bc23a87b71276029c052812b00f211dc2ac86190c221ebc18e8257073a089436d861e895f03bc01b85930dae251c05380a500f211dc0ee85590256246c3d7438d888212f20ebc0ef006e032c4a380a7014a1cc417087cb04960c3c1b681d7071a0e6e29b8850871b089411487af0c95075e38e83a500f106ee37b885081df03bc3bc41119046182a077c037037611dc30e84750c2e1edc308839b0c320c74240892b07b20fa442c81d6812b250c2c9407988ee187201bc0370cc1013606582e700f203cc0268270806f02543b780370222001c11480ef014e06fc41786aa81df0efc17680ee850724f43604111806e1dbc04a8283014e04440dfc0cb05c21f2c0df81fe850700dc141411188ee186430581110bdd00de01b838d095e18121c6c92b0ef200dc04b876f014e029404a8149071a0c7449b438d8bfa250430c41498926077406582e100da231442681490e3900de0ee876f012a0efc03c8273006e1aac1b987ff0d8204ac1ac856311ba19e41c6849b085210c438686bc871b16642cf87250ad21fcc1c686bd058a095c20282848ac70d641b986ef0ac2158c2a987250b360c0c3f9849b04ca1af4214870d0cf11ffe04a81dd00f200dc3ff494788ea24ea088c3e302211dbe4a2876f0c41013602688b4928b11dc3c14079819603cc0788079084903be00382290d4221442968725104209643554095812a181407784af8256188404b861481df025431080ef019612ba49ec47b0c4103be49c80950d42188407784af927a12ba4a1c6d70a2d24f604a87ff8d560dcc49c86a10c0a172c33186910256145c29687250fe61af421c870d0cf21d4e18d893c8e1b10140eb40ef877e03ba04ac939012a1c3407384770bde185c30583e30452044430c885105c214b4271c4e3061d1c3604a828392720efc23b85ef0c2e182c1f181110c32096606580ee82230c7441087ff090103be39882e104e20c3c17c82fb067a0a0c1c0811101dd025649c84770bde185c01b80eb014e02942ac892b02560f8c309860d0b620efc04a82730c320dcc18e84810b2215a41c782c5127a1c6430887530515025624981dd05c2223a01bc4770bde0f8c01b80ad019618641b9831d09021c342c44037925611dc2f783e31272185c0ee83bf092600dc30c831d072d00de04a873105c211c401b8271061e0be417d833d06ce096412483a70be925060958614927f028c310414783ba051a1a6c37106991f2e23788b50f9520661ee881891c3238430f484f8c3a11f434e4137821e04dc11d46618cc21aca223c26506e60c2437e85a70aa61584095835102520a9442784bb117e112422347f786e609943fb8820927b0dcc13287f706e60994181812b06e6156c2a986d70ac208fc2d7835102520a94116873f0892213a49dc4770c2d112e13283b10fee0c0c224844b0976154c095822f0ac20a941a881290e7d162e126858a92730bb423a8782926f0f8c1cb493588f61ad2499c4790c4512be23d86c0830f12c425784390991051e0a38186926311dc30c492f890211d41f1869c925310e420283b68377164c36b8928828f08140a3821a830f081410d81bb030d14a60e1852890b711cc42d48c984de2222094c1291191198623b861a8b5f08bc2d742b7856e1982496c553048e231c32b492b88ee11cc311492983961f4a269c4d3105a07260e482428ca31ab44108650924f04841c54925873a10e402c80250fa9248e359835502561af40ea892189fe1f32068c12b01a114361f8850c905f20ac428426382560dcc0e582450a5a14d42b4839f0f0e098c1f786bc8c2b072c4174183830608dc10240a38396055409580a30f1902560f082e9019a185404a4913874a244a1e6c0cd079a151a2b9c009002215ca0cfc20702fe067c49047b787da1eda490c889116a080248fc20702fe080a3cbc25f0f2d24763d8856b030207f248dc225047d15ce00785729233110446143fb83b20fea48bc2070b9a0804101890f0f6124561b085be922706041e9478182f21e0209bc065026d24462cb88a69187075426d419f8096081c0bf82030402230c0cf807f01d9243e02588b901e6) (ReplayFast.packedGroup 6 0x186c0338935024e019c2ff80330c6a1cd435785ad11f6068611586e50b7a058c121412780ce03ba075c4990d6222f439c408d8fca0bec12b82710dea0c4408d88a080db07942384067806603ac036803300ce1824115808d051614b439285a10c310236019860904560b840934067811a00cc223822b00660234223806700da214429681a105c20312046c033011a03ae2f8806d07ee17f40b385f0811b023401980eb04c318640d1c1670c1103ae046806701d608ac1c481a184561b84392863f0f12168425c816304861a9a075c08d00da019c019812b01d618dc2d6863903aa0c9c1f8873b073e09bc3b6878f04ae053425180f985fe025c3c640eb8256145c29687250c660dcc31686270b6a0efc13987530c561fcc31c8257081210e425f870d051203ac246408d80da019c170803303460232062c22b1205023e1d2808e811b0b843cb808d000e0204200852d036e1c9410b84b9097603e4220836d0dea0c3c06285810abe0e8c0d08637102a0fc439d80e707a21f940a084a3076d06861df866504e223bc0c5c4090f1d023624982e10f2e062c46887e5014a0234447855e8317124c1d0859709ee023e0f1871c80cf00cc033818b0342023c31d86ab02cf08ac098408f811e08ac23985cf02ce1ab20c5c3fb0bde1194033818b04c21aaa0c5c46500ce0fec23a806c82cf0dcc18e85a10b5616a42d386d70a4a150c38b81eb0f120dd418187b70902059c15b818b0b8911d61158619063a16842d585a70a4a1c5c3c487b70902187430883d907d2095c42c877c88cb0fec019860880cf019c0d0806700da0b84019808f034708ac093c9030711019e1fd85ef06020fec01986210c1208ac03381a30f6e0ab2033c22b02d60f8c03387890f6e1484370851f025613c429685a70792049c42484bb005e099c1bb853b09a50ab630e82ad0c211006040885087f710041fd8033073608ac23b88130d55112e23d892b0d81111e23d863c880311dc30243fb806601b41cd83f784560b8409583cd847e0eb6481852c873711dc31d432787e20e7c08c8807086e205a15dc30503d9090e22083f10e1501b603685fb024311f42f740a3857612e2036c06d014604840e986a308f6185a0e9c47d12650486193836d06e6048434c822b10a214cc279852d0dc221ec3c4863f015a1a740b184ed0b5a0fc41cf866f0d3e24641e84121864e0dcc1b6812b06aa11f415e839b0456187430c812111fa090c296853503a615a42598610873708ac380861e871314b42e4432784560e6a051c033014618c218dc44503aa0dcc1bb824305ae14b416582d10dce13ba051c03301461822173c8430c710af625f87388483079437442018e761872090c61d0b5a187a04ac6ff097901fe25f824080db0804036822b00fe1a842e4852d0a6a1b843928569006e12e40f587890882058c35c82bd073e0c9c49183ef07a101fe42d806d006611d403f867d0b8208ac34c81210b4101fe095830100fe0ab433780950f6d09a6095822b0db9048618e8373045616ac2d485a70dae14942a18717125e1edc24083bf060607ac1348167031614f4090824283a71b84173407f8cfa1704115869d02d60f8c033807f0f6e07ac29086e10a3e13c429685a7079212ec1338377071214ec12181d309a50c5e237872e85cf1b4c27642ad84da0fcc1cf8805023224a2145c22b0b91098e115872a84c308ac409425b83aa13fc3c3424188060ab2093c1d3024e090a100c5fb08ea1812098c70f10a104860908130838315e41e841a39036164a036c03300d906863bf86048293061c41a84690922229c17e407f8d4201fc34e41378ff21ae41f2867882330f4c1e78141038102ae0b183d480cf08ac033408f8c7611cc31e4081845608a4312407f80ce24ba036c63b08ea18c2033c5d10b1100de1b98728806700dc10388990cc200cc1418033125500d63af80a7049500ce01b8035040e00cc033806d0d5604ac3c1807f06361c6c33c407f8d560dcc0bf8917018602b410387110a5a15841c5834b00fe07f448e846f09e901fe1c5834b02fe245c0638207044a09040e2807f00a2039403886d50a5101fe0bf83fb03421af420087870cf101a60bf83f500d101b601b82070066019c4a3893106e60c7423b812b00da11bc0f081df03ba156430584f504520c5a036c17f040e080408c81fd018601b402580510ab201c41d2852880db081c0bf8201018623242008069881e133a033c17f040e032c1318547123e1dac487824a809f0154026c257081a0a2201ac037040e00cc01a804d04e60154103840d0f020a2c144825b0ed202d406180f501021092026c207009a081c02a80cb01ea00cc034813700fe019c027875f029101a61038055019603d40ff820308de1f2c0be830f04c2013a033c40d040e015406580f503ba124c347842500fe020402781a3051a02ac1d6808f08e100d601b820704e2098c01a806706e618842d8860d0c26187430886c707c2112a033c27100ce11dc35c8679000e23743fb406786e609c410381dd08ee1a4433185cb0d7219e446e8265088e02b40ff8225100100d649886aa806700cc01a806700d21a2c036823a84b3167433f40d191c2187201bc0d1006e22ca088c3f7091100de01b820b09161024068861b006e082c08886a5102a19cc2ff84990416122445e81d50916)) (q (ReplayFast.packedGroup 6 0x21cc35441d7888a075444b83df101e001c24987750d9e10a421f843708aa20742c286470a36075a13cc0d90142011401982790c0e0ba431e889705821afa174c3bf0066082c36882c1091609c433d86bf07b221dc22281d50d5a1e4c132800703ba0554406822505d207f213cc0d9014211ec02241f385ee0eac23841c188d2125424b81a1914e0bda022c033008a187440a82c1041623f40d0860882d31e8429686e10e4a070425c4045806617bc1df80450c46130437582c105e9011601985ef008a0b0430f4045877e18342d8844503aa225c1ef860904161b44138861110ee18641328169078a111437385710af6169c22a84570fe610ac21782cf06f100fe01f804482431304244865901ce1cc2050c0d9024200cc00b81f30c6211ec35184c10e761a7413c840b014109e62fd82c1112e1a7a0f9c03304161a4c3c2412186ba185a06cc0d90ba604842f681f30bc60b242eb831902ce17920f9c0170bc20b242eb822b05c20af42f4818b875a1b0a07cc2e10cb22254486873c81b317540c481210bda0364107881504f1036600b85e1087a179415e85e903aa03e41b3835f0ae610dc1d0812b048a14c4299850f09e6062c2ee88c307d6110422280d90bcd03e600b85e1057a17a421e85e50886179c095873b102a0af42f481d5048a07cc1f585dd0f4e095c0a680f883e714cc27985310a1e0e7c1f883fb088203641e8849d087e10dc0f984008887005c2f081d507be111425683fb89b60fec22a443d802e17842608363090a0b041f885e90bce203c2ec81dd092612ac1d4843f086e100637c857287f71774214834c85870b0c04941c18882070213cc84304f100be1ef81d5088a10c422a87270af6089442b402d805e00b41e443f78c42185430243c18dee1d321c4c6650d71042e0048011109902f63c88233027e042c28484d5042e021c05e413f827e23c21b2c44508aa10a4258435d802e18820c2c33103090d561908574837b077c0de40bf840e02fa001c003121d067e1fa819e82d30f7c0b442ad89860ab21a9c229105d0d3620484428687077c3d74137831204da0c1c1dd03050ca621c886e864f209425842d380c2152c222810508aa115c15382d28637005c49c420d8bfa225c319401788fa005a050c20d0eb1005e050801712660c662058894860f193c3a742ef8f861b841fb412188f61752050c0a1024109de222827684031cec193860083a710dc29540a183a6005c26087c70402048c10082ef01421852177c201002e184416088790c3d0806100801703a6130439c420188fa074c17786090c3e005c2608897040109e62f482790bad0bd630f8609112e1872177c01703a6130437585d485d3058c47483ca803f21f400f4173902e1eac1e8413f842a04fc0b9412d8fc60f4206cc3f1073e14e440b4041825a218c020853109fa143c41880d885a307543b242ad90760d941ae85bf087a0bd20b5c4c302d50a8e26184070872168c1da428b8d26205435d424787c20f943024235848e0f120b5c4390b461dda084c3070aae13c4082c2651031022e045821e817f1a2c2318051026a03da059c6e10e4a23c439b84b8813b15a4282401785da0c0c00b8932805700ac1a1404985d2033418740378872101c230401785460c0c30d80370bde1dbc00b8225045608a43048007041207743ad81ff0c3e02b404e81d10f921ee425040178bde04bc00b861f00921ccc11f401786aa0274097832908a608fc29785310a6a140c2a884fd0ad2042400b82ee80930d5404e812f06520d34145839102d61f341688611082a012427d88370a9d012630685b10e4a028a00bc017009100de15183030c3604bc19486130b6206243b7831911fa187c12280b30a5e14c429a86110a0613f42b4809d06aa08d401b87c9055a0414145822b105a021c05f4319825e12fc18c87c50f16184218cc4fd0a62145a156c3030c3604bc19482750c3e062430d86130b62137c1b9831b0c32187440582ac854700cc18185d484f3225c2f34075918e1bf4322404986520bbc1c880e100ea0a8c13c82d5009213942a642b788160ada181c785128a00cc24c847d0bc20c0c18c869f0d3604bc04d86150bf61044242430388fa1a6c01985e1128a0c0c0e8822b11ea18c40aa82c90bf50c0e428852d0e4a026c09781d10c2a17ec16486310e46058c18142bb816e0aea18dc3df06350c0e2de866508820c0a164c2091131063e20a84f882d70d4c164839082cb029c2d2412787fe0e94093413182d6063a022c04502c900ce09880330c350afe2938214806704c4019893480cf08ac3708725078100ce098861b026200cc31a822b00ce0e2410682bf0eb61abc358864f07ef14b43614389826203ba193c1d10f25098e1d08908826304c40338263041a0c5e2458389091104c6131813106e9098e03383130066019c19383f70c1218842d9822b0256098c11f86190a5a14c417086e10e4a1c5c18b86110a92095c36285a511aa0d7c412431785c208ac197848107ce0f8430f861d09760e741cf825d06da215418b847087ef019c1898130873718dc31c8633119e18aa098c39b04560c9c1fb847702621aaa1cdc0330735045e08b821e8713104426343758c4611cc31043278ede0c4c03343038e261a7215bc3a1086e0eda145c377124d090e0e88920824f05ec1e9406780ce) (ReplayFast.packedGroup 6 0x102c27c8609045607b405f861d073e221c3d2861f04a214b439284b9088223342ac806d85ca01b205fc40b09f218240c4889d017d02861cf80b3012714b4419403b83aa0e7c1f8804707d600ec446402f805e001c114803f01ae0b0430885ef0c3e23f4023880f07d608f430e85310a660fc41cf850f09e6183c01dc191029a058c0b9402f835200fc01782c100760fc41cf80930c0617c40e8822b02d1024e1f8839f012618e411581cb047a14b43708725097612e41b68441079e0f44137816305c21fc40f8409387e21cec0ea839f077e10c4049823d0a6214542de850f008e0fac220812c81270754115862b0c5a16d402383eb0246209c36c85310a66053c28784f30322116416780a0807700ec3018601113a17c201dc03b0d6e18e411585d10e9d00ee0ea8431012619d4344865d0c6e0fac11587a10a5a14c429986e10a1e13cc01d8459059e1572049c43103aa09c444b83df088a1cb4315845506da15ec37a86e7020a0832017c1a9058207742d985ef0c3e23f401781ed03d60fc41cf847105c209bc341809283db125424b81c106c217d20f5c61104e2187422283eb08621cb422a836d0af61bd437387dd0c3100be160861f03ba2054017861c837b0db437a41a98f0a11e430b41a58636185a04ec8490d0a16a4097809c833308b4058827c82e3048c04d8761047d059639286e112021e4205ec12f0179058618287c2827f07542dd87cf090504e61b7834f0aa903961c784eb04fd038e30c86090e0a186a05fc61f0bde104444f40bd8e861fbc442407386620c8c3524045802e185a01fc03f0bd600cc02280730d7a082c1b180be812b0e84219408386b62452039c073029a00fc2f580450b9a020c04a86050173095c206876d02ca21c204ac1550c41020e01f80450c42082c05c86050bd600cc1b180e30746020c072863b000e08a409c845300e6172c331822702b6074429687930dc206dc39280bd0f2208cc04a4083807e02e430285eb008a00cc105836301c60e8c2298073029a078c0e8813f010618ec37281630c52052c0d4844f02c21ae41fa88cc82c31d5c3d0408386c6038c0f18493074619e42e681eb040e05e4355826f0296235c0d486b909ae11141ee82650c9e15ec041413f807e02e430285eb008a00cc105836301c60894115863b040e1ef205cc03f01721882072c03f00e605342f5820702f206f2071c1bb0de615aa05cc15500e5025609f80b9099501ce01f8095041618842f58033008a0d8c37981bb0ad605740b586bd00e618ec11586c303a214bc44d86cd088a079c35c80970f3a191c4554095807e01cc31d80450bd600cc10583630c0a025438d86c50d7211a444b82e90d790256039803f0422181431d80450c4217ac019820b06c619e404a86bd017f0ba42498278812b08ac0ea83eb115a14b429785310dc21b34287887b03ce23ac0c94073807e17ac022803304160d8c3798161040e01cc14c80550ad610343c0407382c200fc2f580450066082c1b186f30cf207ac355826f0376235c3d8856b0d7205e40ae83a304ca05ac0a586bd034a0f740398095000e0afc4204095807e058410585eb006601141b186f3037615ac0ae816b0d7a19e40f586ab04de235c35c826507ba1ec40bc83a3029601cc327857b088a081c2e684930352135c0e8808386ca115c10c82c50ece0e64056836d012a0c2a039c44502f204e401f85eb040e06240f4804500660d8c2e686910b960894114822d017e1d9c00380c701ca038c0d4819900e2020c0398399105a0db428381710aca0f2a0b0c03f0bd60114310803304160d8c379860502c20a643d8856b04ae1b141d182ff08d20b8c04b88ab095e12c41dd822503da088214cc0a70f810586105803f0bd600cc14c816104f21af4105829902c2001c01f85eb008a188401983630de606ec2b583a30c0a075440787b50b7a1ae4297844103021b341eb81e704de025c32c4161807e17ac022803306c61bcc0dd856b07461814249816105d209bc35e81d505a216f443286b8853300fc2f580450066082c1b186f3037615ac33c8605044a08a4003849302c21aac13782990d7204dc13282e90d7a07542228819078e15dc2b882c50dae169c28b87f3023e219a174c4c310790a661a181811226191c17f83b30c52229a0ddc25f037509e611082ac841700fc14141ed8282050c3a5820483d721dc065827102fe245a0ddc0a705fd05860ee82e110ee17cc090c58304e103661cf83ef0faa0ed448980bb804a0922050c22d107d01163b7803f81b20c4c05080d9008a00cc13c820b007e180439d84c1037500fe01982c1008a00cc0b084c10b6e1cec344865d0c6e1adc1388675045607543d0812107d614b429886a70dc2143c0f581ed017202ec01f864282c301140b0847b0d7d0586022803303aa0a64204825708f61aec31e873b073e1e9c3be814d05d20d6c1b083950afe0a3420f801d02c205041e842e985fe025c3b087a085330754019829908f61aec31e873b07e20e7c11587a1072614b437081eb03da058c05683d30e0e09ba14cc47b0d7618f41f8839f04560a64180826f05d10a661768299012e12ba174c807079e0464145c41f102d082e0228033041611ec145427981b202840228033077e09e426086eb0b6e09c409082c103af075c2f8889d0c05075e0eb86390cee)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c09f8281068e1f4416b801901320544222826a826f124c26083630d9e1cec41e8137017b02f4308413788520494093c0bd0c3d04961f581d5047a14c4299850f09e6223422a844502aa1872090c3030c2d044616583730c8104162ff80d1825e1c0a060c0170d3502fe00b869e817b05540b840ab8c32186c1b9812f04b50106006803f01ae0894114822b000e010420580ab017a22541708093114609c41cf808f0f4a02c638e81e5049502ae249826f002e02ac05882c90c5618cc19180bf0c6a04bc1b980c1097e20f41a588d101360e2c15b856d029a146c0f340c184de102c1cd839f0f4a01b205fc49309820d8c3678139107a10a431b863902460f7422281d10f5a1152058c631060613043a84041807e0034114800701ae01040728093041e1a4c050c81504e2228a049c2e10926077438e839f04e207b41b180a0808300fc0068229000e08ac06b80410be218ac319820f012618d41b9818505cd024e01f80d7001a08a40038041041e089411580e501a21304243873b03ae18da020c22504560394068849301ae077408282bd024601cc0ee826f044a02fc47980410cee1aa435b86b1008e0dcc132809b01c2232c27d404191e6048c039822d044a075404980c10cd6194c338809b11ea209c00a804102a214c405884fd01b503060ea8073008e0ad425a81d502461a9432d86af013623d422280c1002a05440cc410589820d8c3678485087e10dc1d482590df218ba068c4930c120774082861b057a09bc05f80d0820b13041b186cf090a209417181f281cb005c2fd861706060b0422f869e81bf026c30a40bd834a0c0c00b8693041218c2055c609041207743ad87d901a21a4c30d409d81361402006c00d050501ee0a7813b031a0f640558136805f0b840178083092a165a017c2e10be60484092400d807e00bc00686b5025e01ec05e80070452027406f863d002e1a8c17081650e41037e1048316817b1ad409780bd059218f400b822b0d460b841e640bd8cf61ad419886ad01be02f431e40df8d6a1ab41b9826f0cf6082446b81dd0d761d0c1328373066204bc11281fd03fe058c05683090ab6155c2a984e109e2158406f838f04f60f2203dc02f001a00fc303807b01ca001c114867b008e1ad4198812f047e221429680ad0e4a188c18184bb05c21fb2072c60701ae039400b81110d45039635a867b03ba03941f8839f020a1a8c170848508e2131c24a84970652242a082c12f0fcd039600b81ed0d4501ee01f802f001a1ad403d8007013b1944114874080f7005c35186b50d5a09bc33d8047066204bc03d86bb07e20e7c1e9816303d618f411580b70a3901ee35683730cf6011c198812f0b9e199c34a826507ca233c0f780e507621afc31e82c5058e0b342208449080607743a1812f044a222c19b836f0652156c23084e10a22071442f400d805e00fc06b80170d46003420584f90c7a08ac08282e1090a01ec138839f0f4a049c04e4105805e003401f81050d5904e6205839f110e22bc4448807079e06541454105881613e4371863c801b00bc01f80d70c0e003431e82c10d7e225c35d820f1029027600381650e9d003601780170d4619ec01f82c10d7e041400381dd013a04e4138839f001a1cea09cc2e10f4604941b0857f1152165a092c1c10141027633d826f013a1ab2082c1d50452203c11e86bb01bb14c4299850f09e600ea04ec2c10d7e0e1c311809d05a21aec1f8839f020a205204ec3230d7e0fac0ea80470b9e199c34a8225045e08b405f86bb088a0304416809d111a04ec0ac88750162026446d84fb01b90276285850f0dce15f4169402f807e06a4017809d0592049417088b108f61824096c22b075a1bb2092c2c900e622c423d81198c12186405ec22b0575027601781a9007e027400381bf017a11ec30883310c3502f6170847b045217bc308861b008e02f2067c2e10d2e1cc437a80cf019a0cf41a285f309ea092405a888e813b035c092809d0223228c138820f02210276092826f013a0fc41cf873b079e0464263845b102d027603980d7013a1ff40b9874500e6035c04e87fd025a05ca04ec073013a08ac117822d0be218ac31385b50c6618d431b8047025e04e2092c1dd024a0b840f683f1073e1cec23884c7092a125c453877d05f60ee421d802111c507b6170869703ba09c404687310dea033c044833d092e17cc27a847107460922092c26f024a07ae0ee83f1073e1cec1e784c708b611343be88a7092e1be2092c47b024901ce03981ed0ce504960f5812503db01cc18f867083d719cc0398124837f08a423d88b10e860dcc30c4191892e11c2096c5c3025e1bb4296852f0a6a166c2b4812c82e719cc352863503de1aba0b4c497114d04e61b9826507ca04e407283b1058e0b34158412d8e4a12e425d8359125a168424d83910d4e19c420d88bf0571049630d812d0bee17f4300837304ca1374092412d8396048c122852d0aa6184430c861d06e606fa017c47b005d049e137800d03ca078c125406d824e201c2af849500d901ee17086f500f61212082c3d303ea02fa006c2e108e212540e08393001902fe1cf83f10585028617087a30b2e23b2049c0930c020fac33a409387ba0f7c2fb402f835200fc017840b09f202fc00380810c12028413881050dc2024a082c7910f8602b43988618817f) (ReplayFast.packedGroup 6 0xd2c43483cf0d8a0bfc17280210495011600087a704ae00fc06b82250452001c0ee8423008607042ca849706c218ba021c1dd0846087410d80d30286060c0d74041805e000401f80d704e6102412b87c7007b0a24142807d00ae0e542ef402f8f0a0112006c0010446003400b802f024100e63a38006805f102424284a5094e0d3200ac1d10c05004e1fe8038801b00042db8222800300fc00680130cc6172c34886790c42010400a802f000e08a400086b3025e0cc4376852d0a5e14c429a81b70e4a1b3427e8569042e085425c84bb007a011c20e81b306e20ae41c8834b008604f40f380970291010e2668357051d0006009800d002a010415686bd0002196404b83630c4200bc003822905c21b0c25781d10a5a18143c98165024e010c35c40478132021c06d4043920e18ea020c221005f003400a803f0026188400086790246026c01786b30662011c37681710a62053427e80db015a010435e84390faa09c43984041802619e401f81230c42026c01786b30662011c376853109fa038402185350ad20d4429687250b96198c02086c906ee028a023c013005e1acc0238621007e003404d81230926000400a82e10cf20894115863b03ba241c38e85970d7209c41d180590d7a101c21c806d019a234c2b5406d83ba081418a81db022d0166198868703a209da017c03f00260034000801505c2035c1b1865909ea02a40f2802e808f004c310803f0136048c1fb401580261dba000c013001a00fc3558015000e1d1c3598047055a000435e4047802a0882000c001002a001c009822904de1aac01f86c303a21e4c29686b900de235c31d4001802a001c0098621045209bc35586790b96198c01f8605008e20240e58155095e203429685310132027c22086e1036e143c03d87c3042a064c0c68001034e091c0ba401580260054359803f025e19e4355832304de1a44331862102ce026c31d83f711ae1ae4132807506460dcc0368265013604bc02c81e702b6054c0cc406d825e010c0e782cd00b604a403b856680b30dcc4658512802b00540098621007e026c091826f0d5600341fb823f02e214b40a6872500de05ac31d86bd11ae0e2200ac013045618ec310803f001a026c091849304de1aac33c86910cc60fdc46b86b9002a1af4151843902d6130c157815f0d9e016200ac09b02460c8c0e888f5048a00540a985350332010c167805b09cd010605586b280530d4c0034013801a126401f80d70082004c050802905c200ec44c8209114609c448685ad017a0e7c3d2806d025e1bb42968725018a12e425d862b0c7211041b6833104862334187834b049602243f2406d917a062c31a4067811e02c201dc4c10912082407c40298142004c020800d007e03ac0398029000e00ec25f85ad0dbe038c03680670ce101b6068809280cf1a0432b85c30d4a18cc353812f0dda1c8c296853102da05bc370872500ce13f42a08791097212ec01e844907860ae4057804304fd00ee039826f007602fc06e806d02220bbc31a406d8d4a18cc036812f0e46058c44440bf80e609bc46b812500db1a9435386ed0dee2102014c493017e01b425f85ad107a0d2c1b3835f024601cc06e823f027614b429a80290ad20394384806f0c69039632b86a50c661a9c2a2838b07221c8c20c816f057101b605f8073020a0394205826f026e0e7c3d285db00d904de08280730249041613786a90c6604140e8888902c61b9205fc07304de082446b875b020a049405f8676824b1b0c29685350e4a15a4408812f06e61e543c38674820b19c435286a90d4e074409782cb07ba111416b40eb80260c640064093812618d2072c6b1057618e206ec62b00e619c415d8672817f1ac435b837304ca232c16c40bd87fe1212049c0b7012502ae16586408143004c006801706320482049c12301361d22009c041001a00fc06b8013017a17dc00b85fb05c202ac15e85ff0c0604bc19882cb0142024c067800704e20a5c32083f1073e2054296836d0e4a0c3c25c81f7108902f60098041001a00fc06b809d05c202ac0508093019e001c138873b0a2a0af402380bd0d6204bc1988297110a14b405684e2817b03743da40a1841e0282055c4c1112a0d8c2f981270cd90276072803e8033005c09040138082003401f80bd000e004c2fe80190582041200cc0130c0600642608200803317f42fb83230bfe04bc09b401384de004c039801901561bb404e852d105219c2055c45301d5027604e80d1008e10e425f8403101214b429886e70e4a150443684b90d5e11043fa409d8c321a94376853109fa027200cc07300760064338867310561ed201dc6a901a21ac200cc0ab0f6a0064407852d0a6214cc392850f09e6168401d86ae80270b0426080bf06c61cec09386cf0852004c40781250ce9004e2608363024e1b3c21b801305c60bdc1d78484824f11a42478491034102fe00b826f017e1434407869c817b02f42fb85fd0646049c2ff812f057a04de2fe85ff06e617dc137860311e61e1c1f8839f079e04dc2b04127802e17ec24984c106c61cec41e8601060e180a05ec0e5024e02f209bc7250719049e09b80730926011c09384bf107a0d2c09dc123047e14c429a84fd0ad2038404d86190e12186a093c127026e01cc055812303aa0fac02381550fa100660ea83eb008e195c2e186a5025e)) (q (ReplayFast.packedGroup 6 0x95c05f40f983c21f5a062c40d0f7502e612b80550172013c0ae815f00da031417080a505f5033e1d180ce81df01bc23840eb8872026a071c0e30c35020e04181df08e1039601a806110ed038e00380ee81c3031c03840bb85c211c202bc0570175011602b80448173015c05c40bd80ae02f206fc0570b15028e02b80a2816b015c05a40dd80ae076206cc05701f9034e02b80fa81a3015c12440cf80ae093a066c0570535031602b87688183015c12640bf80ae1692038c05700e101de0458076809b015c148829b053a001c02685be8033104c16d8018809b11dc2ac4047808e0132033c067009902ce059804c817b036402640b791ae0132034c069009902c6492804c815f22ec02640ab923e0132054c9070099028e0cf804c8143103c026409f900e013204ec77d0099026e3ea804c81330e74026409390720132048c79d0099023e3d3804c811b1dcc026408b82f60132044c1810099021e136804c81070e94026407f82fe013203ec3f5009901ee1f9804c80f30f5c026407787aa013203ac3cf009901ce1df845080df0e7c026406d877e09ca030c3bf04e101661df841680af000423b85b280a7012c16f401b82f2006a026c07900010126202878e80870bdc42e826305c6010a023c39f0f7d00d602a8207019621dc3b5803501e5011605c840d009e1e940ae824a808710fc020c2a1002200240078249049a0bda01fc23102c900f624a81688077000423b85d4807311dc000400788fe001a019c10d01e500560e58014805f05040a281fc805304d4019401f85c6005a00ec1e50115006e0ae819a8033014c14340178542003c085401388e60002006c61d04da1862000c0190002001c12b801b0c7608ac01f8013001a0d7c19588ab0742098c3cc81230f1e0534302823f080a0fcc29886bd0d72143c098400d803200040038257003618ec11580130e3e1aac00e86b3001a1b1417f82e3012e188445584af002d0076003801b0c7608ac435803e8037001c01f80d70002004c00c801d0d6604bc310801b003e0d7c19588ab013600a200dc007007e035c000801300320074359812f04ae006c170871f05f60cac254809700531e641fb401b800e188401f80d70002004c00c801d0d6604bc12b86910b9609d4355831f06e6026c1fb840d00521af421c83bd029a23d40f38171039e071c28c822f00c215a400d4029813604bc12b81d10d0e23d42988535029a13f42b487a701c20e3c13988c0803f001c01f80d70002004c00c801d0d661c7c0c386ab092600e200ec25706c621fc00686c505fe11bc17282e311560eec46a8021042615ac0a0881e8037152c18f8373071e0a9416a4019800e1e0a00bc8d50c09004e0038282801b11ac1d080830d89001e000803f01ae001c20a800d00260b840c78485002e00ec451826d0e3e02341b3835f09461e6431740178002001c20a800d00261214170884b007e1c7c00d801708f6006409686b48033095c1ad8361072a15fc14687990842065c3b640178036003400982e1007e188c00b812d1161005e003800d0002006c115801305c2063c01f80d704ae0bec39e826d082a227c1e088f88027001c0008415005e005c44a8120801b00040038415001a00643ed884b0026095c3d3877d032a128c20782e50d89004e003800d0002006442587db002600fc00d801f1166095c09c87a702be05740cb824b120a0b941ca86c48037004c00e400d8002001c20a800d04e6006400d803d04ae01fc026828500a60aa4155834c8037004c01f801b1166007400fc22b003e21ac356401f88f6186418f8118803b18f423d86088037000400c8273000e105412b804d050a095c20a848509160e540cb875d0d8900660098017007e035c3188699045602dc017801b0182044c0b040138002063c003c001007e035c003820f0da1001e04e80070002007c00c80130cd1006604e800705c2000400f8019007e035c20487c70e3e033c046836706be128c24f82f30c5e22d42cb4007800200fc06b8007041e19a400e4007813a007c00c8001003a0ff400385ff0bfa00a424981dd04ae0e7c3be86f9087e074a003c09d000200743ed83fd0032003400382570efa128c24e86c505fe0b8c04b84af064d001e000801d07fa027400c800d007e035c1128229000e124c12b87a700861df200ec03f01ae000404e82730812007201ec363112211a4247849109ea0bdc12988a4803f006400dc5b70001006600c801b0c4600fc35a812f01be181a00cc001003e00fc06b801b00321fa41078013007e006c09180d70002007c00c87e9041e0b8400684090f8e1c7c04684c7069600f411f852f0b3611ec24d861b08521d0c179836d009202a201ec001007e035c1128229000e07741a0836b04aa10ec23382f3043a051c04880a88037000400f803f01ae00bc17084090da21f1c12b871f041e0bec1c9839500920a3400d80a8803f00fc06b8001003e00642048257003a09cc24587c70f4e1df410784c708b611741fc88f6803b095c144828500fa015c00e801b10e1007e01f800101ae00bc00f820f0cd209cc2048257007a148a00fc0410c0e000401f80d7005e007c35f81d50c46102412b87c7007a09cc3d3814d11e90106000803f005e003402083fd04ae1df4022874d07fa095c3be8429073e1e9c296852f0e4a166c25c849b0882) (ReplayFast.packedGroup 6 0x2ce01c8086805300a438f40b18162027a02fc49700bd02c63b1813881430b8c05040239106008c2f940af867e009e013830c815b0294053855880b7016c083409d80721822024c0490be9002e23582e10015012614f8295025a10d4094834b083216c4306812b07420124308832f0f6e164c2c886d70ad2214c1c8838b058e0d4415c809d039102ae178825f016a2442034c03900d202aa046c039011a003437d859280d300e40ee8609045601a2055c60b045201a601c808d10c20032030c0390c450176428823d00c6074404f403d86661bb4115871500010096308803d00de0a4c249827500ba187c03180eb013202c401282e301a6028405d826080bb00f4037849300020524171835f0142182402e85f900190176037805d064206ec30c80d3017500f619b860d0b620004056861100c20f8401e844503a201a422b8455059e0a9c216809d0b7901a60a480010af615f43928717001a0c843f981bd0c3100f600080ad0c2218342d8861f00c60524197800d0b12164c2c887250dae15a4428812b0a2e08ac2f7860902d600f40558068815b1bc40a440ab86be0b8c27a406980020f8419b80d90b020db43f9809f00c6220419785af02560a940e381cf00d212da01ec14902ba05e431483a30772229c01e82e30095009e0138310809f081c02740a9892e0902022c3a101f500d601a804480ab015405b830104dd028e171810d05f102860ee81908103003c031892a80ff035c23b805c80e302042de4063800e03f40a881050edd014617088e4808b095c3b88044803b02dc03e807f00de02a43d2801c809f013c07b80f100a20382018c03100c601c204fc007001e1af204ac3a702ee06ac0a5407585c217cc37984f501a101b620680b8803f111400f405d811a175201ac46b0a9202fa00fc22b0f120f8c29084f10d95007617082e5018209bc050803480330414258400d800e188424083d9000e188423986230ede006430f83e907ce0f6c2f7861100de04cc049800d018a03ec412801f0346053a00cc007024e1dbc21c801901fa055200cc0070c4210e4093876f07b2006430883e107da01bc07585ef0a7e05742ac80c1015218240b3822b0c3204ac05d81e50c1602cc39040198872049c1ec80070c4204cc12b804907c61e6c1de83a30bde057c2ac80190bea0d7c3d481630e3e0bac08c822100d604740d7801c8033095c21c813306ce0acc38f806d00320172001c0030c11003e23b861e80130044004800f0495003612b800d00e90236003862106660c9419683350c32185c3088087020a1c7a043c00706e901d6037807480f303c447380f2803f049c03d806f013e22d400f80ee80e30b9417080d48053054c01440698892051202fc3a303c611c2029c12701dd00a617080288097077c447403587460582014c087011a1bd4013c11b0241006e1af879e801709bc03c40038006081c00d804b0636185c05381bb01ee002c085811700bd006e00d80c3018e00a430f816b004d00a600d80ad00020154180831b0c2e00d41378611016e0c8413281088037000400180550602081c06b8189014601b400d831b0c2e0594132892b103205a42b885590b4e16e200dc0290006081c30f816b003615640f081a5014a0b943aa80f105f20254089810d020500a6001820701c9000e02a83010006030c06381a5006a09bc05b8029080e2382014c055060209bc05b88e1004f081c06e801b00a61562001c1a50006081c3b380270ab207840ff4027840e012c05380f28017097c0af80268007000c0fc817d034a002c000800300fe05e40be82070ab201a402580a704720564076400380aa0c0410380d70312000c01482370c16069441082ed06e600040388559015e01b41aa816480e3081c07c4029800602ac2ac81e1034a002e0528755022a01c411d8029001502ae103876a80d301541b982070c1608ec410810f06aa01a432a4003840e000a02ac16d040e02ac0ad8054815702ac0b680cb040e07e400187ca80ab02ac0b680cb040e03d445c805500a21f2c3d9817d00fe01c408e80610ff50396028811701e902ae000816d019602ac072894682db00e430c409583c207ec038823903fd006e10381df02f20574401801b036a03740638203047202540d840e3870a038a0b5c4070c3d01a602a80f48047008c05a404f822e044c038403580aa00d4027806d00d1030617280c082d30414379407780de01f43d28077019903160af80c482cb185c2ea85ef009e18420b1c439096104fe09f837c82c310343b6415b819600a42124159805201c20aac105095501a605180c300d1054e043833e82a3049c41e414f85c6043436241498072069204ec09d111500ae04e802a828f02742744145813a1cfa09fc09d09a104ee04e84d882730f9c2fb41278002251c248848f08ce229c09c813b06ce049a09dc48f0922229c09d800f0022013209ec0390c2104ee248848f08d20084004836705f904e61dd843f026f003c0088009009904d600888d8826701ec037878e813b0274309412d870e0daa094c38706d104961c384c882430e1c1c04119870e0e0a071c39901c5045e09a80e2822704cc071411186fe038a086c35b01c5042e1b080e2820b0d8c07140fd8986038a07dc4370f1d024e21f8092813b001c23b869080eb01d404f841f013902ce11880b2817f))) (q (q (ReplayFast.packedGroup 5 0x12004c005000200ec0048123013e11141ed81d10fc21f7c1228335064a16f4296852f0a6608b411786e70e4a140c2798235005a0f143f9845708aa099c153842d0a7a04fc09d83390676016a004c149000a00ec000801300c2018c1998039001224dc2f7400980760004009806100c60ccc01c800d0b2215a42c986d70b121c940978439002e114c05a800902da0dcc1c782c5048a071425b8441006d002601d8001066600e400685930dae1384034812f024e07a4180800905c2012c2388833011a017430581c7039e08bc012891100160ef41b3815f05fe156404b80850056036a00bc01300c2018c002800100760274115803c8013095c09382e10e3e01441af8367015e002c004847104c6008445a4015800a17bc00f86088017119c23683a1002d00160a480070002021c093801d003201540198023004e0014082816900c606ec0078015009a077c04480830016110423b80630162186430885ef0642193438c800d044a047c2c7820509e6031c22b82c501c5008e00e806f10ee0b8405d8797116900160138087003200cc0938005069602ac04c800f08ee161c3084005804e021c00c803300aa049c011826f000900a6093807e800b049c01484ab000a0492011c06f004602ea019c127003a0b8c1af808300a6078406680a70b19009e00e80350089006604380270082018c00c826f007e003c23b8046806306ec17c8033006201e2023c6190c1218442f783210456193201fc01d020a06ec031816900de01f401f8029008e024402b83b4807f01f400e829f0146033403b808b02ba017a00cc01d010e05a4082812700de0b8405d807503c6088400c802902220d2418780c901fd00a621f8437026d009e05b8087004e00a417080390c12182c308803f065e16240064045810e095c03d808f0126011400d813480bf113c0dc819c804f007403782e100be1e5c0378067004d017e17180a900be1e5c0664055803a00d402a40058136001405e401d800e007203fc43f086e005a00ec01d0cc611dc306401d800200e405c80b3007602840318127003a0104058807f02ae187a050c0b9016600ec0378333017e030421485b110b220940e683e9066e0284240860b0b12163c39284f30466211c0a340c1824e00742f740bf817200ec1998127003a04cc2f780c10c2102e600080b3017e02e2061c52d00b902e605c803b013a010403180c3013d01060828133029e024c21b8040817300ec093806f0171030e03f813d07ce12042c4889302d903061f68396816f02dc23b8608817f02cc01d809d02ce11dc03781270c3202e603480ba816f059c49840b5880e027a043c44b010d) (ReplayFast.packedGroup 3 0x49c0318169020a1dec0dd87e505fe220c36a800d00b2037c12e88a700520edc0a18141084e01cc0e1806500d600bc10282dd01d2038a006c00704220032009c92b0ef20014004800b020a028c17f88a700c6003c22282f9110600a40b481bb01be057404a804f00e60dec0d681d100e1003600486f30fca00c2005c001001200140068013039a24ac00587d3024e0c74197853108ee143c308861904ae0b84028801b015a209442e804b029a04c43044013801a003c005831d065e11dc30c86110e3e004c311800d06ce0d7c024400d88ee002400285ef000601b430883e1065e09a424040038012000c2f7400b926e)) (q (ReplayFast.packedGroup 2 0x1c0018189001a114c05280a70ab224ac09381d5019e111400a880f0b7a077c30582250016095c12e8025002220940d68427043e01cc0358100801700240ef800b020a010c0a0802f01ce0812006c00b0101000e23b8005001624ac031800f000608ac32780c2800f0014004800b000e028c00981891256) (ReplayFast.packedGroup 0 0x292000423b8009000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h58 h63 h64 h90 h108 h114 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1391 u123 123),Z2683,Z3994⟩,⟨(R u71 Z369 71),Z1844,(R (R (R Z3077 u28 28) u59 59) u64 64),Z4116⟩,⟨(R (R Z647 u69 69) u78 78),Z2170,Z3439,(R (R Z647 u69 69) u78 78)⟩,⟨Z958,(R Z2432 u127 127),Z3830,Z958⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R u101 Z2732 101),(R Z4031 u90 90)⟩,⟨Z456,(R u101 (R Z1904 u69 69) 101),Z3194,Z4137⟩,⟨(R u32 Z768 32),Z2231,Z3577,(R u32 Z768 32)⟩,⟨Z1021,(R u121 (R u114 Z2519 114) 121),Z3880,Z1021⟩⟩,⟨⟨Z158,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2806,Z4053⟩,⟨Z520,(R u101 (R u71 Z1999 71) 101),Z3302,Z4165⟩,⟨(R u65 Z840 65),(R u101 Z2310 101),Z3654,(R u65 Z840 65)⟩,⟨(R u71 Z1174 71),Z2601,Z3921,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1760,Z2908,Z4096⟩,⟨(R Z572 u28 28),(R u121 Z2093 121),Z3339,(R Z572 u28 28)⟩,⟨(R (R Z911 u86 86) u90 90),Z2366,Z3758,(R (R Z911 u86 86) u90 90)⟩,⟨(R u121 Z1277 121),Z2655,Z3951,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1429,(R u114 Z2687 114),(R Z4017 u90 90)⟩,⟨(R u65 Z415 65),(R Z1868 u108 108),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4122⟩,⟨(R (R u14 Z678 14) u30 30),(R Z2195 u59 59),Z3505,(R (R u14 Z678 14) u30 30)⟩,⟨Z970,Z2442,Z3858,Z970⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 (R u32 Z1557 32) 63),Z2753,Z4037⟩,⟨(R (R Z487 u78 78) u90 90),(R u101 Z1933 101),Z3204,Z4143⟩,⟨(R u14 Z773 14),Z2236,Z3591,(R u14 Z773 14)⟩,⟨Z1060,(R u114 Z2568 114),Z3885,Z1060⟩⟩,⟨⟨Z164,(R u101 (R u65 Z1692 65) 101),(R u63 Z2817 63),Z4058⟩,⟨Z526,Z2025,(R (R Z3315 u96 96) u127 127),Z526⟩,⟨(R u65 Z853 65),Z2325,Z3666,(R u65 Z853 65)⟩,⟨(R u32 Z1187 32),(R (R Z2618 u49 49) u59 59),Z3932,(R u32 Z1187 32)⟩⟩,⟨⟨(R u71 Z328 71),Z1788,(R u121 Z2940 121),Z4100⟩,⟨Z578,(R u121 Z2106 121),Z3384,Z578⟩,⟨Z924,(R Z2377 u78 78),Z3762,Z924⟩,⟨Z1341,Z2665,Z3956,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1442 u90 90) u96 96),Z2691,(R Z4022 u90 90)⟩,⟨(R u65 Z424 65),(R u101 Z1890 101),(R u121 Z3137 121),Z4126⟩,⟨(R u71 Z740 71),(R (R Z2220 u108 108) u123 123),Z3515,(R u71 Z740 71)⟩,⟨(R Z995 u28 28),(R Z2461 u64 64),Z3863,(R Z995 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z1566 63),(R u22 Z2768 22),Z4041⟩,⟨Z497,(R u101 Z1939 101),(R Z3209 u122 122),Z4149⟩,⟨(R u32 Z778 32),Z2241,Z3616,(R u32 Z778 32)⟩,⟨(R (R Z1073 u69 69) u86 86),(R u114 Z2580 114),(R Z3903 u90 90),(R (R Z1073 u69 69) u86 86)⟩⟩,⟨⟨Z184,Z1712,(R Z2857 u127 127),Z4063⟩,⟨Z540,Z2031,Z3324,Z540⟩,⟨Z866,(R u14 Z2333 14),Z3708,Z866⟩,⟨(R u32 (R u22 Z1197 22) 32),(R Z2642 u123 123),Z3936,(R u32 (R u22 Z1197 22) 32)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1814,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4106⟩,⟨(R Z595 u108 108),Z2148,Z3395,(R Z595 u108 108)⟩,⟨Z938,(R u63 Z2385 63),Z3787,Z938⟩,⟨(R (R Z1366 u28 28) u59 59),(R u114 Z2675 114),Z3982,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1475,Z2700,(R Z4026 u90 90)⟩,⟨Z443,(R u101 Z1896 101),Z3158,Z4132⟩,⟨(R u71 Z748 71),Z2227,Z3569,(R u71 Z748 71)⟩,⟨Z1017,(R Z2483 u108 108),Z3873,Z1017⟩⟩,⟨⟨Z141,Z1591,(R u114 Z2790 114),Z4046⟩,⟨Z509,(R u37 (R u7 Z1973 7) 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4159⟩,⟨Z811,(R u37 Z2278 37),Z3620,Z811⟩,⟨(R u71 Z1165 71),(R (R u114 Z2591 114) u122 122),Z3908,(R u71 Z1165 71)⟩⟩,⟨⟨Z190,Z1753,(R Z2885 u64 64),Z4088⟩,⟨(R Z567 u28 28),Z2054,Z3328,(R Z567 u28 28)⟩,⟨Z878,(R u14 Z2345 14),Z3722,Z878⟩,⟨Z1215,Z2647,Z3944,Z1215⟩⟩,⟨⟨(R u71 Z365 71),Z1831,(R u58 (R u57 Z2952 57) 58),Z4111⟩,⟨Z599,(R (R Z2166 u108 108) u122 122),Z3428,Z599⟩,⟨Z945,(R u63 Z2394 63),Z3823,Z945⟩,⟨Z1378,Z2679,Z3989,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1392 u123 123),(R u114 Z2684 114),Z3995⟩,⟨(R u71 Z370 71),Z1848,Z3096,Z4117⟩,⟨(R (R Z649 u69 69) u78 78),(R (R Z2191 u41 41) u59 59),Z3452,(R (R Z649 u69 69) u78 78)⟩,⟨Z961,(R Z2433 u127 127),Z3831,Z961⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R u101 Z2736 101),(R Z4032 u90 90)⟩,⟨(R u14 Z459 14),(R u37 Z1906 37),Z3198,Z4138⟩,⟨(R u32 (R u14 Z770 14) 32),Z2232,Z3578,(R u32 (R u14 Z770 14) 32)⟩,⟨Z1022,(R u121 (R u114 Z2523 114) 121),Z3881,Z1022⟩⟩,⟨⟨Z159,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u63 Z2808 63),Z4055⟩,⟨Z522,(R u101 (R u71 Z2000 71) 101),Z3304,Z522⟩,⟨(R u65 Z843 65),(R u101 Z2311 101),Z3656,(R u65 Z843 65)⟩,⟨(R u71 Z1175 71),Z2613,Z3923,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1765,Z2910,Z4097⟩,⟨Z573,(R u121 Z2096 121),Z3341,Z573⟩,⟨Z917,Z2367,Z3759,Z917⟩,⟨(R u121 Z1279 121),Z2656,Z3952,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1430,(R u114 Z2688 114),(R Z4018 u90 90)⟩,⟨(R u65 Z418 65),(R Z1869 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4123⟩,⟨(R u7 Z723 7),(R (R Z2196 u41 41) u59 59),Z3508,(R u7 Z723 7)⟩,⟨Z977,(R Z2458 u64 64),Z3860,Z977⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 (R u32 Z1560 32) 63),Z2755,Z4038⟩,⟨(R (R Z491 u78 78) u90 90),(R u101 Z1934 101),(R Z3205 u122 122),Z4144⟩,⟨(R u32 (R u14 Z774 14) 32),Z2238,Z3613,(R u32 (R u14 Z774 14) 32)⟩,⟨Z1062,(R u114 Z2570 114),Z3886,Z1062⟩⟩,⟨⟨Z181,(R u101 (R u65 Z1698 65) 101),(R u63 Z2824 63),Z4060⟩,⟨Z529,Z2028,Z3319,Z529⟩,⟨Z859,Z2329,Z3689,Z859⟩,⟨(R u32 (R u22 Z1193 22) 32),(R Z2619 u59 59),Z3933,(R u32 (R u22 Z1193 22) 32)⟩⟩,⟨⟨(R u71 Z330 71),Z1791,(R u121 Z2942 121),Z4103⟩,⟨Z586,(R u121 Z2109 121),Z3385,Z586⟩,⟨Z926,(R Z2379 u78 78),Z3763,Z926⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2666,Z3957,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1446 u90 90) u96 96),Z2692,(R Z4023 u90 90)⟩,⟨(R u65 Z431 65),(R u101 Z1891 101),(R u121 Z3138 121),Z4127⟩,⟨(R u71 Z742 71),(R (R Z2221 u108 108) u123 123),Z3563,(R u71 Z742 71)⟩,⟨(R Z996 u28 28),Z2464,Z3864,(R Z996 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 Z1568 63),(R u114 Z2780 114),Z4042⟩,⟨Z499,Z1957,(R Z3210 u122 122),Z4150⟩,⟨Z791,Z2242,Z3617,Z791⟩,⟨(R u7 Z1145 7),(R u114 Z2583 114),(R Z3904 u90 90),(R u7 Z1145 7)⟩⟩,⟨⟨Z186,Z1749,Z2859,Z4079⟩,⟨Z541,Z2033,Z3325,Z541⟩,⟨(R u22 Z869 22),Z2340,Z3716,(R u22 Z869 22)⟩,⟨(R u32 Z1199 32),(R Z2644 u123 123),Z3940,(R u32 Z1199 32)⟩⟩,⟨⟨Z334,Z1817,(R u58 (R u57 Z2947 57) 58),Z4107⟩,⟨(R Z596 u108 108),Z2150,Z3397,(R Z596 u108 108)⟩,⟨Z940,(R u63 Z2388 63),Z3789,Z940⟩,⟨Z1369,(R u114 Z2676 114),Z3983,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1495,(R u37 Z2703 37),(R Z4027 u90 90)⟩,⟨(R u14 Z452 14),(R u101 Z1898 101),(R (R (R Z3182 u30 30) u61 61) u64 64),Z4133⟩,⟨(R u71 Z749 71),Z2228,Z3570,(R u71 Z749 71)⟩,⟨Z1018,(R Z2486 u108 108),Z3874,Z1018⟩⟩,⟨⟨Z155,(R (R Z1603 u96 96) u127 127),(R u114 Z2791 114),Z4047⟩,⟨Z512,(R u37 (R u7 Z1974 7) 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4160⟩,⟨(R u1 Z814 1),(R u37 Z2291 37),Z3645,(R u1 Z814 1)⟩,⟨(R u71 Z1167 71),(R (R u114 Z2592 114) u122 122),Z3914,(R u71 Z1167 71)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u114 Z1754 114),Z2887,Z4089⟩,⟨(R Z569 u28 28),Z2056,Z3331,(R Z569 u28 28)⟩,⟨(R u22 Z881 22),Z2356,Z3724,(R u22 Z881 22)⟩,⟨Z1227,Z2652,Z3947,Z1227⟩⟩,⟨⟨(R u71 Z366 71),Z1837,(R u58 (R u57 Z2953 57) 58),Z4112⟩,⟨Z637,(R (R Z2167 u108 108) u122 122),Z3432,Z637⟩,⟨Z947,(R u63 Z2401 63),Z3826,Z947⟩,⟨Z1388,Z2680,Z3990,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1393 u123 123),(R u114 Z2685 114),Z3996⟩,⟨Z387,(R Z1865 u108 108),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4118⟩,⟨(R (R u14 Z675 14) u30 30),(R (R Z2193 u41 41) u59 59),Z3500,(R (R u14 Z675 14) u30 30)⟩,⟨Z964,(R Z2434 u127 127),Z3832,Z964⟩⟩,⟨⟨(R u65 Z71 65),Z1553,(R u101 Z2742 101),Z4034⟩,⟨Z470,(R u37 Z1907 37),Z3199,Z4140⟩,⟨(R u14 Z771 14),Z2233,Z3579,(R u14 Z771 14)⟩,⟨Z1023,(R u121 Z2529 121),Z3882,Z1023⟩⟩,⟨⟨Z160,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u63 Z2811 63),Z4056⟩,⟨Z523,Z2011,Z3307,Z523⟩,⟨(R u65 Z845 65),(R u101 Z2316 101),Z3663,(R u65 Z845 65)⟩,⟨Z1182,(R (R Z2615 u49 49) u59 59),Z3924,Z1182⟩⟩,⟨⟨(R u71 Z321 71),Z1773,Z2911,Z4098⟩,⟨Z574,(R u121 Z2100 121),Z3359,Z574⟩,⟨Z919,Z2369,Z3760,Z919⟩,⟨(R u121 Z1280 121),Z2657,Z3953,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1440,(R u114 Z2689 114),(R Z4020 u90 90)⟩,⟨(R u65 Z421 65),(R Z1870 u108 108),(R (R Z3104 u108 108) u122 122),Z4124⟩,⟨(R u71 Z736 71),(R (R Z2217 u108 108) u123 123),Z3509,(R u71 Z736 71)⟩,⟨(R Z991 u28 28),(R Z2459 u64 64),Z3861,(R Z991 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 (R u32 Z1562 32) 63),(R u22 Z2757 22),Z4039⟩,⟨Z493,(R u101 Z1936 101),(R Z3206 u122 122),Z4145⟩,⟨(R u32 Z775 32),Z2239,Z3614,(R u32 Z775 32)⟩,⟨Z1067,(R u114 Z2577 114),Z3896,Z1067⟩⟩,⟨⟨Z182,(R u101 (R u65 Z1703 65) 101),Z2833,Z4061⟩,⟨Z535,Z2029,Z3321,Z535⟩,⟨Z864,Z2330,Z3696,Z864⟩,⟨(R u22 Z1195 22),Z2630,Z3934,(R u22 Z1195 22)⟩⟩,⟨⟨(R u71 Z331 71),Z1799,(R u121 Z2943 121),Z4104⟩,⟨Z593,Z2117,Z3386,Z593⟩,⟨Z932,Z2382,Z3764,Z932⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2667,Z3958,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2693,(R Z4024 u90 90)⟩,⟨Z436,(R u101 Z1892 101),(R u121 Z3149 121),Z4128⟩,⟨(R u71 Z745 71),(R Z2222 u123 123),Z3564,(R u71 Z745 71)⟩,⟨Z998,Z2475,Z3866,Z998⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 Z1569 63),Z2781,Z4043⟩,⟨Z500,(R u37 (R u7 Z1962 7) 37),(R u63 Z3231 63),Z4151⟩,⟨Z802,Z2243,Z3618,Z802⟩,⟨(R u71 Z1158 71),(R (R u114 Z2588 114) u122 122),Z3905,(R u71 Z1158 71)⟩⟩,⟨⟨Z187,(R u114 Z1750 114),(R Z2881 u64 64),Z4080⟩,⟨Z545,Z2034,Z3326,Z545⟩,⟨(R u22 Z875 22),(R u14 Z2342 14),Z3719,(R u22 Z875 22)⟩,⟨(R u32 Z1200 32),(R Z2645 u123 123),(R Z3942 u90 90),(R u32 Z1200 32)⟩⟩,⟨⟨(R u7 Z341 7),Z1818,(R u58 (R u57 Z2949 57) 58),Z4109⟩,⟨(R Z597 u108 108),Z2161,Z3425,(R Z597 u108 108)⟩,⟨Z943,Z2389,Z3791,Z943⟩,⟨Z1372,(R u114 Z2677 114),Z3986,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1496,(R u37 Z2716 37),(R Z4029 u90 90)⟩,⟨(R u14 Z453 14),(R u101 Z1899 101),Z3186,Z4135⟩,⟨(R u71 Z751 71),Z2229,Z3572,(R u71 Z751 71)⟩,⟨Z1019,(R Z2487 u108 108),Z3875,Z1019⟩⟩,⟨⟨Z156,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2793,Z4048⟩,⟨Z515,(R u101 (R u71 Z1988 71) 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4162⟩,⟨(R u1 Z817 1),(R u101 Z2304 101),Z3651,(R u1 Z817 1)⟩,⟨(R u71 Z1169 71),(R (R u114 Z2593 114) u122 122),Z3916,(R u71 Z1169 71)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R u114 Z1755 114),Z2899,Z4093⟩,⟨(R Z570 u28 28),Z2060,Z3333,(R Z570 u28 28)⟩,⟨(R u114 Z894 114),Z2358,Z3754,(R u114 Z894 114)⟩,⟨(R u121 Z1274 121),Z2653,Z3948,(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z367 71),Z1839,(R u58 (R u57 Z2956 57) 58),Z4114⟩,⟨Z644,(R Z2168 u122 122),Z3434,Z644⟩,⟨Z948,Z2404,Z3828,Z948⟩,⟨(R Z1389 u123 123),Z2681,Z3991,(R Z1389 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1428,(R u114 Z2686 114),Z3997⟩,⟨(R u1 Z398 1),Z1867,(R (R Z3100 u122 122) u123 123),Z4119⟩,⟨(R (R u14 Z676 14) u30 30),(R (R Z2194 u41 41) u59 59),Z3501,(R (R u14 Z676 14) u30 30)⟩,⟨Z966,Z2435,Z3854,Z966⟩⟩,⟨⟨Z87,(R u32 Z1554 32),Z2748,Z4036⟩,⟨Z481,(R u37 Z1908 37),Z3200,Z4142⟩,⟨(R u32 (R u14 Z772 14) 32),Z2234,Z3589,(R u32 (R u14 Z772 14) 32)⟩,⟨(R u22 Z1025 22),(R u121 Z2532 121),Z3883,(R u22 Z1025 22)⟩⟩,⟨⟨Z161,(R u37 (R u1 Z1672 1) 37),(R u63 Z2815 63),Z4057⟩,⟨Z525,Z2022,(R (R Z3314 u96 96) u127 127),Z525⟩,⟨(R u65 Z849 65),(R u101 Z2317 101),Z3665,(R u65 Z849 65)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R (R Z2616 u49 49) u59 59),Z3931,(R u32 (R u22 Z1184 22) 32)⟩⟩,⟨⟨(R u71 Z327 71),Z1787,(R u121 Z2939 121),Z4099⟩,⟨Z575,(R u121 Z2102 121),Z3382,Z575⟩,⟨Z922,Z2372,Z3761,Z922⟩,⟨(R (R (R Z1309 u25 25) u28 28) u30 30),Z2664,Z3955,(R (R (R Z1309 u25 25) u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1441 u90 90) u96 96),Z2690,(R Z4021 u90 90)⟩,⟨(R u65 Z422 65),(R u37 (R Z1888 u5 5) 37),(R u121 Z3136 121),Z4125⟩,⟨(R u71 Z739 71),(R (R Z2219 u108 108) u123 123),Z3510,(R u71 Z739 71)⟩,⟨(R Z992 u28 28),(R Z2460 u64 64),Z3862,(R Z992 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 (R u32 Z1563 32) 63),Z2767,Z4040⟩,⟨Z496,(R u101 Z1937 101),(R Z3207 u122 122),Z4148⟩,⟨(R u32 Z777 32),Z2240,Z3615,(R u32 Z777 32)⟩,⟨(R (R Z1072 u69 69) u86 86),(R u114 Z2579 114),Z3900,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨Z183,(R u101 (R u65 Z1704 65) 101),(R Z2856 u127 127),Z4062⟩,⟨Z538,Z2030,Z3322,Z538⟩,⟨(R u22 Z865 22),Z2332,Z3707,(R u22 Z865 22)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R Z2641 u123 123),Z3935,(R u32 (R u22 Z1196 22) 32)⟩⟩,⟨⟨(R u71 Z332 71),Z1813,(R u121 Z2944 121),Z4105⟩,⟨(R Z594 u108 108),(R Z2139 u41 41),Z3390,(R Z594 u108 108)⟩,⟨Z935,Z2383,Z3784,Z935⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R u114 Z2674 114),(R Z3981 u90 90),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2698,(R Z4025 u90 90)⟩,⟨Z440,(R u101 Z1895 101),(R u121 Z3150 121),Z4129⟩,⟨(R u71 Z746 71),Z2224,Z3566,(R u71 Z746 71)⟩,⟨Z1010,(R Z2482 u108 108),Z3868,Z1010⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1590,(R u114 Z2784 114),Z4045⟩,⟨Z503,(R u37 (R u7 Z1971 7) 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4158⟩,⟨(R (R Z808 u78 78) u96 96),Z2276,Z3619,(R (R Z808 u78 78) u96 96)⟩,⟨(R u71 Z1163 71),(R (R u114 Z2589 114) u122 122),Z3906,(R u71 Z1163 71)⟩⟩,⟨⟨Z188,(R u114 Z1752 114),(R Z2884 u64 64),Z4087⟩,⟨Z546,Z2049,Z3327,Z546⟩,⟨(R u22 Z876 22),(R u14 Z2344 14),Z3721,(R u22 Z876 22)⟩,⟨Z1201,(R Z2646 u123 123),Z3943,Z1201⟩⟩,⟨⟨Z360,Z1825,(R u58 (R u57 Z2950 57) 58),Z4110⟩,⟨(R Z598 u108 108),(R (R Z2164 u108 108) u122 122),Z3427,(R Z598 u108 108)⟩,⟨Z944,(R u63 Z2392 63),Z3792,Z944⟩,⟨Z1375,Z2678,Z3987,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1499,(R u101 Z2729 101),(R Z4030 u90 90)⟩,⟨Z454,(R u101 Z1901 101),Z3187,Z4136⟩,⟨Z758,Z2230,Z3575,Z758⟩,⟨Z1020,(R u121 (R u114 Z2516 114) 121),Z3878,Z1020⟩⟩,⟨⟨Z157,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u114 Z2796 114),Z4052⟩,⟨Z519,(R u101 (R u71 Z1997 71) 101),Z3301,Z4163⟩,⟨(R u1 Z823 1),(R u101 Z2307 101),Z3652,(R u1 Z823 1)⟩,⟨(R u71 Z1172 71),Z2594,Z3920,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R u114 Z1758 114),Z2906,Z4095⟩,⟨(R Z571 u28 28),Z2061,Z3337,(R Z571 u28 28)⟩,⟨(R u114 Z906 114),Z2361,Z3756,(R u114 Z906 114)⟩,⟨(R u121 Z1276 121),Z2654,Z3950,(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z368 71),Z1843,Z3052,Z4115⟩,⟨(R (R Z646 u69 69) u78 78),(R (R Z2169 u108 108) u122 122),Z3436,(R (R Z646 u69 69) u78 78)⟩,⟨Z952,Z2409,Z3829,Z952⟩,⟨(R Z1390 u123 123),Z2682,Z3992,(R Z1390 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
