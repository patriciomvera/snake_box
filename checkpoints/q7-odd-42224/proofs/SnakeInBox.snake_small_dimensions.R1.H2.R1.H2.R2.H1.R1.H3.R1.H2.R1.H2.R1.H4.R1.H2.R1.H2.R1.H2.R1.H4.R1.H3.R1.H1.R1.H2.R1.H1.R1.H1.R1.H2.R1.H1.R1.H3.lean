import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2367067 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 139648178307096) (lf 286727) (lf 286727)) (lf 106113677893777) (lf 1630279) (lf 1876149)) (node (node (lf 918828891648401540) (lf 13087752250) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204361732267) (lf 6510223437) (lf 3178761)) (node (node (lf 117108257235077) (lf 117661971955796) (lf 117108257235077) (lf 117108257235077)) (lf 11879686289) (lf 68725987057741) (lf 3375425)) (node (lf 10478164982626875768844) (lf 69823350956079) (lf 9445746396616225063072) (lf 3342715))) (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 11476967587) (lf 647245) (lf 8255135803)) (node (node (lf 1140957193) (lf 116561118134336) (lf 1140957193) (lf 1140957193)) (lf 11068532859376786243596) (lf 1531270608053633044) (lf 3227927)) (node (node (lf 100615582834835) (lf 16913301628) (lf 100615582834835) (lf 100615582834835)) (lf 169328347742228) (lf 121510330736797) (lf 3342667)) (node (lf 2214846491) (lf 140200686117039) (lf 16040943787) (lf 11543085063))) (node (node (node (lf 73735) (lf 139649520484396) (lf 73735) (lf 73735)) (lf 15369412773) (lf 1679437) (lf 14093884496544365527102)) (node (node (lf 1812111379) (lf 15033172035) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 123709622509781) (lf 3178785)) (node (lf 1261025489527668744) (lf 106115288719541) (lf 105785658223678075989245982) (lf 3244383)) (node (lf 14966579355) (lf 175926222913568) (lf 1957999) (lf 1105999))) (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 15906480325) (lf 1157564759124213952)) (node (node (lf 46730922074117) (lf 1884360) (lf 46730922074117) (lf 46730922074117)) (lf 16040452267) (lf 6241869851) (lf 3391797)) (node (lf 10404368998033204142098) (lf 11585104749883086422042) (lf 1585320401323032608) (lf 3457393)) (node (lf 35736342700049) (lf 811075) (lf 893009) (lf 94568200896536)))) (node (node (node (node (lf 1106053) (lf 102265050841116) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 8486430125394151096454) (lf 974903)) (node (node (lf 385055) (lf 116560715481146) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 123709085556881) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 138552693194836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691421747) (lf 51132995575837) (lf 3547567)) (node (lf 121506572230805) (lf 69823216705583) (lf 15973802150) (lf 3441021))) (node (node (node (lf 4630683653) (lf 105564659515436) (lf 4630683653) (lf 4630683653)) (lf 29140078338083) (lf 876611) (lf 1711436586065690716)) (node (node (lf 5435957257) (lf 15436611648) (lf 5435957257) (lf 5435957257)) (lf 95119232770189) (lf 1761367) (lf 3408153)) (node (node (lf 118209782161559) (lf 139654889193596) (lf 118209782161559) (lf 118209782161559)) (lf 11437512784544503578662) (lf 9298154428528259072156) (lf 3391829)) (node (lf 2080595991) (lf 140200551866551) (lf 68726792478765) (lf 12214255623))) (node (node (node (lf 1122439) (lf 12080144436) (lf 1122439) (lf 1122439)) (lf 125906229436549) (lf 5436448781) (lf 141304358756543)) (node (node (lf 10134659219) (lf 1884227) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 123709622509721) (lf 3227941)) (node (lf 119307280490633) (lf 106115288719513) (lf 140202833862871) (lf 3375457)) (node (lf 8191210140627843104918) (lf 141300197695665) (lf 13503584176538449985582) (lf 14362402902))) (node (node (node (lf 1155085) (lf 13423263798) (lf 1155085) (lf 1155085)) (lf 11879620745) (lf 15906480269) (lf 3187075)) (node (node (lf 46732801122309) (lf 14228774996) (lf 46732801122309) (lf 46732801122309)) (lf 8781505959783715651750) (lf 14832853147) (lf 3522869)) (node (lf 120407194837147) (lf 12752216218) (lf 123710025212065) (lf 3424627)) (node (lf 87045020344130017658339344) (lf 1459208065340948484) (lf 1007735) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 114912455614601) (lf 3080310)) (node (node (lf 1187975) (lf 15436562490) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 6107603027) (lf 3244303)) (node (node (lf 30238247673875) (lf 15436791894) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 105181121531399715726917660) (lf 3342661)) (node (lf 121506572181645) (lf 96114251522628260181950494) (lf 7449976939) (lf 3383707))) (node (node (node (lf 10000375941) (lf 11543371820) (lf 10000375941) (lf 10000375941)) (lf 12148056227) (lf 1679555) (lf 208915598770268)) (node (node (lf 10805715085) (lf 1638595) (lf 10805715085) (lf 10805715085)) (lf 130303739076749) (lf 12618104422856248573974) (lf 3195163)) (node (lf 7895918115861830975622) (lf 105015777091735) (lf 69825498701915) (lf 3359063)) (node (lf 6375596055) (lf 140200551833759) (lf 68726792233005) (lf 12885426183))) (node (node (node (lf 1122313) (lf 13893009460) (lf 1122313) (lf 1122313)) (lf 1324083581831888902) (lf 7315628109) (lf 140754602934462)) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 119311307448473) (lf 3195179)) (node (lf 7969714099905612644488) (lf 12416622745) (lf 9371954918371161129118) (lf 3514795)) (node (lf 35736342749209) (lf 1153027620231119024) (lf 140203773452463) (lf 1867911))) (node (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 101166211170440) (lf 647239) (lf 3260675)) (node (node (lf 99516071190675) (lf 15034081376) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 53332555817045) (lf 3473719)) (node (lf 102815008776339) (lf 1564735) (lf 141302345474265) (lf 3424633)) (node (lf 106113677910173) (lf 125908377215173) (lf 1007699) (lf 10201194520)))) (node (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (lf 2886000675) (lf 936859236700815496) (lf 8389615675)) (node (node (lf 1433759) (lf 13087801408) (lf 1433759) (lf 1433759)) (lf 59926672416805) (lf 1744981) (lf 3195157)) (node (node (lf 84022336846697872777953286) (lf 15436873824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 29140480991253) (lf 123709890928797) (lf 3195211)) (node (lf 990879889489084556) (lf 140200686117051) (lf 7449960491) (lf 10200743943))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (lf 12148121765) (lf 1794243) (lf 69827243663423)) (node (node (lf 11879587985) (lf 14227767363) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 122060287959190) (lf 3440925)) (node (lf 10330320810210796666888) (lf 104465954168982) (lf 69825364451415) (lf 3277149)) (node (lf 10805829783) (lf 35738356162593) (lf 139104127393965) (lf 1105987))) (node (node (node (lf 10268778629) (lf 15302295604) (lf 10268778629) (lf 10268778629)) (lf 12282355879) (lf 14832771277) (lf 141304358772929)) (node (node (lf 46732801122323) (lf 14228717652) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 1794139) (lf 3457325)) (node (lf 7969822190145161560200) (lf 11584834533905444192282) (lf 53332689952801) (lf 3285391)) (node (lf 35736342732825) (lf 1153027619828400288) (lf 7449976913) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 138550679928886) (lf 95118293049477) (lf 95118293049477)) (lf 10994736874783114616866) (lf 1695943) (lf 3350935)) (node (node (lf 86321931657349) (lf 16912449615) (lf 86321931657349) (lf 86321931657349)) (lf 11879702701) (lf 68725718605853) (lf 3440955)) (node (lf 1286173) (lf 69823350956091) (lf 8302034753247350751392) (lf 3539321)) (node (lf 123708011454623) (lf 125908377182341) (lf 2072805) (lf 123155503644696))))) (node (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (lf 123705863938193) (lf 1468216364241534982) (lf 1745077)) (node (node (lf 253969) (lf 13423296570) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 6510223377) (lf 3211529)) (node (node (lf 99516339626117) (lf 123159530176596) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 53332555702301) (lf 3408193)) (node (lf 88521223397525) (lf 69823350956063) (lf 1594332548849745954) (lf 3375485))) (node (node (node (lf 2483134469) (lf 98967589650476) (lf 2483134469) (lf 2483134469)) (lf 11476983971) (lf 745551) (lf 114248139091603012690067514)) (node (node (lf 2214731789) (lf 117660629778496) (lf 2214731789) (lf 2214731789)) (lf 97318390292645) (lf 12544200348022960848916) (lf 3277079)) (node (node (lf 118207768879251) (lf 17047519358) (lf 118207768879251) (lf 118207768879251)) (lf 101167217803412) (lf 139103053652125) (lf 3211601)) (node (lf 2214846487) (lf 140200686117023) (lf 130857723322538) (lf 11543830572))) (node (node (node (lf 188423) (lf 100067638165556) (lf 188423) (lf 188423)) (lf 15369281669) (lf 5436448837) (lf 14093884494345342271550)) (node (node (lf 5570207763) (lf 15033983072) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 119311441764553) (lf 3244321)) (node (lf 101715094462613) (lf 12416639157) (lf 123710025195735) (lf 3277151)) (node (lf 12819095703) (lf 106115691389105) (lf 8523735147) (lf 14227767303))) (node (node (node (lf 13490069641) (lf 105565330604086) (lf 13490069641) (lf 13490069641)) (lf 8486322024707295297670) (lf 13758931085) (lf 141304291655872)) (node (node (lf 46732801155093) (lf 16913072252) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 6376087579) (lf 3424565)) (node (lf 10404369013426501148690) (lf 105015911211163) (lf 123710025212121) (lf 3482023)) (node (lf 53328528744465) (lf 1614019) (lf 892977) (lf 98966247473176)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 8486466157489704943750) (lf 8523800663)) (node (node (lf 647199) (lf 117660227125306) (lf 647199) (lf 647199)) (lf 129205167055019) (lf 123709085524113) (lf 3326221)) (node (node (lf 7822230218758660702340) (lf 139652204838996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959857203) (lf 68725718556701) (lf 3178821)) (node (lf 121506572230797) (lf 69823216672815) (lf 130857387475110) (lf 3506557))) (node (node (node (lf 4630814725) (lf 11543273516) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 876635) (lf 208915598884972)) (node (node (lf 3288604689) (lf 138551351017536) (lf 3288604689) (lf 3288604689)) (lf 130303739125925) (lf 12618104422856248672326) (lf 3424537)) (node (lf 118209782145171) (lf 11437512784544503578646) (lf 9298167940976408625308) (lf 3424597)) (node (lf 4228112411) (lf 140200551866543) (lf 8389501005) (lf 12214919222))) (node (node (node (lf 1237127) (lf 13087703092) (lf 1237127) (lf 1237127)) (lf 8412526040113556504708) (lf 6241755205) (lf 140203773386943)) (node (node (lf 10403094675) (lf 1884355) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 119311441666201) (lf 3211559)) (node (lf 119309428007061) (lf 12416639129) (lf 123710025162911) (lf 3408225)) (node (lf 1318945) (lf 141300197695649) (lf 140203773485287) (lf 15033171975))) (node (node (node (lf 9887797112474236461060) (lf 12214460470) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 828759099600830600) (lf 8707854109071898083468) (lf 3195139)) (node (node (lf 83417800140907063963435012) (lf 14362001487) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 14967070875) (lf 3359031)) (node (lf 102814874558611) (lf 104466155389082) (lf 141302345490641) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 117111747322053) (lf 974947) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 2617548835) (lf 114912455598217) (lf 8523849851)) (node (node (lf 1302673) (lf 138550948364346) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 5704933395) (lf 3260687)) (node (node (lf 30238650343447) (lf 138552827412566) (lf 30238650343447) (lf 30238650343447)) (lf 3691405347) (lf 123709890977949) (lf 3211591)) (node (lf 720662262378037388) (lf 106115691405495) (lf 7315742819) (lf 3441023))) (node (node (node (lf 11074117765) (lf 13892943916) (lf 11074117765) (lf 11074117765)) (lf 15369281699) (lf 1794253) (lf 17249050845)) (node (node (lf 10805715081) (lf 1695811) (lf 10805715081) (lf 10805715081)) (lf 792728653582860428) (lf 122609976533143) (lf 3244315)) (node (lf 7896026205551422750854) (lf 105015642742935) (lf 69825498701911) (lf 3490135)) (node (lf 6375858207) (lf 9371810785588483047582) (lf 130307900350637) (lf 12886007872))) (node (node (node (lf 1188959098322862084) (lf 116560312827956) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11745419427) (lf 6241755149) (lf 140203706269886)) (node (node (lf 29138736029715) (lf 17047249022) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 123709622395033) (lf 3309867)) (node (lf 7969822190145161576596) (lf 12953526425) (lf 9371950412022486253726) (lf 3162467)) (node (lf 53328528793625) (lf 1153027620231119008) (lf 1076488969238724782) (lf 1884167))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 101166882275464) (lf 778319) (lf 3285391)) (node (node (lf 117108257235091) (lf 1867855) (lf 117108257235091) (lf 117108257235091)) (lf 4362477613) (lf 68725987057755) (lf 3506487)) (node (lf 120409073868947) (lf 35738356244535) (lf 141302345474257) (lf 3449251)) (node (lf 123705863954589) (lf 117111478853765) (lf 1007667) (lf 13892780056)))) (node (node (node (node (lf 873787397950718084) (lf 15302098972) (lf 873787397950718084) (lf 873787397950718084)) (lf 6644097059) (lf 972888033719779464) (lf 8523833451)) (node (node (lf 1695903) (lf 13423345728) (lf 1695903) (lf 1695903)) (lf 11068262641749675245580) (lf 51132995624981) (lf 3227925)) (node (node (lf 84023517438318590189256710) (lf 138553498501216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 169328347856932) (lf 139103322218701) (lf 3244363)) (node (lf 990878240020267148) (lf 106115691372719) (lf 7181459499) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 15302230060) (lf 13221798021) (lf 13221798021)) (lf 11611185285) (lf 1925315) (lf 14093884496544902529118)) (node (node (lf 14027202705) (lf 14228676692) (lf 14027202705) (lf 14027202705)) (lf 1062944631225090188) (lf 118761685827734) (lf 3490077)) (node (lf 1261025489527685140) (lf 101167352037526) (lf 69825364418591) (lf 3342685)) (node (lf 12819112095) (lf 175926223028272) (lf 1135037413930598604) (lf 1638407))) (node (node (node (lf 110511187370117) (lf 15436513332) (lf 110511187370117) (lf 110511187370117)) (lf 15503581351) (lf 15906513101) (lf 141304224555201)) (node (node (lf 29139004497941) (lf 14362935382) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 6376104027) (lf 3522861)) (node (lf 1269787) (lf 11585104751532957909034) (lf 1585320401457348688) (lf 3309935)) (node (lf 53328528777241) (lf 565315) (lf 7449976881) (lf 17046683655))) (node (node (node (lf 112710479093893) (lf 139650191573046) (lf 112710479093893) (lf 112710479093893)) (lf 10994736881380318601250) (lf 1827023) (lf 3449251)) (node (node (lf 99516339658901) (lf 16913129596) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 53332555767885) (lf 3522875)) (node (lf 85837127537679366701088780) (lf 35738356211759) (lf 9445746397716005191840) (lf 3187075)) (node (lf 88521223381137) (lf 8412670172896167502018) (lf 2072789) (lf 15302066200))))) (node (node (node (node (node (lf 548883) (lf 98966515908636) (lf 548883) (lf 548883)) (lf 123708011454621) (lf 127008023060679) (lf 1040503)) (node (node (lf 385041) (lf 12482895930) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 12396644407632502292496) (lf 3227913)) (node (node (lf 117108525670533) (lf 15302557780) (lf 117108525670533) (lf 117108525670533)) (lf 12953460881) (lf 68725987057693) (lf 3440961)) (node (lf 88521223397517) (lf 34638576148511) (lf 129757741613220) (lf 3391869))) (node (node (node (lf 4630618117) (lf 100067101294636) (lf 4630618117) (lf 4630618117)) (lf 93469629776035) (lf 876623) (lf 2072701)) (node (node (lf 2214731785) (lf 123158187999296) (lf 2214731785) (lf 2214731785)) (lf 97318390292621) (lf 1531274456545656852) (lf 3326231)) (node (node (lf 100615985504407) (lf 16913318012) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 9298167940976811344076) (lf 3244369)) (node (lf 4228128799) (lf 105015911309487) (lf 1941613) (lf 12080021511))) (node (node (node (lf 319495) (lf 102266661453876) (lf 319495) (lf 319495)) (lf 99517413499013) (lf 6241787981) (lf 141304358887647)) (node (node (lf 1812127763) (lf 1867843) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 119311441764505) (lf 3277089)) (node (lf 119307280507029) (lf 101717107974297) (lf 140202833862875) (lf 3318163)) (node (lf 14966579351) (lf 141300197744825) (lf 8523735087) (lf 14228185172))) (node (node (node (lf 13490135177) (lf 12214362166) (lf 13490135177) (lf 13490135177)) (lf 11879637129) (lf 15906611405) (lf 141304157438144)) (node (node (lf 29139004465157) (lf 17047289982) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 6107586587) (lf 3473717)) (node (lf 87421711769747) (lf 104466155389082) (lf 123710025212113) (lf 3359091)) (node (lf 53330676293657) (lf 1630403) (lf 7315529777) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (lf 123708011454609) (lf 114912455614661) (lf 8523800631)) (node (node (lf 647215) (lf 123157785346106) (lf 647215) (lf 647215)) (lf 129205167022243) (lf 941365585509941392) (lf 3162383)) (node (node (lf 7822230220957683957892) (lf 123159664394326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187619) (lf 68725718491165) (lf 3195205)) (node (lf 88521223348365) (lf 69823216672799) (lf 15503769766) (lf 3539325))) (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (lf 1315075282931302404) (lf 12175328519692063703106) (lf 208915598884956)) (node (node (lf 5436088337) (lf 139650862661696) (lf 5436088337) (lf 5436088337)) (lf 130303739125901) (lf 12618104422856248672278) (lf 3490073)) (node (lf 118209782210711) (lf 11437512780695877238806) (lf 1826911) (lf 3490133)) (node (lf 6375596059) (lf 140200551866527) (lf 8389500973) (lf 12482723847))) (node (node (node (lf 1368199) (lf 13423247412) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 7315497029) (lf 140754603065566)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 123709622493385) (lf 3227943)) (node (lf 119309428072601) (lf 12953526453) (lf 140202833862815) (lf 3440993)) (node (lf 18144022470681) (lf 141300197630113) (lf 131407411994799) (lf 15033491552))) (node (node (node (lf 9887797121270329483268) (lf 13893025846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101166882275492) (lf 1695823) (lf 3227907)) (node (node (lf 83418980732527781374738436) (lf 14362992726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416622125) (lf 122060556427418) (lf 3408183)) (node (lf 120407060603027) (lf 12550750362) (lf 141302345490593) (lf 3375481)) (node (lf 87046201075363972919820304) (lf 125907840344261) (lf 974931) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (lf 2885984291) (lf 972891882211819716) (lf 8389615723)) (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (lf 59926403964965) (lf 6107619411) (lf 3326223)) (node (node (lf 47832447000599) (lf 139652339056726) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 121510733455517) (lf 3227975)) (node (lf 8117288054694580748428) (lf 106115691405487) (lf 7315742763) (lf 3506559))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 1925325) (lf 140754468831452)) (node (node (lf 11879456905) (lf 1597519) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907620) (lf 122060287959238) (lf 3277083)) (node (lf 1253401) (lf 855785096552431766) (lf 53332690001951) (lf 3178845)) (node (lf 86441664369572614550798358) (lf 9371806279240076607646) (lf 139104127639725) (lf 548871))) (node (node (node (lf 84122371432581) (lf 117659824472116) (lf 84122371432581) (lf 84122371432581)) (lf 12282290339) (lf 7315496973) (lf 141304359002337)) (node (node (lf 46730922074131) (lf 1638479) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 1008925627905638600) (lf 3326251)) (node (lf 7969822186296669536392) (lf 864792845495992472) (lf 1843297) (lf 3342691)) (node (lf 53330676293663) (lf 1153027620231053472) (lf 1144045712696787118) (lf 1884295))) (node (node (node (lf 112710479126669) (lf 15302311990) (lf 112710479126669) (lf 112710479126669)) (lf 101166882259080) (lf 909391) (lf 3293443)) (node (node (lf 99516339626131) (lf 1884239) (lf 99516339626131) (lf 99516339626131)) (lf 4362477585) (lf 53332555816989) (lf 3522871)) (node (lf 981871590655615122) (lf 35738356244527) (lf 123709890896033) (lf 3473785)) (node (lf 106113677910169) (lf 125907571875973) (lf 679987) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 15436316700) (lf 1089541) (lf 1089541)) (lf 6644129827) (lf 972891882211819656) (lf 8523833435)) (node (node (lf 927837191354318982) (lf 12885549120) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532859376786292772) (lf 1531274456545771588) (lf 3326229)) (node (node (lf 84023517546408279781031942) (lf 139653010145376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 169328347856916) (lf 123709890863261) (lf 3260747)) (node (lf 990879889489035404) (lf 106115691372703) (lf 16040960235) (lf 10469212167))) (node (node (node (lf 7231862348606289805445) (lf 15436447788) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369347237) (lf 1925339) (lf 14093884496544902529086)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693858444) (lf 999917878962077846) (lf 3522845)) (node (lf 1261021641035644936) (lf 855785096552431766) (lf 105784551419033653416149022) (lf 3162463)) (node (lf 10671579287) (lf 175926223028256) (lf 1067481769849749676) (lf 1638535))) (node (node (node (lf 13490004101) (lf 138550545711156) (lf 13490004101) (lf 13490004101)) (lf 15503646887) (lf 14027432077) (lf 141304291885280)) (node (node (lf 46731190542357) (lf 15034024032) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 6241869907) (lf 3178801)) (node (lf 32437539397651) (lf 11585104751532957909018) (lf 1585320401457348640) (lf 3408241)) (node (lf 35736342732817) (lf 581699) (lf 909361) (lf 17046757502))) (node (node (node (lf 112711552966797) (lf 105565599039546) (lf 112711552966797) (lf 112711552966797)) (lf 96218878664867) (lf 1958095) (lf 3514795)) (node (node (lf 117108525703317) (lf 17046683727) (lf 117108525703317) (lf 117108525703317)) (lf 12953460911) (lf 68725987057749) (lf 3277119)) (node (lf 10478164982626875818004) (lf 35738356211743) (lf 9445746397716005126304) (lf 3219847)) (node (lf 106113677893785) (lf 7822338331541218279556) (lf 2072757) (lf 15436283928))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 7896134315035445444742) (lf 974935)) (node (node (lf 647185) (lf 13893058618) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 123709085556937) (lf 3178765)) (node (node (lf 117110136348821) (lf 15436775508) (lf 117110136348821) (lf 117110136348821)) (lf 864788446912544912) (lf 68725718556749) (lf 3522881)) (node (lf 121506840682651) (lf 69823216705591) (lf 15973802182) (lf 3416479))) (node (node (node (lf 2483200005) (lf 102266124582956) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 745539) (lf 68727732019293)) (node (node (lf 3288473609) (lf 15302393920) (lf 3288473609) (lf 3288473609)) (lf 130304007577771) (lf 990910679573102740) (lf 3375385)) (node (node (lf 118208171548823) (lf 17047535742) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579116744491030) (lf 9298167940976811344028) (lf 3375445)) (node (lf 6375612447) (lf 105015911309471) (lf 8389501035) (lf 12080701492))) (node (node (node (lf 581639) (lf 105565196386356) (lf 581639) (lf 581639)) (lf 125905692565637) (lf 7315529805) (lf 141304358887615)) (node (node (lf 3422740499) (lf 1867971) (lf 3422740499) (lf 3422740499)) (lf 7449485359) (lf 123709622509769) (lf 3178789)) (node (lf 119307817394327) (lf 12953526455) (lf 123710025195679) (lf 3342687)) (node (lf 14966841503) (lf 141300197744801) (lf 69826438324271) (lf 14362001415))) (node (node (node (lf 7379382255801213173892) (lf 13087719478) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416508041) (lf 14832738445) (lf 3162371)) (node (node (lf 46732801187861) (lf 14227767375) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 14967087323) (lf 3506485)) (node (lf 102815008792731) (lf 12752216234) (lf 141302345490653) (lf 3391859)) (node (lf 53330676293649) (lf 1613893) (lf 1657385143260282928) (lf 102264782405656)))) (node (node (node (node (lf 1597573) (lf 13423050780) (lf 1597573) (lf 1597573)) (lf 8265006124671624773776) (lf 110514274869385) (lf 7986667575)) (node (node (lf 9961593105864873607174) (lf 15302344762) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 5839167571) (lf 3211535)) (node (node (lf 1237015) (lf 15302574166) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 105180088500219139439820828) (lf 3227973)) (node (lf 121506840682637) (lf 96111964126363120197550110) (lf 1925227) (lf 3359103))) (node (node (node (lf 11074084997) (lf 13423181868) (lf 11074084997) (lf 11074084997)) (lf 11611185315) (lf 1695949) (lf 1711436586065690716)) (node (node (lf 5436219409) (lf 1638467) (lf 5436219409) (lf 5436219409)) (lf 97318390243469) (lf 12618104419007622332438) (lf 3522841)) (node (lf 6715326495144419672198) (lf 11437512784544503480342) (lf 53332690034775) (lf 3539285)) (node (lf 4228112407) (lf 140200551833775) (lf 7315497005) (lf 12483354682))) (node (node (node (lf 1630343) (lf 12080242740) (lf 1630343) (lf 1630343)) (lf 30239724199971) (lf 5167947789) (lf 140754603065534)) (node (node (lf 84672462880915) (lf 16913031292) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 123709622493337) (lf 3162411)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 140202699612375) (lf 3490145)) (node (lf 35736342749213) (lf 869299194036617376) (lf 140203773485231) (lf 1867783))) (node (node (node (lf 86321394720901) (lf 116560447045686) (lf 86321394720901) (lf 86321394720901)) (lf 96768164659336) (lf 663631) (lf 3252619)) (node (node (lf 86321931657363) (lf 15033172047) (lf 86321931657363) (lf 86321931657363)) (lf 4362477615) (lf 1810525) (lf 3424567)) (node (lf 120409073885339) (lf 104466155389082) (lf 123709890961617) (lf 3408249)) (node (lf 88521357631641) (lf 112713432342661) (lf 974899) (lf 13423018008)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 6644080675) (lf 7969930299079227113608) (lf 8389615707)) (node (node (lf 1302663) (lf 12885450816) (lf 1302663) (lf 1302663)) (lf 26941055082509) (lf 5839151123) (lf 3178773)) (node (node (lf 47832447049751) (lf 15302656096) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 139103053766813) (lf 3162443)) (node (lf 990879889489084564) (lf 106115691405471) (lf 7449960547) (lf 3539327))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 1794255) (lf 2089087)) (node (node (lf 14026940553) (lf 1695939) (lf 14026940553) (lf 14026940553)) (lf 8707655931444491223180) (lf 999917878962077846) (lf 3326235)) (node (lf 18143619768341) (lf 104465954168998) (lf 69825498701855) (lf 3244381)) (node (lf 10805829787) (lf 1581121) (lf 130307497500845) (lf 1597447))) (node (node (node (lf 9731907717) (lf 123157382692916) (lf 9731907717) (lf 9731907717)) (lf 15503515811) (lf 14027432133) (lf 141304359002305)) (node (node (lf 29139004465171) (lf 1695944) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 1008925627771322520) (lf 3391789)) (node (lf 7969822190145161576584) (lf 1531963) (lf 53332690051105) (lf 3244399)) (node (lf 18143888220177) (lf 9445602264933327044768) (lf 909421) (lf 16912449543))) (node (node (node (lf 112711552868493) (lf 15436529718) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 1712335) (lf 3326211)) (node (node (lf 117108525670547) (lf 1884367) (lf 117108525670547) (lf 117108525670547)) (lf 11215908654132681342992) (lf 68725718605909) (lf 3359035)) (node (lf 981886983952621714) (lf 35738356244511) (lf 141302345474209) (lf 3506553)) (node (lf 123705863954585) (lf 117111747289221) (lf 13651140118577370775602) (lf 117657945423896)))) (node (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 11208532131) (lf 972891882211803272) (lf 8523833403)) (node (node (lf 1187857) (lf 13893107776) (lf 1187857) (lf 1187857)) (lf 11068532859376786292748) (lf 1531274456545771540) (lf 3211543)) (node (node (lf 87421443301523) (lf 1884388) (lf 87421443301523) (lf 87421443301523)) (lf 1387137825643986964) (lf 139103322218653) (lf 3293515)) (node (lf 1302559) (lf 140200686117047) (lf 15906726059) (lf 10470088732))) (node (node (node (lf 1105927) (lf 138550008840236) (lf 1105927) (lf 1105927)) (lf 12148056197) (lf 1053962173398220994) (lf 14093884496544902398014)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 122060220711062) (lf 3522847)) (node (lf 1261025489527685128) (lf 104465886920854) (lf 105785658228184424664121374) (lf 3211615)) (node (lf 12819095707) (lf 1441187619047604256) (lf 1135037413930401964) (lf 1695751))) (node (node (node (lf 10268844169) (lf 139650057355316) (lf 10268844169) (lf 10268844169)) (lf 127005875298467) (lf 14832738501) (lf 141304291885248)) (node (node (lf 29138736029701) (lf 1867976) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 8255152219) (lf 3375413)) (node (lf 50031738707987) (lf 11585104751532957843482) (lf 1585320401457250336) (lf 3441009)) (node (lf 53330676293661) (lf 680003) (lf 7449747505) (lf 85772107743256))) (node (node (node (lf 918820095555379332) (lf 12482797626) (lf 918820095555379332) (lf 918820095555379332)) (lf 102816082665643) (lf 1712209) (lf 3547567)) (node (node (lf 99516071190661) (lf 17047347326) (lf 99516071190661) (lf 99516071190661)) (lf 12953460909) (lf 53332555767837) (lf 3350935)) (node (lf 10478164982626875817996) (lf 69823350956087) (lf 9445746397715736690848) (lf 3277179)) (node (lf 123705863938201) (lf 8412634141899923931268) (lf 1876181) (lf 138548666662936))))))
set_option maxRecDepth 524288 in
private def p2367067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x211c30385e10a6a1842522c25d12770194139453589fa123c30387b3113e227444b87b10eda1dc43b787910ee61e1c37587890e9a1ca44ef855b0ac22ae443e852d0a6614d407180d901d2039c456865106e20eac1d683a9013a218c04f8309065207a436186c50ed61d643368693000e093c04745e1914e17fc45084fd0c0e1804423889d112e12042f0893b14892b7e3b786108d0b1dac34249ab9356127256ec31d15b725d424f4ad98c221dbc3c3872901ce2ab453a4ad78c322b56282862c95a70d341914ad18e4210b2567c78913bd2b364aa83bc9597038c0a0897b06392b26184832c938b0cec19c82e313892b1e3c2893b92761842562c9510c212b0e3008922937b26f43b84ac181c6050255fc141063e0144113826a957b01940fe815913f203e4077801a9577019420d4ab989fa127a55bc4050b0d2ad62f8849e95670c2418d4ab1822604444a64aaf8dc21ca418f8aad8bea127a317c62f13bb277424f499384aa264a555c1150c1e0caa36ec30305f6027217bc2f70dba023a4e4c1db0ac11ab64e486ac8d571dcc355467f8cfe1aba554c68f011d07060e08176954f16e45414aa584ba0cda551c24d154310042c64a9f82560cea54ec60910f51c6e38d842c953707641de497992f21ca254cc12909752a5e2ab813a952b079409d4a7f819a29fa549c12906712a461b88336951f04a41a58338951b03440ce4a8b80fa0672544c0e3094129d653a8610950f0bcc4a74a8584aa0cda38ec7390ce710b4339871c950701f415e4a8185ba088c1484a7f837a05da53ec77714f71d443564a79850e0aea4b7c1f712dd29de17985ad14e529d649c831c94e718641b9862b14e3256c1dd4a6f808601141964a6d83ca26443154a6b92720c6a534c0e306411cc63c8873094cf11942cf843e94cb081c182835307ad298e047839114c31a4c3ac86fc94bf24f43154a5d8172027252dc00701da199c3bd869694b3091c11a801a94af049c25c4a558c0e1842529c6090c21294630286108a87150c25a4a4f824a0272526c37f077525de4bb86f69497207440786110c0e182440b8807149310144c144b380b60fcc20d44178966105a523c0b905b60272522c7290f0a18a42f886170c2a127c24e842d01d21c5e1f487170ef61c2a334c6690e2e10b2521c12913c12906185831a947f1df43354a3d8c2618aa51dc9650c5528e63b98788946f070427585508c87123c25646418c8617a43204a358c3e0d6a519c5ef0be618fa518c1fd03fe22924eec7890cfb1dcc395467b8dc61b9c33d867d0f121cb44ee4a0b85fe282a517c60d070e0caa516c2f904d5281e2698a06945717cc3164a2994320274513c167074e0da250cc27f1431283613f8a0c944b0bf41e782e304e5276e1a689da9447101425f4a2184fe027250fc16b019d287614183648e331c642164a1b86220dcc1ae4a19874a0d9a35dc67d0d75285e304894f929e184250ac1670391284e1d583ad0139284632a8a0f8a921942506c1670139282e117826a94130a0c1b64a0783fe054233cc6790e4127361ca89cc940b14cc31f4a03836e27ae1b4836d037627aa500c2f9013927fe1d4833893fb26343c149fb87420e8c04e49f984e6087c13a49f789fa15824fac393067127ce12c809c93e325d425049ef847a09d24f6c4d303fe055a4f5c2df013927a6119827093cf26bc1e049e584ba09c24f1c4ed087d278620284ba929f253c1e049df8c3218b24eec4a30be218b24edc2ff047209d24ecc22f05f2094c13749d784aa0cea4eac23d114d274e184831e93a30e7c32749cf80360f8c1f2841a939b0e5c04e49cb8036095419a49c98ea21e2a4e3c2d9138b06ec04e49c385fa096413949c188ee11e420e46bd8cfe1af236cc7630db126fe17e809c937b158433d874c9377123c25049b9880a10724dbc4050b1926d634f877d0d611b5e3c386d6936713fc25249b1847a09ba4d7c9370e0503ce26880f302a926b63be86d09357251c3b749a9847220ea1f8c3f1083522ee45d801a934f1f14474809c934b22043d7801a9347229c10589169343134c1058156933f17f43018908933b0d44120827093371e3c31e4749931a1d224ccc3870c7d265e37587910d4d2656047842d0d1e1df438c4993866e0cec0e181309323256c1e0474f8ea21d3a4c7c55d0f0a1e1c3a546f58cfe1bd24c6c7910f1d262e3b98770931306f4066812e930f14b431d49858f261bbe3b986ee930709742c64981837e13b24bfc51d0a2610fa4bec67f0dd125ee37089798f0e1aa24bbc7910f0525d64b186e692e7142c3164971844e09d24b7c209013925b63b285f692d7023c029868d0ef61a024b4c16706d1259e03982bc8d2b023c33c869484c7088c131496592821e224b1c67d0e592586185831c84430af415c8221052125760f2895c92bf256c1de495d877a18b44adc70312b31e1c3c2495792a61db24aac70112a71e443754951877a253e3b887730e092536003808f0cd61df4347494b800e19be337866c92930c2418e47078cfe1c1a4a3c7870e512516003842d0cda1dac38d4943887a14a24a0c67b0dc524fe30c862a927b1e1449dc7870edd24e63b789378f0e1b8236ec68d0ef61b7249ac363057124ce10181f3013924c610283d4925f10ec00d492d822e14d41be84ad0bea0caa495c2f30775) (q (ReplayFast.packedGroup 6 0x26dc41e4091897a0bfc25e8625093202445a5c543161b0d4c1e74a6194c2023a349c7590d25024617f8091161a012404886250932149c2a18b3509de2c3402587cd0f56182452981910eda1dc40a887910ee6132c3c787890f92277c3d783990fba14cc5954b0d8c4a12642a18b3513f6197458640918c4a1264293854308620244181806100e602f422c852509d2064c07780f91692006a0c8c1910c212d261a989f8968f189424c852709de18443b8876f0ee61e1c3c4872913be064459d87e710c2038c573849f094a089c2f883e70c522d162d28585111d2cee2938b351676061c0f8809d04fe0daa0c8c76f0f0e1ca43b887730f1213bc0688191155e127c11385f116870af42d28628953b181454e4b41844e09ba59fc371073221042998ae2943b10c42938b3b01de062407c8a1d00352cee59b8b3b167b11942924b3b966a149c59b852508ce064c59cca0d05712cde2748368966b10bc21b85249667181c3048870965f01cc0c9479f8f3e27344044b2b86e22b8c3ee89cd11292ca605e846700e614a2591c0e30fbd2c861cc83d4963f012c024879f140e1e6a2bac4c70ae92c76052896a9633043c1964b07880a12d251cc9570c2126ae24789ab0c2127ce0c5836c8a6b17c431444bd90c6182427786110ee21de43b787730e121e1c3c486e90e5212f43f480e313a6127c25282270be20f9c45386290b4a161225ec8630c1218443b787870e5222a4032821f10521ecc44f889909de126431284bd1146123c24f849d01ce0f9c40589f308ca229c2d9843f0a2614d24f9c8291373229c4b7c23d0b0912f625e872a8c5f123c24f45cd86720cdc09289f28b7f096419b45638c2628e22a1c1fd0416149a10fc56309de087c591860511c9087e2778b2f09de18bc31284990a86158c2df85cd00ca1cac45188ed0f922c741a9825d138609cc138890f060a087c04e81c306751cae26584051382149427384b48b9b16b431887850f0e1dbc52987f714921f922dfcb230acb181449345438ac618bc4dc85bf115218bc2b189b90b7e13bc2d6863100ca1ecc44f889909a61e243b9872b097a228c2478b1f093e0d2c12e80d104e6056455282d912dd12f626984050a86270420e8ab7087e159424585cd165612f24dcc4ef137220024e0c45f08b210524c3c4050b0e12f42e089869373181459145bf89de12644dc8b2f0b7d250e03281588b7f13bc2d686310416134c4e08b070f1a1c2437482930c4a0c5c032835302b2055c0648b191286043401c8037083e11642df8585121d26fe1e983d9038626fa58cc06509a6082c1a9815702b2032406888bf0a3a144c0c480f9087e006c4b0888b051a0db24e0c06513812c1e025804906a626824dcc4d3041613bc2d686310f1a1c2437487850f0e1d743c187910f1e158c032835302b203444a4835300ca2684094820b09a616b443d86130c0a2c1c31e8b190bce21dc23f89b896330dc417583ce960f170455b887694cb0e741cd809c8aeb19642a4857f09162ca22b4c3e307ca10522b1cb070c5e15d458c85630fd21e6c3f9839f068e19442b4854d07ae192e18289be8ac70d2c325820b073e29941eb82fd0ca215942b18b2096630ebc1d8809c8c971ecc44f834b052622a444d825d154a01942698b030b1209cc4b7864b060e122c2bf4b198cb22c643f44b278252055a58cc34b1152097455286470b1115d658384ef0aea196458f4575960e18bc2778b19164e13bc58f857509de2c74597c60716452c7658e8870965b034418e45758aea0d4c295835308b215d423b8b0d091a0bf403289a100962cae093809c965327ec3284b198c5e13bc58c8b27963a1f9258ccb0709de2c7c105835316320c1417e8b2109a61ef45938b1d10d92c9e4fd83d2964b1cc43b64b238b5a2c6a590c57f08f6153404e804b0092055a58fc863163b16b43048b1b958e18c258cc20b16192c5e308893d13bd2c5602f80bc961b0d4c1ec4943886a250a584c39907ad2c1e2778b070b5a18c43c287870ede22a444d86110c0e18244518a4910c52c1e312849905262c1c277862f161216b431886e10f121dcc39587850f0e1dbc11387fb0b0a0f9c58a4b098c4a12641498b0709de2c241138b0d0b0a0f9c58985ad0c621e243b9872b162b12742f6861096271dc43b787730f0e1e243948b118c5a2c3e2f8849c961b089c2d6863106a61e143c3876f161a294c43a4b0d923e097446f8b0b80ca09c2584c4ef0dc12be624784ae843f189424c843106720cdc0258121043e2be2218c43108721492583c4650b7e2c1621e85249607096c2e8858895f3090c00d46e195f20c6c37086e30f0e1dcc3b787890c2217a4316452b860a0f62293c52b0866149a580c5ef0bda2b7257fca3906392bf6309860515cb2b1c316462f89de038c572831d0be617d42d6862e95cb13bc07186e30dce1dcc3a887890e5a127c2f68ae495f72be453a831d0bd228e63718a390c592be62f78ac714552bde087852d09712bd62d0828e95e701cc578801b00ae08ec05e82b309120a1c21f4af1845e2bbe14182b295db0a0c1124aeb844e08bc11d89d3003603440b5819695d3018c1394ae793a624e649c861095cb28ac53a4495892a14bc2554ae38c2618fa570c07303f60672387c77b0cce001a2f0c76b0e1d14d64528625114e17fc30086651142) (ReplayFast.packedGroup 6 0xe4c44387af14ca1264312831700c2220a218c10d113e22644bf86c108620b6418087b3113e02442778b31013a22b41d386050dc32c5c43e4431821a227c44c897f08621b06360856f10f91b0604884ef097b2c5c30388a91146292444d4431821a0dc444f889912fe10c42d988a68863227c44c84ef0d8221f4185861913be1e0c3c687910e121bdc374835b063609dc11382b4821b043417f810d012213bc218804b009a0d1c57e87dd073e0cf2218c10d0c4a126459a809108620d1c1e7820103e216fc04e44318c4a126459a843109de2994100807315f61b84068822703260af415984e914cd06460718188831f0d1c1e74189955e1e1c3b786110bde17b456d831e821b043443e84ef0932189458b8afb0c0e038c45188a90fd21cac44d410d8c4a126404887b3031222b43028613114a227444b87b1166a13bc308876d0ee21e443b9878f0f1218a42d585a7021a063c3d9819088cf0a0c00d419185f20c045a6418f8c260dc41d283a715c618f404e85370a62171404f8994821b22942778625093202443d98189115a184c30286110ee21dcc3c48629114e16943a6876d0f221e3c3b78787166a10c40c884bd166e14942338a83031e089c08644bd8b4a184c1b883a5074e18f404e85d900e627dc0e5818e83132cd421883a906ce0da45148b370506299c0c38189031605ac292801b08be116425e82a3016a00f225ec4bd05790436557810d01c61fa225ec02f1651024610f8091105e024425e886889af29fc0a844bd8c1212f426b809109de2b6430887710ee61e244ef88d70f7a220c40787b905f60c0c4e68b4c8f73235c458897f0d8216cc46f45398a7614e44ca46c192fe0a1c4f982b889af024410f84d7105d15d6126827289af135c304809110d1135e04884ef0c221dc43b9878913be135c44144118822023a26bc4bd05fe0244308876f0f0e1ca425e84990d82135c2ba804b009e1f343cd80e31572123c25d87c88aeb189424c8527032210c42ba8b3b040201cc59b81930a4a05ac5788465150608ec00d46c1897a02443de86c08e2f2a0c1fe85848d83189424c85270322150c2188575143a2cdc0398525032611640b58b2900aa119400d8283057115d63128499166a2cfc4e644bd8122226a0f4c08f03d21046346877b0d81063e0c982bd02d62962086c18f03f607bc51082b88123087c27784bd012204342ba8411105620c441688330fc2038c30885690ee21dbc4bf87730f0e163c3c48729155e127c25285f1092200ac38b86288aeb13bc2f785e90c1215d42bf8205100d104627784110ad3184456c87710ede1f7c3b9878701c61e243948aaf093e129411385f107ce18a42d284378b0a206a208c4ef16960bfc2778411168e1e6a20ac09501260ed2208c20509de12643128415082210dc2b489310cb21e7e30887710ede1dcc3c387890e52277c3f3889501c6184c55784a50c52089c1f38b448ad30dc418486110eda1dc43c887730dd61e2419589df021e1f9c555888b13c2224221bc30909de131c2b8861107aa1db43b883710f221dcc375878913be1f9c555888a882b11dc23c87f301c618443b787870e52127c252848f07ce23b426384148823144c1028411086e273449885730ad225fc2b7c28706cd10462458410886f0814289856f0ae20f544e6841180c62ca2086c4ef093218942a18575021a104456c88028823189424c8543086e10423c2c5cb0c9d10de41987a309a613bc17e830506a6019404e89a1137e049c2b98837086e107a208c7a3105a134c208410d8c4a12642a1810d0aeb18245998a9d0f5621b42ba410d85fe04322bfc0e715fd12de093854b096d14a64ef87850f1a1e1c384876f0dd2292c0738960886f0f9c4d5410d8c4a12642a1810d161910be309862c88230d4c55e410d862e189424c806109de18443b887730f12277c56c810d08221e7a086c4ef15b204d40868191163d104621784370a51043627786110ee21dcc3c489df0eda1e443c786eb062e189424c806106e2134c2a18191021a27ec4e68b2b10c22254296830906520cac309863d049a043c2e08a0702a622441e2857f0822162a086c37108f611dc436857f06120cac1e2810f02a5018626985430916018405e8b2900e601c4273857f078a26840ac80c90219024610f84bd09de02443dc882b106220943f0860914a6038c3b8876f15ce1dcc3c387890e52127c25285f1092200ac31485a70e2f16ac38b842c8f7313bc3dc860916971f945a3c0e315f51ee617f87b916962d1c024804d13621f425a5c6250932149c100830300e6018c0c88193017a13a422c85248f7318443b787870e521dc43b9874d0f121db43c8878f0dd6189424c8b3509de0dc459f8b4f139a0e6401f87c10f721f343d5879b0fba0c24194832b01c62d2a5a7c37113be1ca43d787e710c2223443f87ad110a27ec071830906520cac44a8b4b955e1294309863d0056084c31485d90b8a27dc0f18ab0967f189424c8527012a080418180730322064c2748525086a119449a82208123189424c8b350a4e087c25e84ef01221e8c41288390c120c24308876d0ee21e443b986eb0f1e1e244ef8827167e2d2c18282fd169b25a404e4b4b89de087c41c8609061218443b687910dd61e3c3b887730f12277c4138b3f0c4a12645a54b3f86e22cfc1948837049a))) (q (q (ReplayFast.packedGroup 6 0xe941d3868f013902ee43180bb1016039c184831d0dc61dcc3c4850b0c6219ec0a5c5a507ce26e205dc863113a225c3d8831702f2052c1aa80bb070a21f205dc7e900c212643308741054a02ec44f87b3054a038c30486110ef21dbc38487870dd21ca44e98227054e0aec13f8933114a13f44b6c4a507ce161445342a7913e2264153836b02de25b205dc7b3113e226418b819d0332059c0b7816b021600dc01c897f057609fc143809d087e02ec235497f82de227c44c896d8cde229a3a0c7e901c618243d9889f1132018424c83170c221dc43bc876f0ee61c243c387890dd21ca44e982270e42169449882b30e5609fc49988a50a6b13f429a8ab88e571cac0ce8199056605bc0b5859f021610fc016845b01791c8615a82bd050601e4360c01b0d6705ac1b446618f66227c03086b305b21982359c3710fd2182435981cb0c22038c18486090eda1de43c887090dd61abc3748329049a2afa359c7e906e2038c18486090f66227c44e88990f620184308876d0ee21de43c887730e121bac3c787890dd22aac194832b13a6044c11384e300fa01cc50988ad0c2618f4571852d0d6613f42cd46b38c52169415a8363050e278a2cdc2d1042613dc29e87410ed61b34128414b82f2218c0a5859b10fa227444b87b1070b186418486090c2229d458b876d09360e14336c79112d9166e44f87b30d820a942cd80b903de2802152c2a506cd166e3d9889900c20f264bf819c870b1de438486e912c2036407483090636085c003866d0ed61acc33b86ff0e4218643b687910dee13dc28383c9085a0e142cd816106c11b0644b87b10d82268443e49bf821e093419649a18c320c243048611162e29d43b687710ef203a406c849b0f221dcc38487650f121ba42fb862b0636085c2d380070b0619dc37f87548d831ecc44f88990d8207ec0f7809d0cf309fc1b5818502d619e4159497f81de03e400d846785060d9a067c0cf08ce25fc154836692ff2ce40cc446780e62b8415c80ef01f2119a360c6090f66227c44c80610c221de438486e90d822bac067872b12630ab41b3472b8332283415946c180e62b8406880ef01f2274c00d822715dd033e15e8073057a0ad403c827f0506027400d816701de047c067414b82960dc40bc8863112e1ec403086c110fa1c5e3048611162e13dc1e446e18c121b4627e8b168d830b643d9889f0cc31984358c301013919be2db85b3087d19860dd81bf03320a941b643c98c320c243b687790f221c2437586f70dd20cac1ad835d12c20c6c10a80c5035203a410fc161000e19bc359414b90c6182410f86e110c6052c3d9889f0c4a0f240ff81fb142619821e4c86302961ecc44f889900c20f24509868f80e62b8427180ef0cf3296445343c98c4a197a10fc86306e2182444e8897052613dc283821f10fa1844184876d0ee20f243bc421f90c6182410f86108a87122c2bc421f89fa28c40a587b3113e018431287790e121ba410f8a130cbd149e4db889a87931e443b987090dd61bdc3c486e907920ca2132c98d0ed9087e0398ae109c6034411389d2829718240308265043e149c2aa86110ee2052c3b98acf10f9149e13283710c121ecc44f88a514a62c5c3b6877110fa1e443b9878f0f121d3429381cb03f6158450988ad0c2618f42ec86288a4f0dc43048309114a294c3b687910dd60ca412687790e121ba43b887730f121e3c1328b1710fa1ecc44f889900c2126457584e300e601e450988ad0c262b8c29986291146169445488a7136e1c5a271c19906c60aca10fc26506e20c2430487b31132294c58b876d10fa1e4437583290656043c10f8227045e08ec573801b01a2287a132c3710612182444e88970526018427e84f70a0e18443b687710ef21e443b987090dd61bdc3c486e906520f2443e814b04c90f2630c835b063618ac10a82c90b2a09e421686790da9052e51888a506e218243d9889f11321db43c8878f029614b40e38ae3115a0eac2a2809d15e603bc570414b8af615f4269814b15c2067403e848c84cb01845188371061218243d988990c221db43bc87910e121bac374832915d6087e126826c812301640ab4061843e0244030882904ca200c07384ef15f50996277868f0a4e150c1e483cd09de05e427188330f4620b418282fd04ca027407780f9024a272a2a1c4ef0a861a3e5a387e08a8713bc0bc84e3093218942a18349079d149e277817909c620cc2938347060a0bf41e981f10d81149e277817909c60d1c1e8426586920c1417e809d024a053c132833489c720cc3d188310f420dc41cf839314ca2104413809f0c26181418589df0f061e4437b878f146a0d7431e8ae30b320b340d684e3011e1a3c3be86b10da20584001827880c30244030872b05fe149a096c12d06711ee63bc876f0e121e1c37487290f5f2ab418e45778096013419f45278f5e189424c8527068e0f3c2bb83d08f5f0e4c1cf84ef15fa14a444a472b80c213bc405843181ce2bea086c9dd0c590186048810d08620bfc03046c1813a15c6025804d06690186102818f06e208142778061061618644ef87830f1a1e4438486f70dd20d744b0815b01a2038c0c980730ae21fcc3cd8a648ae30e7c277834907b215c40ac804914ca2bf447f40618726144c27788870f5e2204532807300c21f9c0718189044e0af453382b280c3) (ReplayFast.packedGroup 6 0x1bac53786b10ef21c2437480cf00c2126418b87e701c6274c113872b00fa01cc03c81650b8222440b486090c221de438486e901c6274c113876f0f0e1ca4441888f0b0a0f9c2c389bb080a222a0b4c6090c221f9c3bc870901c601e403986af055a220c0b6809d111e2204337854702d105b612d82e882cb184c30486110ef21c24357876d0f221e3c31d852d1102220c448888f02d210fc33782b502ca0a041428197013a006c06481c882d31f9c276888102da05a400d809d13b2095c02889b7027a0454445411181c6184c1848a6f06520cac31e8ae31556084c08882d104a2166c36584a50efa00ac335c66b000d1cae0cc819d057a0acc065859f02160034016829105ba09ba370c499062e1b844fd83a307421c5e0398199033a032c0bb810b087a003411d872a8dc30dc42aa81790dc11bee3c885d713351b8618486090c221db43bc87910e121bac3748a6f0d621b84371c9610e2e038c3f546e18c261824308876d0f221e3c31e847506121a3c57186eb065229bc3bc87090dd21f9c0718aab13a6166c3cf42a9897a033c05d806109320c5c37183d50cb22a7430886e110ce0aa2370c3170932018405d80cf0dc61de438486e90df6005c007810b033a065c0398167013a138e13f8366897b033c05d806109c61cb430486110ede1e1c39484bd0fce223407184fd02962ae425282270be20f9c5a28660897b182418486110eda1e443758a6f0dc22c5c46088ef09791cb63f2887310c2038c27e8b01162d1cae14882b28e43015c13544e389320c5c371872109320c5c43387e510e61cac07184e28e43126418b86090c221de43b787090f0e1ba439486fb002e003c46187ed021613f4071819d032e064424f807302ce089c04e827f0be20ad42d286608df70c5c575872a8dc71d044e6443384ee169415a40cf81760184067846d0f7e22cc219886d06920f3c1cf839311fe0d94443443391661efc236817908660e14443443388ee11ec219857909a6235a219c62506a60f641e7822187321972067c0bb00c218940678349079e0e4c1cd839d14ca01cc570819901de03e40bb8433087a10e4110801b0b762964159822304fb017c50540cf8176033c586416582ca09f404e46b191fa23441c288948d1f1e3c375838d065606c4571416582d2059421f801b14b20a1415a427d850209f421f816d0035198627e868e89c7089c0a540cf81760184067418983121de2218c9df02b61e340c4c35d02931c2437d40cf831227ec067837106a60f642718661029203440cb815b037e0ed416f82b5044e08f4447830b0c320d741e4831a8293033c0c489fb06a60f6427186610c4a10c403e8a9d0d6202740e381bf0386065c0a489ed0c221de438486e912c2220a358c35305be0ad411e8a2500ca237a330c625086201f41588661013a071c0df819704ea05260328149091a15e2330c2e304d910c60cc819d086206fc06583b502ee0b7c219843d08720acc52c85ba89c7189432e443b8aaa1972218c199057206fc16f83b48313033c049807315c2066407780f902ee10e40c4801a87931b7c157c7910ded062602f8b48819f18944e6807315c2138c0cc80ef01f2033c49a414b89fa0622067cb1515e208f422d801b087616ea05dc3c90296033c05d87b3113e0abc43e8431114a0be449942af817228a2152c0b9138d052e1e4814b10fa186418580cf01761ecc44c80610862229433087e901c60c7453a86e30dce17b43b987510f121cb431584a10b4a0f9c4538585055e29640cc80cb0339052e0a5889f00c21ecc06782a50332059c33cc3011401052e0a580cf01761ecc44f867906022cc233cc87d113a225c3d888ad06cb181425e8afc830703440cb414b819e0b6405d87b3113e0e9c35840cf8296033c3f480e30f66227c4bf880b06ca060c43e830b086229d445286050c0e24cc45688a3115215242e8865283070d9406787e912fe202c0a587b3113e22640c184fd114a19e449941838176033c3f4897f10160d942b7814b0f66227c44c8191044e1c8449882b305060da40b7816b030610fc00d8461007a02cc51447658c261814347cac70c510d9606787e912fe202c0a580e301761ecc44f836510fa0c2c2188a75114a18141018b3111590d960a581bb019e1fa44bf880b01761ecc44f83a9074a22b404e89330c26181405888a50c2213f43b881910ee6089c3c48b428297033c3f480e30f66227c44c806109320c5c4bf880b0eca0aa443e830b0c32258453a86e30dce17b43b987510f121cb4315814b15110aa62b7872b0d1e01f4154843f02de0d92395c72112621caa4bfc0e30a162bea3b2c371019e1fa407180bb0f66227c0308499062e1d9443e830b0c32258453a86df0dc618143c88773115a1bdc3c48b3106b618ac03982770b4a275415b4765874a0e9c04e874180e6138c347c19d033200dc0b5810a8ccf001c11686670ef61b1a067c0cf10fa10c445280bb0cc3198458b889d112e1ec425ec50709ee0c2c53a80e901b2126c25e46618c0a181c45688a3025213242a484b8897b186418586110eda1dc43bc87910ee61c243b287890dd217dc315831b042e164c4a24431817613f425e40cf819e02ec1e487b3113e07ec51440cf819e0f2640582a78a1610c2067c7b3113e226403082a7019e24c41e442a781761ecc44f889900c2)) (q (ReplayFast.packedGroup 6 0x6940d3863e83db10440f648bf88ea11cc31d48bb87be0f8433648b78c3e0e2445ac5c50c7922ce2e0858891630914191489f86f218fa085c0cb021522662af85df0c81220624884f1093d21b64d7831a8e2f003c38b479b913e1e6a433c9af0775214602180410279212e4f38960905b10042e0858690270e041c185d28f3f21443cf47f383ca076440c47ed90da006400780170e111f464a387d08d4f1cc435347d181ba13fc24f47c98f7e21c23e2c4f109f62b423dfc60b14091ef62e986b108051dee007877a8f6f14c429b89948eff003c3bf47a38926127a3cfc019002e003c37b479b8032005c00786fe8f23261431e478f81c60c720c1c15b03051e1e081819c8f0312044ca46d38b32001e00386d304f11dfe00b80190da91df60628161136a046a3bdc019002e269238bc0190e2d1dce30683288ee3172c2c3476b837a0334099476980e60aca3b3c2ef0b4e26523b1c24d065a043c133c15104ce054a3b0c6950e8d1d662e585a28eab0a0c117825504491d4e1c985bb85fe2c321fcc3f9007616ec15e47518ade005a3a2c3090e520c7449b86ec8e830ea41b74417882e15e239ec2ad055600f2399c30d061e252a396c9cd013a059c1b5472b8c6218ac27c850d0c2a1c6a394c30906551c7e18483288e3305cc21c4717802e1baa04dc89f050e003c44f8283050e005c37f4097812e026a25ec60f0979006e3e6801a8e2b1f6438a470d8f361c32384c7ab0e111bfe3d986fe8def1e9c37b46eb8f8a22ea374c7c90dd51b8e3ea86e88dc31f4437146db8fba1b8236ac7a30db51b3e3de86d48d9b1f04367459b807e1b321f2c04f07c910fe173859a84c70134131439b88f20e6a1c7c479071d0e1623c8384880711c41ee84028033006421f400f801e10fa00bc017087d006e461801a8e2b233c00d470d8fda006a384c86700351bfe44c801a8def212c00d46eb917e006a374c8cb00351b8e463801a8dc3234c00d46db905a006a36ac8b100351b3e45a801a8d9b1edc00d44398872006a1f2c3e500350f8e1f1801a8b931bfc2e446c98dfe1b5235bc6ff0d6d1a9637f86a48d3b1bfc34e468b8dfe1a2a216c7450859001e3a280068b9b1d642e646c18ed61b3235fc76b0d911a863b586a08d371dac34d46b18ed61c52357c77d0e3119ae3be866a8d331df438646938efa1a622eac77b0ba9023e3bd808e8d231dec367468f8ef61cf20dac70903691a3638486da8bef1dcc2fb466f8f0e19ba33bc7510e6519d63b187608c471e0431146718efe188a2fbc7690bed19be3b385f68a7f1d5429f45d58ea614fa216c71f085906d635f81b4811f1a3404745d38d22023a003c675000d173633880068b9319dc003459b8c8e16742034583869617322bfc043156115f6307892c8137026c5014575808225aa13ec35304f912ce26884b28ad316d453c4553862228ba2a8c34713851506032899c8233010c08c4251808a094229fc3e10b050fa61ed83e88a7b11d42e4452988e61502246c4730a791216239853e80a701040294403808e100a23dc46f09090476021811c8237010c08d44778752194a236c47d148d0ff61f183fc80cf0124033443788ee1232098c04b026104ce0258132825f012c097426385ba098a205c47d0ba5102623d855087f70f8c1fd43ff87c60ffa203c47d0ba90f5e23d855287370f94205438f87ca101a1c2c3e5081104461708af4819f11ec51b40bb8096262201cc0bb0072033c0884365956a18b20e4c06511c9059632c83d682230a9c3ce880d1022292c40487790a520e141b2870909fa201c41086e910320e7c4b0865907ae038c1a487de819f00e406782a71025033e05d8165007207241cd80bb019e201c2368611019e00e4410839b0fbe038c3bc87090dd2274c113876f0f0e1ca40888765094a16941f3843682230c24308876d0f221a3c30980e30ef21c2437489d30ede1e1c39486af0f1e1bac0678811101a1e7427e881902220e2c40e880f0ad2205c263838e8ad304544dd813b027a00ac58e44bd891e0454256446d8392033c5908659103213f42b4439b81760e6c1a48393079d0e6e01c839b017510662028aba8737072430880cf0eda201c3c886eb06120d4c1e78371139a0ca402f8574871f26dc4df898685d31a8c154c693011d0a160038a3f0d3d07262f785e90c12201c0b4c50b0afd033e2858ad8807302ec01c80cf08fa11ec23687bf116605a4443836511fe0e7c32940cf8072033c05d806109320c5c0b481c9031d0a06530838e83930e6c1ce871714c905a601c80bb02cb0e4c0c7403982ca21b43048309019e1fcc308876d0f2202ec03080e30f7e22cc0bc846d070a221c3bc87090dd2274c0b488f108f611dc2be865911fe1a3c3b787870e521e3c37588b709320c5c0888371007201e41b382830d8100e60cc819d02d6042c016803908f211dc20c88d682d3089c308876f0f0e1ca423c88b708f62ae42f8848f0cc223b42d282b5057a0a0c03c801b02d6065c06484be82cb033c05d8061097a0aa40b287a910d621943f2886101c60c2c30c836512c221ec36f86590f220f5437b837113f60d74039815b0331059615484bd019e02ec03086e101760f5432c83090c12033c0bc86110eda1de43c887090dd61ba453786b102ca0e1c37141658c120c24308876d0f2205e405d83d50cb2) (ReplayFast.packedGroup 6 0x18345734acd86da071c5664bcb849a22ca5dfc16f09d92cfe02f814e930f11bc59f48b58c1a22d24bcc8f1130d0fe606e897887ef0fdc1fc49938026264a4d5c6071355182e27e86130c5a1e0c4c68a7f0e62123c305853309561e2c3a787bf05a6190c0d78475008615742ad80ad0f792d3e17a8b4e916b22fc45a473588e61cd24c3c473130d2de649a8b7887f300d41fc4b4b8c162efa567c47516951e0623787808a7311cc29c47b788e61eda20bc4c7082d0e3e1a3838e932700544c94a0591fa2812512c8111449271602589c49487132c5214067868e019a4bfc30b159d15461808550812f024c04b483381f625fa3bfc8330efd0e6e027839a870b013c1c24bc9833a065c03c816b0db523fe1dd83c106ea079c2e9418791fe003c0c34bc791ae24a24bcc50b12f12b3616f83b28e8f0a1c1b6446b86e61d1221bc11516190aae566871e85471a543a38484830f23fc00c80170db501c627e8b468077115c21b402f80e2002c01d802f05460aac1b480bd08d6061c0ba4721815a02ac2f3455184761c821c7cbc316522992033c55104b20bf4033802f04d90256027838e80cf02540338550825b2994096809c978b09641d2833697870f441e982fd110d2f060b5819a977f14cc3df85f109552ef619d81c3066d2eee0e384be9773184c31d4ba99036040c5d44b11928e2564588404b8096013419d4bb784b20ebc19b4bb58602259a5d9c25d06752ec6114894a975f16b451e4131819a04c25d6c24304e92eae06e850b02192ea637080f510351d060888740974f17042c54ba591420bcc41a4ba391520bcc41e499d8c1a26745548ba18a6e18fa09cc6ad02712e7e0328274837b079c1dc835b042a0b044a64131837a04c25cec5450ca12e6e27e862c9733142c3174b9784da02d41384b9581ce036c3fa498f8a0a263a56ac61315a92e4e121823307ca16325c8c60514a20dfc52c4a5d836e29725c7c2df05c60892097c01700320f943748549097e12d4264812e971b2ad43144b8b89ea14c42ae433d86a60c1417e8a65013a049419e4b89824203ca5c3c129098a12ea5c2c50501b62bea5aec4f916b92e0e2f9862a927b24f451e4b8189fe2b624f2c34b13c92dfe3818705126e262c18e85ef0c212df60538a6296f70d2c092815696f30b142b0855d015e06cc2e94b778d82174a5a9c25d06960cda443c20116a51dee44385170ef52dd608f814e96e717e44474b5383e202723bdc5230ef511b61cf83d307a22d4c2364b71815202942af4b6f84522d523b3c37d0ece13cc2808b4e96db18542d4862a8ecf18b431886170ecd2dae0f283c096d30bd43b3c5ab0ecd2d9e39f848496cb045433f86f5027e06945554b6383ca13f42ae4b618bea12ba3a4c63f0e92157206ac0d501c219aa3c8c60d0b1a161c12685c10f221c7a5afc4f316bb185c3164b5b8c5a18ac22884f30e352d661dd83c115ea0dec0f3899496af0c8418d80df0e652d5655485d30cd61ccc069831c96a706e419c4b5187020e0c4ca4b4d8b4e2d325a7c2ef0ece26545a6c6150c552d2e2e285c313292d2624780e31571263e4c7862c968b02fc08c4b43821e072c0ab41c5897612d40e280c9025d2cfe2ef87810c3618f259ac6f30dde19dc3c98b34966f186c59b4b3b891e12aa59cc38105de0efa59bc61d13291e062418780966b12b42f887be96570fa42e48710965308042954997865a265c09e4b1f81c61d124bcc1d9093e25e409d4b1d8cda1b7a58bc4ad0d4e04ea4c9c34313252c360ed813a95ff218430c887895eb0df4579c1d507792bbe351811a92eb25d418e4acb83ca2b2a575c2dd15d527c606f89f102821aa449b8947063e00ac54449f1803e00844f84aeb84460a3a573c30906fe0caa4f8c9f1063d2b6e358871a959f036c18e4abf8be618f2527c34914ca0cdc19c8261149d2af618983150cd526464c8863094ff182c299863a905b182c398898d095620b431d4a3f81ba142c53f8a3e92cb25944ef4abb86ba03141ad835d0b2a058435b8ad09563201c0818708955f04ac4f0495d89fa2572556c50b15f929fe3c4867d0949297e52f861094f313f45724a0391de280a533c2cb053d298624984a094b3099431f4a47834606c42ae4a3786ee28dc1de4a3f8c3225ca51bc1a106b928be07a81030d9928963ce880d132922d6357899d116a2652510c113027528761c3863c83570d841ad81ab02c12836248849c9417171c31e4a058fb623444ca4a038f9623044ca4a0183c20f024fbc2170cd91c7638e850e93e706a41ae49ed903203d4081801a93cf141c4f1c5ab0c51277623784730ab527661ef83db0939275653787a8939721444788994906320c43d0882b1329271e47988c50f9e26524e1c731095d11560f085d285370a7414d845500d526fe03c803c9373180449048fb91f6006400780170e2923a60f283bc8e2f23a438b49b58c0e190a4d0c609108526761c6838b1551266e399871a9313077c1de4987919e127c498c44b126125fe07a81030e1925ae278855c8083010c020813e926b11bc239855e8897127c22584a0926319cc39c85108e6b233c04782a90e6a1d0c246848f1376127c2258510925b233c24648f187be0f6c25048ed83a20ddc1de48d78bf2248a469c1d1036204ea467c49109b6127a465c5330239231e142811c9187)))) (q (q (q (ReplayFast.packedGroup 6 0x247c4338c6b08da1ff44f784cb11c127be4338c6b08da1ff430488770aca04a41a589ff11222384454806502aa055c06881cb10960bac4f78ba290cf1824636825d10ce31a4094834b0675219e54e860708da1fdc1a5825d10ce0e7c19b48678c0e097423687f7153a228c63983710752222c4338c6098e711b43038b530fed31b654e8b3308da1f9443484cb080a019420c8771083a115c3f6854f0969219e12e834b00ca2794139822705d6219c52041bd818206f2634c46d04ba181c3fb89b70fdd318e29180750339317e616899498b30d9c1b4827f18af059c04e405581f201540fd8150953b181423688010c0e245454e8c45825202425dac34b04ba0cd20bbc07302ed0cf612e833d04e5117e22f8524974f081c0fa809c93eb04a44fa49bf81f226fa5cdc37b05de0eea598c1fb01392c06007801700321b82097c00f025d2b2e2f48b9a93d3012c598858292c709544f446e7848601bc01e41bd83aa06f2048c34b176500de02c809102aa0a9401b826a8cc709342008ba68bdf2b8451445ed8b72148c331446d88da247c23685ed0bde17e449285ff120e1e3c373894112c61e245448bf307ce16942c2823d0b5a20f24f8cbb5145111b64f8860910ea17b44f8846d0c1221bc2f7878f0dce258c54483e712821e242fc887917e616944b785ad104911b64f88a9d08da18245998549098212d4202886893e327c462c825d159626dc47188df0bda17bc46c878f0dce25044b1878915122fcc1f385a50b5a25bc4174acb8c0e17b42f7891312021e3c373894112c61e245448bf307ce1694487896f0b5a20da4f8cc6d0c0e149e2fc890e88db315c63186090a4e27c448388771232038c1cf8347150a2b2c58084fd124a195c2364acb8022002437149f18c12181c4f8860918c62b2c43780e3160213f4621cc7110f12b2e2938c6918ad149e30486070a4e24644f8cc5f1219149e6318527120e27c445445278a4e1824631886313e221ba293c60704ba31144f88527114527c62f685ef0f1e1b9c4a087050e9e29ec0f28acb18820f044f88935077a029c6214c4584ba318c4508607120226dc6224c718bf221d2637c5170a461fb2636c25d136e17e446f4c6b8c0e2442634c25d073e319e1a3833698c7318c632c5ff123d318e3048c5918bb17fc43a4c5998ba3162630c0950b19317e439825d136e237262ec5ff1492237a62dc3a9067d316630385ff121d315e302860718ab24542b28a9d04ba26dc4724c53801e005c00c86e898a3005c00780190035313e00b801907c5313600b8019001e1b8a583c4c7160d27461f98105094d11b623689d0988b236446a8c44989706bc09f4c49858a2d52623c2f316d531162f7878f12821c143738a7b01c617b40f28acb152a27c41de8c2d0782310e0d782c50ae92dbe2fc8908965308ac5b7447988f22ca25fbc47917ed0ac623c82b08c9711e4325423588f208d252ec47914b90cf623c833c825f11e4097412d88f204b21c7c479071d221e23c8886949f11e4527400f88f2003a00bc479002d1d4623c87508dbb11e436e472d88f21cb200cc4790031299623c8a64854b11e41524b3188f22cc2509c479142527ee23c89fa8b0711e42c149c588f227124f5c47913d528a623c8a28939b11e44e6409d88f20272499c479126505de0c9819d09d205da620c0e3152900b601684a68ac7158c18d4c3f81a617225dfc513177d198e331863490db21b41e04c3d8bf2241261dc55d088a157a61cc379077930de087833a966b14cc59a4c3585e630ce1b983ba986300ac5954c2f8e160fa2616c1e718570bd41e04c29891e039c24f4c2783fa16ea612c0d301be1722611c2ff007123de08a8b1e88fb178c1dd447988f211f42c388f6929b084c4a64c218b562f3a60fc5ab0c61307603c819a983716ac60cc50d0c61305e2d6862a982b0d240fe83ce982714cc3214a0994120c82608c0d50e69303e03c80f903393036090833a9817147c31a4c0983ce1a525f1c23b17c5301e2828afc980b08e45694bf186222fc2601c98b0c21300605f832c97ff0bc44ca4b9f86a22e7a5fec1d9129d1dce184837f0ee52fee35782ed05e22aa25fcc63707652f0e526895b14792ca659489cd17852fde5de8bc501392fd60d7813a935f241407187fa8cf326bc4a442b185620a0c33c836c865f03ec1914327865e17bc1934af780c2228212fc25f0b1925ee4bd813a8f6f2bdc31f42db85b6101a15dc9d901b219aa142c0e901b20a145a24235845e1edc14182b1046a0aec5fb8920971f14840ce42b18562119a576c25715d919e60b380130cf22bc211ac235057616cc5fa45a386122aaa158c28300261edc03e807300322734509836d037e28a41d98b8f05ce0ac42d14bf78b7216d400c4bf58b6e00623e4c7c910e52fce2f4862a97e30e1c3b94bef8012004c3674b05886a2c125f6c93712b228ac18e4a0981ca1cca3dbc16f141117662ec85c50ac2156c0f187b697d7180443a4be9872a0daa14ac30b0eda1de43b782af12fa25641b0831b052a18aa5f3c4fd09492f961858a7497c701e415e4be18c7e0b4c31d4bdf85160d9a5eec94712b22e325edc27f05652f660b7836897af167c1b34bd584022f4e037819c823b0aa4351811c97a3248c1bf8874979f14043184bcd86920ce2208c41103d52bb61178aec95cf) (ReplayFast.packedGroup 6 0xece0dd83b28f6705bc6224795815a10422efc0ab1941148e2e0824d0b1513a62548a510eda1cc44c68b4b18e61efc23884030c36187456d871309f61aba25fc0790a45117e03c819d032600f4274845e828b21bc024cba310f100de02488ad028a1f744938037122a29543bc870704e623921d2c0270426296a1c2c61916390b9e2488528848f0fd412389be80930d2c1d2804900be0e1412e8583177a0b9c04e4385870a1026300891e874b0e141a58145074a10244c189e5046208fc1f2440991c205141a58385074a10241cd834b074a32d2204c34b0252329454c89d719550e96078812102a90e161a58385074a0974204833b024232ec48b440984ba1f341a5805900be0cec0908125003602741738a84874b24641c2c34b028a0e941c287b3115622a401b8aa10f06226c0328cb115aa202a1c2c3a5069605141c2804b006e10243ca8cb8881310241a58b43021e12fc12e891314a22bf43b68bb50aae26344598bb888130d2c2048091021e12fe63c8c60870b0e940a2838514b232a46598533097e29443b687310eee1d3c3bc897d131a0d2c64f810f095a17d42f8831d14fe03440ac81cb129e177c2af4c9f8696327a25fc805097e217264fca51193e0dc419c4cb39226301c40b4ca980ca238252cc3a5070a0d2c0a2804b19522d0c0928cb300be2962659cb43024a03f41a5815903f6296604e8bc514b12d0e07e834b02a6323c4e24409966224021c2c34b028a04a46528a991966275c1c28065081203ce079810107c90e961a58145074a1ecc42388a9006e228c299889b00ca32c44058b43114232f40908cbe99630d2c6588cbf9976229a5a1c4ff18521c9c33e87310e9a26d45a1855c997b01941a589d702aa03cc08086fe98f314cc398898d095a17c463c4cbb84ba2e4c4f24cb984ba0d2c40b81df14a22ed63bc870715220ef23cac5330696097452887950ed900de12e834b02522a6454f8bb513ae00dc1f243a58bf217ec1d28cb7920a21645c0881a874b17e40a28cb3121e14cc1a5804b0bf217ec482885911e61f3c4628a550eda06f4398888f0c862f140878a2713ae324c1d280ef0dc132ce1a58ca501de32ca1f8c06507e10e961d2804902a932d648f841b12c60fd43714cb3869604a46528a9913ae03e41f24cb1824203bc0aa4caf91d61f1c45e888b195b06f45284b1d86162c72655c0ff07c932a64838ba3124910262048906837b1de44be81bc994f1a8c06341bd92c206f45204c8382ce320a1d2c15502a60e94059809c994b04a4651c15502a602cc4e24ca1815e157a64fc7790e0e1db44c68ae3077a077c40f4c9d9746217264dcba3115525ae298896a8bef17dc37c46778ef225f444787cf118a23cc0de8960828b19dc0a28926892f125c05f84ae993308bc13582f9192f0c0404e4c9584b209aa646c601122d05160a28677123130e61de83bb01560bb420842e381f20b8a1d3cc8f18710b8e077801a828b19dc45483a70cee0b8c08781290242051447084d1069624446468323046208fc3754c918eda184261bc74f0eed0b8e1d3867705c632442688911120e17f43058924897f184c61b42e3869619dc26284cb06720e141718c950a5a12fa64ac371120e20740ef84ff0e92184c2fe892485c703ec1714c9380b203e4647814f187307bc04e4a5994b214cc48843a7874e19dc64884d1120d06f6013830b06f2187c3b68779055e1c1c1ae8c39037a0eea648c67711c1323e02f81fb029d2cc65d18912934b07bc59843a7934a043c1d384cb0cee2444646c533177726d4592cb250c2127be5bf83ba934b0e9c33b806506960cec12a840913de053c07780f90dc50e9e33b83a70813216c5c0881c874f126426a8129070a0d2c5dd80d101de03e402583390676095421c89a5097e0e9c2044bbb893213541c282e294b3224430f837914b2184244fc61f113d0b8e094834b00960ce419d89ef05c6053c02f8bbb0139322e2ab83bc821b142c0864b1d963a29023d7c937128e1eba644c0ad03d1321e40a8c07121132161ee83df117a14cc2554c8383de064a640c043008e12c2597c855102e2e0448043a5874a0cd416e8366802300440b58b2f013931ae19f822306cd311628b819685cf0b9c2c44c3783be263a609c91318262422124c3bd03be31ac40a4237924208dc1248714985313fc6144aa1914614cc12e87958e62263463c85f1186e12b233bcc45114a22b41a5825d18fe228c640887d0c3e31e43ca8677113613444508aa118e53206622834b04ba0cec0258bf702422e5c5c988a698ff132c44d4c7d81f21bda630c76d14a1311630887790e0e31146304c7b817e296a63cc25d15221efa630c25d18c209ce1a5825d00ca09cc1758a91077531de18780d714e931d61c18af2818f2d1408c80c714e931ce2998b3a8f7b11c43de4b4b931a1cc41ee8b4b117931b6021804715f21f1a56dc7770e9e1db44c687310a661efc5a589ab0ab6186c30e840308862b6a635cba3103d2826504831a98bf164462f4c6980f21baa5f2c0fd13e5269637b8be513492f360ea855c9747184c53c49ef828e27ba55dc0ef01f21c5254ec0ef01f21ba24f9c0ef01f21baa086c0e70c2605a42fa810c8a47067401e852307f527be0fd89c490cf27cc55d446d90ce31ac304887708da1ff4094856513de0e7c5e649ef90ce)) (q (ReplayFast.packedGroup 6 0xaac02a8c9d06a208e428b832300ca03443498ab911e213f42fa80ea80ab29443bc87070eda254c1bf82491746083c57387d9033e043c02c80f900f208ec02a83fb08bd0aae15584e9193a12fc0328ba30d251a8e300883a8d27207c07d832302aa08c411f81230e2919de18481688c87077c1bf89508093326c024864307dd198e1a8857c87df0fbc5984643899613a22bec239065d145e64e8239064603ec40744e99746238a25fc3511939083e5d1820e85570dfc5d188cd0fae23e4658883e841f23343eb88f9195a224a0cfc7dd05622e8c38a414d86fe04d40bc81df13120aac3808703049a254c49b8ae71566252408780bf044e009c10980d102a219ac137869f0172046c0cf820e819f05bc28b8ada803b0074312899f18de053400e88a1019e0dfc47388b90f86189401b885314a22cd42be8779037a043c0ef8707111220544958835076612fa067c625133e24041bf88e711721f0c312813510a60c24308876d0ef206f44a9870711122b9c4c4810f102a1f7425f8835019e02fc53a44bf846a1bac4f9800900b208ec03c805502a20fee0e581ef077e02741758bda803b0074127c5f9114d00762fe801d097103ae1bf83fb07ca0ca407581df17160efc1278560897317e442c40eb865203ac19543e58a6e2f32174c3bf0ac20b1c4c3424f8586261a067c3bb15ea0bc417682e90235020e06c8adc803b31bc1bf814d0c4a00dc09a8a510eda1de44a9898d0e0e287c5738a5b021e033c5a58c8b07de32bc41b8b2f046a0ecc2fc801d153a1ba40418059047601e427781510ad2066c0e5816f077e003c1758aa6819f31bc528876d12a62b9c087877306fe287c3bb874f0ef21c1c4c68b81029a189401b8135095217e463984b90976328430f861b0a5a033c32082d1049e007404184ef097e203443f8adb046a0ecc1f244bf94b61f1454c8b42849f209c566836881070dfc528876d131a296c4a9877315ce287c3bb874f0ede251c3bc870713b21e8c523811b01061a8c12782a907f7079c1df83a7815e158200eca510ef225f4074801d13a50536312814d074e267c42943a7829a0e9c2fe8846874f31bc0a683a707de17f442a43ef86fe13a21d3c14d099617f442640eb94b603ac24f85f1163a18f435182d1055103ae52d80bf02361a7c3518693055203ac168802914b105366378625006e24541fd88a10f8622e4473837f14a21db43bc81bd12a61c1c4448ae70ee62624087824d102a08d41d989f30dd6016411d80790bf200f42b483a7099605341f7857d0e2e072c3d943a78476016403c803d00120e9c25f43fb922a31bc3128037026a0fec44e87b10c221db43b787770e62251c3a78c7f09aa228c03285331852190c4058663022e0e1c1c588b310fa13bc11a83b30dfe08ec07c807915b600f42b4816f07de1e6a044c0d914c1020e2e485cd0cd61a8c08d80890106291c4ce861b0f890fee33b84d518de0dfc48a803714a21db44a98773049a13a40a6c3170c4a2cbc657814d046a2a720a6c065062e18945978caf046a0ecc374823b00f200f42b483ef04e2314c0a687b2874f05341d383fb05f22a9a33bc4cb18de0dfc48a8625006e2e04528876d12a6263450f8ae70ee6043c12685f914b622bc40781bd110628b411a83b301f21b3a00ec3170c4a007465b8677046a0ecc3704a5b88ea11cc3204a2d8c4a203c441823507662fbc3678059047612fc0a68a2d074d24566378309026a245445087c3117220d41bf8a5114ea1db43bc89530e0e25f45738989156602fc114822b14b524566378135193e2d0463f88a3114e18443b687310a66190c08b876f128e30a43bb874f0f622274331838b122a22ca331c5330cc622a25a0ccb309aa01945a08a5099670dfc26587bb11aa22bc658cc8b14a132861bf830914a2254453a876d0ef2075407480d912a625f450f8ae71566046c114869f118a19aa5a0c37f0eda1de44a9870712fa1dcc1dd8ab3049a0bac5a04c9f98de20a41bf8c9f09d220da64fc4cb105d31be01b886f194200dc43187ab10d621943d486251702327c5288807104a06f4430823507661c2411d80f900f215a4637819d15c207bc04e8cab85f22f6a650c5fd108525464a88a50993f218c43588650f5229446458bd18bf22f42645c7790e0e31d43b6898d07760ef417682f10ba62aa464584fb0aae2cdc31f4c8b8ede251c3bc897d0f7203a415d8c898e6608a418d4c798d42046a639c953131a1edc3944c61919a184c45d4b0f86ce2c3c1b64c458bf220ea5c8c85d10aa184c2998b908afb14cc1bf8a5517221db43bb85f30c3618744a98731131a1d3c194857d0c82157c168878094df077c2828a6e983b184c1bf87790e0e2bf46458b9098130fd42c24b35966a1ca2331c9530e6226343314bbd959e2cdc31e4bb58c8218fc30e8ace968722641df4b1d891e124c08d47a381b21e8a587c1bf02e922c607f88b0930b187c5f889850c7d198e38f8c730cc619021d9c0ef02d61acc1b6828704fe0ecc0c9819700fa145c00b49bf937e1f1a3a3c16b0e8e005a56ec49315b9245627e89148cf319e41de4adb81f23072123c05b048d1f7607787dc9543039c4a44a9983aa3022537c95f085d2966587863c943f010c022832687ff00d41ff49bf80862cd453749158bf222aa459c55d1912156a3eec123143d) (ReplayFast.packedGroup 6 0x1f26158819d032e01e40b586f68f6705ac3d9819688f711ec2f347c580561cca3d9c5130a3a1d1a3cdc1a301051ab6356813a8ee7256c4b94749801e1b3e28e819c8d2725644b9457d8c262ebc4b988250afa201a343c05f02b1190e0778c7c8bdb206c2be883a8bbf13dc31644e589a62382249c6011035058e272849302c5171e26988828ae3122c04e443980aa088e11c8231047e1b520bac0550ae20c8c07d80ff06720cdc1b48367024a088c21c817480ab048419c402f80aa18dc1db8499005e15a664688568a630784554419f92a626340cf8bf089d312e442e44a5842e19ba1fdc02b09490ba6174881e87cb0d0c43c424f8eee1d3c49a4035806a0ff2095ca851751015631b83b70932015208ec0430239015600e802f049e327402a837106fe0fec5d1887914a20d0c3b687790e6219fc0958c13021e0ce2095c34306722a14087812b152a1c54068823f06450ba60818714829b0c8c158883280ab0fec0f284bf00aa184c27e8a510e9214c43b687790ede1ddc4c68707128e1d3c4ec814c80ab079425f88cd11f213a452884fb09e21db43bc8777131a1c1c3a7805485a31d3c5b1414d87ca0ba2075c0eb0c7a18fc39a82d10b8e0ca42fa897881d717cc2f8814d0652112c07586408a2f24c455a424f8bfa093a274c1e50c221ddc3a7896b0eda263452d876f128e1de438389d90ac2120402a44bf808229f4308424f805e12e202ac3bf05ea01520a5c5fd0fc500be017801d0fd22294450824f029622ac071822709fa184c30886610ede16944a3896c8297007445287e91156038c0a542998b562b3a127c02f049d08d65b68bfe828b2dc409f406d926e2fb418e84f71335015659c83bf177a14dc44c402f803a00bc03687f512061f0c45c88e7121207945288055129e321c3bc876f0eee06f40a282eb0e0e25f433f89590e9e222463a88e9147a08d42d28299044e20d415a896704fe289c4d3406d805e007403687f911de23043e5891b08ff038c224ca75168e18442fa830d061e13dc28387790ede25f44a3895906422a2401587330e1e1c6c3638b6d045901b61fd807101c623343eb861100da13ec3dc43fb97461ffa174c2e90c7900be01780ae829b17c430d8978815f17e448b402f803a18443bc876f0cfe251c0a682ab005e02bc61e43a7814e007c5aa423586fe079418d832116ae0c3418780df102619ac05385df0d3e232c09f40af89f60e9c036c6110ede251c3bc867f12fa079456082350f1d00be00e86110ef21c1c63a876f128e0aac33f814d0eee1d3c35e897d13ba06f401780af0fea20540f288e918ee253c5c5838100d902be5c08b230f7100be00e86110ede251c15587790cfe05343bb874f13ba06f43838c7512fa0fec3fa888903ca23a44a7856106e20dfc1c082eb16f202bc23f886f06d205bc017883516522d5a1fdc01d0c221ee42fc89ae846b17d4186830f15120084595402f944e28644d38625046a15bc35983670e2e1bac2dc802f12cd0fbe34c83e8874f00741d2c5f90ff50b1e30e85310c7d0aae1ef83db11722a243f5414d80861f0c6208798806f2bd45fd8b58803b00dc00e85ff1245033e57a8b6d17fe2d62041c0270e5202fc0a64037803a00dc43d891d019e242c0418ac310bd020e45689290c221ddc3a7876f12b21de44be87070eda254c27e88fd11a21f6c18480830f5e2acc53c8b1115ea18c407486150c2e11340a686af16b20dec1dc83a71551033e00e80cf0bfa217a044c0d912ea0222024c04915f1033e00e80cf0bf6242a067c01d115a247401b887b0612189447e88d10fb62e0430888210eda1de44a9870712fa29d457a8ab301d20364113814d06e20dec1b988950d66083c4208235019e1b6a107c2290cd62aa40f382f1142d05361dd83bd0e3e02ac161894c819f01e42b480cf0bda061a024c7130805007600e814d0092180c42b4049803a012448d88a5006e21cc48c820f0e021e0c52682498bc628f2107c613041d053600e8049114a00dc0a68872841f0dfc4a9898d0ee6067e5e5863c829b240c48d861306fe1f2c47781350c222ab43b68779131a1c1c31e8a4d077a02ac16388c3082101262fd801d009217f442b4049806e00744398309120622941bf87cb11de04d4308876d12a61ca43b986110ef21c1c1dd83bd14ea0b0c05581a301ce104200ec049003a17fc45340eb85a22cda024c01d0c0603ac00e8037029a0124107414d803a05340bfc5ff10b1053600e803701d6067c62e837f09520924032817f14de23343eb814c852f17fc490424986fe05fc53788e282ff126409a83090c2229d43b68779183a254c630897d0fae1dcc0bf8ae6833f13140cf820f9722210a0cfc4c50093126409a819f0f522194435887910e2184c57e861100921404279876d0ef21dbc1c18381131a1c1c4ac8a7f18be28f20cfc37f061226fc3088a750eda1de44a98b4b0e0e25f43b98ae7131205fe55980bf074903ae2fd801c80db15845bc80af14120aa404786b50d0e058c0be817f01ca112414b806c809318443bc870718ea1ddc3a7876d131a1cc4438853310d61ea43e48641077617c416385df095a0aa4653401d806e0074024886f1142242402acc1d14a1012600e8037193601240a28643028a0fbc254814506fe04d4528876d0ef21dbc3bb8953131a1c1c4a3874f143e))) (q (q (ReplayFast.packedGroup 6 0x2aaa036c60500d9031e302889d0766233c0178555018e01b4496851f0f7a07fc28b85fd09720c245b9861f08722e6c45b87970dbe05240c144398c3e10e245bc98d14b6254c50f83bb077a0bd447b84108a2f031c01785550a2e233c1d987a910d6184445b8860925b20443ce8a4b101222de3b6861f131a18fc45b8832876722743de8637005e01b40638517076e24b40ff851f12560ecc622492d80da233c0ba43b387660ac42fc8c0f0dc123de0d188c30be60caa467c89d119d06b64c68953035a06a4519832a919f031c46783bb11ee1e4e601879291ef039c06385dd0c7a234e2f987348a2f227428b418392c2060c1ae48cf896e01b228bc7bd018e145c036489d98061c1228bc517077520ce1de83bb015620ca3dec3a500d9083e115820e846b0bb411a42bb81d20aea1c2c46d07090a5630c829488b718343de445988b2116c31a45d98b861762409c46d18e50f9623683e4867b0d1c19e47f18c0e2ff23ecc46d15b11e5623787948f7b0e1c4c2404b80962fda3cdc2b117911d1623687448e6b11b453a45ed86a217b2044c30f01111ca63028ba280130024649471f80263262373c34b13d1015e02b86e68833132c20c45d78c1e23da235c46d08d517162368b1e80ab0d1402a4047808e1ef21a4c34913e915fe2368b808afb11b4394434f88da1c7a197c34f065d0ffe23183fe8a2f0bac2fc85098696247c52288de896f17f425c448d80be09aa063c06d06fe31c41bc83710b8a031c1b8806d005e0e941a58a8f154a0e6c470881d09a601943598cb482eb17e440d414b81b203ae187831c818f01b4063863717a1031e0a580c706e20d2c5478aa5091a1db43bc87310e0e05d41398371018e0d2c552848d0eda2634073877912fa0c742f988bf0ede251c409857f122203ac4dd448d94aa2442063c0c705ea07744a740c78f321fc4073838307020dfc40986a10ffa1ef43f7825d0c22031c53a89b70eda17d44e187f6829701b41b8814b06962a942fe885a84e70bd40a6c1dd078103ae50487c5063901b6017855500da1f5c46688f904e618443b687790ede2634383867f128e03ac071814d077e0f94217c5170c7e234c39a43e583b22b120a6c8f9119a1f5c1b8837f07020e0c43c814d021e0cfc12e89248447038c308876f128e1de44be870714ea29a42fa8223005612820a6c0e30c221de433f897d0e0e04f453a8a69003e088a075c06d04e6217421788790fae233447c86110eda254c3bc870710ba05344c6867f0ede251c1f280eb01c20ef45cd8531026e2af419543e5877e00bc2aa81d901ba0f9459c811502260aa43a1892d0c7e2ed42848ab481d718443bc8707077e19fc017855501d6074451040eb8c221dbc4a3876d131a254c075442f80da18443b687310686249412e833b021e10bc57c8401130510be4898925136e238a1f2c1d901ba04ea0a6c37106fe21e41f2814c84e701b4246885d085e1ffc47c88cd0fae00bc492827310f215f452a84b7122515f63b6877912a61c1c4be8ae7077a25243cd8ab2896f13243ec88e300ca26dc202841d04b612dc2b84273924a1ffc2be87790e0e09cc471457d94aa244c52488e2891b01b44dc442f8ffe0dc41bf887906960536552892480db184c2be814d0c261264217813501c629d45a386110bea141c3b687790ede26344be867f128e256445f8a6910a20aac2508b4d005601b2217c37f06f20dc40a68613091a218443588650f521eac5638973175e279c5a6842f100e209427b8b51013e31622e2c7e716a62242246c38306e22b1c21784f7147a2d3430989e706fe00bc2aa86110eda1cc44c688bf0afe2b4435786a50e261cfc2eb80c7080618ec57c848c8aff1fac5a988c884470c3444e414d8c2605344a686110eda1de43b78953131a1c1c33f894712b222fc571863d13ce17042e185c5077e233c07082231092216c2c4824d04ba210c1938329062615fa465c5d7147914e612089a8844725342e3814d0c2618443b6898d15c61dbc4ac89e70c7a170c2e287790e0e0efc33f8947117e233c06882230b821cc44a98601123e237c43a88cb156e243a111c343064608e4111883d0f4220ac12e8539153e20da467c8d3119e272a1dfc1e105ea0efa4a6c6110ede25645d7876d0e622ab41bf83710256210c42d884d04ba260c4db833f080221543f6c10f15f104ae5f5834302562a9441e47c98fda01e4367412b84720d0c191860102551d56308876f12b22d343d0882b10622d3c321c1e1129d0536309814d0afb15f44a645c785e629c45d7457d8f061e344c68707087318f42ee83ba829b18dc1db865f06e20de41bf8aad0c2600bc308876d0ef21dbc4c6870712b22ebc2be8afd147a13bc2eb85e30c760f0429681cb0af605342e387e682eb1e645478c6c829b05341a58175100a208c0ff8bd90eaa15bc32187c882eb10e40ba414d8fc61f7c3f08343047205322bec7e510860d442be45178c36187428b47358c7a18fc2e287348a2f17c428b494d947a11f437dc6fb0e0124c628e8a8a8bb7176c51e47c98f9214743cf49158b6e16cc3cf48cb891e04541938aa3095d14c60e8853091670c243c7489d8e662d5422a8c2a8a37146c2dc863491332f0403e874691070d8c0c946ad83b2037435689729067069c208445583a21152174c81f01ea0ba2407c21904a1) (ReplayFast.packedGroup 6 0x21841bd837d0c1218443b78959117e1824308876f12b2177c5a68b4f132a078450b401380260dc403788ef03ca24d43a5874d12b2262c565861080df00bc47e847108e600fc475842508461084046808b010e11d423785490ca601bc418807506d220440ad81d901ba142c0be86b90d7619f43c583f880eb1f045ec86b306d20d9c0b382e10b420274499846700e628bc3a486cc80df0bcc2d685e70eba1d7c035c95913162fcc308403f8c0e2c9459d401386e200bc09581cb03b20794009836700d60dc4017812b039607640f2801306d207840e88357026a01bc01f8a63057e01d42548131016a044440340b586ce2f6435980b508ce0a1c0818111868627fa081c87315621f2438440b586d2059c3598367107220942bb8c5b18d6027434984890da901d60e581d903ca0d9c24c80750fe6200c4038817050e04ba03ac36706d218945ec86b302ce01d42338287022215dc5148073020627b400d819d048a2cf422f80b512cd040e5ec86b306d2059c2338367050e04442bb8a2900e604bc3748c5302061b3a097c54908ee10e4205411190e604bc558893080eb20e441b88250a92194c3498343066d00fe1b3803f0f421e743d487cb08ce0a1c5148bd90d66166c03981030e9101be009812b03ca07840e88371005e0c941bd86090c221db43b7873112b2177c03784a9097a31b4151406f8c221dbc4ac89470ef219fc0e581d903ca07840e8806f09260d9c143836917b2059c03a8441025e314203ac36902ce2f641b382870bbe01d45a68a0280eb177c097851d00fa06740688b4d139501be308876f12b2177c45f8754802704ac1dc81e503c207441ab8371005e004c25486070c221db43b7873112b231b42ef8b6d030e17ac53182bf0596181c308876f12b2061c5b685df0ef21a340f081d9005e01bc468868a80df181c308876f12b2061c5b685df0ef21a340f281e103b201bc406868a80df04d4254836902620d9c14981cb0c4a1264359816700de1f34439809d18d61aaa037c36902ce1acc09a84a902620d9c14981cb00ea15dc635809d02220a3c23b864f00de24ba03ac6070c221dbc4ac818716da177c3bc868d10ca1a2a009c07502560ee40f081d906e200bc1b382770026234443d86ad0c2210e42b2401386e20d9c13b807502560ee40f281e103a207640e5802f002620343568a4a80270dc41b3836905260d5c09a86b302ce004c43887c7121a04c42bb8a6318d60afc08886e9013a122623b864f00df040c03785670339004e1b88013091221ca356c7790ede1a344ac85df16da061c345cad10d1616b401146ab851e27b400d8b0517a5122621c891880270da40b38bd906ce0a4c2a4865305c2168408880130032027428e84890af2131c30088de80eb0a4c09581e503c207440ec81cb06e200bc192837b0c1218443bc876f0cfe251c4ac85df16da061c5018a25140a0a745ec836906ce059c03a429d917a1f1c4ca41878a0e118a03ac5490ca60b842d08111025e004c220851d013a272c03a8a8c80d72474420882108ce0a1c5ec86b3030e1b6c28e807d0f0d008e14f829d004601aa349c5a115d511ee04282d308f517ae017837d097a04542428af90e7e0f7435744638b6218c210dc5eb04360cb2095c12b08c60f044a787030bd2256460b446385e604aa11cc607177504ae1ab823902550fe655a8972847308e416283c1129e1c0c2f4869284730fe40d7850b005e08e41c886ab0dfa0f04231870287f31ab42f883f88d57142c06e83910dfa118c35480410282029c154423981ba0df44cd412b86e208e41bd812a847308e44ce81af02761aa43558a7b12b21c143bb83c10c22178c5f9499d84720dc4095899b8c12285c30887790ede19fc4a38959008223c44c4c5df117e2d3a231c9590bbe251c31686311622276430a844d0ce508e61b8823906fa04aa11cc357005e08e4231860914c618043e74463929e18443bc867f008218443b789590bbe118c45fc507183d118e308876f12b22d3c30088c48473027c06883710f8a182445f823906460d0c1b4846306cd22fe412843910791f1617a894e8bbf185c2ef47ab8f8a29a2231c27f100e1eac62b4253917e184c47c422584a6089201ac4630069261e15886e2930b144c00c828d851a0d9a4bcc96b12eb03a44b6c22b064125ae644894a92a3216c2028854929b13dc506492d805e2412250c4a10bea1cd247bc439120d220e1a28a928f7b13cc3dbc5b10b522b423a3c07311061da2217c115085d067e306819e885f254c398842e8cf3076406d86788a4704140ce451781ee041400d44b9931a254c30f87b70aa510be5b08aaa830704544a981830a460c9a1dfc1f716f5031e29085150e8d00be1df806d018e1ef4217802f01c612e2217c3830702145c21748cf8f1e22de2fc891e8f1f097419f4517818e181430887790cfe038c428813509321dbc4a382ab12fa1db44c6878f0a2e088a3dec06d077e031c3de83e5097104760d480c502391ef606380dd0c0a18443b7894711e207643bc867f00821c1c59c876d131a0e0c21782230e6a145e2f988be885f0efc25c806c877f17f4036402f8c0a031c308876f128e1de433f885111e2031c30286110ef21c1c1df876d131a296c3b789470cfe00bc2aa806d0c4a10ba21cc34315490ece1a18bb2830718344a9898d157e)) (q (ReplayFast.packedGroup 6 0xfe400988350c0e18443b7895916da1dd433a88b911ce0edc2aa86b911120ea432785c1174a16b42f387f10c5610e431846b98ede25645b6877912fa186414a89df12fe18ac27085b10e3904c600989090d52240430386110ede25642988835026a0d0c4c985ad00d618ac1b886190672193c09888888d5314c400986a887f30fe448146a9920e292446c469386e223da2ebc3370d260d9a298c013121220d445c87c311ce0edc4378609097e240c5d28a770bae07443548901077218441bd81378ef21dbc29887070d1a25644d681368d53283c345c37100d5175e009886f0c122a1a25fc60903ca285c30882f10ef21dbc38389590ece23a21fbc079007a0fdc14382b2816b08ec05a44b781b62522098c1310e81124e290851518a111d638d861716b50c3e399830e87f316b41798c4714da1c0c2f98617126e256418e80df07f110e630b84450e390fe65b6862b0c6217cc280871b061f0c74069896a84f7084c333422389de1aea09bcb6d0b5a18c4315806f08a60a7c150821504f504be2498804822315145df40b5813a24cc180874680eb066c0588196802700bc00988d7005e004c46888fd0fb624a4097861114aa3152009c075022211b4071813707f21b34071846d0026126409a84bf13de1844354876d0ede0744398894712b202d41558988826f01d4071846d0222004c3e388eb117a088a03ac075061e181c23881370c2218043e788c511e604ba187c11110aa180448740758222004c599807501c60c3c2eb83f910ca21ac111430f822201d41878013122617e421c431385860eea03ac11116660c3c03a84750bfa1e94427884910860c4c0ec86a888eb1f5c47c88cd10f21a2c1894471896e11d203ac07510a90c3e0888b330d72004c01786110d5211c43b687790ede07440f086010e0e25641dd85df0d9e0c3c43a46cf8222243a21cc90f0bae21d2088c111087213a425f86cd8bf2038c23680130f9e231447982228d73079435444398222126409a8471026e11b40718438822317f430089210c021ae408889168d77256c31846b98a9218042048b0711bd1ab606e8b988d17076400986a90bd2182434588788d53004c562468b8ee60ef22a1c4c70a85166e2f588728a4f1ee4308451b86120c2c43045118c122b12217c60f085d12fe071846d119a23e43eb8013044727bc5bf82ef077a07441114137909e1e944248137025f004c0974471802612f43bc8707077a074423844bd8c22294c236884288e3004c1dd8471108621943d4886b08da0bbc11144718026294c3b687790ede254c4be8959143e22cc42788491311102e1d4833687730bcc2d683bb0e021c0c4a9895917062aaa193c95f0c5504460098110862704540098a5304721db43bc876f12a61c1c4a38aab064e0ef41dd8313058607440f081e5182214c2187c4a90e6231b44a98115085e12f41938471090a0b0c3b0424f83ca2b12097c7790ede1c1c4ac83bd077607444c4406b85e616b41dd870300d61c12088c1e512ba0ef42f4889c802700bc0098bc7061e102c071846d00260dc424c8135049e123c1fc811103b2079409787350c221de43b787b912fa251c15584a108961eac39b851109b608e408788ce825f04441dc81e503c2076420580e3049e11b4247812f07f20c3c01787350c220c2418587790ede1dd44358865100e21cc4be89470cea298c32a8c0b0942112c2d287ab0e4a11ea088c24f0816044423680e307f21a2c239c47108e600fa127c30f0816038c1b88135049e195450885770e6a21c4185888b173a193c1b383690b4204c4629833f0a362baa127c30f049e0794057424f861e149c354859b081611b425f8611049e1a2a355c46d0c211a2e071846d005e184439a8b7f0d160f02354c371061e284405746a786161cd2345c77906160b1433f828f16fa2b02187c013119a1f5c20580e308da184439a87790ede17d4186830f12fa251c544844b186229a22f5c3090e69166e205857786120a722b2c7d10d511226118823f0dc111fe241856080af0fd402b447593722172205c4b7081511be08a82388817004c205885c888307843e2440b802626e2168c491093d01d62fe8912802700bc03a801310be00bc071846d11a223f43ed8448853b038c39a407580ea0a74009807508160dc442b8625076e19941688a54881701d4205829d80e21f2c46088ef05390b4632887770a5a0b4203ac07501c611b424c813508731cd457d8611061a0c3c28387790ede25f433f894714d221441558c31094102d623980b487f312a463686a710a104be0d9812e85c30bd4425428f834a2fd209bca5505c101d600988490f4a213c2aa828f005e102c3038a550ede1dd44a389590cea177c5a688bf0d5e1c8c39f843900ea2d3c24283750fe2253c11c8845100a04dc317847b0c4e0fe221cc1af036608e2205c01305c20a3a1fcc7a70c5621642d285ad104608f44f842e190b621344a889828547177c4a2428f80260a3c421886b10ca1ea414ec46d08fd0a3e009837b06fa1824308877912fa22cc42787a5109201d2037c6170c2a01ba10dcabd043619ba097c1a5035e2c5a095c8eb0539044607188b3022a25ea009c3710026040e21c8408816b11c459d88ea8027004c1b98bea80eb1de43b7870712b2177c5a688bf00df26545a78a008027004c3d6888510fe) (ReplayFast.packedGroup 6 0x150a02bc3a7123202d441e891f11c202042ff8907005e249c02b8a0e8103112403283a71232134c204885b116e249447a88c90fa60e6c48883f10836241c1f38a5501121de43b7897d128e256401587d080af102442d83a7089220dc05a88e100ca2464269891f03fe015c04080d10222055c1a585eb10ed044622480ef01f21b8c11980650286047c13889630ed6098c1b74081889201941d3891909a607fc50381590696044408f839b0ed604cc20e841b012615cc2438080823f0e9c48c844903fe15245df8c4d0a3a121c1f6841682230e9c48c844909a61f741cd8111083a121c6264057874e112441b88e100ca246426987d500ae03bc0b587dd140e0e6c1b7811f083a0a2c2b84057886a0e9c2248837016a2384032891909a6247c0ff828d140e015c0498167024e0e6c20e841b0ae602061fa808103290a3622480f9051a1b8a02bc435074e112441b88e100ca246426981ff0faa281c0ac834b0266015c2a486e30ca626142e785430139015e22483a712321f5402b8059013a173c48f88e109a60fd420f856b0ca51ece1be879480af247c02b88e0816b0e9c48c8449106e07fc3e082b10f661b8c03c819d0a261474007828706ce20dc1d38919089207fc3e082b10f661b8c03c819d0a32241c017892719061f541d580b4906f207463288b7124a102442d82a7120d1d364938c650e9920c663289069023186460b47fd88da24e23d7c50b0f5d112663284488f5b11b452f4449920e1eb43fe840910b6038c23688f511921f4c224480f86361ba630f86e88ecf0ac43ea8766900b017c37347f380ca132c0ac44a1847632aa1f8c4d107e100ae07484a100560c823e8c96b09751f36032835304e90e9e632890708120e9c42d47c989962c9a3e2c3d907a60c0c4e64349869224423e0c0ef01f2261a3dec46d03ca2a1a3d6c8b712491eae1a987088f4f031c0cb4787872630523b9c05917591d9e0398079139a1acc371476186160d82385c0df12d9029e18e830d064211b40f2813b02820ef44a781af014e007c62446cf8ede25643bc87070d9d1a3e30f89988a5316943b241cd8226073409d40a98c32184c4488399124d008627f860901ba18443b687790ede1ddc4c6867f128e1d3c0a0813b1366220455a855d0ec202a4089802108860fa4385868f011e19a4294838b14151d8627f89c88eab0f641e9839d0c951d360178906891b1234373474b8696048464786e68e93182447a87d30e831844164c6190e821de210cc6190c121d043c6862b0c5a11441b9831106521d1c38082af06ba0d6c27082c90432165435786cb04a11d1e30c862b0bc630ca3a0c3730622182438386f5029230cc1de832906b628dc16180ab16ee203a041c3110eda1de44a982af0e0e25f451b8ab301060c72397c35d12ee18aa291c0790a45168e5638a3c874f247c2fc83a680d301a414f43a788da18443b7895911ea23244928b4d14f222fc2d143838c5a1ef4315438183b2036c2368a5107ca1cd44a7877907060e04186897d0cfe0c841d381408e4f176c30845a389fa17a430b86110cd21dbc589870b06ca0a8e01483e881d7034c075415582960a8a079c065098a0d2c0948b8713ae03cc0aa44bb96da061c2ef871a838313ac0e0431f822a038c184846d0e4e1cbc4a9897d0cfe168c196831f027a04ec14782cf003e02942ba4123824612ea39bc39f11051c8e282806e8e130f641e8820713991bf61968329035e046a374c24b004e28d41ae863d0b32085406080068da7092c01383870aa62fc451a863d017e084c36946db81a21cd2367cb9b183605341be8560829b2d345ae8c1b132a2d3c0a643f38a360c6a1f5c3f307d6313a366c46d0c0e215235dc02716a912e61c384b88d73187c50e46a98c3219b22b2cb4911450b3624785650599032e065836886cb251c4ac83648bb7184c302876d0ef21dbc4c6870712b218f42ed83ba8d2717fc3fd468b805e1fd2271c39509c50bd617a82ef0821175e5b686310a021c6a2b0cb5d07760ef40e78b4e8713221c13f8be8859b037421b424b87120d6c166863c8017002c00a811f049603c40a74531895a12ac08b8046897f11b45358610888f095438f43918eee1d3c0f2855d036624d43bc867f00820aa43a185610ede25643b687310a52181c15486fd0c6218b422386150c3226541c88115077112be3168619111d11de4b8831a888b06c42be443986820cda1fcc1a518950f7e229829e861f0c3c1158b5687730f741ef84ae826f0dec098c2ed077501be2d6863080d7004c1db890902621994009806f10de20d445c87c311ce18dc1db8555174a16b409b89010c0e1fc43088a87088201ac3bc876f03a21a344ac8b6d0c5618c430b86190e3a298c2298a66826f004c41a85ad076e2e942aa88b911ce152409b885308da18443bc876f0eea1ae438389590cea22241e08b6d0c5618c423b81d90c2e170438e84450bcd04de2a488350b5a0edc5d28343026e18ac30c88890752175c23b41378f1a1c1c34983ba80df004c41a88b90f86239c1db84bf12062e9409b806f120104de53b86090772285c308837b06fa04da037c5ad0a9201bc345865280df004c45c87c311ce170452987790ede1dd438389590cea2e6c1e0862b0c62179c0e8844500dd04c60098909106a22e43e188e70a621aa4480813110a6))))) (q (q (q (ReplayFast.packedGroup 6 0x7407e840b0476016403c83f7190632ac180809c88170224158801b02d6031c03ac0750dc6065a00ecc8d10ae11b41db88390ff20074057841711de23043e588190c221b3c439834b08150c9e4818c8d10ae11b41db88390ff200740578417011223bc46086110eda1de43b7895312fa25645a685df117e1c6c35f8917047a0c9c2f7850b08be20622f7c7cb118202bc6468857029623bc4ac8b4d0bbe22fc38d86a10bc211b41db88390ff2007420b8bed145603a418d8945042617bc48686fd0fa221ca2f7c3e91355117e04482b105c611b4057829309de189c2f788730612252455980e90936129411643279206022405786250c622074277881905620b8c570872d0d66006c02c807908be32ac3c241a18c3229cc397832703420bd220bc0af107a223441c87f911de1f2c48b88310c2223741648065082e21ca418c46d106120f63ee808886ab0d5413a483980261f5241bc2571615022648b80891063180442b46a986221aa2416c2070d0d143628684628ffb1824308876f12b21db415789530c260c441c38aad0aa628f42ef818710cd02263fe808910e620c4090882d122e02042b88065012920c63fe8089012221ca416c4ad11b91ff63fc80af107211b447788c10f9618443fe876f061e256425d87d58faa240a05ac46d0169022648b846d0ed224e441c8ab3045602223b4c46d158d168e1a9893a872f168c48e4089815e23bc46087cb011220121cac8190d7608041cb8395056201cc416819300220d8c00d823b0ed120b640c82b1015e1aec10083b713da145c42b803912052076285863082470d2409144c5898a3292402c5ff12051f7611e89168fab17fc48b47d386ee073c1de440b84ba102a3e8c3a9151d1f2635d83688f8b0d1c1c985728f830d2c2b940af815e246a3d5c25d06960cdc32381108e130d2c12e8b0a85af049404e417786961d2c5db86e70f0a024c0bb4289822a154a0dcc3d305ae06e405c809c83eb1e3c38481f50db9089614482248f23005414182b1161d1d5608a838b071a013e258804f008d0136026875481e70134079478f809a1f123c3c04d0f550e26026838887d701341f54785809a2692384c04d0e111dc60268c228bdf01342f74767809a2e9a19ec04d067911e602684788c9701343254759809a2972096c04d02590e3e026838e8ea701344434405809a101238cc04d0e311b7602686dc87c701341f1474d809a273a01cc04d00711d260268a64854b0134152472d809a284a386c04d13f5160e02685828dc701344f546bb809a273204ec04d0139190e27e8b1a8ba3141458d413188da04c417886428b9f1dbc4ac86190c56277c14a84e10f6d04c6185846d0c221de44be831b04521c1c39a88ed0d760dd409845cb8086231a2c6c537118615722c5c4c30969162606d8b0c833f1c3400986eb0bfe1b8202bc19f00ad060e0c180568b0f1e3c02b43b38766015a2b9caa500ad15c665d80568ad71e1402b425f84be015a20cc41900ad0cf619e80568123024402b45439492015a272caed00ad12b6521805688ef2e4c02b44498f22015a20fcab700ad105e4f28056881320b402b4405949e015a1f8caaf00ad0efe3ac8056874f1dc402b416d82da015a1cdcb0300ad0986130805684b7096c02b425784ae015a1a4c40500ad0b462e88056851b172c02b425d84ba015a145c58b00ad098e2c3805684470bfc1ea416586a60f4a0a2c4f705a1050e2c680568267288c02b4127936e015a027c1e302890136027804d0b1a1f5208fc5c10223162402b40a9817e12b204cc9e100ad02064c1805680d300641484057810203441d3891900ae22a4034865b0892082c204885b0faa03cc35388908103015c454844906a6015c45483a712321124105811119520562034c831124a04441d389190892015c454820b0812216c030811f112202a40998143124e184c034883d0ea6020443b8677103901a61d3891900ae22a4224820b0222102442d8061015204cc0a189270c26024c04c82eb0faa16b451e878d0f121a3433e8127103a059c396819904ee01a20a1c6590a9a15ea099c05711521f5432540a9874e246422480571152082c1a980a9124e196458440a9874e246422480571152082c204885b0faa00e441e85ad06a602a43c4867d0f1a25f43098127103a1e1c1e78877139a0c2402f8476824f015c45484490812216c073867717320d2443b40a9874e246422480571152082c3158a3d01520594493411f823e20f430c840910b60c2c08883a71232112402b88a90416305c3c6897d11c20d4c0328b2d02b1047e204885b074e246422480571152082c3ea8c22822311241d384e5123103ce1a9870907a60c144e6408982961f42040c3a71232112402b88a904161f043b3819c80af03cc22483a71232139402b8891116e249448f874910ee020441e823d08920e9c48c87d5011103ce02b8891116e24943a48877089220143a6408986960efc138827505ae325a040c91f116e2494204885b00ae224430c830b011220740b489070e9221dc22488e101e6020205ac6110e6a1de43b780e901b225f44ac87d08113015c44888b7124a1d2443b83a7123211240ff88e100ca02041a587c880af22dc49280b5107a16b41d38919089220dc0ff87d5123e238404085ff120e00bc493854900ae0dc4509892b0446) (q (ReplayFast.packedGroup 6 0x222442987c311720de430f808310de11b414c85c10f2618f2041c46d01061842048c091024215c23b4c1270246106412b83f50dd51d4e101809c8e8b140427980ce8e83196c5e7472f8d760d9a395c34d07a20f4c04b864a8e3b0e8c386864b041a0f6238dc749041a0132369c34d07a20f4c0fc864a8d9f0ddc57946958c120b2430840b1857a0ad405881bb83761a5235cc1f9041a0272357c60112091a5616f809c8d1f105c328468580c609ba2b1c5050ac519ce059809c8cd30ac40cb819d02d631a203ac16f00e919962f0854883db252c29241bf814a07b2043c087037d022604380888343021c0d04663810e1ff205ac08701690e0e04383828703021c1c0465d810e1b3a10cc0870431008604380208593021c1644083810e020a2e7c0870b9d04c60438130814f021c0534155810e05522ebc0870bad0c7e043831e85eb021c17a44bb810e12ea0a6c0870299158604385608cb7021c3db4659810e251208ec087023919560438b5088ab021c22a463f810e20ca107c087041d08d60438234806f021c01b40cf810e033a2f7c0871871174e0438b368b97021c54c41e9810e07a20dec08703791046043841085ef021c17b45c5810e23fa2cdc087169d162e0438b5a8b13021c5aa4581810e2d622bdc08710cd07b604381ec8af3021c4ca4575810e1c72216c087085915b604386688ad3021c3394567810e1aba2aac08715a1153604386948553021c154454b810e2aa2047c087011d1526043871a8a4b021c2e94473810e2da2212c0870e55108e0438a628843021c2ba425386360c84185825285c7020412e8a9f01290a6612e811084a72224073880882570f4c1ec839d0db902363f080131051022e25084b4810f2354212842308420234045808708e604ac1a4854310d6182417184a104a623f420b84b484a7182414c825304ca294a239c52508e6239a171c52511ce0a6447c84fd05c5151e31b865e8a8b0d242c540ff847e03fc569453184ae049a292c42508461084046808b010e17fc4e3402183b6008228fc60f0a6111ee162847a8497187c125451d876e1dc20d6c60d035914661a9882c8247132c09145178c1a1ae2289c60d0d1d01361a3804c89ab155426a44d38aaa1492267c5550cc9006e2bc801a899b15ec00d44c98b02006a104c20900350836106801a83e707cc00d41f783ee006a0fcc1f90035131e289801a8417082c00d44c18982006a258c4c900351286263801a8927134c00d448b8916006a243c54b003511d62b6801a88bf153400d44338a8e006a218c5450035105e2a4801a8817159c00d43f98a3a006a1e5c48700350f1e28c801a83ff07fc00d42038406006a1dfc51f00350e5e267801a872b195400d438f8cb2006a102c20500350e2632d801a864f133400d42e38c2230dc4ee42998bf223ca14bc11509610a064a4831b004e08b2020c46d0c221de43838c2d09e614040f287770e9e24d433f80410ede25644a7824f014e11d45a780df0d0a088602983f880af0e1c02b41bf94a21de44be80eb0eee1d3c33f876d131a11b42c4897f01b6076c39a8141064225242f9830d003e06fc2e585330f7e2dc45f08280837f0a3c5d041b1852e2422057c277077d02262368740803b0c0417c809c8037245c057801b1032007444686190c02215c1858169100900762b48089003a1f14452408983620074452808905fe02bc31281bf0f0e1d9c1e3827f02da0b4432e41bf8036206411087f88363007445280890036206417f80af11821f2c0df878716420f543fc891d06e20e4c35d80db10e6027c0d841bf8036206400e88a501120bfc0df85bb079e1fe41a3822181b6166a0e2c349038906fe00e88a5015e189411041b18c2611b44a487450dbe25044c687890c7e18f45ae862b03620a6200dc089003a22940bc81bf111a0ac400d832705c6215a193c08913da301200dc08905621d4c1c4816b030a128400d42e3815e022415888a505fe00e4481851705c6006c11d80790a460acc143849285c705ac3d341bf8112007445282ff05c606fc1ea8753064e0e6c48e4327803a2294171838f10e602bc1c386090c32015c64841bf81121f7405781bf191a215c236801d114a022417f82b505661694039870d072d06fe1b8801d114a0224171838f10e60c44057861905fe09dc16f875307b20d3442b835b0df225044b080d1037d0b8e2b482e3072a1be2171c089003a229417f832705c60f1c0df42e3815e0b8c3b4893e872b262c35542e385c61fe41ca80e30fa90e56044801d114a0bfc1ca8089003a229417f85a50ea60f2c48b823d056a0b741364327815e0b8c3fc8089003a229417f80d112c22bec4a08789127e1694193840b031a1f7415e440b81a2022400e88a505fe0e561e783470b350c9e22885a5061602bc30c808902f223bc460837106b60d7413b859509c20ae438e886700e617143a4887285c7022400e88a502f20bfc0578a310cc6309c42b8371072a223430c830b037e03441718961045e1b7c4a082af0f120d6c219893e837f0c2c057861906e2022414988c10f960c9c039870d0e922474439840b09de065c0ad81bf0e5e0d7404e85a50df20b7c4a082b5044e2902205c30b0c3211b44ef8afb0ac61e0c4a982af131a1b4a193c30b0c3206740c984ef0861007604480af0c4a20e43fc8417064e) (ReplayFast.packedGroup 6 0x74e12d85a28227074c1c6811289ff15ec2a9447f8926082c0ac43fb8c2e13cc57242bb8f4619ac15d83fb13a506d61be832a835b079c23f4113822606b429b81b4894b036c39a421984321c02004c4ff188a20fc0048834893718240a7810f147215f222ec6c10a4906be2828ae4811b126c3364009811a209435188230c1218443b789590ef225f43b6898d0a06039c40180e30fc20364074830901a220ac3d08009108200bc309882900c2279c0fe8197033a06bc520882702de12944a5851f093613f427b866f0a92165c2c7863b0efe14b422e801b092620ba28fc5030d46208c06c87a101d220ac25285c90e220024420808d104a1824308876f12b2184c4f389470c52169c32c83e91299129628186a310460024420808d104a182430887a110560c240d786a310461de44be8a41104e140c073880301a2038c3f0802f105207f4030819702de06740b582110daa01ec3bf8bd50d76059c5ef809c835f18443b789590c26279c06c80e90bbe2d3457e865909361292004c08d104a1a8c41186090c221de44be87070eda254c3b7850306120c6c4ac80e71006038c3f080d901d2023441283090c1220ac3d085df117e2d3432c85490422084c10b86a1069e1e4c1b881af021e2c741cd866f0f0a186441386b30daa00241a988291736166c2bc8581013e147c04e45d38cca0fa22c8c53d0e41157e30a86170a910c5618a8c0084d32f7456f400b8c9609a4005451f88be2852202c4050edd140e0468825107618042f588228583043c09941b983720f42046c2c1105e02341cec25d07390b06046825d18cd087e075800680970d2c12e8c0d009611dc5cb408d89fe20d4046883b090620ba0f0c46d0c221de438388ed12fa1db4157830b0e6a034c06f83e506b618841de83bb03c2162410f82c089ff17fc41d413983b604e456a439d868e0e743a4864b15d10d7e20087ec86b30d14651433b8ace2d9a160c2c106b217cc1af412989fe0d2c094825d067513fe487848311b50be617c8c9489f70954118827089eb03f432044f18c16248224ac0650926055a202c50b06c90cf619e805f08091236490888f102220ea104c28f084507de10481f70139120e0328090885f1de43b7897d0813256424684ba865f2904367822912960a2c2e242ed8916237a145c2f105da14920f4c0ef0d661cb41d583ad03f600420c1c3090c1228e45554165902a17fc40d40a9885e10040c1404f8926250a023c6090a66011c18484090c221db4630804f026a08dc24c8165131a2ee4603828b06fe0e341c587770e9e0c944a989d503d2140427986110ef225f418d86110ede25643b687310e6a28f401385910aaa1a7407680c3015105960b2840905160dfc455804f026a011c19283090c1218443b6895313aa1ddc3a78c61131a0e2c1c68533039607f42ae8c3b0abe207c27a85330906140c2e98a7e82cb1024145837f1156013c1b88637087605920f4c0ad03d2157211bc04706121824308876d0eee1d3c398840905160e2c29982371212147c308876d091e14cc01f8c6109f613c44c6832f080629fc389861b0acd0cbe31c87cb0cd908de30486110eda1dbc4ac898d0a66232c5dc404f8c1218443b687770e9e1de433f828b009e08dc27f87f4846f1e0411b404f809e1a4a11bc6090c221db43bb874f0ef219fc204828b09fe1ffa023c5330eaa11bc14583870f7e0dfc24a840906e200fc02388ab1126207c3ff86b3046e0cba3aac7bf0c061aba023c6090a6618443b6898d17720a2c39884a9190a1ddc3a7876f12b2184c02380ad0a0213cc3aa47cb8b2e100c35885488eab100c38985670b2218aa27fc7310a661d5224ac7bf09fe1254282899e892b1efc27f86090c221db44c68533092a2ee44cf449585160e3429986090c221db43988c8107161ddc3a780ad0aba076c2548c8506fe1254023c38b071a011a27fc6090a660a2c308876d0e621ddc3a7838b09fe147a3dfc40910ba1e040bfc17f10a51ede17e87668f030a2c1c5838d0a66182427e8611007e1ddc023874f0159147e056848f0a3d18760cb803103311026145838b071a14cc25486090c221db43bb87750e6226343a78675190a102453f85f10c3a186c2558047015a100c3898567187611443904495892a140a204c5330c1218443b6828b0c7217e42fd8409091e2412056c0ad0ab9140e2e18acf0f0230ec2ad850303d1013e145838b071a14cc304811514a21db43bc87770e6219fc3a7804e8c83019426881588517182464885330c12254c398898d0f7e190451985f10b820ca4255824d08020a2a056c0ad0ab507e61a38389009a1c6c0fc87a78c960f420dfc13b037e04f23c9c46d15911dc63a485bf025915ae563893e8a230dcc288421992a60862246c14b12f110761bd83ba8837107422b841a81071abc444808312161abc429856b0fea12341b883730f8221ba246c6ab0ef21c1c4be83bb14820bac113877110de09741a5848c8ee31f0c04485708ad71abc429846d0ad621bc1b987710c2115ae357885311721aac3bc876f12fa256452082270ee225fc1b8856b120a02045b78b4d127e277c2d285ab008216142ba84d90d1e1c5c1f680948ee31abc42987c311720d6c30c857196de24121adc30b0eda1de4157870712fa0d6c1dd83bd1482258407582c1042a1154013894a8107))) (q (q (ReplayFast.packedGroup 6 0x17c16b41cb8bea17c451d831c82eb114c2ba415f8616186426f40c3840a01c2060c76f12b21de44be8a4113be173c14a822b045215d40af85c88033009c49f861900060304061822d00321afc2c5417381d61c2c0da4171845a000c076407786ce0da413f817302e2027434e801d00ee0af20b2c411061e1492038c07102c905b617f823c82af16b41798bf30bbe22fc5a683bb0782190c2b4842d034a04be362875b03d602142c8407180e204ba046c0650a62048c3a6407182ea207c406879d00e22084036880b149602340ab816d0fbd055e0468175103e01c4410806d1016292c3bc867f12fa20343ce80e312c220243e288070612274c05a8581044e0bfc0e586b90282096c028826e811b11b40ba881f00e22e8c410407182ea207c04687df00e202343ef80e314961de44be89611012004c4058399071e1944347852d102e11bc3e28806811b18dc0ba881f101a1e74046880b1496055c0b6c20b0a39055e31b808d10160cf4403830914961dbc4ac8175103e20343ce84fd0b02277c05a82070ece202417f870d05a205b2046c175103e2034525877912fa052c3ce876f12b2177c5a688bf0a92206c216875b0d7e1dd433a87070eda254c217813508da02340258807061225245598b9b050203a428f853d04260d3c3c9837d02ae166c2bc866d07821c843138028811b05d440f8a4b0ede25643bc897d02961e74406842f0eda11b424c880904a618644b0830b13be009c28f808c82db09fc0b6463984fe027228fc2170ccd06d628f8b6d12d618e42c5400f8ade2f640074117822e06d21c1c5cb070513c627889228bef1ffc00989088b271fbc00988d880330c2c23685950b2617dc3b0400f8032003a242c86310de004c3f242938e7a1b8203ac0751209003e00b800f033d01d624288a6802301d439f40098022002211ec23d0011002e149800a8e83245400442f985f20022246c293091907a60f480088cd319a4004473f91320022058c0b1001101ae149806a82ef05dc00441f583ea002239ec8b100111ce63c880088e3f0a4c5d2401d803a0022095c12b00111c764b7800889cb1394004422384460022291c52300111bde3c7800889c7138c0044447888e00221fbc3f700111b766558008818f031c00446d597c60022123c24700111b0638f800885630ac400446af980a0022352c79b0011119e23380088aa3154400446a38e7a002204dc09b00111a763a880088b7716ec00446938dba002201cc03900111a2e578800884fb09f4004456f8ade0022337cae10011199654180088cb7276c004463f93620022039c07300110ab6156800885f70bec0044287850e00222dac5b5001116ce2d980088b7b0a4c2de407980f20022141c28300110bfe17f8008860f0a4c18342b7856e002215cc2b9001101f603e800880ef01dc00445b78b6e00222dcc5b900110ad615a8008857b0af4004423b84760022117c22f00110916122800886030c0400443038606002231cc5b112d6157a310c31101ce1cd20d7c619035d147628e842f00111716185846d0b8917be184846d14a612fc1fd87350ef21dbc11480d312fa2564612865b0a3d174e082807b171d171630884bf0d4e173c114822b187d0cee31f81b30675160605a85678a3a002213fc27f001112ce32b82d8888b06cc22242b385660022248c065069214c409184b30e99055e2488b1d0d4a1552064c157019205622b1c6af10a515362fd8920895b0e3c2564545874e1fa21f8c34707e1130e61686cf0b8a0bbc29244ad8e3a1b4a20dc74907a10fc61ce857287d70abc3c1874680231acc1d68010874f1fec2ff868a84bf1e240a6402992b2177c572863116220d9430a844d0052174a016c6110c121b34016884310a6004c42684ad0fc500b6528885f0c22181c30486cd108621342a289510986153c1d3825f07e21e7c1f586f7138200b420d423d847a1f3227fc10501ee1b8206ac0d50a022bf206ac3870622181430c8a510eda15ac1fd8953055e13fa024c11501aa0122299c61303b614cc4c745078612158a26fc5ad14760c6a255c9651481121600987fa87072db41c186170e821602231c7f700262402178c23d0011069e1dd82f116da17bc2a68b5d0cb630642aa417f8c122b1c304861100de118c0d3850702fd118e26f8c16834f211c3bc87070eda1cc45b687a51092118c06785670ad21cfc39c8621034e08d452684850955069e0d381a3039e26d42874621877a0f041be823489572db42b387130eda1cc430485ad0c5617c420184aa88c7211c42487a510aa294c3bc876f0e0e256409b806f0e8a1dbc4ac88490f4a16b451e885f082e118c0bf461f98f20a2a231c2f30b5a1de43b787750e0e256433a813707760f045b688bf0bbe0dc41be86530af2170439040378c12190c30885b10b521de41fd8707006d033e3048a5507f61de43b7870712b204dc067850108c5186e28089e28c17004c3f144158a0a10522ebc3ab06cd10560ef899085b30d4c2eb876707420bf41e841c387a60f6420a81c305b202722ebc3d307b20e8c325459792fe223a29bc1d503ce152a25cc4c10971147e2eb862b12d617cc115831a8a0710bc30841f383e61d4a0c4c30b0c3e18141c381890c2109961328a7e846f240411b886e80af187c02b4449869211221c6c7870f6e03ca13ac64b04e9) (ReplayFast.packedGroup 6 0x185c23686110ede256431587790e0e11f42368617026218443bc867f12fa0c84213876f12b218ac2d6885101d61cd41868667003e04f4087894900260dc42ff858710dd088610e84270c2e11b409886110ede256431585ad0ef219fc4be876d131a2b9426d84dd088210ac110894910a20a3c21188cb0c750886075846d0882004c06f822d061a09e434082750442162213cc70f04eb17fc3e1422d88da19b418d8217045a1754363421d8c2e11b4308876f12b218ac2d6877912fa1db41578ae509c210ac185821d12c20d841ba80df042a08b413c86910d8d087e20b801883c324042a1886e83b7185c23681da8263074c30b846d026201c40edc4f915c9074e23683fa826304c4447861709b20c5c0e985ad0f59074e09a83b700ea237c1e3832713a2078427f873f0dc104c60e9821d08da2b1c098837508560c2c30c846d0f9e231431684e109ba076c355876d0ef20abc336897d06c2085c10f421d88560c2c30c8a4109be1b7c4a082af0f1218b427084dd06c20d741c282cb043a09e4364853e811f074c13a81790c3211b43e788c50262076c0478c9083b70c2c06f873482631f3c4628130811f0dd41bb81db0cce08b406986c70d7e023c22a82e083b70abc1ba83770616000c10a81db06c109d618584be83b711b40b086b508820aa20e9c61908da1f3c462835b0c21072e30c87010f060ef41dd862d127e0bd42798472823b007436a40f190b216b42368643120a047403881fd01e104762d6846d0ba103fe46f890f01fb134424840f186a603f2005c0f306a60c5c07f80f10d5e2b4c11886e10c0617f42388905023a16b427e86310f061cc446f812300ca243c27882d907361d9c005814f079e043c3238af90802098a078c0ff06a603c43708231038720dc46f40f386a603cc2568603003224140be861301fe070c06880f101f61b8403882310a1618b43c4867d1732243c46f84cb0396019413a41c3876e268c1a98181809e237a0bec31708e103ce1db89a3067a0d4c09c81690c6e24841c480f30386125446f416991be05f4038813900ca184c19e887510b20c240b4890506a60edc0c089a30ece141c17e897083031344032833d10ea0c241a986410192034408086e1063a27e44a082ff0f122eba0bec139067a21d442c835303fa237c0be872909ea24120bec3090db6013a09cc33d10ea216418483530f9e231400c84b3124204e40fe8581120a03f607e864111bd04e646f807105b20e3c19e887510b212cc49085050fb2241418486db06a619041e681d30ecd047623686050c0e182442c8019121e1cdc43a40258c2613f4316878b0e9e18143c1898d0b1a1e3435e82af147e2eac06e81db0bea05f40c0824b023a009409c44b785fe0aca258c19d00e1128e07387ae890f24f452844839226011c43c42658c261814132861089031454038447b868e1dc2130c2610221078610888590f9e231423684e50c22223c3bc830b088207844be873506ea0ddc06f858888c717dc455444f92020454437443381ba036c429442d88662602144c88f121e0a2443a4415925a229a0f5c4b10397121c52b41a58b26226a097c0831141021623188a280471ffc2d682f30fd61e6420487030eba0eec1e081a5025e1e344be868d12ea052c4b58689010a1054616852505960b4c01184810bcd0216097878d12fa25d43f58799029625ac39286c30f1219f434682f308121c0c1dd83c1034a1d742d68499010a07ac292850b172a0b2c0e584a3053e113c23d4085825e1e344be89750fd61e640a5896b0eae1a3417984090e060f043ae85ad005e021439080a3053e166429e412f85e61e643f584090e060eec1e081a50eba16b40178b4d0c6222fc2ef881d0ad210b427e812e881324dc204447f8d9a211c44b87b10a06228223cc3dd007e22f203dc61d0326139c03d84d288a7211c57b88aa8843007411d82b2883321bc48487c31172033c480417f908605fc42e43f788da268216bc23b0db9041e3098660818f041c0384011818e004211ac5ad0cc1069e3bc876f034e1c1c4ac837d07822d74286823485ab142c0374139884204e20d3c7790ede1c1c4ac8137077a2a6c0e781a6800f165400341ff83fe01c214ac2d501390a063b5836c84bf03f4038420b857e09420a6c7050f122e6c60d814d06fa1582103c4b70cf225041be837b0e0a097a0e4c10507ed006600c8801040e2b0c42f8309053a0a04491401992460724561885f0032081c18488e5041622b41a986db08fd082e10588d712522b0c42f82070fb6022444a85ff052a242a162c3f508310a56561885f040e0c2423688d10fb60a9c30887350a0601c43b780d10d4a13bc014420b91ae24a400c82071586217c23688d10fb607fc1058071115a07d632e8610811b132c046401980322f1a076c46d0c221de44be870706120c6c57a8b9b041d0066561885f040e0c2439a846d0c221de44be831b004e1dbc4ac83fb0c4a04d4468843b052a22b41a98b4d03ea141428080710ada11e434b88951022006427e80ec83eb18c44ef85ad03ea225214acac310be081c236861107f61de43b7870712b230b45cd8af5169a3084502425381b625fc1f287f1051e0b14211420791ca081c400892304a622b400982818bfe242a129c3f110f508f61e38070840f21ec491848311c908160fb815902a6)) (q (ReplayFast.packedGroup 6 0x1c41a581290952320411c8479021e27fc04484ef0c5e03440bb4089864a0024020846d0c221de44be801301122584049828481130edc00480410afe000c038407b80d60024020846d0c221ddc3a787790e0e15fc03883b703aa157427786cf000501ae0048013074a11b4308876d0e6201ec03581d5150d01ee2368c81025101ae00983a500d60f7401f812880d711b4308877912fa052c4ba8013074a0c9434687070eda1cc42bf807b045219ac34f806a80f711b418d830d0e6619ac344828b129e0eec0f3853705960a6a007caf5001d00f60048029005a00041db806d0032022446687d700261ffc23686110ede251c3bc897d0e0e1db439889530afe01c401e88930616290426186cf029600ac350894b0426020c43c806b823226d4094403d8032133c15881e900d607b455d87150f0a01e411d805900f6320c0ce803d02de047423084d2811323343eb80130ffe11b4308877912fa1c1c4ba814b01da0cbc43c8893069604a44ff810f04710006004802d08da18443bc87070afe01c40148013076e14b404480010ffe224c03684cf003201ac49583710ca101ae15881e90ca207b455d8715075a1e1403c819306c61082007cab3041e003c20e40018012004c0168001074a11b430887790e0e01ac49583710f8101ae004802d0afe01c402080010052022429683b7000601ac09783a90c661942097c28d0ef501ae319864c8003002401680410c6e00a4044846d0c221dbc4a3876d12a615fc0388013000201ac638830913aa04bc3f588f113b221fc06884ef009707b4337804a825f002423686110eda254c22280410eee1d3c3b789470ef225f4383857f00e20edc00184ef035a0aec057cb9b0a95000e2fc888f056207b4001406b88da18443ba86750ede251c3bc897d0e0e1db44a9892b150e25d4179814b185a06cc2ac855713b202bc3d484230b9a172416987430e22179c03585af07d102be236830913aa03b2001c5f9111e01d40f4804b0dc203e4337400198e2002423686110eda254c186877912fa0c6c109832906e21e4c2228217063a000c00080890e0e15fc0388013185a2e6c1548aef01a218dc296846d091e14bc33686710b1e194c16885f9111e26bc025878517b2318c58040898a5a002423686110ede251c3bc897d0e0e1db44a9830b148200bc0a5802b0032022405789d5098604bc4a58213010631c2097c9d910ca155c28840af88da18443bc897d0ede251c015814b0e0e1b3c4b0876d0e62004c19283a5012604a42548c6d09861a844a58b450771024e00983a508da18443bc897d12c2034452083570afe01c4114817681130024017801908da18443bc897d12c203443b789470056052c3838a4106161db44a9857f00e2004c1db87ff0fae233426784c3065e252c10882131242020c43c874b069604a438a86510952091c02c83af09aa1e140ac408386e60ca2035c9ab05ce1272025c09d0e5a25a2020c02f003100b62748029801200a4236802d0ede25645654029801213f4308876f128e2764014400f97620a2a004c905001e006445c85f90c022424429846d11b201ac308876d0ef21dbc157897d12b22d34020800911120c2c30c8a4113be022449f4009808224142fc89090c02214c23686110ede25645a6806b00e22364025800f003222e411681ed0fea07cc09e800909de15d433485ab01a2234c315400985e20ac44ac8bed0c6203442d2800918121baa020c9050bf22424300885308da18443b78959169a1de44be870700d601c446c804b001e006445c83b7099e30b45af8083045a1fd41278b6b00820bbc1c84089844e16942d585850aea0fb426c84e10e2e02bc1b0406b920a1804429846d0c22236402589050bf224243008853001e006445c87c30ef21974383897d0cfe21bc0f082730126094c3fa404b91b2012c48285f91212180442987c31112022443783b7025e003c00c806b0f561fd2025c9050bf2003c00c806b0fea1da4482860110a617e4007801900d61fd4025886f061201941cd846d121222e43e183b7120210640fb84930e3e05d408885c104ce045c13a894112922acc068822704520544137810f060e15f43c9809f06f6117412842758b5a1c143af814d078204dc3ca85e684cf16b437889530dde19d4380814d0bce24ac1e081370f6505d62d6830908da093412b827506e209e413387630ed61bb4377836f0dae25640a68277169a18ac318829f0c2e05d213cc0d117ca25240388941029909d64958955069d08b612381e905621baa0f6c27f0bad024e1a5825d0dce3034049805f0aa2111c37541a983521df2007c9050ae207b400782218b5a121a0f6c5710c0a1c9a007c7c3117215c40f6856305e20edc31286370cbe020c09a837106fe21bc14c800f070201c2007c56f001e0b6c2db866483db08841d340ab86fe1c1c4be86f5149a0ef44a48ab30afa0d3c05580bf004e068c161821303d908861db85710c4a18dc32f80830c261814025886f06fe08742ee85e30c7a27f451e421d86fe184c3028a4d0df62f0a0edc3b9117904f630b801308da074c0ed807102621844572876f09de256431585ad027a0344116821d04420afc0f985ff0cd22222116c0130c2e11b40988ae50c221db409e827501be1de44be870709ba110421383bb077a0bbc0e884550b122d5c39989f6827b) (ReplayFast.packedGroup 6 0x1d8a13bc92111c6049c13b8912848310040a1414f91c624840a781271226090413bc7ff0c02181c42e800f14aa22ac3b683f10e6221e408a814308022be41424241824e244c2ff806501221504484887910ba12f400082770ede22ac4a383530ece168c6148b0b0c9611dc0778b74829f238c490824d04b6097443c82410bfe0194300885d097a00043b687791156254c4be83530ece1e4c087814f01a2252213ac0ef0e29090649082410bfe118a120c7ff04ae248413c827510ba0d341748241064509d63ff85ff121209d414e427984ba21e449088cd0fae09e4142c5ff121109e6166802084ef096c0938913008e05dc088427586160c2444987c510f109be4c682af070e1ba2133c2671241095612a820e84d704841d942678bf624b212ac3ff0961094e1d38251802600220d6c1b3035a0272127c921118a198c4474247937a1842121c35303da0f6211cc4ef0c6908b612a84d100ca1b04135812516f60a9419a421780e60662108c52d0581083e12f823d094d080e141873902de0db20bcc16706d502f60b586fe80b7016c07c8158813704c43e0406380c6122c03980bc800725f4001405d80ba0da41b682df0406026c03e820102f20662101c1fd09da10b45fc801080bb059c0b5816f003a1ce437f805d00f20b5c04e8203091602f20e2c349038a12d42058475032d082604e801d0d09081e07c80ef0dfd064e2c181a3013905e610186e2821305e4084407f82f201fa038c19300e106660cc8070832b06540384197832e01c2101c20300e108161df807084030fe403841fd898e01c20f7c1ef00e107c60f8807080e701cc038407980f201c207cc0f900e104160828070831b063403841fb840201c20f9c1fb00e107b60fe807081df03bc03840f781ee01c207ac0f500e103ee07d807080fb01f403841e98a4201c20b7c16f00e1062e0c5807082cf059c0384185830a01c20b5c16b00e1079e31b843a83cb18dc1da41e18c6e101a0ecc63707ad0066329801883a7194400c41d18c9e00620e4c45f003106fe1c78018837b0a3400c41b9875600620dbc3ad003106ce1d18018835b0e8400c41a3875e00620cec3b10031066e2a7801882ef0b4400c4171873200620b2c39f003105863248018827b191400c413187520062097c657003101263078048823b21440df411b8c1a12e208cc3e10a3d021e007808681070c4404141178c1e045a076c34b04090316309863c816314e425b40ad868613ea053c2a50161019e19e80668147090c604402f805e0022049c0091141023e184800f08da08a449587010e06254c49b8409065631ec4a4404b8612003c23683730c32012c38081cb077a28dc0d186f90dde0caa025c61906e60c242368953055e012c19580c51435022655989410e0a2e6c3c486e50db20c2400782f312560a84436837d01460e0c208407b956625043c486df055e254c184846d06e618642558a1b127e0cac27085ab0af501ae094808109520252025c08314ee09ea022c50b01ce2a844a0867b07b60532021c30b001e1c1c4be84c3063a0c6c34d86bf004e05c2020c28706d500b60f98070802310c400c400f802600242ff800f0f7a00b40098009118a1f3c007846d05e6184454384410ef21dbc383897d0d1a2564495854d03a216b40b2830f0c5618c416583df0abd003e0168071002611b402180410f9e2314490800f0c221db43bc876f055e1c1c4be895901d600444478619061623b44b08a4113be24fc06f866708a208541b084e10a1e058435b873a8023004c00483c7056213fc00880450dc1003e02088c50f9e00b40388013001211b40f28611049e253c3bc837105d61c1c4be867f014e0344025888f05621acc5ec86e1047601e415982bd0b3e2c0423285d3033606dc007404b808224840e9802d011e01c2022c52303da07ca021c019005a01c4009800908da1f3c462804303ca29440de894f0ede223c175895900820ac449084ff147a00442d286d50dc1010e0208921005a01c40098009078e04c4047888f056213fc00886e100f2148c16b81f2805b23143e78041005a2482020c0130bf60022016c20703b2036c236894f088218441c083e50e6a0bbc3bc830b0cfe0822014c3950031003e03c82b3039209fc3394005868210e40dc833880072634157830b08da203c4b04001801200a4016846d0c221db43bc876f12a61c1c4a380410c6e01ac03d800100060014213842911e2219418c88bb150e2e6c61a85cb0c450016004846d0c221db44a980030ef225f40a589750e0e003c6214003808601143c987a8800301ec0358009005a00f40008005000631c423686110eee1d3c2ae81d50ede251c3d1855b015a1de44be876d12a6004c18489d50056012c1a7837b0a6e149434c86a10dfa26ac22183e8809711b4308877912fa1dbc4a3870704260aec29b837b0625000e0168001007a01ac03d8005001215fc0388041076e13bc2fc800308da18443b789470ef225f4383876d12a60c2c0a5802b13aa130c4a58213010621d2002c009008211b4308876f128e1de4383876d12a615fc038801307ba1ed400287eb11e22764432803f01a213bc57a804b10fe130c1b986a1023615f203dc06b005a00f423686110ef225f45598c7080d700f4016800100f601ac004801300820e9423686110ede251c3b687310afe)))) (q (q (q (ReplayFast.packedGroup 6 0x23143e7809f0142002c04387fb067a0e3443a888f008e188448780c7806e2412005c00b10ea0d1c02681fb03e21d243d340b9853a2412005c0a1013e011c487800b11be0d240a1826304b616740f040ad83f61f22050c071000a216405087fb01c602b443a87c501631a9c44740ad81421fec002857710b10156071811500aa2a5c23740a782e205bc1b440a1800a04e204fc00510b203cc0fc87fb10ea0c2403ec29d00e317ec482400d801a0a44210405581c60c7c317400b8bf6002a01bc0fd11bd002e00580f3120a001442c846d047218443dc800b000a216423689050c221db44c68953026a039c0f6838d067a0d4c121888f10ea0f4c1828371035a0b1c2be804703520622005c905000a21644d7846d0472149a002c0050bfa2482002c0050ff600dc00588a6800b00dc453834d000900ce0de8b00804b07a403e84b0802b01e43704005806e229c002887511be0e740814005800a08c4002800d002a00cc529876f12b2251c012888f026a0c8c30180d1120a042410184fd0b5a2e32002c03314a61de433f88c50f9e001419180d1175210dc01080ac800b00cc012888f000a14e4529876f12b200dc453805502e20da4391816b0911015631281e6806700dc4538025111e182400281bf0c26015406186110ede256404f8323046201c42d6862909de12c40cb803302d61b82038c037114e138c12280970dc201cc0b58070813f00143048025111e00dc45380550c221db44c680c3037e2ea407a8489044a025c18283cf06e2031412b811e812f1f240b3809c80ab00dc4538005037e009446287cf015a184c304850b01ba18443b2876d0ef21dbc2d385ab131a19fc35e8947039a051424f88b50aaa075c35b814102c602840bd4025800a00dc4538055037e00943018aad1209009601b88a7000a01540df8357004a00dc45385390d5e0bfc5d4825704d90156304800514a606bc3b78959006e229c30c862503ce204429c86af05fe180c48286610b4a0af40c68073035a0f3a018c95706590096192888f0c4a093c52889050eda046c4a98288800b00dc45388c50f9e00c400286130c0a01541b88025111e0e4c35d8875013e29443b687790ede26340898959058e031430d8ace804b001401888c5004a301c06a402580aa00dc45388750e92027c0028031009a07ec299802501590156002860500aa025c058888e812f00dc39588a6800b01540188037114e001443a860914a61db43b78953055e256405383d107a602e4058888f012e0a5439740b18b5a15aa053c609006e229c462837102e2223c30c8311035e15ac5af832b0b6215ea02ac031006e229c02a800510ea1824529876f12b2029c0b881ad111e0c0c0d781fb07b1029e01b88a707a20f4c17d86930eb207c456b8369111d00160b2800480ab00c401b88a700aa21d4095807f0a66243c23d80b30cb501fe09581f103f61a4c20d4055806200dc453804700aa223c37b8037114e23143e7860309c6241404b802100eb07ec04e405594a21ddc3a7876f12b2251c3b6898d118a1f3c28b85390646180c06889050a6a2f9c27e844d0bb100c601b88a700aa01d401882ff07b100c601b88a7018608340dd85390d5e02c4053803108d201fa03ac3d107a60bec35c4055806e229c369805510ea189401b88a700ea06b435d824f015b180c4824075841a14aa02ac037114e001401b871b114d00de07d80c7076e23143e78603001201d420a85fd1242142c092888f095e1e0c3c6878912a60abc383867d006e21d41a2813717320344191823f0912303402a8259015904de3e788c501f6031c30180090bfa2484092888f0a1612bc3c18953055e1e34383803710ea0edc0948074806f186400983250c120dcc1888037143630cc3e9832b02ba187a092c7cf118a031c2fe8921024a21d430481f4806f182401b850b14aa053c572876f034e04dc30b861512b207740e781870af104961db860300ea105404d40ad833a027402f80ad04d61b82090c4d111bd031e1db80c70c0601d2063c603076e031c1a8817d082a060443a8147024a04840c9805f091215cc1998270828f0d4419c8359033a051c59f8192830300241db8351018e03ec46287cf006e07fc0c040fb8c060edc03a817d118a1f3c07d888f050a21d41b9821911be0eec29c82eb173d0a161db8075068a0a141458a84850b0a14145c3b7082a067403a801d0a110a161db8075068a0ce4090829281f70edc20a807501f621d41a281310e7a119c02a86e081f705f446287cf0c12184432e83b701f509de0db8276814b06e405240fb8bda01d2063c0fb018e01d20eacb5f03aa23143e782850a02166a142cb5f03aa23143e784730c6109de0b38368828f051c0f989c483630724325414f8e061c144ac898b0c2217a4304862d10f104ee451800f10a9029613f836680a710043f68150803f238c0a782850ffe09dc126825d10f226e442e8053003e244c2508099021e1e4c4a9876d14a5007e304801e80a726e442e82850ffe038c0d8401f822a1e4c3798a7b0dda251c49b83091242265c4e9813b003e02942ff805312121a0c2478a8908960fba142c9210c02238c49085ff121202344898065012221e4304814f092621741848a550e6a1db406880e70e6207fc13c815106be050a046c2c5011909e6184860914aa1cd43b680d112a6) (ReplayFast.packedGroup 6 0x216423688c50f9e001c447830b14a212fc39a876d04de21d41a3807e800f229c00381fb03e2027434986bb04fe0dac0b5818505ae1a2c37040078016248403d8613000a216423688c50f9e0044447830b002a1fec52884bf0eda1dbc57e8735055e26344ac84ef01a2034c06f824b147a065c0ad800706c100560058921000a012a008c07b0022229c00589210dee005403886bb078613bc24081e9160201cc14385290571005645383d5002a1a4c141817880f7229c004800510b2002c490846d118a1f3c03d81ed03f607c43fd809d0c221db43bc876f055e25f44ac80a5111e0c2c30c89611482186c1fd80eb169a037c32c8555042a1adc0d5407b800a216403e80b10022229c0b88467013201ea03ec8a70012001442c800b124211b446287cf01a201ec447830b0c3201f43fd84bf01a6037c572861107f613bc280876d0ede065c157895902b62d341b082150cb101f60058921000a05a203dc8a7002200940b8846701761204056406182d21fea003c215000d012e0b488a68083029404e40158022229c1ea80bb090207a43498b0102ce0102008c009120a004400589210c26001442c846d14f1004648288a70012002c490800510b211b403080110da2223a008c0090016248448284fd000a2164236817100221fec4d7819104d2089c2d2856705fe07ec0f886390569004623381ed018e0052004c00b0022012c1db8547000a2164025800f0ff6002412f823d072e01ec44781ff0022020c03e834b0d0e160a041c00510b2003c3fd81ff02c2006c03e819d0346027405b81510662056203ec00b12421f3c34a88748013002c490807b111e186400288590616012c050800880f7001442c804b001e1fec0ff807b047a01f203dc00510b2012c00787fb010e02fa025c011114e030c0df804b120a01ec065888f019a020c43a82ff031d020e1c38082819b03cc45340cb80f6012c482823d114e030c23380bb802a026607b81050dc101f612f80d480f7012c482823d0016248400888a7037e184c061800510b20dc41e28071111e0c2c03e808310ea01ec3a440838ff6001442c83250306243c26088df013202ec0e2407d847a0e5c12f820f00fa05640a98197082603340e0801a80e301c435d404b914e030c0414011800a2164005892108da23143e7804b001e1fec0ff80cb047a0e5c12f820f099a1324296845701aa223c185861901ba00441bc80f48023004458081bd03a103760058921000a2164025800f0ff607fc065823d04be0e5c06a888f0c320c2c266852d099211b446287cf06e2037443a80ef01eb227c3cb898d0e0e052451b81ca81df071c0ff80110346027403980b709ae065206ec00b1242001442c804b001e1fec0ff80cb047a097c06a888f0c320c2c46287cf043230cc1de83eb146e0bd206ac2030029032e00288590096003c3fd800b1242002404380bf111e0c2c30c80a1814221d40028859001e1fec23687cf02522954247876d0ef219b439a897d01d2036408c831a817f07fc23380c7017e0052063c0cb01f21b8200ac197096205ac00a403391be124c26684c903a200441e58032817f07f410080ad96021a7414386e106d601e40b38420810f0edc20a8087111e028443a819d034602740028859001e1fec18085088143002400288590016248446287cf0051021e1db8415000a216400787fb03fe06dc0dc809d00e60c041768b148097229c0618223114e012c38d887480fb08f41cb825f04a9012e00288590016248445380c30096223c0438905047a01f41b88619061623143e780a10ff6060c48784c11026133436f852d12c20c6c075845b01be09ea050c23d072e097c10784cd032e12c40e381c109d60ffc09181d8810f229c041c00b124200142b3885880fb0dc40058921000a216430c830b035a01ee03982170962056c068835d07920c72025c8a70186012c482823d00e21aec111407180e6085c258816f02d6041439c86e08097229c37b800b1242001442c8223078600e2014c373001e1864185807b0342012c2d580e912c211ac57d86df09ee0abc2bd400b800a002c4538029000212640384029800a216400588a7001e1fec014888f061601f443a88df0e1204a4113831b126e1dbc52a407d8052223c00588a7000a01f41798859001e1fec23688c50f9e30cc1b988df0e021c0c249806512a624dc041857d12922acc109810f01a2009c05f81510cd607dc365820a8053189400588a704ce001442c800f0ff602b4014808700e100a600588a7000a01f4312826710b2003c3fd88df040a00a431a81ff0926133426481c908b2122c2de809d03722f5a03ec071000a01f442c80e70162189400588a704ce001442c800f0ff60284056c09b10e9028603e8087800a216407385ea80fb002c453800500fa17ec000407d8c4a002c4538267000a216400787fb005207fc10286350b6a16e45808011099a124c46f400b800a216446287cf001604bc1c4807d010e1fec19e8875008e243c2bf80c680fb001442c807d10ea0cf43fd87c5111e02b4353407d800a2164184807d014102b609a800510b217ec4d740a18ff6001442c846d0c221de44be83530142001442c80d101f203bc4e986e1044e070a050c7fb001604bc1c4804706a607b448787f311bd027e0b780ad02de085c0cc86bb055a0daa005c00510b2)) (q (ReplayFast.packedGroup 6 0x1de43b7877512a61cc44be89590cea00f455983fb0e6a009c0da8315092e0934120403d808e236417f867f008e24043e183b701221fd4555844f065a0934167807b028604440288401081e17045b2813f052e023c0f185590b4a0bdc2f34031808e1f0c45c80310bde00f43fa40318612011c026806100f21c5c46c81270036294c126810f0061013604b82ff008e023c03f82b50a62107c093807105ba06f4375829102e201da00bc05f002d00f600288d8802f005c0258035808e024c01e87291155005e02580470156005c00280a4802f181402386110ef225f400b803512121ffc43c88b310b900d630280470c22184c11a88b90f8602344294017813a011c01a8017015500d630285a500c201e404c81070e2d001e023809705fe0d4c047808304da00d421a8006802f01fc00b809d083e049c172809705fe023c15a804d0b4201a200bc09d002e01fe023809705fe028404740178e72025c17f808f00fe0ad402683e3050e005a04ec047013a02ae11b87290905027621e809d014b011c471872911b1020e048804705fe0d4c041405780ae2112041c08f01060ff202bc843097a015c3b64045812e0bfc15e807300890236217808d0fe9028e429885d1086198c42240a1806a0af204ec41f024e0b940f0841e8137096c088409980c201e447d408d88da18443b789590ef225f41fd817280071db40018778800b0234002409785e20012048c16d0009023e38e800481131d04002408781220012041c773000901fe051800480fb11dc002407b8c7e001203cc5b3000901d6119800480e30fd400240618b6e001202fc5f9000901361f6800480971804002400f82e2003a023c5ff0009011627180968083081c0204043832e12c40b58079033d0106258819700f202f201dc98d12a6144c1088552806f07b442e833d06a616ec43c8371035a0d3c02f824d093609f42a8827480670bfc121401d83e201d200dc19b026500460878586801f06fc00881b1001d006610b810b0961005617f800e802306fc0e9400f81860f52005c277008100260ff8277014a007404e807309162c52003ca81056d001600780050016248442c800700122e14030400f8016248400380090a0a001442c846d114e077c2e882470bca253a004c01500121f14003800510b20054004833d0ff611b449c85968013004400a800510b2229c00787fb0696002400589210b8e0974548401191be00540028859114e003c3fd834b001210540328010802b21d4003800510b200543fd80db0bd5005643a8005001624840048169001624840028859118a1f3c45380ab043a1e3412440098012005445381bf009a05941a385bf0d71005646f8009002a002c490800510b2003c3fd834b04ba1c24113815f111e04c419b401591be00240028859001e1fec1a580650016248400382a7120a00465c48493002208b417c86e1020203b2008c22f04761b82004c875000a21641848007001212943fd400990ea005400288590612002c490800708da23143e7800f0ff600240a6804512821bbc482894915660e5c00d88df01a2035c07280650cce084c196834f021e0dc40a8847503ee05dc00c400980122414008801b800a216400787fb001624841848007118a1f3c2d6814d006e2504377890f12922acc08b80d701ca08a44a5866b084a1e343838273015d00460028859001e1fec0048905072e002c4908309000e11b446287cf029a250437789491566237c06880d701ca01943338213065a0d3c087837102a207440bb81f68013001442c800b1242001c3e78044800f002c49080090442001a004c009000e002c490800510b223143e7801102ca0cf41a387fb0b8a223c5e2809703f60c141e74011800a216400588a70012003c3fd812914aa1dbc4ac800701361232004c009000e001442c846d158e002c5d78920801321d400288590016248400388c50f9e00243fd85ef0ff6006c008402588da18442b585b10b52030200dc00510b2003c453823d018606fc46f83270992133424581c9035a192c1ea4011800a21643fd83090171002643a800b1242001c46287cf00120044453801b019e03fa00dc00710ea002400888a7001624841cb823d041e07fc24c800510b223143e782f30b5a022453b88df0456223c07e808f02ea0dc40888143006604f4206801a8023001c0088005001603c4490401183da097c0df8397047a083c26483530a32013c01d4009920a001442c800b1242001c23688c50f9e140a003c0070012004400589210c26001442c800f0ff611b446287cf004a21d40948a5504ca1de42e18ae507f61c1c2ed8501185a1952012c00510b200bc00787fb008e03fa008c011111e001442c8007001e1fec004800104be12643e780250096010c262890e8087295402187788097001442c8007001e1fec1a580258022223c00380050012000424c88590016248446287cf10ea0dcc10c8c3300860ef43c681d48023001c0028859001e1fec00881f303de0102008c007000a002400082030176120442c800f0ff6097c0128b010022001c00280090002080c05d848110b2003c3fd825f004a2c0414380710242012a038cb01050e1a741b586e102ce062c210404b800a216400787fb036e06e404e88df00be03f41408150802304c42b74007800e01ec004800b03cd001e03d88a7000a) (ReplayFast.packedGroup 5 0x2902011c51b008e1214231804701260a743f487eb0f3200a43f3400980260134011849300ca0014004801f008e024c1fb847f00561ea44328502805700b41848025826a184439a876d0ef21dbc3ba80d10e621c1c4ac867502a2055c08781da8047004c0238093090a0c24012829d00461fa2012c0470126080c00d8013090a0c24231804d005a0fdc30887790ede25f44a38959055600943f487f70e6a177c01580d1008622fc5a684ef0ada30bc4d5402584a2017200dc21f0692022a009c0470126211c0bf88430f4a217400987e3000a215452a82c90012211200ac00b0006013401683f70062007c00780150b5a006c28d8025006f0a743f5879901690096023801d91721f0c0128888803715ac4224015837e0bfc00a80630359000e023800b0036024c00e802f10c6225c3d888ab061200dc43e829d070e151400288a308fe000c52a4037808e007401788ab08a600dc0ff800508fe13940204037808e024c129848508c6225c3d88309016a017200ec047012601b4423401b808e002c0618031002e006c28d801d10de0a743f2401b8036210a018c0c306a6124c03280c900b61d3403a8836803b007400f80218442159a00ec047121222243fa8613070e060c22489008037211442e8849008e0edc1fb801b0146024200dc6130f4a212402388530fc6294400d876d0076215200dca550ef219fc3b6873112a61dbc247811508de02a457c853b0716100c08e871301c2086c02440178016005c110801e802f030c1db8047008a0bfc0308079003e005c04480390e2d005e0fe809e8017012c02f801b008e0004431884706121ec444b83f70126005c45580b509fa184404b876f12b2128c4ef887d00160c0401c81f301660d5200dc04b00be011c1fb8017009a006c43787a910f2210c308876f007a007200dc0170062006c1fb86110eda1cc463680370042007c01ec76f128e13f44ec842e80430fdc30880210edd00de308876d0ede251c3bc867f12a6013401e801d122630a401b80550ffd01360bb809a807b18443b7894710ba215427e89ab0c5e0f9c068808f0b4a02243308619108a05c427280a706d20d9c35687190d4601643f1402192b2217442484fd0976061c58883650bc20a8a00dc01b07ee18443b78959003e13f4037401b87ee18443b7801b004201fc2d2803d0946007a01ec01f09fa159c5ee81ed01c61fba010c41f02ee007c00ec4a3003a159a00dc85d109a1e9442486110eda254c2548091083e049c3f181bd049a008401e85a50112198400d85f3163100f604b82ff056a01145404031808e2424023885306121f0c45c83f7002e00c44808a550eda))) (q (q (ReplayFast.packedGroup 4 0x4340238b950bd621ba002c84d10ba1e944248843008e214c0018007108e003400288550cba2952003c04710a6142c1fb800700de1e244c584bc800f214c04887e30c2210cc20240038016000c0038009001e007c42683f7026a011c049886911361eec4578a5306121db43bc876f12a61c1c4be895917362acc0a58949117e177c5a6833b004e15240aa86b10d42084c201803f0df9003e0048003008e0692006c60b108d002600580070006011c0df800f001200cc426801f0a3623643dd88af016900260058007001e000c0238009109a146c00f800f006e0072004c00b001e06fc026802d008e0bfc04b822300fe06cc0d6806100f201cc159800d00d207f400c40078006001c023802f1135001e001800b002e0024471822106a6030c00382ff012e00cc2dd843f04da096c13181e503d60252004c0170006002c02b88e30a36030c0238009003a0a7452887eb0f3210ba004c0470ace2362001c04707ee002c001804d005a005404980130012146c011849300ca001400f8029004a11fa014c51b008e024c01487a915fe21c42478a550e6a1db43bc80e901b219b44be811907e500a60238093005600a452a82790e6a1db40a180d10e62014a014c7c7117a00a4445402b8f6221f4451848f14aa1cd43b6877901d20364354897d0232) (ReplayFast.packedGroup 3 0x26003800511c6011c46c810d1099001e0238253000e22ac44d8003008e024c2a286050c221db44c6873104ba0a6404081270b82100409d80c515f20dc40084007800e030c002884d11c600840044007800600d4003800b84ba02040338347012a04b4171807d172d001e01a800587e2000e02f804b000e0014001801f0016003c02382a710dd003e0078aa100262a844a0878905a9004e4a087890a16039c33d881d07ce1694047400f809a011c04986b911b217ac0688b9506a6013a003c01f008e001401780030c26001c049867710c5001e0028003000e0024309867710d1002602388d8800f001400182210122)) (q (ReplayFast.packedGroup 2 0x694023800501260034231800700060004023800908da024c12e8081003610040428a550eda1dbc398894718da2be4155842f021e025c19f819d0411000600280470126003423684630006000430887e90ede09744a381270ac900260bb8260800b000c002800a800f011c12980070012024c455810d108d) (ReplayFast.packedGroup 0 0x5f0096000c000806b00ca021a000c047000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2367067 : (runProg 6 (evenMask 217) (s2367067,get4 s2367067 0) p2367067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  intro h28 h30 h44 h52 h56 h58 h60 h64 h84 h94 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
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
  have good : Claims4 f s2367067 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3959,(R u1 Z10 1),(R u1 Z10 1)⟩,Z798,Z1765,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z296 u69 69),Z4052,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1053,(R u56 Z2025 56),Z3351⟩,⟨⟨Z481,Z4132,Z481,Z481⟩,(R u84 Z1220 84),Z2343,Z3614⟩,⟨(R Z678 u30 30),Z1562,Z2487,Z3872⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z843 65),(R u37 Z1873 37),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z335 7),Z4070,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1102 u30 30),(R (R Z2141 u44 44) u58 58),Z3425⟩,⟨⟨Z522,(R Z4156 u50 50),Z522,Z522⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2373,Z3670⟩,⟨(R u7 Z707 7),Z1588,(R u101 Z2742 101),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4016,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z905 84),Z1905,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4089,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1132 7),Z2250,Z3469⟩,⟨(R (R Z572 u28 28) u44 44),Z1421,Z2408,Z3753⟩,⟨(R u71 Z746 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2806,Z3919⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,Z961,(R u101 Z1937 101),(R Z3313 u124 124)⟩,⟨⟨Z455,(R (R Z4109 u36 36) u51 51),Z455,Z455⟩,(R u71 Z1171 71),(R u37 Z2285 37),Z3564⟩,⟨(R Z621 u5 5),(R Z1472 u30 30),(R (R Z2461 u44 44) u64 64),Z3829⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),(R u56 (R u52 Z2871 52) 56),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3964,(R u65 Z19 65),(R u65 Z19 65)⟩,Z802,Z1814,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z314 7),Z4056,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1060,Z2052,Z3375⟩,⟨⟨Z488,Z4138,Z488,Z488⟩,(R u57 Z1239 57),Z2347,Z3620⟩,⟨Z685,Z1568,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,Z869,(R u37 Z1883 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z4074 u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1108,Z2170,Z3433⟩,⟨⟨Z529,Z4167,Z529,Z529⟩,(R Z1363 u28 28),Z2380,Z3708⟩,⟨(R u7 Z716 7),Z1592,Z2762,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4020,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z910,(R u37 Z1909 37),Z3247⟩,⟨⟨(R u65 Z415 65),(R Z4093 u51 51),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1141 7),Z2256,Z3491⟩,⟨Z587,Z1426,Z2414,Z3758⟩,⟨Z754,Z1650,(R Z2832 u51 51),Z3924⟩⟩,⟨⟨⟨Z247,(R Z4038 u36 36),Z247,Z247⟩,(R u84 Z1008 84),(R u101 Z1941 101),Z3318⟩,⟨⟨Z460,Z4115,Z460,Z460⟩,Z1177,(R u101 Z2311 101),Z3570⟩,⟨Z629,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2465,Z3837⟩,⟨Z779,(R (R Z1735 u36 36) u50 50),(R u57 Z2919 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,Z1851,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64)⟩,⟨⟨(R u71 Z319 71),(R Z4060 u51 51),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),(R u57 Z2070 57),Z3385⟩,⟨⟨Z496,(R Z4142 u51 51),Z496,Z496⟩,(R u57 Z1248 57),Z2353,Z3641⟩,⟨Z696,Z1579,(R u37 Z2703 37),Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z892 84),(R u101 Z1890 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4080 u36 36),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1121,(R Z2195 u44 44),Z3443⟩,⟨Z541,Z1373,Z2385,Z3716⟩,⟨(R u7 Z723 7),Z1598,Z2773,Z3909⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,(R (R Z940 u20 20) u51 51),(R u37 Z1913 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z440,Z4101,Z440,Z440⟩,(R u7 Z1148 7),Z2264,Z3519⟩,⟨Z594,(R u84 Z1434 84),Z2432,Z3763⟩,⟨Z764,(R Z1654 u94 94),Z2850,(R Z3928 u50 50)⟩⟩,⟨⟨⟨Z285,Z4042,Z285,Z285⟩,(R (R u84 Z1020 84) u116 116),(R u37 (R u7 Z1971 7) 37),Z3323⟩,⟨⟨Z469,Z4119,Z469,Z469⟩,Z1196,Z2330,Z3577⟩,⟨Z637,Z1553,Z2473,Z3860⟩,⟨Z787,Z1752,(R u57 Z2924 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3973,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z823 1),(R Z1867 u116 116),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z330 71),Z4066,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1089,Z2117,Z3413⟩,⟨⟨Z514,(R Z4148 u51 51),Z514,Z514⟩,Z1296,Z2368,Z3663⟩,⟨(R Z702 u94 94),Z1583,(R u37 Z2716 37),Z3895⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z901 84),(R u101 Z1898 101),Z3226⟩,⟨⟨(R u71 Z368 71),Z4085,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),(R (R Z2219 u105 105) u123 123),Z3454⟩,⟨(R Z568 u44 44),(R (R Z1390 u89 89) u123 123),Z2394,Z3746⟩,⟨(R u71 Z736 71),Z1614,Z2799,Z3913⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4028 u50 50),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z948 84),(R u101 Z1933 101),Z3300⟩,⟨⟨Z450,(R Z4105 u36 36),Z450,Z450⟩,(R u71 Z1163 71),Z2276,Z3531⟩,⟨Z598,(R Z1468 u30 30),Z2444,Z3823⟩,⟨Z770,(R Z1658 u94 94),(R u56 Z2862 56),Z3936⟩⟩,⟨⟨⟨Z290,Z4048,Z290,Z290⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),Z3328⟩,⟨⟨Z477,Z4128,Z477,Z477⟩,(R u84 Z1209 84),Z2339,Z3593⟩,⟨Z652,Z1557,Z2483,Z3864⟩,⟨Z794,Z1758,(R u122 (R u121 Z2977 121) 122),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3961,(R u1 Z15 1),(R u1 Z15 1)⟩,Z799,(R (R Z1788 u36 36) u51 51),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u7 Z304 7),(R Z4053 u36 36),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1054,(R u56 Z2031 56),Z3352⟩,⟨⟨Z483,Z4133,Z483,Z483⟩,Z1222,Z2344,Z3615⟩,⟨Z679,Z1563,(R (R Z2511 u50 50) u51 51),Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3999,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z849 65),(R u37 Z1879 37),Z3129⟩,⟨⟨(R u7 Z336 7),Z4071,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1103,(R Z2142 u58 58),Z3427⟩,⟨⟨Z523,(R Z4157 u50 50),Z523,Z523⟩,(R (R Z1335 u89 89) u94 94),Z2375,Z3690⟩,⟨(R u7 Z710 7),Z1589,(R (R Z2748 u113 113) u125 125),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4017,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z906 84),(R u37 Z1906 37),(R Z3236 u64 64)⟩,⟨⟨(R u1 Z396 1),Z4090,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1135 7),Z2251,Z3471⟩,⟨Z575,(R u84 Z1422 84),Z2409,Z3754⟩,⟨(R u71 Z748 71),Z1637,(R u56 Z2808 56),Z3921⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4035,(R u84 Z186 84),(R u84 Z186 84)⟩,Z969,(R u101 Z1938 101),(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z456,(R Z4112 u36 36),Z456,Z456⟩,(R u71 Z1172 71),(R u37 Z2291 37),Z3566⟩,⟨(R Z625 u5 5),Z1487,Z2462,Z3830⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R u56 (R u52 Z2872 52) 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3965,(R u65 Z21 65),(R u65 Z21 65)⟩,Z803,Z1817,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z315 7),Z4057,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1064,Z2055,Z3380⟩,⟨⟨Z490,Z4139,Z490,Z490⟩,(R u57 Z1242 57),Z2348,Z3632⟩,⟨Z687,Z1571,(R (R Z2643 u113 113) u116 116),Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,Z881,(R u37 Z1885 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4077,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1109,(R Z2191 u44 44),Z3434⟩,⟨Z535,(R Z1364 u28 28),Z2381,Z3710⟩,⟨(R u7 Z719 7),Z1594,(R u56 Z2767 56),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4021,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z915,(R u37 Z1910 37),Z3257⟩,⟨⟨(R u65 Z418 65),(R Z4094 u51 51),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1143 7),Z2258,Z3500⟩,⟨Z588,(R u84 Z1428 84),Z2415,Z3759⟩,⟨Z758,Z1651,Z2843,Z3925⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4039,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1017 84),Z1957,Z3319⟩,⟨⟨Z461,Z4116,Z461,Z461⟩,Z1182,(R u101 Z2317 101),Z3572⟩,⟨Z631,(R (R Z1497 u94 94) u125 125),Z2469,Z3854⟩,⟨Z780,Z1749,(R u57 Z2920 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z814 1),Z1857,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z320 71),Z4063,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R u57 Z2074 57),Z3386⟩,⟨⟨Z499,Z4145,Z499,Z499⟩,(R u57 Z1250 57),Z2359,Z3644⟩,⟨(R Z699 u94 94),Z1580,(R u37 Z2706 37),Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4007,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z894 84),(R u101 Z1891 101),(R u122 Z3196 122)⟩,⟨⟨(R u71 Z365 71),Z4082,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1123 u94 94),Z2214,Z3445⟩,⟨Z545,Z1384,Z2388,Z3722⟩,⟨(R u7 Z725 7),Z1604,Z2786,Z3910⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4025,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u84 Z944 84),(R u37 Z1914 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z443,Z4102,Z443,Z443⟩,(R u7 Z1149 7),Z2267,Z3524⟩,⟨Z595,(R u84 Z1437 84),Z2434,Z3765⟩,⟨Z765,(R Z1655 u94 94),(R Z2855 u120 120),(R Z3929 u51 51)⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,(R (R u84 Z1021 84) u116 116),(R u37 (R u7 Z1973 7) 37),Z3324⟩,⟨⟨Z470,(R Z4120 u50 50),Z470,Z470⟩,(R u56 Z1197 56),Z2332,Z3578⟩,⟨Z644,Z1554,Z2475,Z3861⟩,⟨Z788,Z1753,(R u57 Z2925 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3974 u50 50),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z827 1),(R Z1868 u116 116),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z331 71),(R Z4067 u36 36),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1097 u30 30),Z2124,Z3415⟩,⟨⟨Z515,Z4151,Z515,Z515⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2369,Z3665⟩,⟨(R Z703 u94 94),Z1584,(R u37 Z2719 37),Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4011 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z902 84),(R u101 Z1899 101),(R Z3232 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4086,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1127 u94 94),(R (R Z2220 u105 105) u123 123),Z3456⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1391 u89 89) u123 123),Z2401,Z3749⟩,⟨(R u71 Z739 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2800 u120 120),(R Z3915 u36 36)⟩⟩,⟨⟨⟨Z182,(R Z4029 u51 51),Z182,Z182⟩,(R u84 Z950 84),(R u101 Z1934 101),Z3306⟩,⟨⟨Z452,(R Z4106 u36 36),Z452,Z452⟩,(R u71 Z1165 71),(R u37 Z2278 37),Z3534⟩,⟨Z599,(R Z1469 u30 30),(R (R Z2456 u44 44) u64 64),Z3824⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),(R u56 Z2863 56),Z3937⟩⟩,⟨⟨⟨Z291,Z4049,Z291,Z291⟩,(R Z1049 u5 5),(R u101 (R u71 Z1999 71) 101),Z3333⟩,⟨⟨Z478,Z4129,Z478,Z478⟩,Z1210,Z2340,Z3596⟩,⟨Z674,Z1558,Z2484,Z3866⟩,⟨Z795,Z1759,(R u122 (R u121 Z2978 121) 122),(R Z3954 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3962,(R u1 Z16 1),(R u1 Z16 1)⟩,Z800,Z1799,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z305 7),Z4054,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1056,(R Z2033 u36 36),Z3353⟩,⟨⟨Z484,(R Z4134 u50 50),Z484,Z484⟩,(R u84 Z1225 84),Z2345,Z3616⟩,⟨Z680,Z1565,(R (R Z2590 u113 113) u116 116),Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4000,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z859 u89 89) u113 113),(R u37 Z1880 37),Z3158⟩,⟨⟨(R u7 Z339 7),Z4072,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1105,(R (R Z2143 u44 44) u58 58),Z3430⟩,⟨⟨Z525,(R Z4160 u51 51),Z525,Z525⟩,Z1341,Z2376,Z3691⟩,⟨(R u7 Z713 7),Z1590,Z2753,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4018,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z907,(R u37 Z1907 37),Z3245⟩,⟨⟨(R u1 Z398 1),(R Z4091 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),Z2253,Z3472⟩,⟨Z576,Z1423,Z2411,Z3756⟩,⟨(R u71 Z749 71),Z1639,(R u56 Z2815 56),Z3922⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4036,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1002 84),(R u101 Z1939 101),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z457,(R Z4113 u36 36),Z457,Z457⟩,(R u71 Z1174 71),(R u37 Z2294 37),Z3568⟩,⟨Z626,(R (R Z1494 u89 89) u94 94),Z2463,Z3833⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u56 Z2875 56),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3966,(R u65 Z22 65),(R u65 Z22 65)⟩,Z804,Z1845,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z316 7),Z4058,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1067,(R Z2060 u120 120),Z3382⟩,⟨⟨Z491,Z4140,Z491,Z491⟩,(R u57 Z1244 57),Z2349,Z3633⟩,⟨Z689,Z1572,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z887 u20 20) u50 50),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4078,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1112,(R Z2193 u44 44),Z3437⟩,⟨Z538,(R Z1365 u28 28),Z2382,Z3713⟩,⟨(R u7 Z720 7),Z1595,(R u56 Z2768 56),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4022 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,(R u37 Z1911 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z424 65),Z4099,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1145 7),Z2260,Z3501⟩,⟨Z591,(R u84 Z1431 84),Z2418,Z3760⟩,⟨Z759,Z1652,Z2845,Z3926⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4040,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u84 Z1018 84) u116 116),Z1958,Z3321⟩,⟨⟨Z462,Z4117,Z462,Z462⟩,Z1184,(R (R Z2325 u105 105) u125 125),Z3574⟩,⟨Z632,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2471,Z3858⟩,⟨Z782,Z1750,(R u57 Z2921 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z817 1),(R Z1865 u116 116),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z321 71),Z4064,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1083,(R u57 Z2076 57),Z3390⟩,⟨⟨Z503,Z4146,Z503,Z503⟩,(R u57 Z1251 57),Z2362,Z3645⟩,⟨Z700,Z1581,(R u37 Z2710 37),Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,(R u101 Z1892 101),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u71 Z366 71),Z4083,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1124 u94 94),(R (R Z2217 u105 105) u123 123),Z3446⟩,⟨Z546,(R Z1388 u89 89),Z2389,Z3742⟩,⟨Z728,Z1605,Z2788,Z3911⟩⟩,⟨⟨⟨Z178,Z4026,Z178,Z178⟩,(R u84 Z945 84),(R u37 Z1915 37),Z3293⟩,⟨⟨Z444,(R Z4103 u36 36),Z444,Z444⟩,(R u71 Z1158 71),(R Z2270 u124 124),Z3525⟩,⟨Z596,(R Z1443 u124 124),Z2435,Z3774⟩,⟨Z768,(R Z1656 u94 94),(R Z2856 u120 120),(R Z3930 u51 51)⟩⟩,⟨⟨⟨Z288,(R Z4044 u50 50),Z288,Z288⟩,(R (R u84 Z1022 84) u116 116),(R u37 (R u7 Z1974 7) 37),Z3325⟩,⟨⟨Z472,(R Z4122 u51 51),Z472,Z472⟩,(R u56 Z1202 56),Z2333,Z3579⟩,⟨(R Z647 u69 69),Z1555,Z2476,Z3862⟩,⟨Z790,Z1754,(R u57 Z2928 57),Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3975 u51 51),Z35,Z35⟩,(R u1 Z830 1),(R Z1869 u116 116),(R u57 Z3117 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4068,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1098 u30 30),(R (R Z2138 u44 44) u58 58),Z3420⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2370,Z3666⟩,⟨(R Z704 u94 94),Z1585,(R u101 Z2729 101),Z3897⟩⟩,⟨⟨⟨Z87,(R Z4012 u51 51),Z87,Z87⟩,(R u84 Z903 84),(R u101 Z1901 101),(R Z3233 u64 64)⟩,⟨⟨Z386,Z4087,Z386,Z386⟩,(R Z1128 u94 94),(R Z2221 u123 123),Z3458⟩,⟨(R (R Z570 u28 28) u44 44),(R Z1392 u123 123),Z2404,Z3750⟩,⟨(R u71 Z742 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2802 u120 120),(R Z3916 u36 36)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4032,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z952 84),(R u101 Z1935 101),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z453,(R Z4107 u36 36),Z453,Z453⟩,(R u71 Z1167 71),(R u37 Z2281 37),Z3545⟩,⟨Z605,(R Z1470 u30 30),(R (R Z2458 u44 44) u64 64),Z3827⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),(R u56 (R u52 Z2866 52) 56),Z3938⟩⟩,⟨⟨⟨Z293,Z4050,Z293,Z293⟩,Z1050,(R u101 (R u71 Z2000 71) 101),Z3337⟩,⟨⟨Z479,Z4130,Z479,Z479⟩,(R u84 Z1213 84),Z2341,Z3610⟩,⟨(R Z675 u30 30),Z1559,Z2485,Z3868⟩,⟨Z796,Z1760,(R u122 (R u121 Z2979 121) 122),(R Z3955 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z801,Z1813,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z306 7),Z4055,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1058,Z2048,Z3372⟩,⟨⟨Z485,(R Z4135 u51 51),Z485,Z485⟩,(R Z1232 u120 120),Z2346,Z3619⟩,⟨Z682,Z1566,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,Z864,(R u37 Z1882 37),Z3166⟩,⟨⟨(R u7 Z340 7),(R Z4073 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1106,(R Z2165 u105 105),Z3432⟩,⟨⟨Z526,(R Z4161 u51 51),Z526,Z526⟩,(R Z1362 u28 28),Z2378,Z3707⟩,⟨(R u7 Z714 7),Z1591,(R u56 Z2755 56),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4019,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z909,(R u37 Z1908 37),Z3246⟩,⟨⟨(R u1 Z401 1),(R Z4092 u50 50),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1139 7),Z2254,Z3488⟩,⟨Z579,(R u84 Z1425 84),Z2412,Z3757⟩,⟨(R u71 Z751 71),Z1642,Z2821,Z3923⟩⟩,⟨⟨⟨Z189,Z4037,Z189,Z189⟩,(R u84 Z1004 84),(R u101 Z1940 101),Z3317⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,(R u71 Z1175 71),(R u101 Z2304 101),Z3569⟩,⟨Z628,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2464,Z3835⟩,⟨Z778,Z1712,(R (R u56 Z2883 56) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3968 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,Z808,Z1848,(R u57 Z3015 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4059 u50 50),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),(R u57 Z2067 57),Z3384⟩,⟨⟨Z493,(R Z4141 u50 50),Z493,Z493⟩,(R u57 Z1245 57),Z2351,Z3635⟩,⟨Z693,Z1574,Z2700,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4005 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z891 84),(R u101 Z1889 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z344 7),(R Z4079 u36 36),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1114,(R Z2194 u44 44),Z3439⟩,⟨Z540,(R Z1366 u28 28),Z2383,Z3715⟩,⟨(R u7 Z722 7),Z1597,(R u56 Z2769 56),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4023,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z928,(R u37 Z1912 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4100,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1146 7),Z2262,Z3517⟩,⟨Z593,Z1432,Z2420,Z3762⟩,⟨Z761,(R Z1653 u94 94),Z2847,(R Z3927 u50 50)⟩⟩,⟨⟨⟨Z284,Z4041,Z284,Z284⟩,(R (R u84 Z1019 84) u116 116),(R u37 (R u7 Z1962 7) 37),Z3322⟩,⟨⟨Z467,Z4118,Z467,Z467⟩,(R u56 Z1191 56),Z2329,Z3575⟩,⟨Z635,(R (R Z1499 u89 89) u125 125),Z2472,Z3859⟩,⟨Z785,Z1751,(R u57 Z2922 57),(R Z3948 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z821 1),Z1866,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z327 71),Z4065,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1088,(R u57 Z2080 57),Z3412⟩,⟨⟨Z512,(R Z4147 u50 50),Z512,Z512⟩,Z1288,Z2365,Z3661⟩,⟨(R Z701 u94 94),Z1582,(R u37 Z2712 37),Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4009,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,(R u101 Z1895 101),Z3211⟩,⟨⟨(R u71 Z367 71),Z4084,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1125,(R Z2218 u105 105),Z3449⟩,⟨Z547,(R (R Z1389 u89 89) u123 123),Z2392,Z3745⟩,⟨(R u71 Z733 71),Z1606,Z2798,Z3912⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4027,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z947 84),(R u101 Z1932 101),Z3294⟩,⟨⟨Z446,(R Z4104 u36 36),Z446,Z446⟩,(R u71 Z1161 71),(R Z2275 u124 124),Z3528⟩,⟨Z597,Z1447,Z2439,Z3821⟩,⟨Z769,Z1657,(R u56 (R u52 Z2860 52) 56),Z3935⟩⟩,⟨⟨⟨Z289,(R Z4045 u51 51),Z289,Z289⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z3327⟩,⟨⟨Z473,(R Z4123 u51 51),Z473,Z473⟩,(R Z1203 u20 20),Z2335,Z3589⟩,⟨(R Z651 u69 69),Z1556,Z2477,Z3863⟩,⟨Z791,Z1756,(R (R u57 Z2929 57) u58 58),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3978,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z840 65),(R Z1870 u116 116),(R u57 Z3118 57)⟩,⟨⟨Z334,Z4069,Z334,Z334⟩,(R Z1100 u30 30),(R (R Z2140 u44 44) u58 58),Z3424⟩,⟨⟨Z520,(R (R Z4153 u50 50) u51 51),Z520,Z520⟩,(R (R Z1312 u28 28) u58 58),Z2371,Z3668⟩,⟨Z705,Z1586,(R u101 Z2736 101),Z3898⟩⟩,⟨⟨⟨Z88,Z4015,Z88,Z88⟩,(R u84 Z904 84),(R u101 (R Z1904 u69 69) 101),(R Z3234 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4088,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,(R (R Z2222 u105 105) u123 123),Z3467⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1393 u89 89) u123 123),Z2406,Z3752⟩,⟨(R u71 Z745 71),(R (R Z1631 u28 28) u64 64),(R Z2803 u120 120),Z3918⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4033,(R u84 Z184 84),(R u84 Z184 84)⟩,Z958,(R u101 Z1936 101),(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z454,(R (R Z4108 u36 36) u50 50),Z454,Z454⟩,(R u71 Z1169 71),(R u37 Z2284 37),Z3563⟩,⟨Z618,(R Z1471 u30 30),(R (R Z2460 u44 44) u64 64),Z3828⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),(R u56 Z2869 56),Z3939⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4051,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1051,Z2011,Z3339⟩,⟨⟨Z480,Z4131,Z480,Z480⟩,(R u84 Z1219 84),Z2342,Z3613⟩,⟨(R Z676 u30 30),Z1560,Z2486,Z3870⟩,⟨Z797,Z1761,(R u122 (R u121 Z2980 121) 122),Z3958⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2367067 ok2367067)
