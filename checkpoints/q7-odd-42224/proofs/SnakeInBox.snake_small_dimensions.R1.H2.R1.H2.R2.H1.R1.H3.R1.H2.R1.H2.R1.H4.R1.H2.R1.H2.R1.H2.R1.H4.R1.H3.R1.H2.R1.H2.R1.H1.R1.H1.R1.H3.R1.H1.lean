import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2331741 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14362001415) (lf 286739) (lf 286739)) (lf 125906229469349) (lf 123709085524113) (lf 974947)) (node (node (lf 3288604689) (lf 13892943916) (lf 3288604689) (lf 3288604689)) (lf 8707709974640019669132) (lf 136903762043081) (lf 17249042680)) (node (node (lf 118208171548823) (lf 123158724870216) (lf 118208171548823) (lf 118208171548823)) (lf 101717107974313) (lf 53332555800609) (lf 3424565)) (node (lf 6375596055) (lf 1630279) (lf 7047028777) (lf 3375457))) (node (node (node (lf 4630683653) (lf 102264782405656) (lf 4630683653) (lf 4630683653)) (lf 100616656707747) (lf 12544182333624451366932) (lf 2072757)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 104576584825608357357961242) (lf 3482023)) (node (node (lf 10330573015638421454868) (lf 16644694136) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 104466222637210) (lf 6778806307) (lf 3408193)) (node (lf 6509830173) (lf 99135754527527676485861384) (lf 7449976939) (lf 3457383))) (node (node (node (lf 1630343) (lf 100066027552796) (lf 1630343) (lf 1630343)) (lf 57727112224777) (lf 999917878962077846) (lf 66528373178456)) (node (node (lf 46732801187861) (lf 126456051843126) (lf 46732801187861) (lf 46732801187861)) (lf 97318457409680) (lf 68725718556749) (lf 3293463)) (node (node (lf 7969714099905612644488) (lf 136354475212896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015844126878) (lf 61029808136231) (lf 3539273)) (node (lf 2885984291) (lf 1053962173398220994) (lf 8389501005) (lf 3187075))) (node (node (node (lf 7379454313395251101828) (lf 13087604776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082665643) (lf 66526963769429) (lf 1007723)) (node (node (lf 117108525670533) (lf 14228676692) (lf 117108525670533) (lf 117108525670533)) (lf 846777897163456660) (lf 6510338135) (lf 3227943)) (node (lf 51129505521691) (lf 55531042054213) (lf 57731273498697) (lf 3490133)) (node (lf 55528894308389) (lf 647239) (lf 7449960495) (lf 10200743943)))) (node (node (node (node (lf 1335429) (lf 15301640199) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 6107619411) (lf 1007699)) (node (node (lf 10805715081) (lf 125355869110316) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 136904298930389) (lf 3187075)) (node (node (lf 6715326495144419672198) (lf 138551887888456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297241) (lf 12986944728738600517664) (lf 3359031)) (node (lf 12819095707) (lf 98531217821735768159698950) (lf 128108608659625) (lf 3514795))) (node (node (node (lf 10000375941) (lf 10201194520) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 14295802005) (lf 1135043460841767092)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 1810525) (lf 3178761)) (node (node (lf 101715094462613) (lf 123159530176596) (lf 101715094462613) (lf 101715094462613)) (lf 103916399665325) (lf 1876069) (lf 3522881)) (node (lf 6509830161) (lf 128107668906183) (lf 109412288176133265261609002) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 116558702215196) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331913224) (lf 122060220711062) (lf 66528373178456)) (node (node (lf 86321931657363) (lf 109963645616186) (lf 86321931657363) (lf 86321931657363)) (lf 3557187619) (lf 105181121531399715726917660) (lf 3522841)) (node (node (lf 7969822190145161560200) (lf 138553766936676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 21475229728) (lf 108203214782563847118569510) (lf 3260747)) (node (lf 6644129827) (lf 7315497029) (lf 130307900350637) (lf 3416479))) (node (node (node (lf 95118293049477) (lf 116559507521576) (lf 95118293049477) (lf 95118293049477)) (lf 129205167022243) (lf 66526426865689) (lf 1711436586065690716)) (node (node (lf 17044108140563) (lf 15033983072) (lf 17044108140563) (lf 17044108140563)) (lf 1396180759362289686) (lf 6376054815) (lf 3375401)) (node (lf 103914654638221) (lf 55531042021381) (lf 7047274537) (lf 3424599)) (node (lf 55528894275589) (lf 1695943) (lf 7449976937) (lf 11275395112)))) (node (node (node (node (lf 1335443) (lf 16643981319) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 51132995624981) (lf 679987)) (node (node (lf 14027071633) (lf 100067638165556) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 123709622395033) (lf 3260675)) (node (node (lf 18143619768341) (lf 14362992726) (lf 18143619768341) (lf 18143619768341)) (lf 1116994424628740264) (lf 141302345375905) (lf 3506487)) (node (lf 14966841503) (lf 8486466157489704943750) (lf 136904835899593) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 123155503644696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6715398561535624495238) (lf 52232641372183) (lf 8121147447)) (node (node (lf 46731190509587) (lf 13087719478) (lf 46731190509587) (lf 46731190509587)) (lf 3288703017) (lf 68725718605909) (lf 3260687)) (node (node (lf 101715094462601) (lf 138552693194836) (lf 101715094462601) (lf 101715094462601)) (lf 139100906021021) (lf 13134568226422340206660) (lf 3211591)) (node (lf 123705863954585) (lf 7969930299079227113608) (lf 1941613) (lf 3457393))) (node (node (node (lf 92918464454789) (lf 126454307012636) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123428) (lf 66526426882133) (lf 17249018041)) (node (node (lf 117108525670547) (lf 123157785346106) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 123709890863261) (lf 3293467)) (node (lf 10404368998033204142098) (lf 581699) (lf 130857454854310) (lf 3490125)) (node (lf 1351717) (lf 14027432133) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068262641749675245580) (lf 66526426767385) (lf 208915598770268)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091735) (lf 1008928926708908190) (lf 3522857)) (node (lf 8117414155484147122316) (lf 125908377215173) (lf 8121032805) (lf 3359067)) (node (lf 99517145063587) (lf 53331750395977) (lf 7449747505) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (lf 56628540137507) (lf 48933972254741) (lf 2040021)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 9150593986187708924056) (lf 3326211)) (node (node (lf 48930482233367) (lf 15302516836) (lf 48930482233367) (lf 48930482233367)) (lf 1414197357163462682) (lf 9445746397715736690848) (lf 3440955)) (node (lf 6509830175) (lf 99135754527527676485877828) (lf 1117020816129425576) (lf 3539301))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 1384489) (lf 103367511432038939215052822) (lf 7986798679)) (node (node (lf 29138736029701) (lf 116560447045686) (lf 29138736029701) (lf 29138736029701)) (lf 401449) (lf 53332555767837) (lf 3195157)) (node (node (lf 119307280490633) (lf 136353804124246) (lf 119307280490633) (lf 119307280490633)) (lf 105015911309487) (lf 1062977070777794724) (lf 3375433)) (node (lf 123705863905425) (lf 12175328519692063703106) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 92919001391241) (lf 98967321215016) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 66526426882121) (lf 1024123)) (node (node (lf 99516071190661) (lf 138550948364346) (lf 99516071190661) (lf 99516071190661)) (lf 169328347856916) (lf 9298167940976811344076) (lf 3178785)) (node (lf 120409073885339) (lf 1630403) (lf 130857387475110) (lf 3375445)) (node (lf 55528894275619) (lf 14832738445) (lf 7449960495) (lf 3441023))) (node (node (node (lf 927837191354318982) (lf 100067101294636) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739076749) (lf 119311441764505) (lf 210014909153390)) (node (node (lf 84023517546408279781031942) (lf 16913031292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 104465954168998) (lf 53332690051105) (lf 3391789)) (node (lf 2214846487) (lf 125907840311429) (lf 66527500738601) (lf 3211615)) (node (lf 99517413531813) (lf 53331750363153) (lf 1657385143260479536) (lf 13422878792))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362402902) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 5839167571) (lf 974931)) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488437388) (lf 119311441666201) (lf 17249042656)) (node (node (lf 118209782161559) (lf 125357748158536) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974297) (lf 53332555735073) (lf 3473717)) (node (lf 10805829783) (lf 56630687899719) (lf 66527500509225) (lf 3408225))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (lf 127004935774371) (lf 12544200348022960848916) (lf 1876181)) (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 14832853147) (lf 3514795)) (node (node (lf 10330573015638421454856) (lf 16912449615) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 855787295844155546) (lf 7181492323) (lf 3440961)) (node (lf 2214797329) (lf 128106595147973) (lf 7315742763) (lf 3506535))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 122060287959190) (lf 8121139304)) (node (node (lf 46732801122309) (lf 136351656640566) (lf 46732801122309) (lf 46732801122309)) (lf 97318457376912) (lf 51132995575837) (lf 3326231)) (node (node (lf 7969822190145161576596) (lf 138553498501216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015575691422) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 6644080675) (lf 1679437) (lf 8389500973) (lf 3219847))) (node (node (node (lf 1155085) (lf 109962437656616) (lf 1155085) (lf 1155085)) (lf 102815948431523) (lf 53332287332377) (lf 1007707)) (node (node (lf 7822230218758660702340) (lf 14362001475) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1499191) (lf 53332690001951) (lf 3260711)) (node (lf 10478164982626875768844) (lf 46734143692805) (lf 57731273498665) (lf 3539285)) (node (lf 55528088969221) (lf 778319) (lf 7449927727) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 15301927012) (lf 1597573) (lf 1597573)) (lf 8412526040113757855876) (lf 102157552558725185994768402) (lf 1007667)) (node (node (lf 11879456905) (lf 126455380754476) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 119311307448473) (lf 3195139)) (node (node (lf 7895918115861830975622) (lf 14227767375) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973658265) (lf 12986944728738332016672) (lf 3408183)) (node (lf 14966579355) (lf 127008023060679) (lf 136904835915977) (lf 3539297))) (node (node (node (lf 11074183301) (lf 13892780056) (lf 11074183301) (lf 11074183301)) (lf 100617059360931) (lf 990910679573102740) (lf 991351)) (node (node (lf 29138736029715) (lf 138550545711156) (lf 29138736029715) (lf 29138736029715)) (lf 3288719401) (lf 53332555817045) (lf 3162383)) (node (node (lf 119307280507029) (lf 125358553464916) (lf 119307280507029) (lf 119307280507029)) (lf 103916399665309) (lf 59930430971941) (lf 3547567)) (node (lf 87046200935750735069642768) (lf 119310502125705) (lf 16040960235) (lf 3375473))) (node (node (node (lf 40134926082057) (lf 117658213859356) (lf 40134926082057) (lf 40134926082057)) (lf 101716168335497) (lf 1777753) (lf 8121024600)) (node (node (lf 99516071190675) (lf 12482895930) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 123709890977949) (lf 3195163)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 21475229728) (lf 108203214782563297027211302) (lf 3293515)) (node (lf 11208532131) (lf 7315628109) (lf 139104127639725) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 117659019165736) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 66526963769417) (lf 208915598884972)) (node (node (lf 30238247673875) (lf 15301640259) (lf 30238247673875) (lf 30238247673875)) (lf 11437512780695877238806) (lf 105784551419033653416149022) (lf 3408169)) (node (lf 6936696433977169445004) (lf 97926681079912863791333380) (lf 66527500755017) (lf 3473751)) (node (lf 88253503491431971867082756) (lf 1827023) (lf 7449976913) (lf 11543085063)))) (node (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 46734814781461) (lf 13651140118577370775602)) (node (node (lf 14027202705) (lf 102266661453876) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 136904298930329) (lf 3285391)) (node (node (lf 13745439023113) (lf 15033172047) (lf 13745439023113) (lf 13745439023113)) (lf 1116994424494424216) (lf 9445746397716005191888) (lf 3522871)) (node (lf 1318945) (lf 1646665) (lf 136904835899561) (lf 3424613))) (node (node (node (lf 73735) (lf 125354526933016) (lf 73735) (lf 73735)) (lf 8486285992611741450374) (lf 103367511432038939215151174) (lf 974951)) (node (node (lf 46732801122323) (lf 109963377180726) (lf 46732801122323) (lf 46732801122323)) (lf 3288702993) (lf 68725718605853) (lf 3293455)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 103915996946589) (lf 13134568226422340206628) (lf 3227975)) (node (lf 88521223381137) (lf 8560262138234951729288) (lf 7315742821) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 136349911810076) (lf 110510650499205) (lf 110510650499205)) (lf 8560081976655523119240) (lf 48934106603545) (lf 16712016089)) (node (node (lf 86321931657349) (lf 125356808634426) (lf 86321931657349) (lf 86321931657349)) (lf 3959840803) (lf 139103322218653) (lf 3326235)) (node (lf 87421711769747) (lf 680003) (lf 1071984270166769830) (lf 3178833)) (node (lf 29139809902627) (lf 14832738501) (lf 1957999) (lf 3359103))) (node (node (node (lf 1302673) (lf 136350717116456) (lf 1302673) (lf 1302673)) (lf 11068532859376786292772) (lf 123709622509781) (lf 16980484317)) (node (node (lf 47832447049751) (lf 16643981379) (lf 47832447049751) (lf 47832447049751)) (lf 101717107859607) (lf 1004422578034032798) (lf 3195179)) (node (lf 8117414157133615890572) (lf 117111478853765) (lf 7047258185) (lf 3391835)) (node (lf 125905424130211) (lf 5436448841) (lf 7315726385) (lf 12214919222)))) (node (node (node (node (lf 1409359877) (lf 92369177608216) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 51132995510293) (lf 2039989)) (node (node (lf 1812111379) (lf 12080242740) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 6376104027) (lf 3350935)) (node (node (lf 18143619751945) (lf 15435874383) (lf 18143619751945) (lf 18143619751945)) (lf 11585104749883086422042) (lf 9445746396616225063072) (lf 3522875)) (node (lf 2214830105) (lf 99135164195684672269221896) (lf 1049465172316979368) (lf 3359079))) (node (node (node (lf 1122439) (lf 92369446043676) (lf 1122439) (lf 1122439)) (lf 26940786663461) (lf 119311441649815) (lf 7986798647)) (node (node (lf 46732801155093) (lf 117659958689846) (lf 46732801155093) (lf 46732801155093)) (lf 401425) (lf 68725987057741) (lf 3211543)) (node (node (lf 119309428007061) (lf 138552827412566) (lf 119309428007061) (lf 119309428007061)) (lf 105015911309471) (lf 1892455) (lf 3408201)) (node (lf 1008894837821505680) (lf 1794253) (lf 8389501029) (lf 3539315))) (node (node (node (lf 110511187435657) (lf 100066832859176) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 48934106505241) (lf 8389615723)) (node (node (lf 117108257235077) (lf 13423370312) (lf 117108257235077) (lf 117108257235077)) (lf 1387137825643986964) (lf 1826911) (lf 3178789)) (node (lf 981871590655615122) (lf 1613893) (lf 1908841) (lf 3391829)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 909415) (lf 3473791))) (node (node (node (lf 1187857) (lf 102266124582956) (lf 1187857) (lf 1187857)) (lf 6936768500368374268044) (lf 123709622509769) (lf 210014909153374)) (node (node (lf 100615582834835) (lf 13893173320) (lf 100615582834835) (lf 100615582834835)) (lf 104465954168982) (lf 53332690018385) (lf 3457327)) (node (lf 6375612447) (lf 8412670172896167502018) (lf 57731139051561) (lf 3277151)) (node (lf 95119098552453) (lf 5436416017) (lf 1657385142991847472) (lf 1695751))))) (node (node (node (node (node (lf 1106053) (lf 15033171975) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 6107603027) (lf 974899)) (node (node (lf 9731940489) (lf 117659287601196) (lf 9731940489) (lf 9731940489)) (lf 1433647) (lf 136903762043033) (lf 17249009888)) (node (node (lf 118209782145171) (lf 126457259802696) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 53332287299617) (lf 3506485)) (node (lf 12819112095) (lf 98530627489893313900199942) (lf 136904835916005) (lf 3440993))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 12544200349672429617172) (lf 1876149)) (node (node (lf 10403111059) (lf 125356405981236) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 14967070875) (lf 3547567)) (node (node (lf 10330573015638421438472) (lf 16913129596) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103366643761306) (lf 6913024035) (lf 3473729)) (node (lf 53328528744465) (lf 110514274869385) (lf 7449960491) (lf 3539303))) (node (node (node (lf 40134925950981) (lf 109961632350236) (lf 40134925950981) (lf 40134925950981)) (lf 10920940888539839889416) (lf 118761685827734) (lf 8121139288)) (node (node (lf 83417800140907063963435012) (lf 138550679928886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691421747) (lf 68725718556701) (lf 3408153)) (node (node (lf 7969822186296669536392) (lf 126459138850916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 2621488) (lf 108203214782563847118798886) (lf 3195211)) (node (lf 2886000675) (lf 5436448781) (lf 68726792429645) (lf 3375485))) (node (node (node (lf 86321394720901) (lf 11274936360) (lf 86321394720901) (lf 86321394720901)) (lf 129205167038635) (lf 66526426865737) (lf 1007675)) (node (node (lf 7822230220957683957892) (lf 14362894422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396146124410372118) (lf 6510338079) (lf 3309863)) (node (lf 88521223397517) (lf 55530236715013) (lf 8121032807) (lf 3359063)) (node (lf 29140078338053) (lf 909391) (lf 131407344681134) (lf 10470088732)))) (node (node (node (node (lf 1204359) (lf 15435874311) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 1744981) (lf 811091)) (node (node (lf 14026940553) (lf 136350985551916) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 136903762026649) (lf 3227907)) (node (node (lf 7896026205551422750854) (lf 14228774996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614280873) (lf 12986944727638820388896) (lf 3424567)) (node (lf 12819095703) (lf 7896134315035445444742) (lf 136904835915945) (lf 3309923))) (node (node (node (lf 13221666949) (lf 116558433779736) (lf 13221666949) (lf 13221666949)) (lf 127005875298467) (lf 1761367) (lf 8121147495)) (node (node (lf 46730922074131) (lf 102266795671606) (lf 46730922074131) (lf 46730922074131)) (lf 401455) (lf 68725987057755) (lf 3211535)) (node (node (lf 101715631349911) (lf 126458065109076) (lf 101715631349911) (lf 101715631349911)) (lf 103916399599773) (lf 57731139018789) (lf 3178821)) (node (lf 88521357631641) (lf 128106595147913) (lf 16040943787) (lf 3408241))) (node (node (node (lf 79791760533807327459983364) (lf 123155772080156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402121) (lf 53332287348821) (lf 17249018089)) (node (node (lf 117108257235091) (lf 116560715481146) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 139103053766813) (lf 3244315)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 21475229728) (lf 128108608413863) (lf 3342667)) (node (lf 11476983971) (lf 7315496973) (lf 139104127590573) (lf 3473789))) (node (node (node (lf 253969) (lf 123156577386536) (lf 253969) (lf 253969)) (lf 26941055082509) (lf 53332287234073) (lf 208915598884956)) (node (node (lf 30238650343447) (lf 15302418532) (lf 30238650343447) (lf 30238650343447)) (lf 1396180759362191382) (lf 123710025162911) (lf 3424553)) (node (lf 8117414157133615939732) (lf 97926681115941660810297348) (lf 66527500754985) (lf 3490135)) (node (lf 88255274378863047984037892) (lf 1958095) (lf 7449976881) (lf 12080021511)))) (node (node (node (node (lf 1597603) (lf 16912449543) (lf 1597603) (lf 1597603)) (lf 56628540153895) (lf 51133264076869) (lf 2072825)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 136903761928345) (lf 3293443)) (node (node (lf 48929945346069) (lf 15034081376) (lf 48929945346069) (lf 48929945346069)) (lf 1531963) (lf 8302034753247350751392) (lf 3359035)) (node (lf 2214846493) (lf 44535120453701) (lf 128108474212521) (lf 3457381))) (node (node (node (lf 188423) (lf 126454038577176) (lf 188423) (lf 188423)) (lf 8486322024707362447494) (lf 103367511432038939215151126) (lf 974935)) (node (node (lf 29139004497941) (lf 12214460470) (lf 29139004497941) (lf 29139004497941)) (lf 401453) (lf 53332555767885) (lf 3326223)) (node (node (lf 88520954912905) (lf 125358687682646) (lf 88520954912905) (lf 88520954912905)) (lf 139100905906333) (lf 13134550210374361710628) (lf 3260743)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 8389501035) (lf 3359091))) (node (node (node (lf 92919001325701) (lf 138548935098396) (lf 92919001325701) (lf 92919001325701)) (lf 8560118005452542083208) (lf 53332287348809) (lf 16711884985)) (node (node (lf 99516339658901) (lf 126456320278586) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 121510330736797) (lf 3391773)) (node (lf 102815008792731) (lf 811075) (lf 127558852591782) (lf 3244369)) (node (lf 55528088969251) (lf 15906480325) (lf 7449960551) (lf 3383707))) (node (node (node (lf 1433745) (lf 138549740404776) (lf 1433745) (lf 1433745)) (lf 103915728511147) (lf 119311441764553) (lf 1153060608667254972)) (node (node (lf 84022336846697872777953286) (lf 16644595832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642742935) (lf 1843297) (lf 3244331)) (node (lf 1302559) (lf 125907571875973) (lf 7047258153) (lf 3178845)) (node (lf 99517413499043) (lf 6510223437) (lf 7315529777) (lf 12482723847)))) (node (node (node (node (lf 2483134469) (lf 98966247473176) (lf 2483134469) (lf 2483134469)) (lf 88859811084653856798556166) (lf 12544200349672429731908) (lf 2072805)) (node (node (lf 3422724115) (lf 13893009460) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 6241869851) (lf 3416479)) (node (node (lf 48930482233365) (lf 15436734566) (lf 48930482233365) (lf 48930482233365)) (lf 105015911211163) (lf 6913040483) (lf 3350935)) (node (lf 2214830097) (lf 99135754527523827993837576) (lf 1117020815994978472) (lf 3408231))) (node (node (node (lf 1237127) (lf 94568469331996) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 122609976533143) (lf 7986667575)) (node (node (lf 29139004465157) (lf 123157516910646) (lf 29139004465157) (lf 29139004465157)) (lf 97318524526761) (lf 53332555702301) (lf 3227927)) (node (node (lf 119309428072601) (lf 125359358771296) (lf 119309428072601) (lf 119309428072601)) (lf 105015844192430) (lf 61029942616103) (lf 3424585)) (node (lf 1335331) (lf 1925325) (lf 7315693645) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 102265856147496) (lf 110512261177481) (lf 110512261177481)) (lf 10994520702001000833058) (lf 66526426882073) (lf 8389615707)) (node (node (lf 117110136316053) (lf 1695811) (lf 117110136316053) (lf 117110136316053)) (lf 1387137825643986964) (lf 53332690034775) (lf 3309861)) (node (lf 1286173) (lf 46734412161093) (lf 7047274597) (lf 3424597)) (node (lf 55528357437477) (lf 1695823) (lf 909359) (lf 3506559))) (node (node (node (lf 2214731785) (lf 109962706092076) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486564) (lf 136904298930391) (lf 210014909087838)) (node (node (lf 118207768879251) (lf 116561655005256) (lf 118207768879251) (lf 118207768879251)) (lf 101167352037526) (lf 53332690018337) (lf 3375413)) (node (lf 2080595991) (lf 8412670170696942895236) (lf 8121032777) (lf 3318163)) (node (lf 125905692598437) (lf 6510223377) (lf 1657384043480219696) (lf 14227767303))))) (node (node (node (node (node (lf 1204357) (lf 15033491552) (lf 1204357) (lf 1204357)) (lf 8412526040113757855906) (lf 5704933395) (lf 1007715)) (node (node (lf 11879456909) (lf 123156845821996) (lf 11879456909) (lf 11879456909)) (lf 3288719403) (lf 123709622493385) (lf 3162371)) (node (node (lf 118209782210711) (lf 136352864600136) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 12986944728738600517712) (lf 3522869)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 128108608659657) (lf 3490145))) (node (node (node (lf 11074084997) (lf 109961363914776) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 14832836821) (lf 1745077)) (node (node (lf 84672462880915) (lf 126455917625396) (lf 84672462880915) (lf 84672462880915)) (lf 3288719405) (lf 122060556427418) (lf 3383707)) (node (node (lf 84122774184073) (lf 117661971955796) (lf 84122774184073) (lf 84122774184073)) (lf 104466155389082) (lf 106993846205060452603936802) (lf 3506497)) (node (lf 6509830169) (lf 128107132035271) (lf 7181459499) (lf 3359083))) (node (node (node (lf 22541666230281) (lf 13892812828) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 999917878962077846) (lf 66528373178456)) (node (node (lf 83418980732527781374738436) (lf 12482797626) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 105180088500219139439820828) (lf 3424537)) (node (node (lf 7969822190145161576584) (lf 136354743648356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 2621472) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 6644097059) (lf 6241755205) (lf 68726792429613) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 13892911144) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649251) (lf 48933972287513) (lf 2072701)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 1396180759362289702) (lf 6376087639) (lf 3326247)) (node (lf 121506572230805) (lf 55531042086981) (lf 7047274569) (lf 3408215)) (node (lf 55528894341157) (lf 1712335) (lf 131407076245678) (lf 11274616839)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 30239321546787) (lf 48933972369429) (lf 811059)) (node (node (lf 11879587985) (lf 138550008840236) (lf 11879587985) (lf 11879587985)) (lf 11142328842871013457958) (lf 136904298930377) (lf 3252619)) (node (node (lf 1253401) (lf 14362001487) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 141302345490641) (lf 3473719)) (node (lf 14966579351) (lf 8486430125394151096454) (lf 128108608430249) (lf 3375461))) (node (node (node (lf 13221798021) (lf 117657945423896) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 52232775720983) (lf 8121147479)) (node (node (lf 29139004465171) (lf 12214362166) (lf 29139004465171) (lf 29139004465171)) (lf 3288703017) (lf 53332555816989) (lf 3244303)) (node (node (lf 119307817394327) (lf 136353669906516) (lf 119307817394327) (lf 119307817394327)) (lf 139100906021037) (lf 59930162274341) (lf 3342661)) (node (lf 123705863954589) (lf 8560262142083443769540) (lf 130857723322538) (lf 3441009))) (node (node (node (lf 84122371432581) (lf 125354795368476) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 48934106603593) (lf 17249018073)) (node (node (lf 99516339626131) (lf 117660227125306) (lf 99516339626131) (lf 99516339626131)) (lf 3691405347) (lf 123709890928797) (lf 3277083)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 565315) (lf 130857454854342) (lf 3457357)) (node (lf 93469629776035) (lf 100344827939109294114897932) (lf 130307497500845) (lf 3506557))) (node (node (node (lf 385055) (lf 125355600674856) (lf 385055) (lf 385055)) (lf 59926672416805) (lf 66526963769369) (lf 1711436586065690716)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 11437512780695877238806) (lf 122610245099679) (lf 3457321)) (node (lf 8117414157133615939724) (lf 112713432342661) (lf 57731273269289) (lf 3539287)) (node (lf 95119098552483) (lf 1712209) (lf 7449944113) (lf 12080701492)))) (node (node (node (node (lf 873787397950718084) (lf 16912539772) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724199971) (lf 51133264076821) (lf 2040037)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 9150593986187843240136) (lf 3318163)) (node (node (lf 18143619768329) (lf 15301640271) (lf 18143619768329) (lf 18143619768329)) (lf 1414197357163462698) (lf 9445746397716005191840) (lf 3391803)) (node (lf 2214846489) (lf 57729796874309) (lf 136904835670185) (lf 3506533))) (node (node (node (lf 319495) (lf 136349643374616) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 103367511405016791359471638) (lf 974903)) (node (node (lf 46731190542357) (lf 13893025846) (lf 46731190542357) (lf 46731190542357)) (lf 3288670225) (lf 68725987057749) (lf 3178773)) (node (node (lf 101715094446217) (lf 126458199326806) (lf 101715094446217) (lf 101715094446217)) (lf 1135011022027194524) (lf 13134568226422339960868) (lf 3342663)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 68726792478821) (lf 3391859))) (node (node (node (lf 110511187370117) (lf 94569274638376) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123400) (lf 66526963769431) (lf 1153058409375531192)) (node (node (lf 117108525703317) (lf 136351925076026) (lf 117108525703317) (lf 117108525703317)) (lf 169328347856932) (lf 139103053652125) (lf 3522845)) (node (lf 102814874558611) (lf 1614019) (lf 1071984270166769830) (lf 3277139)) (node (lf 29140078338083) (lf 15906611405) (lf 909419) (lf 3408255))) (node (node (node (lf 1433759) (lf 98967589650476) (lf 1433759) (lf 1433759)) (lf 130304007577765) (lf 136903762043093) (lf 1720442135784570974)) (node (node (lf 84023517438318590189256710) (lf 16912449603) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855785096552431766) (lf 53332690051161) (lf 3309867)) (node (lf 2214846491) (lf 117111747289221) (lf 66527500738633) (lf 3277149)) (node (lf 125905692565667) (lf 6510223433) (lf 1657385143260479568) (lf 12483354682)))) (node (node (node (node (lf 2483200005) (lf 100065759117336) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 12544200349672429731860) (lf 2072789)) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 6376087579) (lf 3449251)) (node (node (lf 48930482233353) (lf 16643981391) (lf 48930482233353) (lf 48930482233353)) (lf 104466222637226) (lf 7181475939) (lf 3375425)) (node (lf 53328528777233) (lf 99135754527527676485877768) (lf 1925227) (lf 3424615))) (node (node (node (lf 1368199) (lf 98966515908636) (lf 1368199) (lf 1368199)) (lf 26940786663433) (lf 122060287959238) (lf 2039929)) (node (node (lf 46731190509573) (lf 125356540198966) (lf 46731190509573) (lf 46731190509573)) (lf 97318390276241) (lf 68725987057693) (lf 3277079)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015844192414) (lf 61029808365607) (lf 3490121)) (node (lf 2617548835) (lf 1925339) (lf 7315693613) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 11274838056) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 53332287332425) (lf 8389615675)) (node (node (lf 99516339626117) (lf 14227767363) (lf 99516339626117) (lf 99516339626117)) (lf 169328347742228) (lf 6510338139) (lf 3211559)) (node (lf 18143888236557) (lf 55530505183301) (lf 66527500755045) (lf 3473749)) (node (lf 29139809902597) (lf 663631) (lf 7449960551) (lf 3539327))) (node (node (node (lf 3288473609) (lf 11543371820) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486540) (lf 123709622509721) (lf 210014640652382)) (node (node (lf 100615985504407) (lf 117661166649416) (lf 100615985504407) (lf 100615985504407)) (lf 104465886920854) (lf 53332689952801) (lf 3391797)) (node (lf 6375596059) (lf 8412670172895966150788) (lf 8121032745) (lf 3342687)) (node (lf 99517145063557) (lf 101553310987325458780586000) (lf 1007735) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p2331741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107a501c7650ddf280c3774ad58cde2b4e3ae841e95a319ac4e285fc959f08843844acd81de18f41744acb8706151a509c5310f2b284c3ca46c98b7619aa363c7bf0d8d1a9635286c895931c841a346ad8d5a01c2563c383158b14742a14ac38e461c3454746a18d421bba560c5d115311bb63df86ec957f27342864abd87ee143255dc20d0702155255cc10505f91d1e3a383b8956f066c1a34ab58d821baa559c51d0a612ac60818444955f0d842b98536955b118c0d381209557030425c8aa6955314d43068420954f117c1b08424954b119c02581249547040c550c30505f52a7e05d8420953b15ac3234a9b84420be23a4c7770d270ee43498748953301ac1414a978ba60e042ac4a95865e0994140499983622662549c10305f92a461c585870aa92a3e31d821505cd2a362c48250951726041a24a89806a00dc1754a878a66181c3354a838ac6085412149d98c1618144ec4979858a25e2540c2150ade09123b2c0bb05bd082e3ea8764840f081c004820a908f15c432046b78b26080c12a40c78006031c34387c10d6d206653e88190afa211240cca7d150229a44268a83150e212c1c5844b0ab6211c3f285710afe213c41d8555044e188c42484691032017c1da840100f213b421f4a8788a221242b88623109d2a160c983469507159442847d38fa61f5437e453d8a7a19e2540ca7d0ab615fc2b2857d107621444228a810c8a18bc318884b10820e2c4d44a818afa21142b2885108961184237845710922064425855b10861f941c58a2101fa2a0400b8555044620ec3118579109d2a0602b8373076529fe21e83b094fb18ac3214743811e0a5403c46898d121d0c1dc4a7b8206288253cc5db09c219f253bc2c705ad29d63e1868a94e70e442c7838c94e31efc3e5429b8b561794150829b063d129631b85db0ad2257a03fc07f00fa0d2a0c5c18b094a13c2537c403086919fe05d846705b21844210467d8cfe17fc33e4a6d8cca0c5a535c6050c1619ea534c62b0c89299e0338a5e94cb181c30589718a6a25c416b4a1d915207844a34761853e0a5412b469f8d3e0b7430586110cda108c3aec7cb0d471efc3ae469f8e021c1434f86a30f961d8450e451183061442531c63705d12986305866c94bf1d6c03c8a5d82aa0cec190475b84c21d6a52dc5db0bed29661c5844894af055c0534a558f2217f23a2c7450771294e32c866a94a3188440e475b86720c7a34ec69d0eb61082527c61d114929362308644949705541924a4984c60c92523c4451005291619d82fa8d871814322469b8d860ee434d874c9487138433d4a418ab6190a516c321064a06145164a3f857a01e251ec621129d28ee112833905ed28be1878597145d28e622b8644946f26dc3e249d384ae072c12c479b93a61e6a51ac22500f128ce4ce8420946318644164a2f892a195a516c29900f128ae0f982549453189c43446d58f921b52513c61b10b1289630a8874944708a412a49f18c36207237fc2df13e21bfa39ac7a90e6928861c58444943f19642e3866a8cbf197c3364a1d884618243364a1b8cae286630a8682942f186c50ac6171149144628881ba94271ecc3e64a1184420bf2507c2c505b5283600b8a0b86ae0d641d94a098f2a1ecc3af4a07852628160c2807894071a843814a0187ce0fa41da46d78d4a1b5a4ffc5fd0a6e1e463d686c18f921e4234bc6970d8127f630d887287a30ed41d983d106fd27ee34f878493f3100c21049f7871615524fac6bb0f861b2a37cc7c90df127264e4875a93e71e444f8c69d0e420d2a4f7c9630e4127b624580cd028927ae3e186f293d3157c32148e191c2005a324c5650c91279e187830b11512796228864493c71254245892e93c3159432147938f7e1e4a4efc6210c4e24c24eec495090624e24edc5950616080412a46e38f521b8a4ecc9c10689275e4db878093ab25d437449d38faa1eaa4e8c07107721ab43e187448e130be417e818d02151a9e38486a70e3e0d1a4e7c14b014d25e64bc8344939b1c9c3c3c7890f0d272e28487c78f8e27263e48782938f0ae41a249c592fe1eb24e1c9b70f55270633c899f933e1f4a3cfc7bf0f3d1c4e3528712937f06841a349bd908a26ee25c81a10a1126e63c789b78faa1f4a4dac2b9069526ce2c485509363061c0528108935f176c2fc49ad89b619da4d5c7d90e1b1efc38649a9845215524d3c435134b1f644d1c7bf0ed126860d3834a933f1f5438f47078d4a1c1a362c6ff0f921b123dac6130cda1ed43ea87c4933b2624382499b898a19b24ccc1b900f1265e3da8612932b019c14149938e6e1ad6038869b0d6926460ed82d6931f079c16b4237839a08da4c6c1e105ad262e4b287ca93131a8c3b049878372124c28c4985858e0b624c1c34713031c844bfc7c90f8d25f63c7897b8faa1e6a4bcc2e712ef1c7c4bac7d50e1125ce00180710d161f0c356468f80061a36347868c92e31c0c4b7c7b30f2925b616282d88e531a94394496b868a107439089698f921d6a4b3c00307721a343de874692cb1a7c38049638f921bfa0d7c1b7035e01e24b0c8c911a623341b0841c92bf08542a2860f05cd138e07984e3086a1844174495d92ba115c23588fe92bb24cc22c890092b7249c22b892892b3159446049579176115c45e49558ae215944a249538ae222fa4a8c2b50689) (q (ReplayFast.packedGroup 6 0x37c06787a09683258c3908344965f1c844b1899094ff02ec16c4a7386320b640a58b5c94bf16fc55749f587ea27424cac0030dee097a4c9c15113ea03da47cc2af068923d64db86788db7005436d433f893e0cfa478c01500261e82476c61511d3186c45548e587c2264c1c448e181ce2cba46dc63705cd22c6432885f12e5061e0c380a50219225e196806704f5218615685b513a10bae10682eb01ce0504125814290870cb44ca48258d6a1dfa407c26303de08840e747ff82ae0c823f2c40101291e9e3d3845d0ef91f8e00b846f0f4d1f5616287bb05b21f264b1870a8f8729fc28a47c185920b2c34747bf82aa0cec191440b89be13843a6869308161a6429089968f7b16ec43747bb858a0ba23dcc2c505cd1b6e00987b083db1a1c34786db0e8e17140f647b7865a297a3d9c63d16d1005e40380168f53205c3d447a78fc61e9a3d0c8130f411e363f9878c8f131fbc3c447b18ffe23823bec8030ef91dce40787728ee31f943b8476d90161db23a2c7e90e891c763fc871c87830fa4539435980820d6211bc03f046d0e461f48390871b0fa41c6438f87d20e3a1c4c3e107110e1e1f08386870b0f841c2438986a20e221c3c351070d0e161a88384802b00541e0400b80160f02009c0130781005e47480168f5323e400b47a7904a005a3d0c8f5002d1e3645880168f13225c00b477d91ca005a3b9c8f1002d1dc642180168edb23b400b474590c2005a38ec8db002d0d661ac801686af0d5c00b46998e3a1a62373c71d0dcd1b4e38e86d287731df41dc40718efa01c2001c77d00051b463be86d08d231ea434846e18f7a1b8235ec7bd0d791cce3de87328e571f0c3a2468b8f861a2a35cc7c30d711aae3e086aa8de31cac378474b8f7e1d2a39ec7bf0e791bee3e486fa8d671f2435947178f921c5a357c7890d5d1d5e3c4876c8e7f1e2439f43cf8f660f3a147c7b3051d1d463d987b08e9f1ecc3d045a98faa16a2250c7d50941184e3dd86128e971ee430946fb8f6e184a2d4c7a70b51149e3c6852689431dc425046b38ee61282205c75708150f3e3a783ce8d5f1d441e743b98e960ee2147c6fb051d01c635980708d571aac03846958d5e01c2001c69500051a4634880028d331a640014b0188aa2d024d6c5871359299e1968b00946b0c1451a49798c6e25e2271c63d09c514961aa852494170cb4533429b87da0a6a1e8ca0b07a12da62298b6893cb18bc4f24b718c5a27825b7c62d13d12ca62c48b28965f12045104a958b962a52539c35914e51446048851094c70b3453149db80be276a10fc037043d03d601a80f4843b00dc10e440b86a6102a293c3550a4d0dae1a7836a89d70f8c275436d869e0db2026c03300990e2601c8388870f00e41c3438580720e121ffc3df07fd03e601a80f881ef00d407b474387da1d0a030c03b00c1042e01e810a821b00f40864109807a042211bc297046d08d601f8234846700fc1194231807e08c24adcb2f12b513c61f584f086f70d5c1bd437d86ae0df22f2c3ed0bc9179e1f685e689e70fac279439186b20e421c6c35907190e3e1ac838e83170fac0c549b1807a26c25adc3eb07ce2d6a5b6c5db0a3a15125b5c38b0a9d2da620180ef08692d9e35f86b18d6201c25b2c0f714eb000c53a86ba94e313145384b6385960b240ef868e8d171a2c0014b6180a2093a5afc7170f921f5a5aec0a902d92d6e28a891496b3112c28a42a38ba60a8a38dc72b0e351c563ea8714940f023c5034b578a662d5630782da96a70afc03c49978faa265a366c0b312e51a36131831e867f0544001868d0d990cf619f807706791bce15080788d9719dc26d843e80031f0c36586f302a2000412f4b5188a211a44174b4f95ae0b621ecc3d707b209fa5a6c1fb049d2b4e569866c9697040c2204b498afe29f25a3c32d0c93099418f46478c5a19222bbc5770c8d2d1627484e713a12d0e209841c8db31b640384b418a0e0e542194b3f88ca11844804b3d8ba6156236cc6ab0f821b6259dc5db11a929c60608a70967304042768440966f196433644478716111a358c7a90d612cd6230846910612cce0f0888896630b145474b2f88c211444994b2d91a21384467437f86ae0dfa209c60d082614d2595c0fd08852ca60fe8538964f100c20f4b2587da0fa42ab4a3585f60be407f8a34964703ec09f47018cb21c02590c5650afa241258fc229152220ca58ec05f028d26b61c5854f088e174c4d64b1b83ce076c4374b199632160c2b588709633218c2b68904962f040c0a34b158c121072589c403086d2c461df84d8961f15fc3214b0d84522a42538c2d90e031c04538866c9617039c584c4db08852c1e0f7826304f52c160f7822304c6073a26ec40909ba10ca581c6590cf52bfe0338afe9603297c5338aff836605ca343c7c10d0e000a57ec28905cd2bee317884695f308a402f825695ef12542cb805f076d27ee1c084328ed314244fd876895eb11f42214af385b22bc64ce841e8e9b1d341dc4aef83c215d41244ab58a3a158c5418ab50a650e7e1fc839e940b0bf417d829d14092bb622183ab08912bae56f875d0cd92ba6305860f0cde2b9e3ca853295cb100c227836108422b8e504853095c312542cb805f07651496291852512cd2b7e25b841e95bb07845074adb841a0bf2559c36115652b6616d8ad78c22) (ReplayFast.packedGroup 6 0x116e30b88d2882b185446c87f5118e232c20a86710f8a1f443e587cd136e1ca438386a30ea2185c46986190c36233444984630176119c16f865914fe07a430286110f82108c3aa852d06ce0ffc15d82ad18f10ffe1a685fd03460ffa20acc270c2a23643fa88c71196196452987c50fa21f2c5ea89b70e0e1e4c42e845b0c2e234c30c88cd08a6119c20a8a7f0eca12c426088cf1192183c16482cb03d214c4347855d0e8e23542cf838b1725116e30a88d90cb2112c3fb85970b1a23241c788d508b618cc2ed86cb119d2f563e287d1136e1ca43838bd5055231dc0ef8c7505b218143e08c798d2a2f341a34c7785be31d608e834698e712a43364c71897e2cda637c98314a531b615c855b0bb630c2635c22d05fd31a61fb850a989f313c5f44c6796fe181c2a14c658be227d4330867898c71c8c3c287af0fb20d2c33e8a43033206a42ee85d70cc627445c189f50796141a62ac7110e1a1d5c3ec8c54934f0bf407389a70cf9318621d8554982f17741568c170cf9317e25a835d17b627264e4841c98b3198462c4c5d880610ca62dc5db16fe19f433081a498b3198c4e84c5781ce11024fac3fd13e91b1605d86c4973b07845ce4c55886a18245214b91895612d45c849cd939a0d2a629c1e70dfd31461fb85810bf5313e4f782d8931b0b144c64c4d92d2107a625c0c312e52b962a187a30f3e1d5c3ec84330c12308a504c1e10a69044e2b081128a2702ec3ea41138a3a100c227811306c212a42988a090839044e22783830c72100c28e836115ca14c43c7879704161cfc21b843307320e7426d83ef0226144c249882098930b145a082d6954b02ec5524c4788061034464844f12c12b0e15c8ac3068931161c189fe96eb0ae45ba4c4392ee1ee2620c199068d30fe0a38145187b06cc0724c3b856a170c1a489810cd530660f482da8f672b3460c87b2987318dc06087d4986f258c4b4867e954b0784552860f0c1a28cc16d4385870a1ccc3a34aa583c22a9261ac30305f909a613481ce98670b3c168868a9863294c4e285f8985f0784616c7651857258c614c721138d309e30d889297372e6c2e38c2592de1f343354c238c6a138433b4c218b760784335898b05ad075622f84b70cda1f2c3c986a30f8a0d842bd8aa71842307420e85c50b6e1844301840708261d340ea81e30d312e6e2e38b9a846315542a7829f046130861b0857b0a62183420e4c1f8632027c369c3170632168c0a886d30e99307620284b11837303c3364c198eae1c4260bc9c30bf530560828a2093f3114c4fc4c1188c612dc60886689827118c56f4c118f961a8c2124c0f8f961a8c20e4c0d92020e2c4994c0b880e1082600cbd5180130264698a911191301e26d8b02980b05e40c0850882ef05dc1a345d9851a0a2c121417782ee0c62155c2ab0bb1300e3a385210d1d30061548bd713a12ffe116855097fb16844e8474988e223f2263c749098d05f60be831897f713042e0866897f30d4c1a7841c97ef2a243f847538ea60ffa5fac5710c3a21ba2eac5d50a852fce0d1869497e30f1c3a64bef849206fc1234bed8b4a097a5e0c21f048d17662ec85f8976f1ca447c4775976e2f042de872a815b16f42d9852f0e9a1a6420380ad084113263ba84c897d7136c33d4be9834e0d1a5f3c729138d002e486800a95b7039c56d4be58f821d1a5f1c61d11a52e0e2fe8b8307fa1ab25e9c72906891dde5e9841f078e1dda091c0350066048a5f0c3df07ca17ea5efc57f0c952f761ef83e30a152f6e1fa84b50a0d0f1e20f83c708411dde349877709912f661a9834f08412f5e0cb834685530aa41a24bd5856e068c1a54bd3880a126c20f4bd181762612250c4050956137c25040f994ea03e25e7c665030219ea355c6ab0d5a1cb43458407083e10841e3836a979b05ec33d4bcb87ca0f8c33b4bc986a60d544cb42d385a607525e3c665178b139433d41d583aa14842098996970717f42fc83f517052f0e33285dd0cf12f065db853706ce1caa5dfc5d30aa11b8e3a587d88d9f083459e40ed8cca18dc16683470e3e25d438a89b714c60b9c5368319172a19ec33c80eb01da0a340e2849f02a2087437186ce977b02ec5d34bbb933e0d1a5dcc5db0c6619da5dbc5b30a3e14ca5dac5fb09fe19f25cfc2b9173d2ece31a8938976301dc03982c2975f270c2fc46db93de0b5a005c00b0db52eb638f89b7172d2a9629a87990f2e1c1c4c482db0c222a7a362c7650d8a2a925d3cba713092eae5a087649667076c5994ba9834e2e9e4f78346974b174c2a74ba38e3e26dc33e4ba183b61bfa5cfcb4113092e7628e85630a652e6e0ee853282170be417e818d0142042a3c8c7910bf12e6614e8232972f19945214b958cca2dfa5c9c54f0aaa0a7c2f24b918166030c4b34b8d85722e324ffc677134a10ca158c2b10b7e0fdc4ff4b8f895612d43a64b8d968229da5c5c66517130d144cf8b7e8d9b06a40e981df0d992e1e36087ad135d2e161fc83f103492e0e2eb872a948718d45214b818b16286a5bfc6330bb619e25bec6950e660e1a5bdc73d0f5d2aa62bd836115512de639e87d896ef162c2a848f1801623c218dc0710d621bdc367825f02a20c6a0d2c4df09ca2742023c047034a04925bac04b0b0209225b9c407083d2da631b82110bba0b9c5aec9ab0cf1037e31088a8819f))) (q (ReplayFast.packedGroup 6 0x3286106825298ff0c1407f8146830705240c1814498db26dc5354c278af2190a604c1d903d21f0434580af815e0b6246cc2eb11ae15fc46c822910b92d0654888ce91b30bac46b857d0ae23022465c62d118f15b432148ad858a0b5a11bc23704f516e6383845a87ff196c2dc866a85d70bac08988ad07fe1864466861b11260b145a08a7e8feb15742f543ff87fe309c1758113115a185446c87f5118e232c30d8893058a29fc37e8965136e1f2c63686590c6e17b433c4c6d857619c426084b11939126e16286370cb203bc56687d50e161c3405a897f0fb2294c3368b030cf2126c1e585a1098d218615d85c110c1309e17581970c2a236430b88d30b7631ba608c211041e25ca5fec18f02112ebe1ad804307652e960738b7b870211125aec7a50a8d12963ef87db0e261d3c25249d78cf6275c2844b2d8cf226ac1764247848e275417648d1896227422fec5fd16f60e822f5cb7f0bb62eba175c61511b217ac46482eb10ba1964468855b0b22162c46988d505722dfc2ed85bb175d234659688d0967708ec3e8866c965b044c45682eb18222172561c2c51585234646a8113115a18dc30a88d90cb20bac42e861b112608ec3ef86790ba6154410687b9057225d4410c71f068908ee16287290e0e1c4c11d83448fef18dc2aa854f041a174c5ae87b885d717ac4648821092a044c456861511b21fd446388cb0cb2186c44982eb058a1c7c3908975136e258c4bf82d705b219b43fb866a8bd72084636885d184e17aa26ec65d09ba2e9433645eb8c3617ac17547f78796007c31b86590f721eec5818679037e026424d85a112cd0bae449830f022622b431b861511b219643fa88c711960d141a382eb0b262cec4698c7f0cf10bae0c98081054a0b1431b86590fee19b452983cb11a21bf416b82d903a202a412882eb0e1a1f645818679179a126c1458bfc91a30f2c31b865912ea26dc3dc8b030cf22f34146849b17f91fde16287c50fa225d438387b905ae08340e882508bd70e4c2f586170fed17ae24688cd0c2a236424988d1096e2cb408988ad0c6e19643ac86a3136e1f2c3c286770cd217ac6534c27995232846134b3b8b1a2cea596c48509262cb2654c1130c6e22b2650c113115a1c7c4ba8ca10f71329e468861511b2112c242848d165a233425b85068fef185446c84850926123446788d10fee2332650c113115a0b14390896305ae0b6400f81bf1941329632e866c99431c7c4ba8113115a185446c87f5118e232c17480990d323282651c66d0cd60f2c256874699431c844bf871f136e1964581867914a619b424d85a107961d3211dc2e704760b5a64ac6590e161c344bf87d90cda13e45814c7b8af607841b08a6503a931d62dd853698db044c456861511b2185c4698619119a186c44985bb03c22abc3cc87071319311e15b81a90699304656185db057227625d2c97f0ecd25863a7875e8227044c61347f7896e311a3aac2df05ae120605c87c088b71ab434a868b0f8202ac16c411382260ffe30c88cc8227116c3aa844b0c2a23642dd81131192120424a848f119e20844688c95096e1a8c3e586708227185446c85bb0eaa112c1b08113090a11f441088d1017625843048c10822715cc1c9861511b216ec3aa844b07fe1fdc467838d08062584468849310422b1c42e811315e316344d4496186c215cc1c985bb0a52103425b89610ebe1a8c4b787cb0a62181c3344ad581762b543e887cb0e0e1a8c5a74ad5817629843368a7f0c122bc2563c36115491d563aa8307061221744108617185e234a3aac3ff0c2a236432b855b0c2e234c3aa858d0b1621744648ab38b760d84327475591aa0ffc30b88d30cae185446c85bb0eaa31b442e47558c2a23641ff861711a616ec46a86570ab6165c63d88c88ca31e4c559441581520522089c11311a90ffe30a88d90c2e234c30d88930c3223343268651082a16ec1ff88c90ae60d84327885d0eaa2ace3e58a528eab0d843518793156614c446a860d04522a7c5d288208c9f078429b8a6518490ffe326864f0ca20e4c1ff84f514350ffe30a88d90c2e234c30d88930c322334326864f0ca210542dd8a530fa21bc43e2897b0fea231c46583ff158e2082296c57518e90ffe2dd8a530f9a1d443e586a30fa21c1c39487c50cb202ec3b28a7f03d207640f3860f0c220b2c3e08a9f15aa0f1c34c86f50eaa14b425883ff0e9a0ab42eb825d0b51327e35681df03a60b2c3454c4594660b7a204c40909ce18d42ed8c44993716d464d4c9d855a21844e88c9b8cb619aa64cc5dd0bae274264bc40315d712dc5754c95880602ec56f4c938cb2272e4e5866c992326dc5814c8f804a00ac12a4c8d8aba14ca645c7c5136e2dfa644c58d0aad321e1508340990b08342a44c4d989a1e0a641c5bb0ae62b42640ca530cda2fec2da84b11801280e5018b7498ff16ec63eca3714a531ee5298795156531e604c80f496031e1c580841c98ef110c17e829d03220d0220ac61511b2105441086510896186c30b864d1126234c2dd8a530f8a1f444bd86f1158f2b1c1c08ac511aa2e94106822910ba15d415c8c7583c2090a5d2c55105fa0be415080ff06812b162ae86330bb62b12563c5bb14a61f144db86591562233c31a8ac696db15745b64ac796fe19e45d288d48d9718d42ed8ac6882b185446c84150b76) (q (ReplayFast.packedGroup 6 0x2c1c15f8a3e8b9f09e4196800f0b9e062469e8b53160d34f63138279065a187c524826303ee186468f8d3d03a209ec1528d41143a21ca6a0cd4110e218b43214d419a82229445587f5114d35060f08d429a7b09e4196861f1492098c0fb86191a7a18641968a4904c609e40fb8d3f1a8221bc6a1c8cb1289350630c832d1492098c13c81f71a7e16ec43a88cb129934fe4a385bb129d34f630f8d1f1a4a29f44a5894f14f3196415c85ea9373250c4558949129a29e44dc8b9c9a7726dc6994ab585722ad269cc86f0fea21c21d8c3b70762162c1c841f783ee17241404ae9938e1c7c4db865916fd19c633887d10e0e0b5c1628ae9117d34de15c88588cdf0d143378720956b21d44628949156a2532641c3f71905330e0f08cc29a6b0ae44364d338cb2290a698cd1b0ae621ba2e7c263065a0c922e4c5c90b9d34be0c48d209a5b24f443688a31a2a22f213cc263001e2924196806b00ce005419281890f6e0d0c65782a104f216ba665c93b126a332c49b4d2b8ba2172c00a45cf8b9e0052694c86d10c621ac67288709a4f2dfc4534d2590de21d466588709a47229445f8ac31289348614983429a3f347c2ba85691289347e437855d10e1347665783429a3715d42c089029a33250c49e886d19e6228a68bc485092a0e3268ac34513de2632689c5ff0cd50e7e024839e96230ef45884a6192c625fc53082d8817b02f43e04a49865a056452440ad8176306405682da9a2302ec20f421f8dbe087a687c5330c022c3a158c361056134362af86409a171f046514d0982b205ba683c159064134162378a6899232fa4648871e9a07185c49547558e0e1d52680c6590cb6294c33685c5095a2742240c96312fe0b7c16b848106c9337e2628403089e2b4a664ccdd05f2073c14c83408db3077c0e9868e83571b640d54c9d8c6e1eea5dfc20d177d31961628c4e894f0564253440b9792102a1efc3df18c91cfe2268cc8875f2f6439f43858c660eba158c1dd05610d461a8838498c712dc32c866d0f8a26dc521440b87c6102a4d3c4e118c51aae15d8c9c88f72f64355405388f6014a3bbc635134d1cfe1f187768563160415846398c721cfa371c6350dc50d7e1a7835e970b0f8c5c24c998c6a337a608c3e5193127d61ef89f492bf00dc608463b8c76257a62fc45f18bd2d161f18b44834b0f8c0d247c388f61f0a1c2c3e30709325e2268c968813198c20448b18fce22c2502ccd7140932f62418a7a996716246594acf801e2b3a365c55d0d95307631886428c5f18bc51c465d8cba30725b0c2bf16c1239631b8cbc814b0c1c052450f861e143a250c663094100e601c88e491e3248447843c180820f021c8c04107210e3e020838e91af0bac46b47e580ce1f9267fc1cd046525862b482b904851e5e4b084208e7f113c1c184030a3a15841b085350f1e1e5c105873f131210dc1ce842101ce010c054814499fb0994192451180be05241da851102891a9e35387b899f7226467288a099f3240c672893499ef118c25b8ad499eb1c8c1a54cf38b76193a678c94b045233b2677c0e10f412d860fd8b60875311241d48442870b138426f838499db16242aa40ad83b202b2384ccd70e110e36020838c99d7089419c82f899d31e1c6344c8d83ce16fc6464ce78b76185c45f4ce58ace176c4ff4acf80222b3a1fcc3f903521432671c3f90a153386196815702e12b2e2b0851d15950d9632d8ca286bf0d7c1b2896699bf138452186090865337617e818d05f1336e0c8844899b3062c2244cd7807a00fc17e42c184a2044c1604cc38b763094661402784a2009c12b4051857e01440fd82588f371e6c2fc4cd58b86294a65dc2290aa232ec17c49c58b7612dc2fc89c50cd1334e31985e30cf131360d084b918991fd632c85bb0fe933462dd8c308dc719945cb82cd0dc5154e2e98552999f0ad44424cc9880618e42708cc90bb608344d34ccd856a222a665c5bb0ca2330a664c5db0c6a2e4c3cf8cc78fb229e2662c97b1589330e2dd8c8c978b18dc5e286ac991b14746464c4d989a1422660c5cd0a7132fe19982e0997b0b341774b938a3a15742a24ac78c3219de30d889e8a1f165c02f825889db06a418b81c1050e25ca025c1a7009510ee2a883a90ab10ebe3e687510f8a26dc2ae85db14b613ec33b429f845a0bf2012c143004a051a029c38b14422dac21f8555172600f41f6829f09da143c1de8079076a0ebc029837e862b119c2bd8ac682b713cc28a411384a2022c12a40a58b1a08a430d89a905f215441508b2500820bf40c680790c2a0c5408980a5057e2c141288257004e01741ac81050719029619b85e5077e16b419280a502b50eae02082fd08760eac384825504ae001c00882bf04110c5618a822905f216342a88cbb85fa06346434b5385262d4a65cc659196f12fc4e54cb5845216342a84cb3840607cc1ac855487570eac1c6466f92c625fc16b860b0cdd32c64e4850695cb1e7c3ec87a30eae18d421986090ced27fe1c1863508aa138457286070c1a27fa2abc58f0716155a025c04b08da0492657c299053a073a051c0a3094d32b60f082cb01560b6a32dc65b0b6e19aa655c4210c1a14c2056c52f015a10142104c038a3e300a652c0fb13d912ce2598ca496ab2d5429a4a23860a288a361c72112c61b0c16c4ca98ae2190a653c2bb0699) (ReplayFast.packedGroup 6 0x240a09bc86f10d2218c3288aae824f0cb45248263045a073c0fa827904fe013433385cf03ee1664314409584c609e4196827f045a013433385cf001e292404a83d9130e00542d587b717fe156409383ad0fc9049e196800f1492098c13c81f7160a08b42e7804d0cce02544c383d9002a1edc13f85ab17fe1564093866f026e0e9c43480bb10350e9e13c832d1492098c0fb804d0cde09fc25485b1074d19be131832d04fe08b40e781f503a22c14452865510b104de582832d1492098c13c81f704fe025411681cf0b9e013425485b103a204dc1d3c263045a073c0e8804d057219ba09bc86f10d2218c1b0869e824f049c2ce835f0719049e02d87e4812b0cb400780091492098c11681cf03ea2c1413c827f0f7e173c0fb801102e6038c4ea833900f20a6c5ff8559026e0bf40818127012a0e3209bc309026e167404ac3a7012927561168c6b02520be24dcc869125615e449749a78fae19e24c3c3d909b11aa6225843e8cab16c46a445998b160a6c2a845178a2e0132299c6351141145e0e885bb1a910f5e3e5860f0f2614ca109c26304f20cb413f8d210d19056e2298212809b29240268d2b04c60cb413c815b04f607d44558b0710ea07dc4a485b105720f5c279894c87af0cb413183d714920134695827902b609ec0e581d1160e07dc2e78d0f129e24c42d8829b032621d415c89490aa2162c48489f3155d0f5e1968263064a0c7c0c4800914920134695827902b62c1c13d81f503960744687894f0b9e24c42d881f707ae0f640b380150b5621d445582b9129213cc4a685170aa2156446283430b32162c03a80bb121201841c68839155e12143c781410c9b25d40738c9c8a2f15442ac858b12120e3418a835f107113ce2ba8b8717390f5e1968263064a0c7c0c4827902b609ec0fa81cb03a22c1c687800f001229240268d2b129e07dc4a485cf126216c400881730152038c1eb8493053616643db830906be0bf449d84f3024e145c3f2864d1212154431c894c8b3321d4455859912910f5e13d81d110ea22ac4a485b105360f5c49d835f0b33231455a8add0aa21c0c2c5896f155e24221ebc943057225242ba88f71246205420186351372113427089a7134627ec2ac4277892614520adc32d1492098c13c81f7009a343c695894f0b6209dc0ad8a4a87870f5c0b7415b854a25240ad88ec8427100c077843682b715d413181e118f2078437486eb12ea1b045ce8533129a18040e7820d045a1ee4462404d865a098c13c827f009a056c4a6859904c60cb413c827f054a2084196827904c60a040e8827f054a003c52481f7129207d445581ef10ea275446286330bb6343c4a788f7102a25ec4db8b9316fe19f4109866109b60c7c3db85af140e01ec049801507862d140d2893b128611f426885148b330a542f3415b865a09e4131828103de0134687894f04fe072c0ad858b0aa2155414a838b058601cc1edc08b0126098c196831f0b9e0024524827903ee00446908413077a0dfc1db8655092a1c220adc32d04f2098c14081ef04fe056c04982c305261a321bec975136e3274585867a82b70134196827904c60a040f7887503ea22ac0078009149207dc4a485cf1262242418a883906fa343c4a7827f0396056c1ed80150d1a0c942d78a070312174c690817306120d7c17e84f3127604ac201844f0a2a35043bb415b865a056c3464413852a17920adc04d065a09e4131828103de21d40fa88ab149207dc4a485cf1262242418a883904fe343c4a781cb05260b0c0398d2100e60d7c279838d0ab215542f28b110c9a261a026cd0f065a098c007827904fe0a040f7831f05260b0c049808b064a062450385cf001229240fb81f503960744008804d02e619d430a80a901c624bc4a388a910e615d41a1868502b616642f3894b0b5e147400a83db06b60df429a8491076a1e3c1c08cc482b7251c0ad859d120e2ffc2aa83610ba60e34081847f0886136c33e87df0fae1c1c3608b5482b7124465e815a809b0cb4131827904fe0a040f7831f05260b0c03d83250312052c15281f503a2173c52481f7037a12a426984d7002a01342d7435f86122a4a124cbf901661a2a026c5d30b3e1854497894711e620444548873128215d41a185e706be1ba437e871f0eb21eac124834b134231442fd850515b2030c059804d0d0e1aa21afc575136e128433e84e112722a0c4b286a30f260d7c392875118a217ec48384fb197a2b6405d883686bf204448f834b134213f441b8ad9197a02cc209890706be1072541c7230f5e2ed41a549d5950627545984c79848608340e74a7594ea31e26a0c4e11285343e5a48d0e8ea71a243a94d0f865a2924131827903ee343c0f78d3c9a1f0cb4524826304f207dc1408d2b16a62522525c875149628fa2e7c2630b9e343c0e781d1160a09e46a0861f0c320cb452481f71a8a2d244a38d3f1a9315d44e387210d8225fc5434d478e0e0b7a6a2c27904c6173c5828d410c3e18641968a4903ee25244a7857914f9343e2e78b0504f2350430c8627065a292413181f7041a072c116827b05020a942d88d451a1e251c68a88c29a1f343c45f857f1839343e2bc81e104861bac3608d0e9a8b229445488911a8715e460e4279865a09e43464d41865a292413181f70c3221cc69ec86f16a715c453e45cf865a173c3464a3f801e)))) (q (q (ReplayFast.packedGroup 6 0xfac48a8b5b0a32248413b85930b0a123c244882b0a72247447d890d06b62dfc61b87d68d1b064c32c87e5122a14644908a790cd616ec3464a798c6e19643e287d112ea26dc39487070f7219e41a288ad12da0a3415d8a788a33199c1f383eb0c7e1a0428c8911889629a23f2c6370cce13d40d38c950d0620ac3dd87b901ce083448887e51241244600d886707d20fac1f68a2f191223ec48e8ce5122212142204a79803e23743fd83dd068e1eec3dc809902f229560df89728fcb190c2ad85650fc905c603481708037006c4908b0f003618ac4904a4b9496244205ec0bd05bd292e1f483eb1695292636c87c101660b6251fc06901a605ca501c54f1239280636c874693f712a459b49f385722e2a4eac7d9150527062dd85ea935f170c618401b8036186c44e498d86c216ec20e875d8eba19a2492c9d9165e0d1200dc8db0572006c2b485db19a21a3630b89188037249448e85851232078415c88dd0ff60d14390872312c61bb416b82df15de14b416482cb13b2006c10fc68b0bba087a2c2c5850d19261e34c85bd0e99249615c8ac3123a1a342c28d151231236e30a8924910b2d8c3b247e5964a24723dfc4e1148629ac30382db083614d23d7c1570ffe0bc40534791842a0b92014c1fb00520a0a362c2cd11b51aa607382e48d3f017c500468d87d20fb42a74671858a236a337c6a9122109ce15781db04e5193e18382508bd70d144c08a52802b135c266801480eb185403a45998ae60fdc52a430d8bb616644518887056a0c322ccc5db19f6166418685178a2e22122ccc2b5199e145e672887c87b7251467c893c80eb186c03a8925129a084c455888f056a176c18683b18c2e2522186c5bf191a15743c842c383e6164c1604267991a1e4c3d7855d0b7e0ad44d74075960a088c2c6855100ea0c341838615111e22ac46282b5189207440e7826904ce179203ac6190c2a2c1444782b5044616342a88555001224c416183230c2e252447681e707b601d42f28c49077a23141bf82fd07622eac41c43b1844616342aa80590206274c1c6809307610f6e582888f056a088c592800f0786312446243c399ba33ac03c4323891e11f41c642c3960a223c15a82230b1a15544a182811a2e20e40d3861b0c2e22ac4a480bb18a50a062c68a1a84f30d144c08a1e84c7229442c85791151084e10981f6846b24ac05d883283ef0cb413c8263046a1efc51f804d149207dc68f82c303ea09ec140861b054a16c432c85eb05db29f44a542c38cce0b0c1ed8d2485870cb40e8827b0b320bb211ac2c3009a0cb40078a4904c609e40fb82350646145c503864f03de28fc14081550785193e19682791492098c0fb804d046a0cb4327465193de25b228bcb070c9d0c8e11a804d0cce0cb4524826304f207dc1918155147e0bb4328827a846b08e4196826304f2145c0fa827b039e0a4411a4517809a0cb4524826304f207dc337851705721fd4691466f809a0cb413c8a4904c607dc1edc2391a3e2ba41ed85bb12890b0e1968a4904c609e400a868d058609fc2d782930bce084e1618263065a0c940aa808b04250b0e524832d04f2098c1928155147e1a340fb804d0586193c045809510b207d468e465581aa0b82327c6670c9e19460e88d248c9f098c13d82ed854a34e2161c04d149216c4196827904c60c940aa8a3f03ee0b0c68f82ed0c360f6c2cccae90a2f25140f088a687b729e46a4894485db0b0c524832d04f2098c1928155147e01340fb8d1f057229f44a387f512950b96176860505c90b0e0938b0504f2098c19683db0a2e09ec0e7829105850f6e196808b00ea01cc1a1868c826f25a43608caa824f02540458b05065a2924131827903ee22940fa827b176234743464095811601341968a4904c609e40fb8095026e07440f08281117e16c41628126826f0254045832d1492098c13c81f7026e22fc16283a798560b5a09bc32d04c6292413c81f70b9e01340458095026e16c42ba86710c9e0a544c682df083622e214ac70312ca25bc3e58a86826f09e4131832d0a2e0a0204acb0501160cb4524826304f207dc026885b160a06f43de8094824f09ec0e782a5041a0d1438f872112ea25fc68982e6812b0b1432c863718de294c3e287d112ea26dc3948707193a0b9c33c8bcd068a25b416b8099051a0aec00f88b081172c141968a4904c609e40fb87bf045a0254093808b1a7a21cc5bb858b052a1554161838b07b5022e09b8127065a098c04a85cf0012292413c81f7045a2c14026859912562d244a38b770b160e9c14a84130aaa24f416183bd0716123c045809306fe0ec22ccc263045a145c0e74137865a098c524827903ee08b40e781f5160a04da093c32d04c608b40e781f5160a292413c81f7024e04de452851710b1049e093832d04c608b40e785cf149209e40fb81d1160a013409b85171256240c501883306be0e3449a85590c6a174c1ecc6591382271a1d3ccf718c620cc1af8934826f1ef409b4127865a098c11681cf0b9e292413c81f703ea01343338628812b098c1968b05009a173c524827903ee09fc04a8193024e0f641c683a70b3a0a6c5ff43a784c60cb413f85b1045a073c0e88b05074d0f661318279065a09fc116829b0ab10e9e1af8137074e352449543a7960a0cb4131822d039e074413f85b10cde04dc32a88330d8a) (q (ReplayFast.packedGroup 6 0x11cc31184c6893318ac319894b0c6e230c31a893904522ae416a89650e460d1415284990d2618a234fcb610f411a4e6598a8c8d0f07640f6458581762ab224ec05d0c56011c4398633129618d449c8637118611dc483822911e6247c16a86030c0a082427a83e9129e1274206846715aa29fc31484c109621bf438289650b1226dc4c487230f96154454f8a530ba60d6c2d88b29111a0ffc349877b068e19f40cb84ea893b18ac02e804710e618dc46183e9041218cc4a58635127211dc4838605125e11cc311849d05b202a405a84c790a6133c215835b0d0d1276315805d125e161446b8623128e0fa44a7820909ea23cc48f85ff0c0a1bf44b287150e461f2c18c8ab714a62cdc32d849d0b8a131a2c2c01b0c56017431189470412011c439863711860fa4319894b0c0a126416c898f015202d44468853160a133c19687af0eb61e840028069035e05ca24cc62b0c46253c4b287cb1a7e294a236c4db0cf90fa6315805d008e21cc31b88c30c66252c31a893908ee241c30186050c3e18744978585128d0826315805d008e21cc31b88c30c66252c31a893908ee241c08786031282069c1f4846d128e08244a7861f125e126405d82770ec61a8c3528785155a039c22184db18d10826315805d07d2251c40888f3123e17fc3028ba904120b5c05c80ab03b21a3c1b287d10e522fa22c2c4670b0a09da343c62b128e253c3008d3f0ae6284c52944778452163c4fb42098c0a313a02ec6370412017430a88c480bb18dc104805d0c6a22ec23b88b9017611f445e844b0d0d082602e844b0c6a18cc104893708ee11f4496893f01761a1c30a894c8d0f180c2ff8aea841301740238635041211f41918af110d5082600d805d021e0b5410483070b1a08a430b89a90aa2335c17c8cdd07561bca104c61500ba112c02386350c0617fc435886d10ea11dc43480bb15d5048611483070b1a0bca02ec6370c0a186402e88b90c2a231453f89650f96339c529405d8c3218cc02e892d051e18544a685bb0c0a294c4c58a7e80bb006c16a810f0c6a011c02e861904120aac30a86170d0e0c1c5788cb50b1a08a40528cd705f20bf465d82a1087a0f0c0d7811303a2023428a84a90d3e04842f089308243181405d81210c06119c688469f8bc22422046c08d0126095a343c6030c0221a4431887510de119c69887bd04ee0d8457142098c32185430b82090cdf0c1c1404209808e180c2ff886910da21d405d84b718261ef43ae405d803621ac1838af10b1a08a430b8acf00820e343848b7705f2337400382a100f2044c02e8209057e095a2f0c6050b471c0416b4585933a29fa179cc6105f904864ce82da808f18ac090891f11e6204402382f3125d11ee3118d3e808f011c31581210c460dae3468946824318640908617122e2024475892b05e7011c2ff860514fe259439187cb19010aae2c5847d0cde0aac32b82f314410aae2c586190c2e014a120c617127904863468047808e18d4319862b0c021814090894f1276253402582b905560dac16d82410e062424350896f0716185c2c589490aea2bbc5d7853486d702ec2c242ab929e07841d841218c2a0482147c6171289090630282db0dde2dd211ec617126904863158121046b187c497412586ea0d5a090c605185629fa074c61d128d012e4a7894308fa24ea023c62b008e118c02580e90241048e30a893082430f9c497404b808e118c31582d50bfe012c48f88f3102224bc5ea8b37097612b43118a1d128e120432d87211801012e08786171752181416b82d903c2012a023c1a7021e181434f81e10572011c1a6872112c60b6430b804a808f011c34f81e10c5624bc311894681d31a7c0f086171292187c495404b8c3208d2023c2b9034e02ec34f81d303be078430186db096a12ac4d087210e461c9439389690d8e1d443c38bd9153e048c0258121024a011c5ee836b048208f439686890d0e03a423d85e1051e168c15546dd8cea185434246db834e180c68887630e520d2a34fc1a705721a7a1dfc3bf031613c40c883208d3f181436d834c8d1b17fc3028c208cdf162c4fb45c3929624e44838a91128d161630c893087d31874311894f19ee24ba1f3c61f129d09de1b08a9e8037006c13b89210c6618dc48e83e7116d09de315801b84ee24842c2890d0036293448a401b84ee24841f4827712421614486801b105611a4320401b84ee24842c2890d003623ec2328640803709dc4908585121a006c248869f0b2a24641f58641116e1144525458584ee24842c28a7c8b83138462a427784ee236a2c2c5710c46246228cc0c11309144e34c8736891303bc28941eb80061b740f543ed8be60d1200dc01b10cd0fa61f483ed0ab6159450143eb8ae2307213bc27707d20fac30d86250c4e248448c890d0c56211c228866e87bb0ad44d74277913a196400d886704ee2eec5bf891d07ba22dc31b8c6f0d4e16ec106848912310f7600d886704520f9c1ee8b2484ef09dc44e43e78036219c114858d164909de34688b70cb2006c43383e70b7609dc48c8b370f8a26dc5bf891d045212262c48b2487cf196400d886707d20fb452987c5136e2dfc48e8229164a32241eec55b14fa248213bc4a9032623743fd83dd0b8209dc0cc81a909f212b44308c1117460d1213bc5c31102006c43385bb123207f42d8865907ce) (ReplayFast.packedGroup 6 0x1ca4351878705520fe404e81d103b6077c44681cf11ae081c0938852840f29c40608ad6824f121424189071282204448f88f308f224bc4a78c7b128e204c0818127098e18a44cc81b302d6055c0ac87a109b2013c1bc8030813b196425b866d0fa21c1c3e289b705ae0b7c04e82c901861a2c35684e51605073e32c84b70cda1f4438387290f8a1c54163834714ee26141a28121816613b200ac48510e6120c4838479125e2504225861d002a24844294015925e241c30e894706c221cc2bd8a1d11522504408891f0206057400a820704d6048446b8665058e29dc37e87050e06259438a89b713121a844b7872302ee29b418c86790cf6176455482d3121a14d2090c90710e618744a3857b1282204c08186290ce60dcc1df8265089216742d7838105720fdc09085d307321f6c39e8a82802b251c483892f1022247c4c5801511ae19941638a77135e1bf44468715122a0c644e787a0802b204c4cc81b3002a295c3d04015845a073c6358269063a00524c5c8131316266446b82c714ee26bc37e8965111a1c54391806914da0d1412d82a504f5262e0d9898a935f29dc4d0c9ef11f126661178a5d00f1262e027806509af05cc01884d706f508be117833905fd005600a816c92e31874490c8a90182251c50e8aab133a0b7a48ec13d123306cc349491586c215ec532826b037a057404a88d7058e29dc37e87050e06259438a89b7131225bc391831902ee29b433d8aa90a6a0aa4486c347093e026c2d381a9063523ee0f881ff0f4105f60be8c1e91bb041410480a691b70c0411481f1199114ce02385329183030462648b7868a0d1c27682d6913b026c276488181a6013c417c1b30281011e31580468fcb0c1411482f687a70f4c26c477b8c3a253a2c5c36f11e104060a181490202016403c4581855a0d12118c09b018d048615c85810d421d441218bbf024104c61c5858b090a195c30c8231088a002409883d08ebb04fc3a4c0d301921e8237ac30505f91bbe1108a2a86d70dac379437788be0dda346c9cd18d10a3e027828e8c0b1814226845f11fd1816493845511f9178602d828e89db066427645b580b601e2147c1b30291048615c8c50808f048402386371185011e30285e1008e0a3c242868d061e163430b86190cae185402986370c0222fc45c88c50b6a22ca346c63710b6185446286170d1a22fa302c6330c6e23022f0c6370c6a22ea147c637103d0486023828f024220dc3198635060a252c49c82291525009602a8025028a1b6c015824e82430c1c09085e109261814081868119ae1b7e1af8ab1044a0e3c24e8b1c8d0308a41af4605860e124c30b875d0b1a08a40528af10c3206d4020838d0e120be466e805f054201e451181490bca023401583bd877a0dfc57b45e1808e18043a485e10c32185430b882d107211dc41988270b6b16ec3f2436b86c2284a090c307008e0dac09084850206111428dca1b074f16342cb838e8243011c3a4836b0242011c18382810e910dae3ae858d045217843378d170aa90a3e14788730dde253c1b5828f10e61dec377894f008e20dc31a893908fe040c319894b1026204447982e30bfe181434082b9074e076c0ef81d3111a188c65e8443125e241c26d8a710b02214c0da8c2b05b202a405981410db21a2c02186f50dbe146c2548b370fa21ca437882a91781146e30281b518560b6405482b90bfe18a428d88d707de271c5688c170e3e16d412f871514d91dee14788730ef620bc4a7486792fe2cda417c9410d1a251c614897f10572cdc3fdc4b70c4624ba3bdc28f0dde21ca2a9c20d0702154a377c61d05aa28741d342ab866a23e4446428f8c2a18cc155894d10e21a3414743a9871e2ac2155c3a90c2a18d441586190556185c300877b0dde21a4431886f0f7a1f961b0857314261bca377c3a90c2a18d4415861705561dec34683a90c2a1fec3f284930c2e18d441582ab02061dec30c85ff0c0a24ac53883a7109e074437781b502860094064876d045a022c664477b90ea18643bd482b927621ac30b868d12690e9e30283a68bc318d441743a985aa286430a87fb0fca178430c875d090a040c32b844500820e3c1af82fb07520eb414e8233032200440048c3f00f1178630c86170a9a18d449d886b126624d449384b703c217822a6c48502060d7c32b854d08891f9602387e48ff7011c30a83090fcb20e440d868d0f6f185c419477b8c0218144988949121207841b0857b12e11d763198635126d1d2631988348e6f02cc36c472d88d21d22384c55907821542380c0d119dd0dce26684d711e10a562e888f0849715f42b8890280bb135402e418f852a0b5a070c37301c210aa084c0410889014e0298682800f0e2c5108555087e063c084824b000e0f42379c5ff0d9109de23382768ddf2c6c599885680372ff421f4015803600521e1c01b0785084e00d821283ef006c0fb41278036049a04ac01b0129022e00d808a8b93006c2e4404d803601322e7c01b0b9d004e00d80128db7006c50346a5803628d2349c01b140918a600d8a66898f006c505449d8036266224cc01b14590fa600d87b680f3006c03c41af803606ba1bbc6030bfe12dc4c642098316110a02ec0e106ee10aa023c2090c6e18ac02e88c3093a18d449c86331296011c4398477120e18141f4849914fe0b6449780a9016a))) (q (q (ReplayFast.packedGroup 6 0x2c0600a848308962c6432541cd85fe073418f4aeb85fe0c7c14b823295d30a843844ae38cb2138456cc1a1196d2b5e157834c95a30d1c0d08a4d10912b3e4d78874956b29344934ab38cf219f432c84e112752abe0698788833f067c6714aab868e2aa60ca819d0d292a1e36c80bc950705dc1a28a79810206aa533c6231279299653b87371309292e2708c5c946b0f845be4a2d8ba21b7205ec0bd05ad28ae30e884e9433084c2cf859d02e601a43d845838b06192a44ec90b11be1ff446682c70cca0d1c53b898506320d140ef889c9427187c24b4121868e29dc4c2834503be048200aca070029282e06182de8a3f0d84360896903c2147a366ca770d9a2612503c44b0c8917f634286748a3f14d42fe8aa90a3e14845c845fd86c21b044b48b43154d013e0cc8508802b00542fe8229009e30d408180fb026623ec511858f1407189c24b45fd802a112c30d89410bfa214c0d08a0313ba278c27084b9140b14243c089b71a6628f2501c0150c362734483894110e62044479891f0f2b1884312894f0f2a251a4fbc0cb01b21e822fec0150c3621cc2fe89cd8c4e24ba2fec2b90c42253c18184ad128218942fe8c6313b917f64a38575081a03544a083030896241c24b83f706c2040c09f80430c4234fc2fe47958cb2075229bc4e1172e2694537423d8f2a14da00ac0150452013c11e8479091624e41c68ced128e25041f385bb14a634ec3e2477795561a8c3c28abc847b0c141148a93009e24bc4a0804f1272100c27083050452112c3bb809b8ba61c22027c2291a2e16342aa40158896005404d848d009e08f445188a1113e20fc27081a1097214243c089b71a6623b211ec04f091a1254225823d126621b44808929109a100c060824103c20d84622423d891a1254225823d139a070c2708c631092273e0d08cb8931724ec4c58930939b112c246823d092a273449388fd109213840d084a0939b112c30a893b131708b442a485791fe08b442242b1926a08b4427423d90d621a441d822d89c20efa027c48d092a013c11688a310b2228444c889f18c622ac19a88770c2e0ac4452422d845a21b44c583350662221c10382ea845b215c32c89af0386318c1168883065a08f24d7c86b18c621a242bc857047a0cc4196893b121a223a42bc86b10c621a443a83350662215c175861716362e5c43787d70d82297a027c48d092a013c451886d0c2a262e4a1896b9252240430b893d1a362aca490c9ef14ed013e246804f1142227c63188ec8c53100c3eb87dd12d21d5c580404f891a013c43588690c2a318c43a404f809e08f61758629138e1c844b18a7703c208f248cc2c70cca24ec47b8815124624c43bdcb970fbe1ca4383871b068e0d144c28a770166030c27644ad825e2462027c309091a12b43bd890d0c2a138466b844b1262223c10989150b3a1ea44e3871f041629bc073822f123a04fc522804f00f1245606480d30f512436270882191f21c7c39089b712c629ac4c8477b8c2a24ea398c0c901a61df2256c48d092a19640e18c63045a220c109859f095a34ec38f459f8192034c3d844ad84261234631859d0f6201a41ffc6591a660d1c3eb819312fe31cc0b9422d91fa136468141c39002243c47188ff124e31ec11e409b802a112c4a08873127213840e1809b10a606842138cb90916253c483859f111a0cbc398409b927222a4479891f02ba09a4245838d045a235c33282c7172e1f7c3eb87290e0e1c6c4bf82ab02ee0c644a789850cbe294c04d84ad09761b4a116c0d7102223cc48f8331065a1674116894f111a1e8432c801911f21c844b1897f13220ffc6854269915224bc63182688387250400a893909c221cc22581c310a60684213848b0942241a398c8d70d1b2eb44df459f83421384157868c894326d46748726884f22a449783bf880623020e1c1c3027604ac1df41c3915221cc4a08015084e253c30f88a910e6250400a8939102223cc48f892f0806128446b8665058e2e5c3ef87d70e521c1c38d86fb05520d1c4c282d702ee070c0d480b31895128624b894110e624e4270892f084e253c3bd83931026128444683e915fe0dcc15c85cb04ca16bc1a285d317451286497893909c2112c25080e714de082c33944a1855e109c4a78939125e100c270881311e6247c29d844b123a2664032867302e605ac10584a906e6052c219859f09420e1c398861d0e56251c1b3896a8ef71ebc3bd888c8f5f204c10983e90f4206cc033815702d51dee22582af0ef6039c5378bd30edd1dee2018813089624744cc805b027e19cc1058433070208b43d787a08ce70abc41044279272318c4f1892f120e109c46b8629972e2f9c3ef44278cb2204c3118427128e18a444684d983b615ec26c422d845a02542ac888d0ba60abc492459d81f6295a26ccb9b0b8e183c0c740158896040c2428479090622a44a08873125e241c093801502760efc42984b912420b4c3bd43bf8192034c14f87a0824f049c42981a1018212e45d388d705a6253c197888d06f30abc5d042d381821964538861115a5049e0938269929e0cd4198888d11ae081e0ed89ae824f2044479891f096e196433687d10f9e1ca43c382a907f202740ed81df111a073c19688d6802b121445488731282120c4838479125e2044479891f089600544a784b70cb219b43e887cb0f9e) (ReplayFast.packedGroup 6 0x1b5c3c282dd02c6143430583c5135d08b618282fd044a00344c8815380f2054c05341c980ca0c142508a11091a121400a844b03921bec02a830d114e24b449b822d10a11bee3c4877d0f6208b43b8430d80ca0c1409f81c90942284424684850896335c17d86db061a1e243be87b10ee2169e27089a6861b0c343298258861b123424a84850896080c0fd830d05632294158892a8393019418284a11422123424280150896284c17586651542229c40688ef123624b449b8773058e100c29b84e1172e006444e87df0fae12d4255871b0df60c6418b85a70392027c4b34aa18942019450982eb060a28442468495090a112c55080550efa1ec438e8adb972e0e0c3ee875714952a86032891d860a247251dcce50e3928a61868934943308941274a13860a264451d8aa10676335c03c44a18942280e503894093e70d1c1a28081054e06aa256c0d3095912be4c884ae93c7007c06344ad8192005a250c4ad0942040c50389390c42189c4a78c63125d12f65098936894312b40328015097a12844f189bd93ba221e310888689430e3c501844b08f212844978853034212e43108449129e136c64944bd895a005425e89bd091627cc49b892d0c42215a509c6410abe189449a49f38896191a4dec4ad097a280a2b5c9b704162c0c48489f3127512f6032801508f2120c1c784a1163a112c25e892d153a23f225ec44b097a21440d084b913ae19642a5c621129912f622584bd0fba1e1c320856b137912f6225862116062a7448444a181aa1282257c1ad00f112b62568a07125e11e427980151296278c0cfcce5120d05360d084e1070619945cb82c713ae1f7c3ee87db097a12bc394871b0eae1e1c3a78349063210e4219819f029a027c30680f50d761afc39586b10bbe0a242a549ff936e2ee24feccfb114d27ee304867a93e70e0c64c499180b206cc09f491d923a04fa256c0150896264425680e7140e252c4ee875d89c229bc4d18cc68d871b0c1a244ad80ca264402f840d089629344ee84e1084e214c18282fd095a08843ae49cb8bb619f24c8c01500ca2644206849702060e3c2258a4d1152214c58e89a6935f19e466985df0349269e25c81a113ae18244604991881a125c08183050896264406480d305fa088432287a09323103424b838f0941227646a877300aa199409f819313ad1286081830519ae0bec17e84ad053a04fc02c8cdb00f10196250861b00c912862508941094221b42258015127e179e2b6864a894301942f389fd0bce019451485e7081a128443a8b01135d179e032861b0bcd1da61c181a109721da452545e780ca179c48889cc8bcf12842f38911110f318c4a745e789420194488891f11e620444a789dd0cb2241c0ea84dd8c4a251a250c62100cb281c00a80651146250449f886d0612121424a848d1266240449483830ade179c4a184a109ba235a3bdc5230bbe1bec4d344a1889621b4169884d09421dec44342d3898a0b4a3bdc44b03ee0cb4256850701ce03ec0958b13002e1d9c034897f13f605ca2f3c6151281137669a8b8a80cb281c00a80651152229c242849519f50196503801500ca1372283c2fd17320bea250c2af03b6128447c44dd8bce278c225877b0612121424684f310d224b4498890b0ffa237c47e84e1070615bc4e789ff1092177c2f1890d11061374254850711ae2e5c3ef87290e0e1c6c44e4507895a286226ec65909c22cdc4e584dd0f9e06640d4878713a20fc4283477b93c624bc483894b08f2339449c45e7881a1a142428acf0d0a1254242844b0bce215c3bd8c631211215e631894c8ef7112c242849519ca179e400890f11c623fc49d89370cb212dc2f38b368d0b112c48f88f31022252c439894f0cb2318c25b89dd166e241c2f3c7c50fa21f2c3e789b70e521a8c3c38cd318820fe404e86ad0d2a074c0ef86d90492101c56f44a18e3e1c8c10586ed16262b6c1214065940e00540328873090a12546944065940e0054032868513c61be42508485091a179c27944a18342278c225892f120e11e449c84e109411be6429848d10911a1622586f9090a125442b868509c2100c4608ce510a11a16342884a8df3112c359c8530d0b068425c80c1159219d64b18969169d0f36672885680cb281c00a8065079a278c33a8a1289e724e42468926879b0194503840d168612544ee891f11e6204413483cd11ae1994163877a879b27742708015092a049c139c821111909c60ed82af09c21be44b1827104e6264403183cd0c160b24165817318461a6425485df0d661d32093c4f31295019650380150896121423c8483120e24bc093806511ae12144f9894a80cb121423c892f1296204c40888f3123e040c52e8065111a0abc0ed8b11067223e449280790e3e1c842f1807b136e258c4c882df05920b2c53580c302771a2c27286ac80cb040c48e8483090a07dc3ad823305fa04ec03287ae8ceb123424289e3124e179e49685af99ca23f2279c6850eb60ae430e85e7128e13cc2d886750b5e0dca5a1c40d0c2a125a599caff00f12c9632c8bb894330cb450c4b1d89b6112258dc1ad02d52aae1548aaa80fb01f40d54a838cca0b1c1a382a915052c661988b1196222baa0e6c1cd15d52c4619881cc8b5f09942d74b0786720bdc14b831e8b6b00ec2da4065800a0e3c52e8aeb067201e40328cd902d5)) (q (ReplayFast.packedGroup 6 0x1de1818a4d1152204c439881111e6247c02d8129015214ec0d68853034201da122c44d084d06b605480d301921e840fb888d02d3076c4d082de82972fac221405b860614ec02d844d08c2247c479881110e6204c49c88a9020604b446b814b10a606840608077897200741bc888d00ee253c5308ac8803b068419d8339068e01e438f872100f626dc36a896302c60b6416f801d0c1629ac3e08cd309ca1a520a5c05b08c200541818873089a24e4081812d11ae22a40a58168825b1184454881111e6247c096416990e62044479891f0a762c644a78659096e19b43e289b719a6059444681f7065a2baa0b2c659096e19b43e8872903b62b5c0d4809c8297113423089390206117c48383031152204c40888f3123e019446b812d8cca04843ef8b9482430b1c39487070e360482093c4fd068d019619d833900f216d4417405b860614ec03284e10806016c073812d05e210d43b787670416268c39487070f021f644dd8c630c8a2e5c4a7891f11e6204443988a910a6235c155831f0642096c0a58127111a076c505827080b701942708303081a016c3228139884e214a02dc0650606103429d80150c8a247c479881110e609a4454813311ae016c6318b11129d04ce5cb87df0e521c1c1a382a918821b3202dc81306760ce403c81b30282016c0cf406580ca293449c406580ca0c0c095c6451151019603286450d6501de19781cc80cb005446e8103060614ec1d48065026604e40b2804300ae05a403b864510e61e8446b8207111a0c341068ab1074a06b44a38a1d0a3a158c0958b5c839f1d2c38c40778a7605a403b81030676055417f8cff064d06b629c85c909de2bb2095c707025505a600a853b0752059402b813911ba040c22285b502d20d620b2c139002a14ec1d488dd02060c0c0a081ad03661114020807902ca28340b4c22b195e0bfa0b2c445008201e40c980190c8a247c479881110e6059446b820701ca073c4468a1d129e0dd4660416586720bfc1068291052e05940b4888c82cb064c0ed82af15ae1c8c37682430ac605944a341cb8e522a120b4c069065a09ea0b2c375006205a40b284988273005429d83a911ba040c0e8813900ae0914558835903960c3617f81910885091602b8103002a11142da835904560bfc19c864510e62e3446b413983a214ec1d488dd020605040c981ad03660394222804100f2191443988d706720bfc106822b06b204e43c586f112c104e601783b707de2c24285413387022ac2095ca77025621742b188d280cb005429d83a900ca0eb4558412b8de21c1c53b824510b9019600a853b075223740818141032606b40d98445008201e4032835904560bfc19c864511ae03940e88cae80cb1114020807903260192072c921068d019622283a30702039401880690ab60194320887303b6223207ac5db12f626dc63340e583a2156c032c5db0c8221cc5c682b911ae0d3419c871f05fe25ec642405183de093c15e82bf00f10056250861b00ca0c142508051002a24fc0998a11090a24cc246892908061254480838311ce244c22582e3021e228c09580a9027212b40e485670bb61024161893d061a03d4072430d991e00ac016820d04b214e42a482a50b621e6a095c4a1091a01444948065002a24fc099848512661254480844b0256213406082c3048103d604b82fd041a15243ce87a30f3e2b944b487570fb213a41e38b130cf203d4330869a8587100c1b087970d950726201859302a624f43ce83610d3904ce2428933092a24041c1848d1252201447383050896039c07d813316261dac4d1874f0ea21f640a981c9054a159c2ed85430bf6181c29183fb07e6334c5a28bb88393274c12b8259002e08341018acb1279054e2c986cb127904ae028880700ca0c144c8812b05fa08940a9412b80ca0c145088051002e015448e40518942186c2508065060a0054028812b14221234242844b0392229c496893708061384460885101a603243b941c9891a1254242844b039208b41ae86fa845b034c0648a3a839302a424a84850c7e112c27988a111fe1cc442581a109722af433a8782814f12e40d08659139e2cdc56987c50f961f3c306897b136e1a8c3c38cd3084a14345c28397072a1752028c4a1091a121400a8051125a24dc30a885680a3029c250848d092a019402885af0896039c3ae4051826603fc07d803d092a1214182865303922a6c3be88ff060a0be4352820d00a20b0c11682588587080c514422d854a159c1fb85db0bf61eac4bd89b70a8a181c5bf41c9807a0bd412b829300f20afc51482c30d6e1df2053c4a1091a121403280150896072411680a7114e24b449b85a710a1029e116830505f60bf4006848d092a121422586fb014e053409f81930619053611282e3021e016403c83cd067623f448587fd11be21240a682ea814f112c2428495091a08b437d830505f6003442581a1014e04fc186c6930db601ec18640a7860a0bec17e8225001a016403c8189014d1bee4508899113e20fc2708768861b123424a8485060a112c18682590b260ac437d87718e7e16ba37dc495090a18fc22584f311fe212c1e2c4b90eed0c362468495090a18fc22581d1061a0d761e685ae861b112c279880111c623fc42589a7018212e41868425083e0d74308860905ba1f4c4d7430d8eb21d8c35189b70e0e) (ReplayFast.packedGroup 6 0x248c47b8815123224ec484898b05d61384201857b0a3e1d9c4868435111e039c026822f148a245403c81b3028508c663181c28023016c1848009040e1a0c2a64009840e016c00a8009159e005402d83091436005402d820700120c240088591046608c445388a50e7e2282119c92d125624c415c87f4846308ac0f08ccb0e7e215a115c94918c624d2008c05b0c2e166a004c309020601945588041071e0d7c17d8443053a06442da823300f2051c00880091879081e30a805b80b606b64a08b0f10d904ce181810300ca111414f8089819601de06c835880b7016c00a8089129601dc3138085811624e4270892f010a214c0d084b9089a2812045c3030206019414f89f6810b0c0c06a8887075101de02d808910e62044479891f115201dc042885307ce01c663887d10e521c1c0384085881a22a440888f3002a043c0ae808511ae19941638235129e022c49c8b970fbe1c1c38d82d7130a0c640e981df0461022e45481030886136c58187df0fae1c1c4bf82d7166e1fec50e408581ae252c00a859d0c3e253c042893909c2208444685cf065a1e840348d33133e0ffa042c65901ae16740818a7b010a241c44684d9176e251c3e8882a80ef022443988a900b6252c40888f3123e24bc03b894f18c612dc59b89390fa21f2c3e787290e0e1a8c3c382a9188232f4483845f07f20274356869503a6077c3e0824905b102164098213045e0cb404287a080ef022443988a900b6252c099885300ee02a406980c90f4205a4446808b173e235a0a5c9ef05bd04ce4978133197a0912099c92f12e2241a03bc089125e21cc454881111e6247c00a807711ae1994099812112721f7c081814a80ef022443988a900b6252c00a8077066224e427081ad0f5e09ca0d6c92f1272113427083311026271c38f820b14de039c4408998833f29344964089961e0224587805b10e20054322846b14f6218a096c6231269037603d83e8815f1874444408580d2220403c8155163501de1988a5d020601dc222822f008201e40d98141010a08240b5405b80b62504463886c80e32aac54382cb015d016e02d801500e204b406e887311ae067c06b8853040e1a3449c419f8c4e235c00a806512722e5c2068235033e253a06ec12d00e2016c00a81ad0152037406b82071032068431788cf174e2282103c10318ee0bea096c071040e02a406e80d7025a247c479881110e622a442981a1072e253c25f8c7114c21f443908707069a0aa462083a2825b01c4103805b0a7600540968103088a0bf466b82fb0a0e0e3c115833b00f216d40a38091085229041db420780e2016c00a81ad040e253c313825e839b0734429425f80ca24e4439819f04d1081e0d68071081a08d20d6c01500b60194096c8cb011318bc4354071835a01c4044892f11ae253c33284b719162cda044c10907dd01c60d68089052e235c49786210cca21cc40888f3123e02a4454898502420b1c1038ba7025a1acc37e87df033206a406980c90e2a19e466980710f4229b42ef86f7037a097a14bc1090c420aac44f41ad80b600540d68297129e0eb4409853b0206111417e82fb0a0e0e3c115833b00f216d40a3819303660abc4294297835a016c00a81290a76040c22282fd05f6141c1c7822b067616d40a38193052e0fbe4638868852f118414b88750cb212dc58489d6852f11842f341ad8112016c29d8015052e0fbc49c8621125e113427088731152109c0d6885287df005429d805b052e0f364ad8a68852f040c2228cd70a0e0bf417d838f00220024115833b00f216d43108c3e8113016c00a808900ca0a5c0328128875b04a414bc92f051f253c63189388113016c04480df0c42005442c856d052e0194450408980b60054044828f123e23cc4088873125e235c09983a980ca24e2147c109119621a2044c2d500b600540328089051e24bc122c93909c20912147c62f1569022600a805b00ca0224497812992b61912044c01500b6019408488731026214c49c833114ba1384226808901ce29bc1058673111a0fa414787ae811305140a18b07011201e2084c46114d10196081814502860224349405b80b600540848873125e019446b8665075204a406b8853137e1c7c4db8b970cf62c2449c43a98606235c4978015046a253c1d48939033e2e5a1d4c665060622a408184430c46136c50e867b0fa629da032c05b021224bc18188a910e62044479891f00ca02a406b885303420e5c4a7865918e21f143e889b70e521c1c6698c41069a0e8e16f82d9056e327a1cbc8a9015226d43908963072b0b7c1bcc61d1439019602d8109125e0c0c439801500ca040c49c837909c2253c32c8bb9033f1f5c360897f166e12a4215835b0c46251c50e851d0ac614d2032c05b021224bc00a806512720de44a7892f060622a42708873164a1f5c360897f166e12a4215835b033e14742b18a08833f24bc4a38371033d0de6084805b04690196439853b0c3e188c4a789470cb214742b18b9b111a0194186c85305ff0684157c98318e10aae05488cb10ba21a45d380d7034220ea14bc4570c9509c631788a0839b31c44ff87c48213016c465886916de188c4374065865a0ea40e6810900c909a62708b2480ef0ea42228b190082019202dc05b02520c0c00a8a4d123e23cc4088873115201dc46b86650266048449c87df0295))))) (q (q (q (ReplayFast.packedGroup 6 0x32c425b854a804b24e449b855f0049016e06580fb0289009630286411271007600a8009003a19bc182861705c600944738805114624f449f80731266016c021805f120201d430c892880eb0e0c2b0810f0806113c1b08639073a07640f487390e76082c4b48b13086610840c0809914e9016e00a8009003a19bc0128619060a24a403a805b120101d6337807312660c1449f844f1436054c0e487a501521ca403d407395620334039805f071d009600e8009002a00944538619113e0244021805500b2017c1c788991562117c03a86fa812300940048305003a0054039805b13f9009600e8619002a0074004809100be0e3c5588059004a0c1466b86170c0a0ac405380e701fe01e467582eb01ca0d7429b892c814f017c3028059060a0bf434982fb044a050c03c80a906761854175898b0cca029c64b814d125902460128009003a00540488619060a185c0398391024a1812048c01d0c3200940048305003a005430b807307220244092ca2f0b2e2b84288802d07a10246004801d002a185c012807305620244072c84b124e23fc0d083c4814f212c40088e3126e249c05388fe812313841ae892d077e2142039c3050c2e040c5588147074e0e3c349844300e6023c04884f104b22bdc1dd802f06fd009600e8009002a08d4012804300aa016402f86190c0a01d600a8009046a0c1400e8cd70c2e01d407380ff00f233ac1758a1b07b6156c09c8937124e23fc1b083f7172a2de41d04075860a284403a80d78d26050a03ac0c90e6208b43b94025802a002411a801d004a1864182805b0c09009600e8619002a0024182801d004a016e2cb8a1a804b0054004801d060a335c11a802501fe039c1188617024a01e40d9814901a6035c02d8773125a2a6c63180750681016e27080a9060a08b4072822100a21dbc4d1805b0e0e1f641ed81e7053504961128ceb05d6049409cc4e1172e14dc3ee892d0eae0392092c9371452014415e8b4d0ef90396537829c81af03fc18289370e6208840288a28804b0c141188391028a284406987310ee60d5c570822c803b00241828015003a201c4a080d704520094072864305fa03ec14b8571127903961148807060a015402c82fd01f603fc00b807915d22a6a03dc30500f5035e00e89411146002400a893f14d2035c066839112ba017c1af89e912790336182810300ca284406680db002d035e4ad80d7046a213206bc807060a24a44ad8b3f0182040c02f814703262a8c36d83470e42258c16f864303a2156c12c407b950a052200ec07b00120c1400a801d1026253c32c80e50452009437a893901fe318c521892f0fae25fc5298b3718e212a442980d708561c2409283c1071a0e9412b8743029104966768d3e81cb253c32c894b01ca0e4449c84e1039a253c631892f0cb20c1409c80fb02ce1154483805f06be049469f838514a5059e4a7813901ce318c49780d709c20c140b3814900be241c1c18439134a34ca0b3c94f027203fc631892f10260c140d9807919d6235c5cb87d712fe11ec529413998c604e449740e59296196411a8853191631c200ec009060a005400e8cd7004a0394317827281cb0f3418280d7027203fc534845712ba228402f858f0bc2288c0a4807903a2064c67580e5119d007603d801d0722002400a8a6908ae256c4ae893700be0d7c4f489348273035c182814313221a4a00ec009060a00540818065156208d466b8a1101520e3c02f8147032604e40cf8a6908c2227c3fe88df1216212449884bf174e233400e8aa2827327b406d835880f70024182801500f6335c01281670c3e091413484e102710a6e53582dc852f08a42c48cb3144509ce1148305109622840d08a690c8625742ad805f1446095c0e882a501ca1bfc46780a90786023c0a44269802a00241828cd7004a0f320b3c015001201ec1828cd7004a08a43848cdd05f20a8403c834100b206cc19881490536179436e85ad02ce0c92012c229060a040c5588ab90fca2844012835880f7002400a861f0c3a09a4454837510a60a5c49780c1097206844a589470a3a0c1466b810300ca2ac422182fb05fa0e041c784db032213c44d3820d044a017c03c83bb028e01ec048808f04e609641db802b06fd0dd630f892f0c3a251c4a58305046a1cfc49c42698c3a187c1348a4d125508d61828065019208d21afc3710b2a0eca092c813128e16541d986ef02490aae4a2859507661bbc1ba8772853b10e41c188fc852f0914270862f027324bc226813884e72044479855b0a8e1e943ce897b0f3e176c39489690f561f6433c867d0692182433084fb055a108c0d283c914b509a64f4819e84bf0ad41a4424980be0c142ca86ef076a0ecc1ba8a0d01f6051c0488692848b2ad449c4235860a040c0328ab11422034c1ac423181f603240a2422f8212249a103c907125e2b6c46b405b8a2e222a004c05b0c360024103805b061200541178b81046108ce53b86fd12ca1c543918a8284631864494886d0c2e24f4480857b06c23462117c009040e250c451886d0cb2016c49f8617198624f2004c05b0c36016c30c800880230d1c38f8721136e258c53582d68013081c0088acf002a016c1848009040e08bc4988b810cb2185c49588fd0572320a117c011002a016c1848009040e2e0411788ab18c62282117c6050612185c1158231102e) (q (ReplayFast.packedGroup 6 0x2bca039c38118ad00760538073003a091449784b9034208b44a78621031724bc45481858182059e328834680e700740ae816700e624c4568898118e1059e0c5807388c22f7a00ec01d10a60424424401d803a01cc0a68927147224ba0a6c109051d007600e80a6825306a4159834a803b00741228045021e04a44978073129e196425b8625128e059c58184db029a12dc32c881111e6247c59b81d50f8a015c483414d89ca136c4a3892f102223cc4a582150ac614740a6870f087e1d3c1c0854682cf253c3eb897f1a7e19a20a6c51d0ac608542168a8f0f220b4407380f708821aec1c08c330a8e25f403b402f87a200bc1d9407783c601da094c01d021218940b34057936e25d402b40cd81ce110a039c6210039015e1c5844701ce09a200ec073003a09140048311008a015c48f88f3102224bc49c88a9089a318c4a781290a7618744a38a1d029a0e4c0c286e90dfa1c7c3c0878f15ba02a406180cd0e221c342e087570fb203cc5258575039903361628c9d01ce03cc0a180cd03260adc1a54185889a13844ba820b136e1ee452582490cf9053649c844d09c22044479891f071a241c2bd851f0e161f5c3dc86cf0cf904a64978939089a053202bc129003b029c00e824500ae24bc0c288a880af007412280570212059a02bc8cb0c8a1184235889f126224b447e86590716161c3fb401d80e609140048311008a007414e8813125e22a404a845f066a241c30e8947143a015c2b18b310a3a1c2c4b186c115ba106429a429d88c2062e30e81679372190a00ec245003a0cd43228095915222341628152803b09140048311008a18743228813125e22a44a38a1d058a054c446801d0726059c02bc94b07162e3446b819f012a1e840698057087e17840a4818b0931059e10a856316621474385870f0e1a1b043a787d9173a14d42a38545139616841b38350803b24bc0048167003909ce1c5826901ce2882134c2e505d208343058b3d0cf105c606981708493083454b4245801209120cfc0c9033d09164618109117108fe4628ae3117508d622586f910aa212c06b8844845f03044b6422d93062cda107cb150cf1049601a803705c901162258045091a122c092886d1282160c48041f18c4e228a092c045091a112c004812503e2081e534887283e3189c246844b03e2081c53488a8840f081c246891101ca253a103c479091a244449c41f19222230a092c61f008b01144368125092a18544a1896b0387186c4514125940601160228495090a112c092886910d6218c06b8a24824b01140048495090a112c0f886150c36070c1038125113d081e103889901ae22aa103c40309c20b1463181ff11ee248c4848617045615ec28f870b0ece1bac3eb87b909c6290c15c8c5f15de08440248c58838722840e1893a83ff00d42e08a8883e3121445c88bb0c2a318c46241c98c362242053c869149a21ca022c073008a244449789bd125e2044479891f014d067e07e8a56808b01140cf848303920f3449741c9872614ec2258009021223cc40889dd1152230c2708c63129e18744a38a1d03921c2c38787110e1a17044b186c10d421d5c3c387d901e6292c33e83810ba6153c2ad81cd89c219f43df85d90a1206a451a41c989c20e4c29d844b0f761ee4078820d041e10ec2e9867d0fbe1f74383875715ba292c0618513070d067e2258139092e01142258009021222a44618167030b253c0c0c659096e2cea0b3c9070012230c454881111e6247c216853b0c3a251c2bd83610a3e1c84385873b0f061f5c3dd87b901ce0834108816703020e042ac84490ba611b20c0c39d073208fc281834a82cf0fe46028039073a0e6411f83f10696316427f867a82a72cbc47c4133830a0d0a022c44b001204cc1c98045029b04e409d81091152252c598870d198d04ee32288c28267112c09981398c8a24ba099c0090896007430e81090d0a22a200ec645143a252c00e8906824b24c4072c23b0fbe34ca06bc4e1096e18a469940cd85ce0ba4078895e818f01a426b40a78f2a241a042ca5704261e8203bc3690a6901d6034817302d600c425183d280e721a40848872808b0114241822f13b90116483810911f900964618a4d117100762b7864b123e23cc408892f128e230c1b0851d0a6a1e3c3cc897512f626dc3788a8f0c762a0416782d114d6178c02280490275005600f81bf018d002600e861b003a00241828015004a00ec02c862700e604cc11486a519ba2ba403c40738012009402c801d060a005403980cb01f6035a039c0150012009402f838f156200743128073128224fc49e895b1a1901ce02f805900aa00ec182860500e601d44a582070f4208841e140758c0a29a2039c05f0c0a12f449c4025803a0024182801500b6189c01280730b1e26a451181f103fe0d62039c30500b60a5c099862700e62504499893d12b62bea039c133071a26a42ad8627010a18143204025804a00540048305003a016c66b80730722092403a8941127e15944ad864080eb0e44182805b00ea01ec03b894b15f60aaa03dc457089a24ba03bc07700f60246534892e80f70c1439f40778c8e251a03ac93912b612f2039c305020601945588a1100ed00961c78015156200944a0893f1202256c54e4025802a0024182838f15620074302862507b600942708771125a2414201836107ee) (ReplayFast.packedGroup 6 0x83a10dc34518820acc1538b6701ed083e106881111e6247c602806d040608641fc85c2814f02cc053420380da03dc10b8b6683e706a41a580830a1904be0618c188007199c001812f13be227a097c0030212037a062c6211141024611d8091083e182403886790d7e0a3435840918476026407b86bb0d7e1ae435880c5051a008410740038896000c048406f8166302a036c6990d221a2c35f80f700de01b46028bc50cc22e3a001c20304560b1416a844b0032002400184970242042448f88f313ba04f402280f110a618744a3818b11ae19945cb812f0fbe07a4394871b068a13b41a3418b866a017c333804d00261e840fd8069152a0dcc0b8815901a6162c018412f94ee1f4c5cb400384560064087842d090604244798811025e18744a381d903d2062c00186710e1625d44b1871f12da31040598b648007241c4a38361102223cc48f844b0472043c001896d0dfa1c144b289b713121c8c5538421068e13e44fd4003858a02cc00186990d221b9435f80f700de13946208199043a00dc391851d08222e3c330874a8317251c0f481d9120e0d8440888f3123e112c3dd870b12ea1c344b4871f0fb21f546208345068e02cc0d4868f0d2a0a2c33e81f30cf104f60d0818a825f120c084842d0456080c22580190012043c124812f027a0914338413d920e251c1b08811123e112c08788ad0e0a25944c4872318820d141a382890352086a097c813058a199c61c87bb10a61c2c19a896305b629dc05488d7009a004c3d0805503f601a40638031025e04f4257837b057a2b02124c811123e173412482450ce222b4382896513121c8c4df8c41068a0d1c429828903520cd434a85fd0d7a12a401c80f684931eec122c70b12c622b211dc3e507c619f2101c44b012208ac00c823b058a112c10184970242042448f88f313ba138402280f301e2075c4ba820b136e091c3388a4b0cfa163c12241d78dfa1c7c4b688ad068a030c0eb82b3054e25ca123c4e112ea082c4db801d0ce2292c33e82458a82252a10dc6b10d7e03dc03880b30841080e216844b0472043c084891f11e620444a882b50e3e1c84393897912ea26dc4b18787193a25b445680c30166075c00186910dca1afc07b806f00da139410e8bdb18b507ce27c8b14812f204437e896512ea1c8c64e867118820d14106821b054a0acc34a82530d7a080c0f980f7012e1e8211dc109111908ae30a82448423079c2df82b50b32297a103c4f918b219ea0d6c2b91381006600c8009035a070c16a886d0572185c69641ad803206b20ffc71f136e2c0c53484db00ae2cfa0eac1bf01e2278a072c37d0f8a19b2066c8f70cb22f2200cc0190c32006406680e4839325d44db82e916162c0a072c0e50267189c45440e58c4e188c1318642819b006400481c9019a0394439886b08ae081a072c13303aa253c072893883ab0754317893a83ab07fc11d87d10c8a13dc59b41c98012006406681c910b621cc43a86590c4621bc5b786450c8621c4235855b10c60e2c3fb41c98266188c0e481ff04760f8c26f84e50fa22cdc27b84bb0c8a23cc40889470d5634520e4c94f1a862522099c8c30c46309c45f40cd8c3e006204ec70b019a1eea022c5c10f7500762268975041626dc099401980120064434801d021e027443a8a27096e196442d866d0f8a1f443e58975136e1ca438386a3193a19c45818679068e3104456828d035213f40df8044834b304462c86788303238464e40718806101c07b40458fce219434a86bd007222c407b80c3164d00e60598b72806f275c28486091391006600e8019034200dc30a8039055e24c201cc1a1030a12e411688ec806f006400e8009116a22bc3f88615118a01c40e4401980320074022809d006e24c432c8039160634cc33c8677124e136c49886591216237c3fe8ac3047624b43a087d114a62cdc2d084f7097613e465183470d4e1ccc38f82110712015c0d288fd0bd20e7a01cc7df047619da01bc09d0032007401c80368263186c45040398072139426f83e3057223b432c84b70c2e186c3f68895114a15d42dd89c50cd217743e68751170500e627081811276060427084e507c6002415c81d50d0623dc40a894d0c2e25240988039121100de04e8019006e007210ac6650d8a26ac33d41ff84761f7c581403780121a0c01b861b1156196425b8b030fae25fc30b86690b76229201bc2b9006e185c68a822a82d7215c49b4037858a05ac30b81ff02620ae468d80371a360ae44e3871f0e421c944db875116062f8447b89491212117c28f41ff929a251432c8c2083c719941628153138e2e345b485d70e3e074c0ef89750e2a2f240928a6306320c5c04f89948073117c01c41d585722cc42ed85690e1a27520e6c45f113105ae2ed84a50cf904ce3dc8a4b0aa619f2009c3310192055c3ff832504ca0984099816b02da01ac266801282cb0f841f2890f1496269433e412183fe200204ec615003901260ab8cfd002500de01a8033006e091a00cc01d001222e44208045039a136c00484e111762cac27286150392231425b8659116a22bc3f8866d0fa21ca409082a905d6059443c82130f1a00646238659096e19b43e8872905521c1c34a8a49013900e62ba851f06c20fdc39d87ad074217ec1cc80490bba176c01c41cd8012185446284b71606219c3eb40a7880e))) (q (ReplayFast.packedGroup 6 0x20444a7865915b231c426f84e50f8a1f443e789b70e521e1c0368678818f0094087814d089a118422f894f10a624e448384b700be0594446818b058a04f42d18b37018e07440dd87d082cb2cdc3e287d1136e1ca458184fd04bd05360a68025021e10b4084894f10a612dc0b2818b058a04f459b85a3018e1f440e880550377034c0e5807482cb043c09c81648317279c429818b115106660fc82e0831707e432a41719032214a0b2c165149a214a0b2c17102ca03541708171040210b408781091022253c44688fb128e12dc0cf85c7143e09e446b8c6f0f8a1f2c15982cd033232544db86a3012105c652688a882cb29344f3415998c604a209cc12918c604e209ec1290cb212dc526866d11ae073c3e24139858a04a425b8a4d0b4622340f3820e825304244a740c7833e084c52687a080071854001408f858a10b4187810f067a0bac332808e80f70b14090807a811f073c37e871f130a0d1c1a280a903260a940a481430076093407381010f761c2c38687170fb20c5c33c825b054501ee03d84e1080601145cb81650dc603c43ef83550e521c1c38d89850186031a03dc665058a048448788e3039e1bf438f8781130a29dc1a38c41068a030c05981a909da1c6438b870d0fae32741018670806f13844ba820b136e19c4525867d041a174c2a08c89120a08444a2400b8e0a25944c4872300de086a001c667006e277c00c8037125e04e423588fd00be01ec11588df0ffa000c087889f011e212400583310251023e087815d034226fc353871f0e4208344ba8963193a22b44b68c1d01ce02640e8801f037e02a42ad81410d16094c35d808f01ee05d40dd400b806e24bc44f8019027211ac47e805f00f608ac0878849001604a646681cf0dfa1c7c60e8a77068e0d142ad81d109fa0a946508214801700dc497889f027211ac47e895b0456242c46f87fd000600640cf813d01ce1eec385870f12ea1c344b1871f0fb2002c4418129115a31041a3834503ca079c137826d09fa140428282a70cf61ad462c872f06da0f3a005c05f0cce01343d8859f03f601a40188a9506de002c0ac84cd02e104f64978a2116e224b209cc139006f188401b407f8aae2dfc4a5403781fa00dc1158019021e01fc2268461123e23cc408813d01e6081c198888d11ae073c04b407f80fe0cd453480f3827a214a03fc07f097229a448f88f310222234429833111ae199404b89b71486073a03fc2c5014e062c02280f3021201fc446418b8c8a04f4446820f10a6079c19888ad11ae073c37e4037806e03f608488a881230b9c04882e8806f08ac001801900120b14084891f11e6204409e8853006e24e4270844d0806011407880f301ce01fc446861d128e020c0c586fd0e3e1d643c081d7095212d425580fd037a235a0ebc41f083a142405483610326241c02f81408317006430e894708061134270881111e608ac0048975136e19c433d867d172e1984331828d11ae27d40c580fd120e12a41b08cb080ff1134270881111e6247c0eb8975041626dc1238671149619f42a0894b0b12163c4a38211120d00de084822b027a00642168037040e223403f84170a02059a103c45f120e214c40888f3123e0b1400c8009021e18740c5894711ae073c37e871f115a25b40978345068e31040ec80b30d1606a427e86ad051208520e7c665058a25d438a89b7193a0c645e3867b013e127c4c9407f902223cc48f807f012f1bf438f896d188202cc0eb407f88be2044479891f021e25d44db8c9d00fe251c0f388ad0e0a25944c48723068a0d1c620821b05660a9c27e80b3080e19ec211836718b101fe4ba8671041a32744db890700be2044479891f021e14a42ca85c3012e0864456896d03ca02cc34586bb01ee13944e54037821208ac09e8853102223cc48f82c500060064004810f040e223430e8947006e12a425a84ab00fe1bf438f812f01fa235c4c28411016606f63328c03039e031a07ec61d0cce062c02680130f4201540fd80d300d200c4516837a80ff199c0048975193a039c1be866511ae0134009807e8107030c1b48a33025d01fe3d0820902e100e6304837c806f251c446842d027a214c40888f3123e0b1412480370dfa1c7c39c87590f0200e4027807f0e16020c38b818b018e235a03fcc9d00fe19c2027c4e5009d031e33288b681071c343ec870b0e2e00e416289470492223409e8853102223cc48f8667120e0d8455383f9083a02a430484050cf619e426d844301fa01b40c980830f4206f4026868b11ae2f1418b82870689020e02a81fb018d01b61a5850d05160f7a01bc2c5128e0924446842d027a214c4ba89b7193a19c4036878b0f061e14394870712d21cf401c807f09ca06645e3803711ae0d840c5890680ff2044479891f021e03dc35d86bf0d7a1a2c39a8217037e086434a8a77071206a403f88d70696062c041890706c20e6a036c9750ce232744db82c5128e0924087824500d909260618369025e26742124245858a029a036cc0501ce10b440888f3123e01b4101821907f2252c5108906840f10b440888f3123e18744a381e7115a1bf4382896512ea26dc4c48723193a0d141a38c4104360acc15380b3080e00e41e38206841f2044479891f058a029c107871f1882075a107c2c5014e204448f8975136e3274338821b0e421c9c33a87870186) (q (ReplayFast.packedGroup 6 0x5400b8941128624a432c880511ce244c11c810f004200c400e893f0b1a185c49e87f7006e0e3401c86fd0e3e22b41a281d1054a143a01cc975136e19c433c820d013500de1628659100a239c489842d06fa303437e87590f8a00941b088ad131e04bc529865b00de19743434031858a196440288e7122608e42018405080e24cc30b837d127a1bf43e28a1f0cb604bc456868714a5008632c880511ce244c11c810f090a345c4998403003a24fc2c687f6803b19641628a710ef6008437e871f0f8a22b44b6801d14a62cdc00f80b3096213040f68525037e184c389867080430b144ba89b7132e19c429f8678802f250c494864508962cfc4ad805f0042228c1858031109a13141168b3703261f440a48729019603641a28c1d002e0a942ad89d28063196406a8149028a064c0738347183a1c7c0ff8975136e24fc29e82e480432cfc2258659004a26dc58184db00ae24fc0108c1c804b1bf43e2896d082e2cda010c975136e14f4338401d868e27cc0bc8bcd13563272005c345068e160404081950015005630a8014802319945ca8b8b0fbe0aec15687290e0e1c6c1a382d902ee004200ac0031282002445e861d07d624f2008c0c10355000e00186270006186401880030012005401b840d021e007400888f31022253c49c82ff1a661f7c3838713004a22b2008c64508ae24ec008812c803b230c4ab813a802b00c400a88ab004222a200ac003001200c400a8039058a00744a781c9102223cc48f871f0f8a0d1462083470c4606a464a89470ce20a24680401d8c8a011432c801c808b188c1f589488073231446180390c4622fc008c06d0c86294c59b852b0a0213dc00840398c46211c45f401588f2005401bc2711151005623c844b081a043c09d82c502421914479894f09e60bfc69980450fbe03c43838713115a0b6400a86708063187c00140258ce232744b680990029002e3568695181202f2001c00b000600944978ac70016002445c80031262237c3fe810f058a0bfc01889271a661f7c383871312da0b5c17381d5193900c6004800b11720b140018931004a24bc48588df0ffa121430b892b00621c7c3e28345068e31040d48c9515fa3402018c9310cb20df2012c93100431964534801d80da19b427b850117762c0a005c019004a000c09f80250006043c027800b004218144748c630039008600c84850c2e23b432c84b7166e1f143e58975136e1a8c581867909b6174c01880210c360732018c58d0c36349a010c61b088610fc44c88a501ce0e3c1b08551083a083430882ee803b0bfc010400b800600c4012804f0032043c03a800b0c0a01ec063898b071a0bac196801c8017013c1628009021e10b424280370016196425b8b37014e1f143e887cf12ea26dc06680390e521e1c3388c9d17ee2f2c5798c4103e601fa005c48500320c3c30b804f006e10b403a8009021e242442a894906c2002c196808f1435013e00488c518c622ec2428108804b00c4001800900c60094230894f115212dc0b2888d06660c32012c0630252009417f8c63009d018e08782d502b2018c23088c3129e12dc079807502ca04f4196888c80c70b5452688c3027203cc03a832d027900c60318003006200de22f8019006e12dc59b806d8f8a1f444db8729024e2c0a01bc13f121100c6031803111da196425b8037034231c43e287d10f9e26dc39487870cf20d242f8850c806f00640018063006223b425b8659001200dc187806d0262138420180d71a66275c3eb81930c3625a444c8adf00be1052036c031001200640018063006e10b4476806d009f043c010c4b7166e1f3c3c3804f0f961a8c5fc86590f8a26dc33c823b0fa21ca44ba8125068a07cc14580910d5a18446198adf00421072018c00300c6002400c803700da043c03a80310cb212dc07280c680eb06840c240318006248c40a88f700c6002400c803700da0c3c0878855006201ec49d82eb008a039c03a888f012e25d410589b70ce2292c559820d0702174c2a08c8902d501d640b804d122a05140a18055095e1ea41308157064900c600180630012006401b806d027e0c3c30b8949085a215440b8923102a23dc162810f12120d84005803105d6073c37e871f0eb222b409782d918820d1c03781d90152064c0d4868b02020a143564031902e067c02689150f52015403481fb00ea060c01881b300f20dec15e83d51531002e491881511ee223c04b81e712ea22b40058c9c80db00240368109118904fe3418a2e8213006425b8b370f8a26dc603830f0a3610fa01bc44b090a00dc0d0823f030a23b46318130806f1254242844b0c7e043c11a806d006e031c09880d70c362262063c4b7058a318c09080a7121e238c59b87c50fa21f3c4ba89b70e521c1c3c38c9d0ce207cc620896d00ff030c10140379a2e1254242844b061e043c40b893b121223b403d8045003a0bac073804d122a01fc01b813f095e0af467282590b1a05aa01bc91500aa00da03fc04d03f600de52b87a8803b223c49d84e11246205447b8097006e15ac2c9801d02d501b64628c631175018e001801900120094063815d097206840c2806d089a118422f8939129e03cc4f389070cb2017c0b28c71111a1f143e881f9136e1ca436b82e10cf20d2405489f70ba60a940b189d300fe018c2c7823680db068425c810911e6) (ReplayFast.packedGroup 6 0x56632c87c50fa226dc394867916060d141a385dd029b05ec53c413f8cb203042628a71133608b4530861105920b2c3e887cb033a065439087070d460d1416f8423055a008c45840dd81ba04fa0a2c5bb142d04f60ab804902d9037615c8659068a1c7c39089b712c625fc33c8b0319aa266c5fd8a530cda326c2ee85bb0962185c404884f11d622243a68747027a299417580dd117e25b439b88ac81bb0064249830919ae037447588090cb21ad45a28bcd126a026c0548064827f0ae41a2872112fe294c2dd87b6827b186c452413b92c625fc16b8c9b17c904e61a788eb0aea33ca098c88514fd04be5fd84b1055a065c43082bb0d5a27ac15a86ab0e561f143e885230b521c1c12e82c914fd04b600e8b7f0fbe1f5c383897f12da1044336412b8cb22fec1a28581068e19b464d82bb032e234204dc34d0dfe1c840ef809a82532f2c4e18be08093132c2688048824f119c56a84c1017630dc1b1897f1936026a04bc19b012d043605d8617021a2522008c2c7002104862688172821b078461582de82130ae45c440bf8ae602a4058c5bb06c219ac3e586a30f2632aa050c5730b760d844cd84c50f9603c435187930a6218342908423017e02c40f5868f155230ea031c4930b1a186c3f786590c2a08341138223093a05240a3810101ce061c050883f0f1204344cd802b031a1f14031897511ca224a049c059029100be66b82290926185c3408af1014a16341c681b500be2ddc0a48cbb04ae104c64783c301260ef2016c6170926165c02f8ae1005e0f442878255005a0a4407c41058926040c36f410181922aba02dc01901fa02244828391126e124402f845100b6211c15540fd811203f41148cd705f20bf466e80fb0e120a8403c861b120e23ec2c7811281fb186c4a540f9892212740a1814901fe16d200ac39300320054044838d01f2185c67840f98112186c4a5894704520d8417c82fd19ba03ec51e88fb1272113c201865901f203f442982e10656321c3844015802a186c51e40158c4a196400c861b129621cc4a383610af6040400a893908fe022a00ac3930806113c07c80150952306a080ca1f0b8e077411e40fd8152035466f885281f31314607899a81e30d842dd8c2518e9022623f810300ca03c4508808881e311fc55840618666062a00ac853111a06d406a8015066608140fa8aff0f420184591406384b20c841938275066d00d62008078803300640318941000600d2063c1a30d5901ee2d2849f0635018e2068017038600662068017003203f420680628033006430d86210251006620680170006006440e8463025600642068017096e1964001881d034e118c4eb84df09ca199c078401981f2069c231861b018e19144798625128e12dc32c801917f61f1c03d40d9911a036442940f98c36000c41b8b3514d103ce144828b1659018e00b80630c3622ac25b8659000620740d3846313ae137c27280f181e222ac32c889b112a1fb43c587830e5225fc1a288610cd103c6455881d08c612dc0d388950fda01ec00c8a1481cb041422140d98426033a06bc2211991032e19582e0803319644eb84df019616ec00c8a370cd1032e15d83fd157e0d2a031c62100c5031e526881080c7185400b88a300c6341445440a7871611dc2aa8a5911220834354406d8ba62daa031c0170006294200cc67900da19ea00bc019002e018c001882d125224c45f4872112fe029c52940bd83b207a40f687c10156313a053c5bb1a05025e262822c81231c7c39089b712c60a6a00cc063002e000c04b82eb0cca02445de8bd10032068c0cb86fd12ca244c4738805128626dc3e5865f17862fec25881a48137258c53082d909622f9204bc063002e000c04880190006024405d89430cb2026c4368097117a25b437e8965136e1c8c3e58679068a17b452940978cb2201c16a8617012e24f449f85bb18fa2dfa04dcc2f0481025e183861704521634578828107560f0a048c82910461f8441888390cb212dc59b87c50fa225d44db87290e0e19e433d8b7f138e174c2728835103632d440f896d001222b2047cbd112ca1c8c4a8407f8b96099413e4021899a342200cc1a708c602ec1a38c4f0e3e1c84391860b0c220b1416482cb136e258c4b486c7148619ec54f87650042006455684e5004603e203dc4b507ea143203ac58d0452193a036c4e51821018e30a8016809f0ae42ba834b0e42258c3608b56802f000c00b882d125234144974017802e000c02780351281013e0278cf708c619144a7404f949a20da022c2291365005e16a8003002e20dc4a0892f034e02ec5de88d7009e12e4429861d128e018c0e88a1d03ce21cc446804518ca230a022c941034e204c1f48045068e313c26d8c6d0e3d018e4a080bb17520b7a027c003002e20dc4a0892f08c602ec33a872117d1011603382bf152a210c1b985d1094e23c200bc003002e24a401acb350c8900c63048661075d005e00180170c8900861a9834f11be2a7c4114019806a1ff42c287e0802f11bc59a882c802b035465f4009803e1eec04c8345068e1ee4040828914a9000e001801703e2005c00180151286002445e8019004218644a04021940e008449f80310e3e1f141a28c1d006f17cc5294031858a19640e48038804330742af8a66802f000c00a8009117a006400b8941038600640018009117a)))) (q (q (ReplayFast.packedGroup 6 0x17aa01cc6251151009632c8b7f0fa625b2003c6170c2a186c06e8019000e252440488eb122e229432c8025017600b44a2858d009622fc3fb896d064600e437e404b8b1a0c1c66b822905f233742a882a100f2174c33c81130fbe07446a3402d8cb204bc5bf87d317a1009630d88a50cb2037400c840d1066124c187802d128a163401788bf0fee00e41c086fd0e3e1ce43e2802512da22b41a28a53166e106c0e882a50be617d42878399120500b64198659122e23ac40480dd0472006427a801105d600b409688be805b176c29d830f0926103466b810519d624d41c8849d005a240c2b3844f07ba0b4c444884f04260fa402c8231029200c6069876c800f186c06e801909ea103402a810f0096015c40a88f7124622ac4a680bb0b1a01bc46280ad0c0e182433086630106242424780311276014c003865680630b1401887b280df163430d88ab102e0c1c052822905f233742a882a100f217941a081130b5616b40e8881705be25943918951068a223c152832d098e09fa02bc04b00aa186c06e86590b7601bc52980570f8a1f444db87290e0e2f2c3b281d10cf20d141a385dd054a065c03a818a80df16ec02580550c360374453806f00ad01ce201845301de0b9455d843680df163432c82290aa2018e2e9811a8097015430d863f0032176c09488ab0176012c03188c5058a067c039867d0f661f7c3ed893b0e261d3c3dd8ba51589018e02a861b1156037400c80bb0096248c47b88150aba13d40c2806f0fbe0434031406f8176176c5bf867d0c16182433084db14fe1bf438280f513120e041d7843f08a624ea031c92311ee20542ae87df0fb60634383874f12121d945b6859703a20834327404b8c7e13d4225848f00960b0c48440558c36037400c84f5081a0154031881511ee248c40b883911562534249830f0b1a00bc462806f0b1a0c3c2498975136e1eec33880e7041a15442aa85d30cfa136c57a838d00be051c3b0849c80df1bf438f896d115a0d142c0800b068e02a40e882a50576064c0a4825103560164113817500f100e61be803880c7186c02a80dd003213d4031806f014e02862c686590b76294c3e289b717961f2c3c987d10e5225d433c83450ba617bc2a88163041a1ee43f880a0814f19642dd8a530f8a26dc5e587d1101a23bc050c14502b101be32c85bb14a61f144db8bcb0f961e4c35180dd003213d4206830719ae01bc01780a50fc205740ac406f860e16ec2068835101a23bc08289370722100c016890506c215cc078844f0cba1074298806f03d2130460140638c360154453861b081a006406e881d061e00bc448858d11361fb444a85bb0cb208e427a866b0bd61f140ac82ad12ea26dc0508679160622642e984db014e017c031855080ab037400c84f50a7604a440a88f7124620e4455801109260c3c13382eb111e01540c28854826f25b44b287230f9604aa097c0bb0cb2176c5bf87df0fae1ca44bf8a61068a04bc1a34083858a02ec23383610ae609dc04187590ec61d7c4ba870712de0ba416d853101d607644c340ad858a03742c68019015a242409b87df0e262b340c0893a826f0b1405d801909ea19e433d85d30bae2dac49d840308a603bc5668c390e1625a41d740ad858a02ec49188f7102a0e4c23383610ae6063433c867b0ba6136c09b815b015a1c2c04e8acd127502b64b18969015904de2a78323071a04dc04e40738cc6198430482c50a3a15742ed853b0176248c47b8815003213d426d8031009624ec0d0839300e61bf438f87590f1e1eac16d81a5001616f429786890992108a0d2c5310bf217dc1b382bb0ea501ce4ba80f500e60ba20d0c909071e09dc220864d0eb100c616280bb08a603bc5668c390e1625a4018419f858a157449188f7102a2dfc3ef87db031a1c4c3a7890905d22b34562848f01ce2dec49d418d86c2119c05d87df0fae1c1c4b486c104ee32ac30880ac818f065c063415b8646153a02bc1290b76196400c8a530f8a1f443e589b70e521c1c39e8793179619e45818345068e17742f785f109b60aec0cb81630162062c02b80bb0eca25b40f481d90fe2116a02bc20b0fda224444c8a35091e015c0ad88a08317203447788a70eca29fc0f481d9030f1f0422d8183194d01560fb8915036a0cb40a48055027a1ea20c2c0c1028a1d8c3ef8b7f0c161824330866305b225943918345068e0aec156819513a20d9c2618422828b1ca4383800a8253176c2dd86590237294c47a87c48163119c1b080b102360e8206ec61501b904361528bd281bb037443a8145021a04a203bc1e10aea02ec15c86e90dd61bb44db89630d8232b416d860b0c1e0b2433c80770d1e177467a8183832e2fca0b5c40107d105965f78bc0828b037443a8839025200641d889c70e461bb4390896309260ae40f08d1515de0b7c4628043015203041848149036a2152094c8ed01bb0374094861b10b2185c432885f0fce19643de886f14a61f143e889b70e521c1c33c834714fe1d942ee819703460b240f4845a82730c5c0e2821c8253196415c812901ba19640a280bb07b2271c2eb872112c625fc5308a7f0eca2fec25882cb03c2185c09c88091401058e1a783550a61051615c83450e4225fc0a28a5281bb196406e8865057204a609485750c2e245a06ec01909ea03743f38a27027e056452986170f79) (q (ReplayFast.packedGroup 6 0x1c46b887305720d1439089630a32026e012800701bd012e00388370c8a190c2b285710096026a06ac67b00fb0d1c0a6834480f7001c41b802500f601f204ec637013901fe03f849a819f011c32240c98b1232ea044c3030111031666b83c28163011c3ea4097865a04f2028c00f00a101fe31e848880430cc40104075865e01fa039c0d5020101360378073004900c63338a2b09a6013430e807507d22bfc064803080eb003403a40738032001c03e864305c6199c479881110e6214c2698621066222a4042807311190216409804d07d21d2457f407385720d14390896300c21c8c37681db02d2054c492824301860b242ed821e80df02142ad8025000e006403980b1060a025c2b28571018a030407783450d861c84225806f12c60cec19c8cd705be01e424e81d100b2033c08940ef854a03b630e80eb860a156c4aa8af9049503661528305199a2be443e40d7860a09ac15a89510d861c84225806f12c60cec19c8cd705be01e424e81d100b20b04067c2f5028d03163108a4e81670c1400c89e50c8a112c037833b0672335c03c849d00b2051c08180c48163001c41b807b8ae201ea039c007006b01cc01a8872813720dc2bf881a810b009403e8085000e190c04bc8f31022247c31088a9018201144468097129606140744097901e204c182822905fa0f0c07d869e808b254415a871f0e4226dc4b182df05b2079c30589d9128e2dfc0224085804a001c321887305720d1439089630c4222a4060839480fb001c321883680f718744194075800a1db2039c57f17e9018605982cb05b100b63f980190c862794322855b0afa254c4ac88bb089600b445940578c8627942b288cf11b2235201cc03d020e01e201ac57501d100ce3048032804b001c00e894f014e0092019c3c718b1009600e80331072001c4a7801913c2253401288c513ca24ec23f88170c860fac2ad857d12922424016c05f15220e2c1da8227167200d2012c007129e27844a6864313ca15c42be893b12922c3448440238cfa03d4305866305d210c4275401d8cb201d401c800711e6204448f801d0176008c09b88c28047001c408891f007223cc00e802d129602ec056888d0cb200cc114802314a616c42dd8d3f165226cc1ad85d30cf21f5c4b4812700f5008e0038811123e23cc01686590f8a1f444db8729160619e41a3817b0bba008a00ec0ad000e223448f881111e600e432c80330472006427a883700c2230c1628a7110a605645298bfb166e16c469f84a9096207f400e894b004a235c03986790fbe1c4c38d805680e7174c2f689b3068a08346214025836a0cb41098749016205b40c4831d1a4209f200ec007123e2044479801909ea0074208802480c3001c41b80ad111a247c4088813007200cc00c84f5060a01cc5298d3f03fa018446b8011129608a42c48cdd151a044c15e807880c32cdc25486591336214c409880f065a01843a4833906762cca039c91f102223cc32c87c50fa205644db814516fe19e44a380459296174c02240238176247c40888f30fa21f2c39487070d4629fc3b2807303d2008c33f807b93f2170a039c2c9030d018632c899b166e214c25481b5065a2d1c683807d11e1012619680b0807300e405380608073018404b80ad006608e400388f31022247c454888d10a607e4199803911ae012446182cd01da065c0d1807b12ea1c5403986c5038a29b203dc71f0f8a04aa039c2cd0cb225d438a89b714c60c645368b030cf22f0c075807a80930c0417080d7019d00e60568007111a22a4030809710a60ccc01981f91026043c00c80d9013600e418089471a7e02c402480730ab615744a58085035e089c1508550810b0ccc0b68173136201a40424073800e22a418088c3007201cc4a340498426132c268804911e21e841328069064a34bc13d40b18426204c683831f0ffe098413287a1035e03bc47840738cb2001c33581290bd631bc3e287cb129625d410589b70e7a19e42e985f10162241c2c78b6b00e624e2077c0690241026e429832b111a03640cc40618cb200cc003801909ea026c03080758c860374335807507d903763e287d1136e1ca4069c6790bde0d12056c2b515163352030c811123e20dc0ac806119aa2232030c85300c222a204dc6590472001c262899b045a1f143e8819d032a25d44db872917962dfc33c83450bba0ad42f7864305da20444548837111a1a5435e86e1002a230c04d88d714c61b141668071043a071c3da409b83f20c2c1948b0513ee0b8200ac30b0032005407e406f88a2012c1828aa305f208a449b404b88ca20d45a88b1f104d00ce037804b000e006427a80330fce2194439813f01360564053c4690c89026e32c8a5300ea0d142f9864280eb1c7c4db86790bd2190a019c659000e006427a89c707b20ae4084871f0e421c8c39483e50bae17744db896312fe1bb45818a5313362cdc5fd8b0f0b7617a425888f310221d3439583b90e8e01d4373877902622f3401984eb17de05942018527058a184a041c103135901f6035874902e501d615c8659069a1c844bf8c9b166e2fec04d84b1018602cc3a386d90275012e025806f90ea001c587894e8097001c025887310b21894654886e8097012c587806e806700cc03e406f800e00e202bc17d05d1012e58780071a7e012a02ac17300a701a43d0404b8572) (ReplayFast.packedGroup 6 0x12a44c64015804a004c023862b115222ac15c83450e4225fc3798a148027009431586370026186c4614013804a18ac31986030c0217fc008861b129e2ecc4a5801310e608a41808ab905f2337447d801511b60d043d082a1052626cc2ab8027128e34fc483855b06d500561808229018a044c2c4858f128e241c233898d098a214c05f80ca80270094315861b129e0ae41a2872112fe344c3128d3e80230044023862b00260054011c6151151005631080138026004431586370c6a18cc02380231152005446140238026004431586370c66011c2ff861b11562244453853300460c24081848505720a7c0328073107e2a2c4cd4013802218ac0094023808e22a44488859114e1a0429940158c36253c5d9894b011611fc4ee8941120e0ddc26e4013808e27c441b4011804a0054011801300221c7c39089750e2a26dc4b180350c8a2794321802d07d6112c23285650c4200c4338820d006623544698b41119100d60038621006a22a2008c013002a004400c84f5004a001c0b884d312a2012c03d81b5009a0154310806d00b60b14041866500de160402b87df0dfa1c6c539406f8cca034a036c025000e006427a8015002629f40264057936e08ec4ba8125068a0d1c15d806d035501560038025003213d400a8013005a013606f8347068a1604040807c80970cd41a2834710fe21ec3f5887905760ab41668665035601bc0264013802a004401280070032012c02a805700261c7c3908975136e258c40c864513ca190c0da844b08ca18842b28031193a039c16282d90152050c0a0831100be1874125401380ae00640038025002200540258071036a134c19880850ae2254400980ae810b009400c80070022005453e804a80e3006400380250022005440c804a80af005402a8019000e0094008804b0c3a0fac41940558032001c0128011002a00b4025c8c3106e214c0da84d301be012c44689510e42258c45681e701d1012e198805480472d240258057004a235c33289c70e3e26dc33c86210045015e00a801100320094003804b1692015a009c0130426187451f876c80db05e45e6860b05d1015e41b8853036a134c1988621012a015600982130e920152025c011000e00b44614033859a19945318bc300662f3c37286970632027c07b4033859a199409c86c48047001c0f188a8802b009400a871f0e4225d44db8963004619144f28643089611942b2802d0c4208bc018c8a1113209cc453402d8c8615fc008802c8047005439089630022001c461822f01350056008806d01820d141a389c7032a005401187df0e0e25b4016c81f005a216a011c2ad05760304008801909ea08ec53e85ef0cfa19e4305866305b229a437e845112ea13ac5fb8824802b065415682bb0182004400c84f5004a001c461881111e6247c1628c3912da2aa435686b50dfa1c1438187070d7a1b843bf8975136e26244b780710ce200542f7867d0cf2198c019842f09d500564db891f11e6005410e861d037e071c4a387750cc6184a00ac9750bb6008c5bf40118096004401880150e3e1c843918715136e258c0428061006a015c32286430cca0b1c53b8b95130a103c2b8867b0cf20c5c18c874b0bae07040bf849f02a21b44293403580c2001c46b881111e61994163898514ee19ec18b83190186070401a4085804a001c06f80570c8a27943108665172a112c232867b09b60222041c8d70ae22f8a00ac06d0062012c00a8011003213d40128007068a0a9415d82ad00fa03b4003801909ea0044018806d068a0aec156864300f9013611d887b0fd6013203ec34711ae204448f807c80db009400386211152190c02dc571149d013633280d48063012c00a8305002200940038019009a20643228a7d036a0cc452e844b0ab615942b880310166035c66b8ceb0152024c03c403180b60c142b285710afa00c4444887d107a222c248805f04620a5a02dc331065e20f2026c66710a618840da84d3066222a4042888d008a2544054872102e605b4360815700b601344a5405b90260c141148ceb018a03e402c8087120e0a5c127894703a2297a026cc8d01d1005600a804d00b61c7c4db80570c8a279453e8665172a11942ad857f0cf221c4431806d10d5016e00a8011003213d402d8345068e271c15d82ad10ca1f9c42e807d835601f433282c70cf601be5af817680b700941a286211a6d013600a8011003213d4012800711ae21cc40888f3123e199431088a9138e08cc163871f0e42074c0ef8715136e258c18c867b00c200d60bf833e802b0094003803500990046025800700de020c008871f0e4226dc4b1805b11ae2e5400a85191151016e53e864513ca015c2b285710afa112c332867b09b6016c28c80899142229c44c8103088d016e18280190112016c47f89350452276a008c04b01060c140378345054a0ad40088a7d0ab615942be80eb01b207f412c80c900be2c82008c02500de0d141a381950102020c00c84f5000e235c40888f3123e199431088a9058e030400882d912961bf438282290e2a26dc18c867902c2053c0af85d30bda17c460889b30d5e0d9c4a34083809601bc07780f1068a1c7c4db86450c86279402b844b08ca15fc2b2857110d619944318871010621ba078c025057203c442e86fd0cca26dc33c85ef0c8503c615c885d0c42146469b40ef80de))) (q (q (ReplayFast.packedGroup 6 0x46408e80b0802f005c1a381150ca1005e1a38977193900560008013925600465a9800b8012187c01440098052188c0058007001225040d38029081a253c32c891f102223cc4a380131152011c01280ad1186223400b8015068e0bfc64889390e42004442984db0902235c10980e50886287400e83390f420bd401c887305e22d8200bc0070016253c00988a9005200244a0801908ea005449c40098012188c0144009800e253c0058947002622a402380170012230a00bc007001623cc408891f128e253c00988a9015a223400c8029090e008c00b8853004e235c0058007123e00441a28347102202b415680c713d600c2011c0070045009e2678813003a084c19c8701035e009a014c0070051002616286590b761b240198c6f0f8a1f4406e819712ea03343948707031e0494004896c800f18540034031858e196402385bb0d921f1406e8715136e00c40c740338cb22f2c48b87d712fe1b22018ca6d0cf207645f6402d8002220a00cc0190c3e00a430a8018804f084c1968173012e014a00cc0270c460062013c0070051009631b81a70cb20b141a3802518de3244627871f03d217142db80ab0815006601a82390016001c00c8941034e253c4a38659123e20444798001125e189c4548047005a0d1c648872109be25fc24083650cb602f4529401d804e084c26a806b00ba010a00cc007128e253c483891f102223cc005801d11ae0004497813300220d1c5eb8345034616ec00c82ad14a607a40ec85b90fa1007627a8007129e251c32c891f102223cc005801d118618dc01888a900fe0b1449c8001125e11cc0e486fd0e3e22b44b68347068a07a40ec8111032e068c079845a8063273446186370061007601a8239000e251c4a78813123e2044479800b006622a400b8853003a24bc267802d111a0cb410984c70eb606bc3808172805b287c0f382790fa20a9c016872917ad00764a780470039009e1968b471a0e23c200bc027002d010e3d080d119c100d600388730047251c4a780230067001c00089cc804722a450e8022806300744a740078c2e001a008c031058e011c32c871f17920042018c19b016a2e9a008c2c7008e196438f87210e2a26dc4b1897f06322c0c4c28a530cbe05fc24f80ab002100960128be8805f066c05a8166805b287c15987d10eaa1a52013c1d903d2079c0cd80b5068e1c844b1897f05b2294c32d84b3059607b200cc5bb0ae6294c1eb818e802b011c00a4017833602d40a58346800f1864003401589c23242003c00b0032011c00b800709ea1ff448588df126224ac0138869002a24b401688b900fe249c23e802f12da22b405580b903b21a3c2dd85eb18de0ab40c1402f808e1bf44b189b7180e0272016c58d0cb2011c11485510b76018a013c047000e009c495402b800224b2005c02b0c4600ac30f8021002622a44a38837008e000c27a891f102223cc4a78d3f14a61f443838729008e002c0ac402b804200a6000892e80431864010402593de22b2010c021004a185c02380071256048c02380070052000c27a8015125a06b405088688053011c0038d03008e001c18480030c2a24c4015802f005100ae02380070c2a24c400a892c805321a4013c1e1004500960098001113d00860098020804719642ba8c210b76183c5738a52804320740238007146100660008ac6802b18cc09440138002273416a8ac680230f2c3694001802a004c02380070032004446b8811123e2f445de8665011e0b1c37e819b032e1c544db8a6d06322f0c33c867b093e031c2eb80008027004401680250046004a00cc011005a00940098031004e00940098011021e103400c80071152214c05d8033004222344a88721008a258c4b688c28043134c1988813042600a401587a100d2008415f82bd00f206bc0aa816e8057204c0ab87ff064a0a6413281af068605bc04b819100d6028c47840218662204c0fd806900ea09ec14182610ba206bc01088f08053134c198881307d200a40db8067057e05bc0b98157063a038c01588968067004c00c8027000e214c2698011004a22a405d881309ea199c43982b902d2223430e8947143a0c5448380330696013c39080910b66258c4b484db141e0b6c461861107d205ac1d781b716b100ce0038873004a22a415c8013002202ec30e8947102223cc48f807715de045c01988c3193a1f2456e4033800e004c00c802710a6134c1988011004a22a405d887302d2223430e89470aea0ae440888f3123e01dc577811f154a0d6c0c9852d041a010c18a8907021e0c4c40983e902d6019c0b982fd0f86042a018c047004500a61988d070ffe204c1f482130092192415f87a1052a00a2013c011004e00b631580a6804f009c00880b702ba0094009802d008e001c40888f3123e00c438f8721136e258c4b4876505b201844b6860b0c220b244618a6b16fe19e44a585d70c3a251c13b81e9120e1a6423b893908a6139c5f84031956e0042016c8a9000e18cc31b8891014a229a013c011004a009c23480cf17be2162013c0130c2a00440128013115221cc1bc8c2c804b188400940158c56029c0084013802200942ff8603008e18cc31b862b002622ac4548891114e14cc00a88590b1a0c1c65d830704522ae4052858d0fde33ac17e80c50226023465982f30aaa2294140838b087a06bc44c851508ce) (ReplayFast.packedGroup 5 0x17c01e824f01fe31fc00282f6800f0c1401840018016000400c8623000d003600080190c3e02b44a4400796a6004c00680068027006c067845d126a00bc45f80cf08e2004c5b88027002f005c437401f80020062004c7290e0e1c4c1a2834712da22b464e86710102026400f8179051206fc0044019801618ac321800b00321964315801d0bde17cc08d401d8cb2002c31583450bd61c7c2f488f48037007400540198016009401985711255005e0118024801b00d40068017117d003602382d50052112c00589e10c86006401d800d0496010401c80e10035005e02380170c8a002a01fc0010c4e24aa009c10f0e5a00fc3138012807f1cb4311801d120500362bf85710aca092c452886f001a24d422e80ce80771914321845d0ae224d2018c0310292050c02c803a800f001c0b84035800224aa007c035001d00f6028800e805b07ec007402b83de003a009c013103900a6534800a804715fc0054013800e22a43158469113e188c4528643000e15c4454400f805a003c00580470c8615c43118888801f21dc000862711050036014800e800700f4005800308f2112c0008013019e227a001c03d156200f41828a930056008c0328135001a002c3168002804700fc01e8103060a051c02f8059152608940158023032200345a5403f954600f600889350c4600044934035857a2862018c03d008a008a007c035001d000e018810300061a4a019c61d1261004e312801280131a3c34a803f006629f400440338c46245c2b88619123d00260048001006500f60dc803c808b06c401e4043892200f2020c4cf007900ce30f890a801f00cc007403f8002242a010c63f004100f601f803d127900fe0038b53128100f63118001125100ee07f8022800b001436d4023800a01e200dc0010f62006c31387888037002c02380010f62188c3b68643003615e43a2401b808e00043d8810f0c8a190c01187e30f4e157c38e802706b211cc00d8444804f11dc0134039982a009a01ac223004d00ce1c58026805708a401340298b1e009a007c555004d003629d838e800b002c01486310c8a001401486310c86112c020803d00661fe422c8a46800b00a4318800f000a00343d8802b0c8500ce2ad804100760ecc1b88571101500ae225803d08a2119440187f91442159401340298fe6010401e800b005224442224029807a00fc00582fd00520c145a487e88053003c006800500161e9c5344027801600ac01488a7008e009a018c483162d009e01386428053189c01540278c462552012ca7d0015005630f8014800f18fc003402388e215da00ec047195100662378644800706e40014017802e)) (q (ReplayFast.packedGroup 2 0x20cc182803500be0012007c009007e229400780010042004a007c03f114a21bc68d80470c86002a004c8bf000f00544a4803f114a011c47588090016190c004801d0fa200da002cca500860064002800f0eda036c0034019805600b43b64013928e00fc452804712060004419800308b21912002c2210916) (ReplayFast.packedGroup 1 0x1f0c46004401f88a5000a005c0038001001618bc45f800310650016006800f0012005c01f88a50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331741 : (runProg 6 (evenMask 217) (s2331741,get4 s2331741 0) p2331741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h56 h58 h63 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2331741 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3923,(R u1 Z15 1),(R u1 Z15 1)⟩,Z905,Z2055,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z342 7),Z4007,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1127,Z2257,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z526,Z4107,Z526,Z526⟩,Z1422,Z2448,Z3566⟩,⟨(R u7 Z723 7),Z1765,(R u56 Z2666 56),Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,Z945,(R Z2141 u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u65 Z415 65),Z4026,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),Z2299,Z3335⟩,⟨⟨(R Z569 u28 28),Z4127,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1496 u89 89) u125 125),(R u57 Z2497 57),Z3615⟩,⟨(R u32 Z774 32),Z1844,(R u37 Z2703 37),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3963,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z986,(R Z2218 u105 105),(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,(R (R Z1232 u96 96) u120 120),Z2346,Z3428⟩,⟨⟨Z594,Z4150,Z594,Z594⟩,(R (R Z1603 u96 96) u127 127),Z2613,Z3660⟩,⟨(R u1 Z817 1),(R u101 (R Z1904 u69 69) 101),(R u56 Z2767 56),Z3866⟩⟩,⟨⟨⟨Z190,Z3986,Z190,Z190⟩,Z1051,Z2235,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z484,Z4086,Z484,Z484⟩,(R Z1335 u89 89),(R u63 Z2388 63),Z3501⟩,⟨Z656,Z1726,Z2650,Z3713⟩,⟨Z879,(R u37 (R u7 Z1971 7) 37),(R u63 Z2821 63),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3927,(R u65 Z22 65),(R u65 Z22 65)⟩,Z915,(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z365 71),Z4011,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),Z2261,Z3318⟩,⟨⟨Z540,Z4112,Z540,Z540⟩,Z1430,(R Z2458 u64 64),Z3572⟩,⟨(R u71 Z745 71),Z1791,Z2677,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3949,(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,(R u122 Z2163 122),(R u122 Z2998 122)⟩,⟨⟨Z440,Z4031,Z440,Z440⟩,(R u32 Z1187 32),Z2329,Z3351⟩,⟨⟨Z575,Z4133,Z575,Z575⟩,Z1531,Z2541,Z3619⟩,⟨(R u32 Z778 32),Z1852,Z2722,Z3823⟩⟩,⟨⟨⟨Z160,Z3971,Z160,Z160⟩,(R Z996 u28 28),(R (R Z2222 u105 105) u123 123),(R (R (R Z3077 u28 28) u64 64) u188 188)⟩,⟨⟨Z467,Z4053,Z467,Z467⟩,(R u57 Z1244 57),Z2353,Z3439⟩,⟨⟨Z598,Z4156,Z598,Z598⟩,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2619,Z3666⟩,⟨(R u1 Z830 1),(R u37 Z1911 37),Z2786,Z3875⟩⟩,⟨⟨⟨Z290,Z3990,Z290,Z290⟩,Z1067,Z2239,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z494,Z4090,Z494,Z494⟩,(R (R Z1364 u28 28) u31 31),(R u63 Z2401 63),Z3508⟩,⟨Z692,Z1732,(R u56 Z2654 56),Z3719⟩,⟨Z884,(R u101 (R u71 Z1997 71) 101),(R u56 Z2860 56),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,Z2124,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z369 71),Z4017,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),Z2267,Z3323⟩,⟨⟨Z547,Z4117,Z547,Z547⟩,(R Z1442 u96 96),Z2481,Z3578⟩,⟨(R u71 Z751 71),Z1817,Z2687,Z3776⟩⟩,⟨⟨⟨Z87,Z3953,Z87,Z87⟩,Z964,Z2188,(R u57 Z3003 57)⟩,⟨⟨Z447,Z4037,Z447,Z447⟩,(R u56 Z1195 56),Z2335,Z3386⟩,⟨⟨Z580,Z4138,Z580,Z580⟩,Z1536,(R Z2562 u58 58),Z3644⟩,⟨Z791,Z1866,Z2753,Z3829⟩⟩,⟨⟨⟨Z179,Z3975,Z179,Z179⟩,Z1018,Z2226,(R u122 Z3091 122)⟩,⟨⟨Z473,Z4058,Z473,Z473⟩,(R u57 Z1251 57),Z2370,Z3447⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u113 113) u123 123),Z3677⟩,⟨Z864,(R u101 Z1932 101),Z2799,Z3879⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3994,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1097 u30 30),Z2243,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,Z1373,(R Z2432 u127 127),Z3515⟩,⟨Z703,Z1752,(R u56 Z2658 56),Z3733⟩,⟨Z892,Z2022,(R u56 Z2869 56),Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3939,Z35,Z35⟩,Z932,Z2132,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u1 Z389 1),Z4022,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),Z2275,Z3327⟩,⟨⟨Z553,Z4121,Z553,Z553⟩,(R (R Z1470 u30 30) u31 31),Z2486,Z3593⟩,⟨(R u32 Z768 32),Z1839,(R Z2695 u120 120),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,Z2195,(R u57 Z3013 57)⟩,⟨⟨Z454,Z4041,Z454,Z454⟩,(R u56 (R u32 Z1200 32) 56),Z2342,Z3413⟩,⟨⟨Z587,Z4144,Z587,Z587⟩,Z1590,(R Z2590 u113 113),Z3652⟩,⟨Z802,(R u37 (R Z1888 u5 5) 37),Z2762,Z3837⟩⟩,⟨⟨⟨Z184,Z3981,Z184,Z184⟩,Z1022,Z2231,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z480,Z4063,Z480,Z480⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2376,Z3469⟩,⟨Z635,(R u101 (R u65 Z1698 65) 101),(R (R Z2646 u113 113) u123 123),Z3707⟩,⟨Z873,(R u101 Z1940 101),(R u56 Z2810 56),Z3883⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4000,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1121,Z2253,(R (R u63 (R Z3233 u31 31) 63) u64 64)⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,(R (R Z1389 u89 89) u123 123),Z2439,Z3528⟩,⟨(R u7 Z710 7),Z1757,Z2662,Z3752⟩,⟨Z901,Z2029,(R (R u56 Z2881 56) u64 64),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3924,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,(R u57 Z2067 57),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z344 7),Z4008,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1128,Z2258,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z529,Z4108,Z529,Z529⟩,Z1423,Z2450,Z3568⟩,⟨(R u71 Z736 71),Z1773,Z2667,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3946,(R u1 Z45 1),(R u1 Z45 1)⟩,Z947,(R Z2142 u58 58),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u65 Z418 65),Z4027,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1177,(R u101 Z2311 101),Z3337⟩,⟨⟨(R Z571 u28 28),Z4128,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1497 u125 125),(R u57 Z2499 57),Z3616⟩,⟨(R u32 Z775 32),Z1847,(R u37 Z2710 37),Z3791⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,(R Z992 u28 28),(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z460,Z4047,Z460,Z460⟩,(R (R Z1233 u96 96) u120 120),Z2347,Z3430⟩,⟨⟨Z595,Z4151,Z595,Z595⟩,(R (R Z1604 u96 96) u127 127),Z2615,Z3661⟩,⟨(R u1 Z821 1),Z1905,(R u56 Z2768 56),Z3868⟩⟩,⟨⟨⟨Z247,Z3987,Z247,Z247⟩,Z1054,Z2236,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z490,Z4087,Z490,Z490⟩,Z1341,Z2389,Z3503⟩,⟨(R Z678 u30 30),Z1727,Z2651,Z3715⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),(R u63 Z2824 63),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3928,(R u65 Z23 65),(R u65 Z23 65)⟩,Z916,Z2086,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z366 71),Z4012,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),Z2264,Z3319⟩,⟨⟨Z541,Z4114,Z541,Z541⟩,Z1434,(R Z2460 u64 64),Z3574⟩,⟨(R u71 Z746 71),Z1799,Z2681,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3950,(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,(R Z2165 u105 105),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z443,Z4032,Z443,Z443⟩,(R u56 Z1189 56),Z2330,Z3382⟩,⟨⟨Z576,Z4134,Z576,Z576⟩,Z1532,Z2554,Z3620⟩,⟨Z780,Z1853,(R u101 Z2729 101),Z3826⟩⟩,⟨⟨⟨Z161,Z3972,Z161,Z161⟩,Z1004,Z2223,(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z469,Z4054,Z469,Z469⟩,(R u57 Z1245 57),Z2359,Z3443⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2620,Z3668⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),Z2788,Z3876⟩⟩,⟨⟨⟨Z293,Z3991,Z293,Z293⟩,Z1076,Z2240,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z496,Z4091,Z496,Z496⟩,(R Z1365 u28 28),Z2404,Z3509⟩,⟨Z699,Z1735,Z2655,Z3721⟩,⟨Z885,(R u101 (R u71 Z1999 71) 101),(R u56 Z2862 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3934,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,Z2126,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z370 71),Z4018,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2268,Z3324⟩,⟨⟨Z548,Z4118,Z548,Z548⟩,(R Z1446 u96 96),Z2482,Z3579⟩,⟨Z758,Z1818,Z2688,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3954,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z966,Z2191,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z450,Z4038,Z450,Z450⟩,(R u32 Z1196 32),Z2339,Z3388⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,Z1543,(R Z2563 u58 58),Z3645⟩,⟨Z795,Z1868,(R u56 Z2754 56),Z3830⟩⟩,⟨⟨⟨Z180,Z3977,Z180,Z180⟩,Z1019,Z2227,(R u122 Z3092 122)⟩,⟨⟨Z477,Z4059,Z477,Z477⟩,(R u57 Z1253 57),Z2371,Z3449⟩,⟨Z626,(R u37 (R u1 Z1677 1) 37),(R Z2643 u113 113),Z3689⟩,⟨Z866,(R u101 Z1936 101),Z2806,Z3880⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3996,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1098 u30 30),Z2250,(R u122 Z3201 122)⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,Z1375,(R Z2434 u127 127),Z3519⟩,⟨Z704,Z1753,(R u56 Z2659 56),Z3735⟩,⟨Z894,(R u56 Z2023 56),(R u56 Z2872 56),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3940,(R u1 Z37 1),(R u1 Z37 1)⟩,Z935,Z2135,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u1 Z392 1),Z4023,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),(R u37 Z2278 37),Z3328⟩,⟨⟨Z557,Z4122,Z557,Z557⟩,(R Z1473 u31 31),Z2487,Z3596⟩,⟨(R u32 Z770 32),Z1840,(R Z2696 u120 120),Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3960,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z971,Z2205,(R u57 Z3014 57)⟩,⟨⟨Z456,Z4042,Z456,Z456⟩,(R u56 (R u32 Z1202 32) 56),Z2343,Z3424⟩,⟨⟨Z588,Z4145,Z588,Z588⟩,Z1591,Z2594,Z3653⟩,⟨(R Z808 u96 96),(R u101 Z1891 101),(R u56 Z2764 56),Z3841⟩⟩,⟨⟨⟨Z185,Z3982,Z185,Z185⟩,Z1023,Z2232,(R u57 Z3110 57)⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,(R (R Z1312 u28 28) u58 58),Z2382,Z3488⟩,⟨(R Z647 u69 69),Z1712,Z2647,Z3708⟩,⟨Z875,Z1957,(R u63 (R u56 Z2811 56) 63),Z3884⟩⟩,⟨⟨⟨Z334,Z4001,Z334,Z334⟩,Z1123,Z2254,(R (R u63 (R Z3234 u31 31) 63) u64 64)⟩,⟨⟨Z522,Z4104,Z522,Z522⟩,(R (R Z1390 u89 89) u123 123),Z2440,Z3540⟩,⟨(R u7 Z714 7),Z1759,Z2663,Z3754⟩,⟨Z902,(R u56 Z2030 56),(R (R u56 Z2884 56) u64 64),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3925,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,(R u57 Z2070 57),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z361 71),Z4009,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1129,Z2259,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z535,Z4109,Z535,Z535⟩,Z1428,Z2453,Z3569⟩,⟨(R u71 Z739 71),Z1787,Z2675,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3947,(R u65 Z63 65),(R u65 Z63 65)⟩,Z948,(R Z2143 u58 58),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u65 Z424 65),Z4028,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1182,(R u101 Z2317 101),Z3339⟩,⟨⟨(R Z572 u28 28),Z4129,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1498 u89 89) u125 125),(R u57 Z2503 57),Z3617⟩,⟨Z776,Z1848,(R u37 Z2716 37),Z3792⟩⟩,⟨⟨⟨Z157,Z3968,Z157,Z157⟩,(R Z994 u28 28),(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z461,Z4048,Z461,Z461⟩,(R u57 Z1239 57),Z2348,Z3433⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z2616,Z3663⟩,⟨(R u1 Z823 1),(R u37 Z1909 37),Z2770,Z3873⟩⟩,⟨⟨⟨Z284,Z3988,Z284,Z284⟩,Z1058,Z2237,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z491,Z4088,Z491,Z491⟩,(R (R Z1362 u28 28) u31 31),(R u63 Z2392 63),Z3505⟩,⟨Z680,Z1728,(R u56 Z2652 56),Z3716⟩,⟨Z881,(R u37 (R u7 Z1974 7) 37),(R (R Z2856 u120 120) u127 127),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z367 71),Z4014,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),Z2265,Z3321⟩,⟨⟨Z545,Z4115,Z545,Z545⟩,Z1435,(R Z2461 u64 64),Z3575⟩,⟨(R u71 Z748 71),Z1813,Z2682,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,Z958,Z2170,(R u57 Z3001 57)⟩,⟨⟨Z444,Z4034,Z444,Z444⟩,(R u56 (R u32 Z1191 32) 56),Z2332,Z3384⟩,⟨⟨Z578,Z4135,Z578,Z578⟩,Z1534,Z2557,Z3632⟩,⟨Z785,Z1854,(R u101 Z2742 101),Z3827⟩⟩,⟨⟨⟨Z163,Z3973,Z163,Z163⟩,Z1006,Z2224,(R u122 Z3089 122)⟩,⟨⟨Z470,Z4056,Z470,Z470⟩,(R u57 Z1248 57),Z2365,Z3445⟩,⟨⟨Z602,Z4160,Z602,Z602⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2630,Z3670⟩,⟨(R u65 Z849 65),(R u37 Z1915 37),Z2797,Z3877⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3992,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1088,Z2241,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,(R (R Z1366 u28 28) u31 31),Z2415,Z3510⟩,⟨Z701,Z1736,Z2656,Z3722⟩,⟨Z887,(R u101 (R u71 Z2000 71) 101),(R u56 Z2863 56),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3935,(R u65 Z33 65),(R u65 Z33 65)⟩,Z926,Z2128,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z386,Z4020,Z386,Z386⟩,(R u71 Z1165 71),Z2269,Z3325⟩,⟨⟨Z550,Z4119,Z550,Z550⟩,Z1447,Z2483,Z3589⟩,⟨(R u32 Z761 32),Z1819,Z2689,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z968,Z2193,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z452,Z4039,Z452,Z452⟩,(R u56 (R u32 Z1197 32) 56),Z2340,Z3390⟩,⟨⟨Z583,Z4141,Z583,Z583⟩,Z1546,(R Z2565 u58 58),Z3647⟩,⟨Z797,Z1869,(R u56 Z2755 56),Z3833⟩⟩,⟨⟨⟨Z181,Z3978,Z181,Z181⟩,Z1020,Z2228,(R u122 Z3094 122)⟩,⟨⟨Z478,Z4060,Z478,Z478⟩,Z1288,Z2373,Z3452⟩,⟨Z628,(R u37 (R u1 Z1678 1) 37),(R (R Z2644 u113 113) u123 123),Z3691⟩,⟨Z868,(R u101 Z1937 101),(R u56 Z2807 56),Z3881⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3997,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1104,Z2251,(R Z3208 u125 125)⟩,⟨⟨Z514,Z4098,Z514,Z514⟩,Z1384,Z2435,Z3521⟩,⟨Z705,Z1754,(R u56 Z2660 56),Z3742⟩,⟨Z895,(R u56 Z2025 56),(R u56 Z2875 56),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3942,(R u1 Z41 1),(R u1 Z41 1)⟩,Z940,(R Z2138 u58 58),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u1 Z395 1),Z4024,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1172 71),(R u37 Z2285 37),Z3331⟩,⟨⟨Z559,Z4123,Z559,Z559⟩,Z1487,(R u57 Z2490 57),Z3613⟩,⟨(R u32 Z772 32),Z1842,(R Z2699 u120 120),Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3961,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,Z2214,(R u57 Z3015 57)⟩,⟨⟨Z457,Z4043,Z457,Z457⟩,Z1209,Z2344,Z3425⟩,⟨⟨Z591,Z4147,Z591,Z591⟩,(R (R Z1601 u96 96) u127 127),Z2601,Z3654⟩,⟨Z811,(R u101 Z1892 101),(R u56 Z2765 56),Z3854⟩⟩,⟨⟨⟨Z186,Z3983,Z186,Z186⟩,(R Z1044 u5 5),Z2233,(R u57 Z3111 57)⟩,⟨⟨Z482,Z4082,Z482,Z482⟩,(R (R Z1313 u30 30) u58 58),Z2383,Z3495⟩,⟨Z652,Z1723,(R u56 Z2648 56),Z3710⟩,⟨Z877,Z1958,(R u63 (R u56 Z2815 56) 63),Z3885⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4005,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1124,Z2255,(R (R u63 (R Z3235 u31 31) 63) u64 64)⟩,⟨⟨Z523,Z4105,Z523,Z523⟩,(R (R Z1391 u89 89) u123 123),Z2442,Z3563⟩,⟨(R u7 Z716 7),Z1762,(R u56 Z2664 56),Z3756⟩,⟨Z903,(R u56 Z2031 56),(R (R u56 Z2885 56) u64 64),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3926,(R u65 Z21 65),(R u65 Z21 65)⟩,Z912,(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z363 71),Z4010,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1132 7),Z2260,Z3317⟩,⟨⟨Z538,Z4111,Z538,Z538⟩,Z1429,(R Z2456 u64 64),Z3570⟩,⟨(R u71 Z742 71),Z1788,Z2676,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3948,(R u65 Z64 65),(R u65 Z64 65)⟩,Z950,(R u122 Z2155 122),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4029,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u32 Z1184 32),(R (R Z2325 u105 105) u125 125),Z3341⟩,⟨⟨Z574,Z4132,Z574,Z574⟩,(R (R Z1499 u89 89) u125 125),Z2511,Z3618⟩,⟨(R u32 Z777 32),Z1850,(R u37 Z2719 37),Z3801⟩⟩,⟨⟨⟨Z158,Z3970,Z158,Z158⟩,(R Z995 u28 28),(R Z2221 u123 123),(R (R (R Z3076 u28 28) u58 58) u188 188)⟩,⟨⟨Z462,Z4051,Z462,Z462⟩,(R u57 Z1242 57),Z2351,Z3434⟩,⟨⟨Z597,Z4155,Z597,Z597⟩,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z2618,Z3665⟩,⟨(R u1 Z827 1),(R u37 Z1910 37),Z2771,Z3874⟩⟩,⟨⟨⟨Z287,Z3989,Z287,Z287⟩,Z1060,Z2238,Z3158⟩,⟨⟨Z493,Z4089,Z493,Z493⟩,(R (R Z1363 u28 28) u31 31),(R u63 Z2394 63),Z3506⟩,⟨Z685,Z1729,(R u56 Z2653 56),Z3718⟩,⟨Z882,(R u101 (R u71 Z1988 71) 101),(R (R Z2857 u120 120) u127 127),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,Z919,Z2121,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z368 71),Z4015,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1151 u31 31),Z2266,Z3322⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,Z1440,Z2469,Z3577⟩,⟨(R u71 Z749 71),Z1814,Z2683,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,Z961,Z2177,(R u57 Z3002 57)⟩,⟨⟨Z446,Z4036,Z446,Z446⟩,(R u32 Z1193 32),Z2333,Z3385⟩,⟨⟨Z579,Z4137,Z579,Z579⟩,Z1535,Z2560,Z3641⟩,⟨Z788,Z1865,(R (R Z2748 u113 113) u125 125),Z3828⟩⟩,⟨⟨⟨Z178,Z3974,Z178,Z178⟩,Z1017,Z2225,(R u122 Z3090 122)⟩,⟨⟨Z472,Z4057,Z472,Z472⟩,(R u57 Z1250 57),Z2368,Z3446⟩,⟨⟨Z609,Z4165,Z609,Z609⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u113 113) u123 123),Z3675⟩,⟨(R (R Z859 u89 89) u113 113),Z1931,Z2798,Z3878⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3993,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1089,Z2242,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z503,Z4093,Z503,Z503⟩,(R Z1367 u31 31),Z2421,Z3512⟩,⟨Z702,Z1751,Z2657,Z3724⟩,⟨Z891,Z2011,(R u56 Z2866 56),Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3936,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z928,Z2130,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z387,Z4021,Z387,Z387⟩,(R u71 Z1167 71),Z2270,Z3326⟩,⟨⟨Z551,Z4120,Z551,Z551⟩,(R (R Z1469 u30 30) u31 31),Z2484,Z3591⟩,⟨(R u32 Z764 32),Z1830,Z2693,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3957,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,Z2194,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z453,Z4040,Z453,Z453⟩,(R u32 Z1199 32),Z2341,Z3412⟩,⟨⟨Z586,Z4142,Z586,Z586⟩,(R Z1552 u96 96),(R Z2567 u58 58),Z3651⟩,⟨Z799,Z1870,Z2758,Z3835⟩⟩,⟨⟨⟨Z182,Z3980,Z182,Z182⟩,Z1021,Z2229,(R Z3103 u123 123)⟩,⟨⟨Z479,Z4062,Z479,Z479⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2375,Z3458⟩,⟨Z631,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3703⟩,⟨Z869,(R u101 Z1939 101),(R u63 (R u56 Z2808 56) 63),Z3882⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3999,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1115,Z2252,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z515,Z4099,Z515,Z515⟩,(R Z1388 u89 89),Z2436,Z3524⟩,⟨(R u7 Z707 7),Z1756,Z2661,Z3746⟩,⟨Z897,(R u56 Z2028 56),(R (R u56 Z2880 56) u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3943,(R u1 Z43 1),(R u1 Z43 1)⟩,Z943,(R Z2140 u58 58),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u1 Z398 1),Z4025,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1174 71),(R u37 Z2291 37),Z3333⟩,⟨⟨Z564,Z4126,Z564,Z564⟩,(R (R Z1495 u89 89) u125 125),(R u57 Z2493 57),Z3614⟩,⟨Z773,Z1843,Z2700,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3962,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z976,(R (R Z2217 u105 105) u123 123),Z3052⟩,⟨⟨Z458,Z4044,Z458,Z458⟩,Z1220,Z2345,Z3427⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,(R (R Z1602 u96 96) u127 127),Z2607,Z3658⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R u56 Z2766 56),Z3861⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,(R Z1046 u5 5),Z2234,(R u57 Z3112 57)⟩,⟨⟨Z483,Z4085,Z483,Z483⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u63 Z2385 63),Z3500⟩,⟨Z654,Z1724,Z2649,Z3712⟩,⟨Z878,(R u37 (R u7 Z1962 7) 37),(R u63 Z2817 63),Z3886⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4006,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1126,Z2256,(R (R u63 (R Z3236 u31 31) 63) u64 64)⟩,⟨⟨Z525,Z4106,Z525,Z525⟩,(R (R Z1393 u89 89) u123 123),Z2444,Z3564⟩,⟨(R u7 Z720 7),Z1763,(R u56 Z2665 56),Z3757⟩,⟨Z904,Z2033,(R u57 Z2919 57),Z3922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331741 ok2331741)
