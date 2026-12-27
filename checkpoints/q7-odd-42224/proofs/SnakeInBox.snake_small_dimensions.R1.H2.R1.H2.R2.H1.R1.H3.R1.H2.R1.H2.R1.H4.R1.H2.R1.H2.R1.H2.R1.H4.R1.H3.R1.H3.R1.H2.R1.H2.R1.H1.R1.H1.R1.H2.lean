import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2464210 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 16979959965) (lf 15504007331) (lf 3162383)) (node (lf 2214797335) (lf 57729796874309) (lf 136904835899561) (lf 3424599)) (node (lf 15235080355) (lf 48934106587207) (lf 13577312605488510992464) (lf 3539327)) (node (lf 62125695672361) (lf 9224371956933029675162) (lf 8389615707) (lf 126456722931776))) (node (node (lf 1155085) (lf 106115691405487) (lf 65428391780423) (lf 3326247)) (node (lf 1279072873855819788) (lf 1925339) (lf 9224444023324234498218) (lf 3391845)) (node (lf 127005338443943) (lf 53332287348821) (lf 1007715) (lf 139648446742556)) (node (lf 132504104607913) (lf 105181121531399715726917660) (lf 14020088513050675347548) (lf 136353669906516))) (node (node (lf 14027071633) (lf 1581247) (lf 66527500755045) (lf 3440961)) (node (lf 35736342749213) (lf 62128917192777) (lf 59930162339885) (lf 3375473)) (node (lf 1400875) (lf 53332287234073) (lf 1728691) (lf 139649520484396)) (node (lf 4228309015) (lf 69825364451359) (lf 17114833145) (lf 138553766936676))) (node (node (lf 14228357266) (lf 125358017413317) (lf 62129453998121) (lf 3244363)) (node (lf 123705863954585) (lf 12470404365078758055954) (lf 69826438291503) (lf 3539321)) (node (lf 7449468971) (lf 119311307448473) (lf 8121147495) (lf 117659958689846)) (node (lf 8120705049) (lf 12986944728738332016672) (lf 16712081601) (lf 8120705049)))) (node (node (node (lf 1122313) (lf 1564735) (lf 13134568226422340206660) (lf 3293455)) (node (lf 10268893321) (lf 99135754527527676485861384) (lf 132506789159081) (lf 3277151)) (node (lf 15369347241) (lf 103367511405016791359471638) (lf 13577312604388730732592) (lf 109961363914776)) (node (lf 62126769446953) (lf 53332555816989) (lf 8523833403) (lf 117661166649416))) (node (node (lf 112161730035853) (lf 140200686117047) (lf 108203214782563847118569510) (lf 3522861)) (node (lf 6375612447) (lf 6241787981) (lf 62129722712109) (lf 3359079)) (node (lf 127005875364007) (lf 53332287348809) (lf 811059) (lf 109962437656616)) (node (lf 3691405347) (lf 123709890928797) (lf 69827243663455) (lf 125358687682646))) (node (node (lf 5570256915) (lf 55530505183301) (lf 62129454243913) (lf 3227973)) (node (lf 53328528777241) (lf 12396716465226405969936) (lf 130307900350637) (lf 3482023)) (node (lf 58827831877675) (lf 119311441764553) (lf 8121131109) (lf 1638472)) (node (lf 104465887019174) (lf 140202833862871) (lf 17114800353) (lf 138553901154406))) (node (node (lf 10256777044239291965458) (lf 179226167279687) (lf 128108608659657) (lf 3457357)) (node (lf 123708011454621) (lf 14698602707) (lf 140203907735783) (lf 3391869)) (node (lf 16040468655) (lf 136904298930329) (lf 8523800663) (lf 138550679928886)) (node (lf 11585104751532957909034) (lf 8302034753247350751392) (lf 1144050660901912768) (lf 11585104751532957909034)))) (node (node (node (lf 40134926082057) (lf 69823350956063) (lf 128108474425541) (lf 3195163)) (node (lf 32437673631771) (lf 7969930299079227113608) (lf 9150666052578913616040) (lf 3408225)) (node (lf 56628003282983) (lf 119311441649815) (lf 1007733) (lf 139648178307096)) (node (lf 91882494582086001678942224) (lf 68725987057749) (lf 17114816699) (lf 131954818023496))) (node (node (lf 1302673) (lf 140200551833775) (lf 131407143526599) (lf 3522871)) (node (lf 6375596055) (lf 7315628109) (lf 68727060930661) (lf 3506535)) (node (lf 1384489) (lf 66526426882073) (lf 2007267) (lf 126455112319016)) (node (lf 12282388643) (lf 9298167940976408625308) (lf 14093884496544902398014) (lf 138552827412566))) (node (node (lf 1728659) (lf 55531042086981) (lf 66528037642341) (lf 3342663)) (node (lf 53328528744465) (lf 132505178546321) (lf 139104127590605) (lf 3424627)) (node (lf 1417261) (lf 123709622509721) (lf 7852564565) (lf 1867876)) (node (lf 4362526761) (lf 1144036915530088606) (lf 17114603713) (lf 139654620758136))) (node (node (lf 118208171548823) (lf 14362935495) (lf 132506789404841) (lf 3375445)) (node (lf 8265006124671624773776) (lf 12544200349672429731908) (lf 1080995317913796782) (lf 3506557)) (node (lf 16040452263) (lf 9150593986187843141784) (lf 2039929) (lf 123157785346106)) (node (lf 12953542813) (lf 6778806307) (lf 3350935) (lf 12953542813)))) (node (node (node (lf 110512261177481) (lf 69823216672815) (lf 1892455) (lf 3424547)) (node (lf 10404368998033204142098) (lf 8560262142083443753096) (lf 16040960235) (lf 3514795)) (node (lf 10847144907794660253730) (lf 972895731106496662) (lf 1007735) (lf 116558702215196)) (node (lf 97318390276241) (lf 68725987057693) (lf 14020088513050675347548) (lf 123159530176596))) (node (node (lf 5435957261) (lf 4362592305) (lf 1071984270166769830) (lf 3277119)) (node (lf 12819095703) (lf 1712209) (lf 68727060930605) (lf 3244399)) (node (lf 15637749927) (lf 66526426865737) (lf 2056403) (lf 102266124582956)) (node (lf 1499191) (lf 69825498701911) (lf 17114718399) (lf 131956428636256))) (node (node (lf 14295441555) (lf 125907840344261) (lf 66527500738601) (lf 3457353)) (node (lf 87046201075363972919787536) (lf 5839167571) (lf 69826572574823) (lf 3424633)) (node (lf 3288719403) (lf 123709622493385) (lf 16980549861) (lf 2064508)) (node (lf 8120623145) (lf 53332689952801) (lf 16980517089) (lf 8120623145))) (node (node (lf 118209782210711) (lf 44535120453701) (lf 136905372803301) (lf 3490133)) (node (lf 1400995) (lf 12544308438262711230532) (lf 62129856946225) (lf 3408255)) (node (lf 35737416622125) (lf 16846135515) (lf 136905574121688) (lf 116561118134336)) (node (lf 16980074653) (lf 15504023779) (lf 3547567) (lf 16980074653))))) (node (node (node (node (lf 1335443) (lf 105565599924380) (lf 1876069) (lf 3211535)) (node (lf 2214797321) (lf 99135754527527676485877828) (lf 128108474212521) (lf 3490135)) (node (lf 11611218083) (lf 52232775721031) (lf 13577312605488510992432) (lf 92369177608216)) (node (lf 62126769446957) (lf 1810525) (lf 8389615675) (lf 131954281152576))) (node (node (lf 24740957888517) (lf 106115691405471) (lf 108203214782563847118798918) (lf 3195179)) (node (lf 1319069) (lf 15705260236) (lf 1941613) (lf 3424613)) (node (lf 127005875314855) (lf 48934106603593) (lf 1007699) (lf 1376296)) (node (lf 132503030800529) (lf 123709890978005) (lf 1711436585663037532) (lf 138552693194836))) (node (node (lf 14027202705) (lf 12953575601) (lf 57731273498697) (lf 3506497)) (node (lf 53328528793629) (lf 53331750363153) (lf 68726792233005) (lf 3408241)) (node (lf 32438747504683) (lf 66526963769369) (lf 1126034062429536434) (lf 1490998)) (node (lf 93696104730988573316399126) (lf 69825364418591) (lf 17114833121) (lf 139653278580836))) (node (node (lf 14228357272) (lf 125358554316997) (lf 66527500509225) (lf 3260747)) (node (lf 88521223381137) (lf 14430150867) (lf 13503521126143666995246) (lf 3187075)) (node (lf 7449468967) (lf 136903762026649) (lf 8121147479) (lf 123157516910646)) (node (lf 8120508441) (lf 12986944727638820388896) (lf 16711950529) (lf 8120508441)))) (node (node (node (lf 40134925950981) (lf 69823350956091) (lf 13134604255219359170628) (lf 3326223)) (node (lf 14563877015) (lf 119310502125705) (lf 136904835670185) (lf 3318163)) (node (lf 11544101026) (lf 103367511432038939215052822) (lf 16174948529) (lf 117657945423896)) (node (lf 62125695639569) (lf 68725718605909) (lf 8255266875) (lf 123158724870216))) (node (node (lf 385041) (lf 105015911309487) (lf 108203214782563297027211302) (lf 3178801)) (node (lf 2080595991) (lf 7315529805) (lf 68726792478821) (lf 3408231)) (node (lf 819750800968704162) (lf 66526963769431) (lf 679987) (lf 116559507521576)) (node (lf 3691405331) (lf 139103053717709) (lf 69826438225983) (lf 126458199326806))) (node (node (lf 1237139) (lf 55531042054213) (lf 62129454243881) (lf 3211591)) (node (lf 35736342732817) (lf 132505178579089) (lf 139104396091621) (lf 3539313)) (node (lf 10994736874783114616866) (lf 136903762043093) (lf 8121131093) (lf 1736788)) (node (lf 104465887019158) (lf 123710025162911) (lf 17114800321) (lf 139653412798566))) (node (node (lf 100615582834835) (lf 179227241021511) (lf 128108608659625) (lf 3178833)) (node (lf 106113677861009) (lf 14430134419) (lf 132507192058031) (lf 3416479)) (node (lf 11745452199) (lf 136903761928345) (lf 8523800631) (lf 109963645616186)) (node (lf 11585104751532957909018) (lf 1859683) (lf 3195139) (lf 11585104751532957909018)))) (node (node (node (lf 9740205152083120300036) (lf 69823216705591) (lf 15369789637) (lf 3522845)) (node (lf 32437539397651) (lf 8560226109437932765320) (lf 1925227) (lf 3440993)) (node (lf 56628540153895) (lf 122609976533143) (lf 958563) (lf 92369446043676)) (node (lf 97318524526761) (lf 53332555767837) (lf 16846250171) (lf 136352864600136))) (node (node (lf 1433745) (lf 140200551833759) (lf 1071984270166999238) (lf 3277113)) (node (lf 6375858207) (lf 100344827939109294114897932) (lf 62129722662989) (lf 3359083)) (node (lf 3288670247) (lf 53332287332425) (lf 2007251) (lf 131952670539816)) (node (lf 12282388627) (lf 1826911) (lf 14093884496544365527102) (lf 139652339056726))) (node (node (lf 10403111059) (lf 55531042021381) (lf 62129454227529) (lf 3375433)) (node (lf 53330676293657) (lf 132506252353681) (lf 1957999) (lf 3252619)) (node (lf 11068532859376786292748) (lf 136903762043081) (lf 16980582645) (lf 1884262)) (node (lf 4362526745) (lf 1843297) (lf 16980582641) (lf 139654889193596))) (node (node (lf 118209782161559) (lf 15436677319) (lf 136904835915977) (lf 3391829)) (node (lf 1335331) (lf 12544308438262711230546) (lf 1144046262788374702) (lf 3539325)) (node (lf 16040583343) (lf 6376104027) (lf 13872496543863466164312) (lf 125356808634426)) (node (lf 16980123835) (lf 7181492323) (lf 3416479) (lf 16980123835)))) (node (node (node (lf 110512261243017) (lf 69823216672799) (lf 57731273482311) (lf 3522851)) (node (lf 120409073868947) (lf 181426532859980) (lf 16846266603) (lf 3539297)) (node (lf 100616656707747) (lf 999917878962077846) (lf 974947) (lf 117658213859356)) (node (lf 106114751766673) (lf 68725718556749) (lf 1711436586065756268) (lf 125358553464916))) (node (node (lf 5436088337) (lf 4362477601) (lf 1071983720075411622) (lf 3350935)) (node (lf 14966579351) (lf 53331750395977) (lf 62129722466349) (lf 3285391)) (node (lf 128104447402121) (lf 48933972287513) (lf 2056371) (lf 116559775957036)) (node (lf 3691405351) (lf 53332690001951) (lf 17114587327) (lf 126459138850916))) (node (node (lf 14295474323) (lf 125908377215173) (lf 57731139051561) (lf 3490121)) (node (lf 88521357631641) (lf 6107603027) (lf 62129856897071) (lf 3449251)) (node (lf 3288719399) (lf 136904298930389) (lf 16980549845) (lf 2080894)) (node (lf 8120623129) (lf 12986944728738600517712) (lf 16980517057) (lf 8120623129))) (node (node (lf 819742003801809042) (lf 48933703852103) (lf 132506789388489) (lf 3539285)) (node (lf 1466531) (lf 14832804037) (lf 62129856716849) (lf 3441023)) (node (lf 62125695688749) (lf 14967070931) (lf 2056315) (lf 117660629778496)) (node (lf 12953428125) (lf 15772459235) (lf 3383707) (lf 12953428125))))) (node (node (node (node (lf 1327250) (lf 138550948757660) (lf 107598678076773038304280644) (lf 3244303)) (node (lf 10330573015638421454856) (lf 99135754527523827993837576) (lf 136905372803273) (lf 3359067)) (node (lf 15369314467) (lf 103367511432038939215151174) (lf 13577312605488510795824) (lf 1245208)) (node (lf 62125695672337) (lf 53332555817045) (lf 8523833451) (lf 139650862661696))) (node (node (lf 42334217805837) (lf 106115691372719) (lf 108203214782563847118798886) (lf 3309867)) (node (lf 2214846491) (lf 1679437) (lf 62129722712165) (lf 3457381)) (node (lf 100617059360931) (lf 66526426882133) (lf 1007667) (lf 100066832859176)) (node (lf 1466419) (lf 139103053766869) (lf 2072827) (lf 139652204838996))) (node (node (lf 7674638256168252833928) (lf 1613893) (lf 57731273498665) (lf 3522881)) (node (lf 53328528793625) (lf 62127843385361) (lf 132507057873125) (lf 3441009)) (node (lf 32438613270563) (lf 66526426767385) (lf 2007157) (lf 1523770)) (node (lf 105015642742935) (lf 12913153249393756520478) (lf 17114833089) (lf 131956831289446))) (node (node (lf 1237015) (lf 1630279) (lf 132506789404901) (lf 3293515)) (node (lf 106113677893785) (lf 14698586323) (lf 13503584177088541573166) (lf 3219847)) (node (lf 7449600047) (lf 136904298930377) (lf 8121147447) (lf 125356540198966)) (node (lf 1405189058732671016) (lf 15101321425) (lf 16175079617) (lf 1405189058732671016)))) (node (node (node (lf 40133852274697) (lf 69823350956087) (lf 13134604257418382426180) (lf 3277079)) (node (lf 10805780617) (lf 128107132035269) (lf 9150666052579048063176) (lf 3342687)) (node (lf 15302230178) (lf 103367511432038389123694614) (lf 8892402629997261095088) (lf 126454038577176)) (node (lf 62126769446929) (lf 68725718605853) (lf 16980599003) (lf 125357748158536))) (node (node (lf 385055) (lf 105015911309471) (lf 128108608643239) (lf 3359031)) (node (lf 6375596059) (lf 6241755205) (lf 59930565189677) (lf 3424615)) (node (lf 1035923583082487970) (lf 53332287348761) (lf 111830139851395718072385586) (lf 117659019165736)) (node (lf 3959840803) (lf 139103053717661) (lf 14093884496544902529118) (lf 131955757547606))) (node (node (lf 1269907) (lf 46734143692805) (lf 66527500755017) (lf 3227975)) (node (lf 53328528777233) (lf 132506252353737) (lf 132507057823949) (lf 3359091)) (node (lf 10994736881380318601250) (lf 119311441764505) (lf 8389566565) (lf 1753174)) (node (lf 100617260679318) (lf 1008928926708973726) (lf 17114734817) (lf 136355548954736))) (node (node (lf 118207768879251) (lf 179227241136199) (lf 136905372803303) (lf 3342673)) (node (lf 123705863905425) (lf 1744981) (lf 140203773452463) (lf 3441021)) (node (lf 16040452267) (lf 9150593986187843240136) (lf 7986798679) (lf 116560715481146)) (node (lf 9224227823600260169882) (lf 6913040483) (lf 3227907) (lf 9224227823600260169882)))) (node (node (node (lf 92919001391241) (lf 69823216705583) (lf 15906676933) (lf 3211553)) (node (lf 50029725442067) (lf 8560262138234951729288) (lf 7449976939) (lf 3473761)) (node (lf 56628540203047) (lf 999917878962176198) (lf 958547) (lf 1277980)) (node (lf 106114751783081) (lf 68725987057741) (lf 16846119099) (lf 138551887888456))) (node (node (lf 11678236816) (lf 9371810785588751483038) (lf 1071984270166999206) (lf 3359035)) (node (lf 12819112095) (lf 14027432133) (lf 62129722662957) (lf 3441003)) (node (lf 11879653543) (lf 66526963769429) (lf 2007219) (lf 136350717116456)) (node (lf 12550824099) (lf 53332690034775) (lf 14093884494345342271550) (lf 125359358771296))) (node (node (lf 14161207443) (lf 11953940565911115702276) (lf 62129454227497) (lf 3408201)) (node (lf 53330676293649) (lf 1080987069898653840) (lf 62129856929895) (lf 3375481)) (node (lf 1351139265060642828) (lf 119311441666201) (lf 16712114405) (lf 1966192)) (node (lf 8120705079) (lf 53332690051161) (lf 16980582625) (lf 8120705079))) (node (node (lf 100615985488019) (lf 15436792007) (lf 136904835915945) (lf 3424597)) (node (lf 10699552943005631823907) (lf 12544308436063486623812) (lf 1974385) (lf 3359103)) (node (lf 8781505959783715651750) (lf 104576584825608357357961242) (lf 16712114409) (lf 131953878499386)) (node (lf 12550774941) (lf 6913024035) (lf 3449251) (lf 12550774941)))) (node (node (node (lf 92369178460297) (lf 96111964126363120197550110) (lf 61029942616103) (lf 3211559)) (node (lf 1286173) (lf 1794253) (lf 16846282987) (lf 3228003)) (node (lf 127004935774371) (lf 999917328870719638) (lf 974931) (lf 126454307012636)) (node (lf 132504104607917) (lf 68725718556701) (lf 1711436586065756252) (lf 126458065109076))) (node (node (lf 5436219409) (lf 1441187619047604256) (lf 1908841) (lf 3375425)) (node (lf 14966841503) (lf 62127843418185) (lf 68726792429645) (lf 3309935)) (node (lf 15637815465) (lf 66526426865689) (lf 1859795) (lf 117659287601196)) (node (lf 3691405335) (lf 69825498701855) (lf 140203773386943) (lf 131956697071716))) (node (node (lf 14295474329) (lf 125908377247941) (lf 66528037642313) (lf 3162443)) (node (lf 123705863954589) (lf 5704933395) (lf 69826572574767) (lf 3473785)) (node (lf 4228259887) (lf 123709622493337) (lf 16443547861) (lf 109963377180726)) (node (lf 4362412057) (lf 12986944728738600517664) (lf 16980385985) (lf 4362412057))) (node (node (lf 963857191877664914) (lf 57729796874311) (lf 132506789388457) (lf 3359063)) (node (lf 1859747) (lf 9003002018649834406084) (lf 62129722499121) (lf 3473791)) (node (lf 62125695688745) (lf 16846151899) (lf 8523849851) (lf 123158187999296)) (node (lf 16980123821) (lf 15369789603) (lf 3178761) (lf 16980123821))))) (node (node (node (node (lf 4630618117) (lf 138551351410844) (lf 13134604257418583777378) (lf 3260687)) (node (lf 10805780631) (lf 99135754527527676485877768) (lf 136905372803241) (lf 3277149)) (node (lf 15369347235) (lf 103367511432038939215151126) (lf 13577312605488242360368) (lf 100065759117336)) (node (lf 35737416572945) (lf 68725987057755) (lf 8523833435) (lf 116561655005256))) (node (node (lf 9887797112474236461060) (lf 106115691372703) (lf 108203214755541699262988326) (lf 3457325)) (node (lf 4228128799) (lf 5436448837) (lf 68727060930667) (lf 3506533)) (node (lf 127005875298467) (lf 48934106603545) (lf 811091) (lf 105564391079976)) (node (lf 3959873587) (lf 123709890928845) (lf 2089087) (lf 123159664394326))) (node (node (lf 1812127763) (lf 46734412161093) (lf 66528037642343) (lf 3547567)) (node (lf 53330676293663) (lf 62128917192721) (lf 139104127639781) (lf 3457393)) (node (lf 58826892337187) (lf 123709622509781) (lf 8389599349) (lf 1572928)) (node (lf 855784546461073558) (lf 12913288357932669026334) (lf 17114800369) (lf 136354877866086))) (node (node (lf 47832447000599) (lf 56630687899719) (lf 136904835916005) (lf 3342667)) (node (lf 123705863938193) (lf 14295916691) (lf 132507192090855) (lf 3375485)) (node (lf 12819243183) (lf 123709622395033) (lf 8523800679) (lf 126456051843126)) (node (lf 1531963) (lf 15101321377) (lf 1144052859925168320) (lf 1531963)))) (node (node (node (lf 40134926016521) (lf 69823350956079) (lf 13134604257418583777348) (lf 3490073)) (node (lf 972865490711134344) (lf 8560262142083443769540) (lf 8855486620552901755048) (lf 3375457)) (node (lf 1368103) (lf 122610110881943) (lf 974965) (lf 136349643374616)) (node (lf 91880723694654925561987088) (lf 53332555767885) (lf 16980598971) (lf 126457259802696))) (node (node (lf 148437157003280) (lf 140200551866551) (lf 128108608413863) (lf 3424567)) (node (lf 4228112407) (lf 5167947789) (lf 68726792478765) (lf 3457383)) (node (lf 1035927981531652258) (lf 66526426882121) (lf 2056437) (lf 125355600674856)) (node (lf 12550856883) (lf 9298167940976811344028) (lf 14093884496544902529086) (lf 136353804124246))) (node (node (lf 1466515) (lf 55530236715013) (lf 66527500754985) (lf 3260743)) (node (lf 53330676293661) (lf 123709085524113) (lf 132507057823917) (lf 3391859)) (node (lf 1053937981860438178) (lf 136904298930391) (lf 8389566549) (lf 1835104)) (node (lf 104465886920854) (lf 1144037465621479582) (lf 17114734785) (lf 138555109113976))) (node (node (lf 100615985504407) (lf 127008023060679) (lf 132506789404873) (lf 3195219)) (node (lf 123708011454617) (lf 102762974726248130400632900) (lf 1144046262788374758) (lf 3473789)) (node (lf 12819226791) (lf 8265118743802991411352) (lf 7986798647) (lf 117660227125306)) (node (lf 12953542829) (lf 7181475939) (lf 3285391) (lf 12953542829)))) (node (node (node (lf 110511187435657) (lf 69823216705567) (lf 9003074085041039229124) (lf 3277089)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 10846928735012546469922) (lf 999917878962176150) (lf 958515) (lf 109961632350236)) (node (lf 132503030849705) (lf 53332555702301) (lf 2072701) (lf 117661971955796))) (node (node (lf 1187857) (lf 1581121) (lf 1044962122311188646) (lf 3506491)) (node (lf 10671579287) (lf 14832738445) (lf 68727060930637) (lf 3211631)) (node (lf 11342766217) (lf 53332287332377) (lf 2056419) (lf 1409068)) (node (lf 12550824083) (lf 69825498701915) (lf 17114718431) (lf 126458870415456))) (node (node (lf 10537345171) (lf 117111747322053) (lf 66527500738633) (lf 3424585)) (node (lf 87046200935750735069642768) (lf 1728595) (lf 69826572574827) (lf 3408249)) (node (lf 1941677) (lf 136903762043033) (lf 16712114389) (lf 2031736)) (node (lf 3691323417) (lf 53332690018385) (lf 16980582593) (lf 3691323417))) (node (node (lf 118209782145171) (lf 1646665) (lf 128108608430249) (lf 3473749)) (node (lf 1368227) (lf 12544308438262509879364) (lf 62129856946257) (lf 3383707)) (node (lf 1450033) (lf 14967087323) (lf 16712016089) (lf 109964048269376)) (node (lf 16980074669) (lf 13060772241828668530722) (lf 3514795) (lf 16980074669)))) (node (node (node (lf 109962438246537) (lf 106115691405495) (lf 61029808365639) (lf 3309863)) (node (lf 1279072873855819802) (lf 1925325) (lf 16040943787) (lf 3375461)) (node (lf 100617059377319) (lf 1777753) (lf 974899) (lf 131951865233436)) (node (lf 106114751733905) (lf 68725718491165) (lf 1711436586065690716) (lf 131955623329876))) (node (node (lf 14026940553) (lf 12953575585) (lf 62129454243941) (lf 3408193)) (node (lf 1318945) (lf 62128917192781) (lf 68726792429613) (lf 3342703)) (node (lf 1044931881915957384) (lf 66526963769417) (lf 1859763) (lf 136350985551916)) (node (lf 4228309031) (lf 69825364451415) (lf 1148555359906676926) (lf 136354743648356))) (node (node (lf 10470228114) (lf 116561924391109) (lf 66528037642281) (lf 3195211)) (node (lf 106113677910169) (lf 6107619411) (lf 69826438324327) (lf 3506553)) (node (lf 7449485359) (lf 136903762026697) (lf 8523817079) (lf 116560447045686)) (node (lf 8120705065) (lf 12986944728738600452128) (lf 16712081633) (lf 8120705065))) (node (node (lf 1253401) (lf 48933703852101) (lf 136904835899593) (lf 3408215)) (node (lf 11476983971) (lf 1761367) (lf 62129454063665) (lf 3506559)) (node (lf 62126769446959) (lf 14967070875) (lf 8389615723) (lf 125357211287616)) (node (lf 16980123805) (lf 15772475619) (lf 3178765) (lf 16980123805))))))
set_option maxRecDepth 524288 in
private def p2464210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf4385496d80f2072a4b5c073063525a63f3859892cf1584223857292cb0f0c1df882a84f30f6c13c83048d771f9c2ce46398c7200ba303c6bb0c0d258e269843892c30cd419287a692bf091415c826505252576131829892b715f42ce48a980da0c5a36cc065113119ce2b986d90dae1b6c37586ed0ce61ba6454859c8be717cc3744959839607240378876856f250415b802892af08940e44955823e072247ac8f50b39254e16c82f292a3082426985ae929f006c047494d80ca0c1a404c4d31011252e03281ce92930b6419282f2844b089c112803490a3067c4284947846208cc01a494580e6023a4a1c67d0da9250600a8044927f1b6436b86db0dd61bb4339859d127b148c177493b85b20c2249cc2c10a1124de1fc8432876311ec20b43af87620a741d74935848a0a62499c49f029d24c6298812109d610d2497c1a3125b006409f492b8a6222ba494c2df076a0c12493c57d0b6124962b185728d431b6436b86db0dd61bb435088be8c931b4c32446798d3219e447d49238ac611442b94921824610d42dc81c8923f006c09f49178dd6245a48ec6d90db61b1248dc6eb048a19cc177491986d6122c00d8298922f19cc47d49158892099c14183050cfa194a489c06701920c1c340c3dd0beb17d4340491186320c6c17483ce921f1fd4373490d90da179a485c58312130e642ce46678cce0a6a483c2d911f5241616182868c2707340e5816f0c25223e47d888f0b39240e2a685250a521684480c6a5080d23fe16c832304960bd442d840491fb0dac245801b052923ee2a7839105e5234e12588d291f3153c47bc5a111eb223c17948f38b3623c640e850891df046c414418f84ce109a073c18f01ce00ba476c6a50809218e06483e290a71664352c8630d49183e429860e91d71534474c4b10b35180e301802e91cf099c472c3ed0845238e322823c91c3048c0e448df8ae618ac45148dd80ca08240e548db85820f8a46cc265086d235e205885b05e9235603b81cc8cc3198414d48d387da1012468c0730631233e1c988cd86662332421c24b1085233612582f0919708240e448c980e6072a331c11b039117be14d85ef0cc51b3607086cc918f11841608286918b01cc0e648c387f209bc2348436918321f42ce48bf880e14842cd48678a9a219a32ec2bf058e0a6c013865d0dc617fa33ec6f70cf918e630386bb0c7122f622884b10ae61f9c2cd425d84ba0bf245dc25d054522e60378034916f0b9417e48b5893a150a0cbc197006922ce26288b187f6105a457c123086d22b6014804491571664454c52305e5229e0398868914b13641dc85b2914715243f648a1831a227e1638508913b09d423b8270913715f42cd489985b20c1a2dac52b05e916ce2da85190b65225e2c481e8912b147c29285b0912714bc2bc489182e205a409f463f8b3a18fc11e488f8dda19d636d8674911b0b5c18b488b84b6105a444c2db07160bda443c4d90a01221632f829a844707d439b42218442088a441c3b90b611bd611781ca8bf717ec37a85b0910308ac01a41c7823e08ac0e340a38146023a43fc1050ea121f640986e690f703dc09f482d87220f8a354c82d0d5121e610f81ca90ef047c01a48758e9615443a8487387f2105a438c233039521be2aa857890db154c2bc464f8d76193a2f9c5f30dae15ca435c59103d921a6137831890cf15f425f859a90cb160c2ce462782aa189c2cd48638d921bba430c11b0362073242fc3ed0882102a42ec5490ea1088e111803490b71a94364867690b3047c42bc225039d215608d81b1038d214e34c86f08c2702d401a45f98bf2184a313c6ef0d92189a315c62b0d4121460ca8034909f1424207884d8d86212e37586a0909304fc07b810c908f0a5c14a82b504c517d62fa8692908b0ff441a484385b20bd2420c26f086d0be61c9833505f118463728610907f0f8c410c8210ce520f623f85788c471b94311483b8ea220e60848736906f0b3414b483580b20012351c6db0d4520ce3a387590bae1d5a418c5ad105f204c347482d8dee1b02415c02f0536180c372865e905307240e680b900f91a5e34c8696904f0d8c2bc482587ba208e37488218dd61a4240fc2e3063120763fb86c29037140c2d6881990261b02356c6db0d5918c62fc8630902f0e4c06783dc902b033c11e48138dee1bd2408c6ad0db61bea407c6db0db120361fc846b0869202e3fa86d490130ecc2d6462f8df61b6c3174807860e201637d88038db61a02400c3310f111ffe17183148ffb0e742ce46cd81da00d22fec6cd0a59004e01780130c021b8c2fe465187061662305c6510be300bc2f8860a8ff70e641ee47f9848a0bd22fbc5f70cf118fe31f87f78dd61ba23fac6f70d5118b637b862c8c831b6436d86408047028404f8023012602443f9c001005e17ac37286028fe31b2435246458bf219123f7c6eb0ce51fb61f684068bdb000414d85ed0da619823f5c5830b351fa636b85f30d42101a3f3c6e90c571bac36b4191805e0644073c6010dc618aa06ec0e701ba00d23f2c471024604fa178c2f10a2a0be208ac11509b610923f1c2bf072e0f8a3f0c389076a0f723efc7df06560cfc3c447df8f4e0cbc3c547dd86560d0c38547db8f2e0cac3cc47d984b60bf23ebc7d70f76111c3de47d788a211043e247d583aa1d5a0e9c1d30e09) (ReplayFast.packedGroup 6 0xc6c2a085bb039529762cc882307b517d62fa830494b70c5c0e6816f017a08d252cc43f0ace13644724981887e2602473c56909b2239a52bc29d06ee26924b4c9690ae5295637c87f71135294e16083e080f70c6418a80bb009601ea528c86b0a42108a527c67d10061a3c37d89a892230c6c18c89110a8202f44b64807839207341048065100e16ca2ffc27506a609ca12fc25f082d009e30085ff004d2936122841694970c4421b4a4990420bba51fc585147d291e16c8304936f193425289b6948b0b8c17e4a4389b221ac2d985850dc9290616083ed09660924443884d080928fe2c3882a947b0ee437286b504920a0a515ca2b0df128ee29384229473264c0e64a378b0e16b2369c2c70da528d6132830a825704ac21b467f88860fb433f43df819e0f7a516ca2d0a0d28ce16084610a0d28c625a8502945f1fbc1794a2d8d52108a33fc67f1457212c2054a2988461ac4356866f0df60c14513c52313f5289616c82f3060a288e3f7867e944306c40e44a1f9026220a50ec8850df9286e33786b09433267c4fd4a178cb21a5250ac1070009284e1fc84369423023c0718060941f0d2c3ff464b8c9609a2506c16b01fe053a0cbc1a3032d282e4c6840490f306bc43c48cb821e232a504c2690c9a1982305c425084604443058268934b098417e48b9844a07240e58129117112b625689a4940f01cc40f41ab836600120d4c1a903560002502c57d0a9e0e4416089b9077220c24f2c57d13c9280e2d688190a01280644d881d0a0527fe4fb84bf13fb1fc4377859a93f715a41dc85ac93f3166c40e8500933b15a433e8813060a26742d649dd86660bc41c28247105527662a7839d13ba27624fbc4bf080d27d6202852705dd23de25c818111e520c641883da864f0b64193854f072223da4f9c07705d621a24f8c54f066e0e444ee859893df196433b49ed864e254a4f5c337058e0344416417184de10cc21b898b02e20a8427949b9858211842cc86ed0dde1bc432b86690d2e231c284850107b605f40c584d9137127a63a489e788e61d4a4f2c54f0962092c2cd89e38dda1a8c20749e1866e23ea4efc12700092776376867505e1276e1d9892693b3160c3fe49d78a4e109a4dfc647043226fc41546238c46180a4eac401024e10d24e9c1e30e0907ee39b81fb0e29274610985ae939f0d143c349cd89ae16ba4e5c229039527261cd84b70b310fc61f88406937b269c4de84b30c8d271e1d985b0938b1d542658750911b158c44c46878aca1d0a10cc21b0432180a1d0c509111a0b1c30140a981520bcc1d082f3055a0bd21d0c5ef0d0e0e824e1c2010e6d02a616d837305e5029e05380a90b610ec62c483bd076122362848503057e22324e0c589042a26fe26e85ae937b269c20782510c8d26ee26984348a5b14b437d49b9877a1ad24dbc4b30cc126d610585b09367082c4b049af86ca26ba4d8c47306a615e24d7c4730af126b623f835310dd26ae26c85670b5926a61f084fb0b65269e25289a587de101a1c2c2db070a0bca1d8c2170b61096612c83b09347096423484169037112c26c881a93430fac203499f9032140a4c5c98b0631267613284d3086519564258654933719dc3f8840a93331fbc466499784021c524cac4d1098e0a8a4c9c1b3132306c4002498f8b12082c441498d909a140a4c5c079079e0c524c4c33707260bca4c3c1dd0e0926160b7812c9307162444149618b1221aa49fc433086e05c4279412b886605c407b812a9267134c2b485ae924b16b44028304909f060425a82c1109d248e34b83e2911b135c323488587f2196433485090a0e128c2698417086609141328282910715a4441486b8ace13642d748018c0a193413547d98cae1b12385c3ed084d1bde32b86fa8dd711cc21a46e5876e0ef441543d987b21422371c2dd05e51b6e0ff87148da70afc41546d1902616ba367c3b311191a2634483c48287050c3f946c98aa61d62363c1810a111ad6305826c8d67060c28446af82fe129c415469d8d3a2004384469d865e0d1438546998aba0fec2a1468b835e08bc43546858aba1f62341c72f09621cca31dc5471245188631d862085371a2c14d402f8d1600ba1fbc6d307ed1936369864c85c31b9417046478dca2212000c6e500011806371860081eb191c07a46298c8e18a2296c6db0a59182636d86088caf1b6c32b461b8dd6186a337c6990d05196e34c865a85671b2415946698d921b1a332c6c90d5d196636486588c331bdc30c43758dee0dd2296c6d10a59186e367852c892f1ad424b46198d66125a1fbc69d07ed0dd6342837485c319bc17042b38cd20aca14dc665053503d630d80f48c13186407a402f8c1200ba300c601005d1816302802e84f30ca413c49158ada245245ec54d117923fe2a7893e8b6b154447f45178a2e16d2491c32b124915be2a4892285f3152c17c41158ade0452497c489125d228e22088a2838f06bc0e348898a9e222242fc54910bd24c623889308bd708bc2f547db92c21f6a0b6c16d1265260626c83ed084918e613784328c0f181c01745eb8b2216fa10ec639043900062f5800092ff140428484d7031620aa4bec4d3084918d637b863492f71bb42d0497980ee072a4bbc199006917f637b85fc92eb0914177465f8536138c32f86e50d6d25ce40986d492e30ecc18a496f864a)) (q (ReplayFast.packedGroup 6 0x201a0f2cae903ca1c12317c4b1151e2b8a27fc4d90ad22b6451386ad00ca1bec0e5820911490a2e2458579024604fc145843900aa2b22206c1f10e890f96511889884d3241c4108aa683cb2a0c0bb848b0e9607943aa85df0ba6171c2f0874f0eb21d6c3a383370722153c2be823904761d8c2ce88250e9a1b9c37686f107660edc1de8353135a29bc40986a30d2e1d4429983e3062a0ae401e826f081a1d4a0f2ca830e96122c2b881e50eb220cc36485c10baa08e411d81830af229bc3ad874f0e6e0c7c3a6810902060ee42b482d90ea200145278307036601940e6810f024620443a941e595061d2c245854f03ca1d6c2e485cb0e9e1d1c19b83910476060c39b810902061d4400284b10366168c37686f10d461a5c571882d0ea613fc4d0892083cb2a0c3a5854f0b2e13d424585a70afa079411b82390bce18bc1b285310a6615543a884b111361b9c409886b0ea6048c1f2843512661d320f2c57d0b4e2a0c3a5854f09ea06e42458277026215c43a381e50bc618cc3a7864f066e0e4427c874d04d20d4c4d68a6f0ea214c429984b102e216643a986e70fea2962575c8410ea52ba630785cb0eb617843aa85e30e9e074c2b8883315d20c7c1af83530e961d341c8854f09f12ba6382860f0bc21d542f1874f0b96122c541874b066e0e442a7875b0afa13e43a689ad0af21d4429884b10b321bb43518ae30ea609bc21b8137108d2b9e2a6875095cb0ecc55446798cf21a9a571c54d09621fb2570c1ef0e8928be2b582190c060ef42d8481189b22044452440d8ace0fb42d784d302be137c286882b09460a9c20644fd945e0f72097c87b025d13ee2b483b90cfa204c44c81c1110513e62be83b909fa27ec27d84f914b913f637c86ff0fee1a5c2cc84fd07b52b7e2a7888e95bb13ec212490f896215f456e47678ace26023b1c54f0afa0e4444189ed0df118be56f857880cf15a4033821315b618bc4414075836601d2193c74b0e9e1d343a884b1064d1d7e2be8a8314de26b42a2875f0ad61d2c3a787530ea20e44487475f8afa1d7c3b187670eca0e442b3890f89b212c456c890f0b312b762cc856715b92a0e2ab8a8280eb089403a4adf86ca179a307c1d30e8d01d603a8034810b183c04249138726244a56ec4d90dce1fd456c4a278772136456c86b10d5a19bc37d8a27060d2b6e0d38213038520464088ad987da10fc212407580ea072a0e9c1d30e8502de2ab874a80fb02dc03e43d78dde19a43738813087e136444383d70b592b5e0d88ad5824e073200fc01f011d2b3621782728da315f42b384d91136280437382390da10f961378315127e0f9414f8263051d25de1678298840f25dc29a84750a62048c49581c9086a05cc0e680b9006a154c5668745043e081c0cc8103027e0064002807704e12b360f3812312ee14d40e484750a6210d40e680b9048229da4bbcacd12ee11d42bc8ac5024610c421b827106d62b4e4c88828886310c45644ac5824611d453c843504e214fc1b5882892ef2b3423a85790246000c0d981cd039202e45698a79086a2b141fc813f021a059c4bb4ad3824606cc0e481cd01722b3423a8579063e16e402a85df0bc2174c0cb87e5158a10dc1fc87150e9e1d6c3a387510e9a1d641dc854d15a3033c2be89098732209245ac57d121101560d981c902e616e40e6805515a222d42794acd82462b3446ac1b311a92b4629f83ff039216e42794311824611d453c8435062214fc0e64acf820a0012566c4750af2048c5648311159726440e64ac9824611d421b8ac788020012562c28b04e1292652483da958715f42b484b108a6267c26b84dd0a9a166c53886e7057a0b1440989650b612b0623a892b0af128a6133856906520ee451485210a4e249217ac2f50a4e101255fc389076e0f7255ec19f032a089401a8abb80de073a55cc073069a207a480c90110cd2a661c68a98956f0e241db83da956b1f9c44d4739896a1ce2559c06f011d139e27383ff0869281e1378a06911715744454ab18dae212c4514aaf89ae1412556c34b0af12a8621f8aa09547155c1a58a830af211d41398aa292c709dc160846104e2258c5014655848a0a2432a840e955714a421349ed8fde27b2554c0d3154f0cdc1c883dc954b16c441783dc95470b8c1a5807a933f267c2d74a0b8962282a3ecc5090fb20a22550c86b09b2267a54fc36315352a762ab882691db168c29388ec953712044374a998b02167254bc7ef05dd2a562cc881d110d2a4e233886e94cb136453245f58bea0f6a548c3bb076a20aa478c8f10b452a3e35186ed11352a362fb82f28fdb10fc3f648af87f222ba545c2df077e15a426c826712492a261078a87842220aa542c44b09b6141a541c48b150115fe253857e8d5f05fc357882b0aff15fc2cd4a8186be15e253fc4dd09ae20aa447c2d90722223a412c8250b3929f602d882894f70b0422488868ff703243fd4a7988ea10e253bc5b902e608d253ac10f085129ce17889ef93de0a224eec2c1072215f42cc86ed0dde1bc433a86690d2e14044f583e309ba135c06289dc93e312c412589f0945f28bc3484a718962114c4794a6f86a629b6245857894d7091c1414a69801e0b1453187d90a0d299e26c820f022229964358811085128b6224826709b628b2531c44904ce0a1a530c69704f20bba52fc07311a2) (q (ReplayFast.packedGroup 6 0x1d6c2f085a1041210ac41681cb00ee0012416c1af0e8a082c3a345a180a61d242ef874f0afa153c1c888c1072215f42438053105a134c3af85a105d601dc139831d076616c42b387528b43121c1c8882d09a61d7c382857d0ea6001419d854f020a040c3a887370496110c25f85a0905b1c142be882d0b5d20ee1758077063920b62be833b104b147432748238aae2ab2410c1af11c11d7e0918311086a14c42bc42c3858603541f1471985860f82354c05b0009063e22183ed031d1a961dc88830a460c1205cc1cd0172072224bc4d50292125a33cc9930a85198e33786a6881b103438a45a18b421bb433a86a313e918fe10387528c6719d44bd45a38aa2234a2cfc6ed0d462b8a278c399019e13c209ac1350e0915ee47d859a86df1a9403e41358b9617243a780530e9204d424085c10eb22b9c3a884750ea6171c3aa836f0e9609cc307843d0b3e06cc025805b039608bc3a287470b06034c2bd459f8b82172c3ac813508ea014c13987490b921d3c1a0860f0aee00140d8811b085620a411785bb0e8a0c5450782d70e96160c1c8864e8af71534258859b0dda1a8c1f684050492234c37786690de21a5c1608341114227e42bd8a5309aa136c38c83b31522283c38d457b81920e64278c3e3104601f209ac5c90b8e172c029860f0e9e04d42a285310a6a155c2aa86c912421d2c3a887530e921d541b7c337096210fc4f888d30a4619e209ac5cb026a1d1a187c4b113fa2b8a09ac579063e172c2e4874f0c1e171c2e0805301a61d243ac8755058204d41a5874b0a9e0e44416868f0d221fd43fb859d0a3214842c18745045e06bc0e481cb021e048c18787530bd611244be41358b9617243a780530e92171c3aa85c10eb2034c2bc831f0c1e0dbc09a83990e2a016c002849f836223ba215c1b10cc50a2e20b853f01fa09a6002804b039507964eb8308826b0b041f186910fee01f4086c4b9096220ea03ec5a30a22167a029c07d00a617043ad405380fa1d643ad85c90e9e171c3aa810d15061d2c2a7807d0eb61c140f2848b0722014c3a68353135a29bc44987510a6214d429985cb096224843a3875301a60fb421f813512da07240e5810f023e00d400c82690b3227b437884d30d2e2b942df42698a32148c13483150b7e0994269842b0d52140a134c3370722153c1d9831315520a5448d869080a71c140868a830e960cdc1c8854f00fa1d6c0f282ff0b961d1c06981350516167428c8053076609a2029c57b0b0616fc029874485171c1416c86ed0cea2782029c1af0392072c091811f00a613c424f81ec826b082411787450b0618fa086c07d0c1e172c3ad407d8e0a01f42be87590baa1d3c3648a6f0e9a0cb41dc85890e8a144454185d70e961d1c069888f0c6501f6382807d0c1e25dc086874d15de04d43ac874307720cb42b588210db504d619688f4821b01f43a1856b0c1e25dc1e981e509160d4c4d68aa314de21d43a8874b0a6214cc36485e107221d5425885990dce204c40487530ebe06fc489407d92ee0f4c2d3870503ca122c541807d0e96043409a874d06a629bc4868533032e2bc403c80bd062d04d6382897700fa0794541874b021a0cdc245856907720b6447a87590ba61d54412875105161d4c26c89fb0dfe19bc44c8065132604d40e648258e0a25dc541874b066e23d43ac85d30eaa122c17f88250af20b641dc85690aa222043a984d909fe0fb450c89fa91030bfc245812311b2134c56281b300960732145c12307f226ec46c410d89162a0c1e985a7066e04343a2828b0b2e23d42f3874d06a626b45378533035e2bcc03b8079000a21ec08d801911020722579c1af038e0c5c0e5822d006a0f3c00c82d1053a2572145c6c914de1d341dc83370e8e1d6406985d305161d543a984d913f61bfc34b83dd111f0e4c121c1f90e29043612186c914de1d343a3898f0e02191408642438a9e0e442ce86f30c8a1d1c086c20b01a608f203ec9770e0a07942458aef048601f40868993149e04240818aef066e17845418123111e001403b82410395043603e833711ea264c245874d149e26b408d810c8487090c0ca819f1326072408d807500092bc6537853512d92bbe541874a95db12e444d4ae9835e087c564c1c9154f048c3a9407d8bae1d62029c05300f92096364874d0ad220943a54aa1833e0892447c875111e1eb43d48a230f55293e0e4813f00320892513c3650e9d25de5278a830b4e122c513874f0bbe0d942f1886f0af214c429a8753024629dc21a81c9039a08ac27980b9053e00d4131801912ed29de09184350392073405c8a76951f01545674a4f8e9e178c3074a2783ca1d3c24585df06ca21bc2bc85350d921d443aa8a238ace1364258843f1226140c10486c103921fd40878ad891b315a440389250a7e236250cc6f9034a186a4f6c4b10722140c40e8598901309bc31c88090629268621f84d9143121de01b80d5047a08240e4896d10ed083e2b3820f09c216ba499c1f90e8913f6067839309f9244e2be84b1154113de19083910a9e0ee42be86ed0d261bec2cc83db09ee27ea47dc5830e8923d62b48825877209a2410c2d91225204610989828ec715342588a008c5f153431743e5873a193a134c2d904d202041f288fa84d30cb4134464f8a9e23d2319c3dd13da1a4227fc2d90ada0ee427f84d9021e) (ReplayFast.packedGroup 6 0x1d2c43a888f04960bd4520875911261c540ff874713661d140d78239039202e4104803510d616cc01b85230b0a1b940bf80d30a0d08ee10784d900b61d4403f806702e2004439180fd05820d0413b83d30b4e1ac43fa865b0d2e1b0444385070962129425986c90eb2075c3a5824b05ea0a2438a800d010607fc529874702fe1b9211cc1af023e08ac0e4420f80b61d4403f806702e2004439180fd05fe0b041a085710ea611d43af882309a61d2c447826d0d261b1437d85070a0220cc0bf8239031a08ec25284b30dca26a207ec27709ea1d34138883f0ea611d4091892b087210dc02a853f1051016e008872302e209dc033848100b61d34138883f115e1d4a02dc06700221c8c2408171058215c427a88230e96016c28885230afa162441987590e8a09a43a984d901a6141c0c1883881a71b0c3f789890485016e00887230902208c3a5857100b620cc3ac820f01a605c4160834100ce13d41348753110e03f436083e310260e4c4d989330e2909a654d855504d1083e03380110e462a6c2aa84f5041e1d4c134c123151e0c42107c06700221c8c2b8848110461d2c02d883301a605c4160834109b203f41f083e3071e042439b81830952141c36086cb102619144d9820f0e8a1b940d7887681fb13643478695102619a443582390a0d016e008872302e20d042a788c113b900460b8834100220774230874700b6175c3ac857d085a09a429c81810e6e0e1c3a6882301fa14da1c3c2c104ee13d42d382ff107e09c43a9838707f21bfc49f865b09922934144453984d210b40ee874700b6175c3ac857d02e21184160834104ee14e407e874d04e220fc1c38a1d0ea503f603381dd0e8e016c2eb8759094609a421685790afa05c4230801105820d04411874b072215dc122841701fa0fe42ff457787220b041a08a7281fb105c07e83f9000a1d4c41d8567110114e613481dd0e8e016c2eb87590afa05c4230801105820d0428486c10d8a204c32b88c704ca0e1c3a688230a6f1d2c2a789dc870f20fc4fd875309a624da134c06700b610b42bc81dd0e8e175c3ac857d02e2118400882c1068209dc3a88ae7111e12c43a5853910460e541c3874d04e215a441f83b90ea6280c4b184d3024e10cc1f5853f0a6e186410482688a6f11841a0818b14fe101c06286a70d2e294a216c1dd0e8e175c3ac81710aaa02dc4478750882306bc3a2405b8a6e234c0b880110682019c2ba857708222a4c3a88ae7111e12c43a5853907321c54216874d05c6194402d8ac6885b234c0b88341002215dc03385370aea104454987510962223c3a5857d08c20b0413b82ff0ad20ee41388a0309a610b429e82e713be10ea216c8d302e20d04008857700ce14dc2ba841115262b9c3a884b10a720e6438a888f0e9601fc328853f085a29f229cc57d058226e41dc8a5c882315f409882c104ee0f4c27a85a7091e1d4c139856709b220fc3a6891100ee14e429e8411062a262c1d9837710620bf41c8874a8a7314e4171874b140a12e450a87368cab27bc17745399322150a29bc8d302e209dc03383d30b4e14dc29785390aee19443a98273107e1d3418a837d131519462be817108c20044160834100ce2a4c3a88ae7111e12c43a586550fb2142412286c305fa1fdc3284655896215f423082c104ee238417f89b90706195417e48e18afa1d341388569077213e4501839909a61c5421d805b13bd23661cc81fa91a707742b888328c330b043ec850904961b043a588130696220c3a6432783fa1cda0b8c5710c321d2439181dd02e20c7c1af83530e961d3447a883282e318643a4872303ba15c40b8874b114210f423f89e910661d442b384d9064e2b64355884d90962b8a193c4b10266140c4268ae282e318643a4872303ba15c41768171087a11fc4f4875110ea1364419857d0722243c09989ec82e30bb403386190e921c8c0ee874707a613d42d385d710de15e43ac8ae70ea214c429a85330afa0e4419381710ea6243c0998a229143155c54047f38392150418a461980fe014c3a441d790460b8c1a5848108ea09cc5078a571315019e03f81d7028e014c0338748828f1d5c0ed874280cf09dc0eb807f0c1e13d445085d70eb215f43a188d3028e1d2c05b8aa30e9a09c40338751096213d42be80670ea2114c57383b90ad60b041a08a0309a610cc53c810114ba001424ec39900b61c52033c5a707f210dc49f8433021e0474002849d00ce0b9c2a181b70e89051e2b5857d05820d042a7888f07221d4446085990dce1bb437786f1102619d4334869707b627ac1db83bd05e20bcc12682470a4e0b744df8a7f02122abc30c85af0e6e05740a387f291a701fc30788a10bae1d641a081d70ea6112441f874d10461d2c2a7888f13ba1d44460c4b9107122860eb84750ea620fc3a6848105820d0403f860f0ea22a8c3a5888f05ea1b6c3ac489387da28aa0ebc74303ae1c8a447c57d13e120fe22484d914510bd60648393107e233a136c24b0aa20b0422986570cea1a8c141826d05ea0e144db487d90fa2582440c4d9076620c23fdc401023a10d22d0c5e10c1e1c142ef85d3026a014c2d0874f0e9a1d6c3ac87490682127c00288f50e9615f41dc81b300b6012c0e5820911061bfc34b87fb0e291c2e221870a893f000c24f482d829218622d0c48710461d2c2e98759026a)))) (q (q (ReplayFast.packedGroup 6 0x235e032830a91a701ac0e648c78fd215ca350c6a10ae5214e2a6839110a60fba0c3c18704791eee143874e84871eec12187b4918302e411c803491630d941a78270915f11cc31c48ab8ea21c8c22c87569153153c2a6879a8cbb19743f648a78ad21d32450c747112707443a1488f8fea204c52c89ab04ca25c20b4c16909e522360ef874691030a64148847304e91e163aa81890e451e0e2be88828efb1df43c187770f0a20fc3c047c58eaa21ac3a947318e621f143dd844b0f791f1622284550f891cc63978733087e1cc222dc45b08aa11843c6445b8f7a116c3c848778962103a0c5c35706d609c2007c00f120905f60c5817d0dc91d7e3af86d6909f25cc441465d89b226320a9c65d02a521062a8824b0fc520a622085728fb30e4419a89688c4f153425f862682cb16c40b285ac8d7b00bc35e475f8fde1fdc3ec460d85d622a2034c6070c1a01a2335c399019e0ee41948aa48c9b121445046058ad626fa27fc32109fd0f5e2b383d68c03062c414427988ea1d7a135c3910a9e15f42ce86e7102627ec190867d05b215a41dc83050dda19d417786f10d2e09e44418165113202bc1ee83db00761814326826b054e180433584d905911abe0c686ae900f15a440340d38aaa034a416c56714cd20a62308a6890370c8448347ff8aa226f23f1c461109d1a962b486a489f70c8427d47d98a9e22aa365c54d14e119462b68a2c8c33159c40d460f8a9a27fa2d1c569124906562b68194861f153418745778a9a243a29cc32115bd14de2c38a8a89930d54453449f82fa2a1224ec43f11cd12662a689f6885b153c4e4415b8aba056a1f7c4430b450f1e2b58ada87130fe44d14259899a09621c3c325111905c60b8872281ff03fc096404b8096023a147c32305b215441f684430496235a00ec25b051e0a5401f801c86230b042248282861301fc307428b8d1a0f1a143c749107e1d32121c78d107e1ea20fec44904ce065633e87f514760c220aec12303ad03f608d8004818b048c0e4842b035501d610f81af0391019e23b812304de057421b819f032a03f2008c1030009003600881710e46019c3ab81e10e8e00343a480c500ea0ac43a8415d824611dc143884081030ee41db8a0880eb1d5c25180810e96152c0fe855f068601fc1888753088e01d44b3810f02361b543fa8813084a10a4290826513f616b43a683b3048503163a481fd0eae157c1a1807f05161d441888753088e03143a5854b12ce1b5436e87f5102619a403a85010a06043c15f82c7084a14841f985ad0b5e057437240c58eae0d0c062808080eb041403a43118246230c24f80758622067c0ca8075159d0c4624181ab149d0a2e3a481fd0abe152422885730dba19a4281817705161d4c09184771326293a145c4510a92157c46f42878a7e048c23b8a4e83fb136414387530a7e048c23b81fc850f134c26c8753024611dc21a40c58946120c06287590afa151c0828005036612742cc86ed101e259c3a9812303fb07245508a4e818b265417283a50d0a0d2412d858d0aba128c0f987450b12031408280050366150a062c74d0772120c2af83eb0a7e0fe43a98275088e13644fd8a030dfa0ae43328293084a0064087895681031d5c1a180810e2a032406281f303fa1d1439b82870ea2120c12d855b04820a2a143c5890abe152422882b1050e15cc1c483970daa1b744098669076227041d0818514fe20ac1f7882c85eb120c20b42878abe152422885730daa1b7c3fa869707ba0ecc1dc874d06921ffc132826f14b21d4a134c4b502f6140a0adc25b090622c2062c7570abe1d642be83990a8e22f4062859c81031d5c2af81ff0eb215f42a38081117a226c062c7510dda1574241825b101e105c4b3808387f21d4a040c09d050d0036008875703c21d1c1a181710e46019c00680c50192020c06880810e2a056c0f8874504d207fc143c75904db12e40fd42698b1220fc3a68277083209cc26c875708ba0b042af888714061b041d9881310762584104823b885600120adc2770ea607c43a2815b04d21d420adc58908ba0b042af85490ae61b5436f867d1026196c4e08289050e092435a83b913f60c1c16f8a7e801b1d5c22e855f0686056c13687510a9215cc158823b04ca0032158c4b1096a0ab6193875884db1d4c13b82698246075c082827104bf2354002400d85821b7c36e865b0d2e19a4143828307c60f84280800d055a0edc1de8a7e84771d4c091845d0582157c0eb87510a9215cc36f86dd0cb61a5c33483e10a020ef426984d709ba10ec51e853f006e255a0adc75708ba0b0413b855f083220fc139874d0476259c2a387590a26144426c81ff03fa1c5439b825f0dfe1bf434b86650cd20f843f18425110e141c0ad84a9030a1b9212fc4d910d616b410483b30856090e41d8004847713643ab855f0daa1b7c36e88130d2e19a41f183e1110e141c15883b7077a08ec3ac84b911b108ee0f981fd0e8a1cdc4e08185095220aa107c3930db5075e2358a1282e3078c3ab40fd8a7e016a069c3f9086624fc14f849904bd016e112896d00690046008817100ce13d403f872301fa016c21e844908a61d4c3a881230ebe1554547405b82e2016c3a880d30d92223c05b40d380b61d4410783ed0ace136411d8425021e01fc033817100221c8c07e82c1068209dc1e985a703ae) (ReplayFast.packedGroup 6 0x9cc0968a7d04e612142f341a58e4629a410085530af2174c0d28419152611cc43a874b13d21d543a8824b0666210416087370a5a1d341dc82d914920e4c4cb452d887a01cc53e8265159a0a0c0e68653102626d20d2c5530ba615e43a9874b0eaa26143a680f105b211fc43a875107da13fc0d281af0e8a29c42c4852c930b154c2e987550ea615e44c28a7d0e8a099413989b308fe1bf43a8866514b129f60398910815f02bc1834a738a961d2a538c745131e1d32534ca670e8d0aa615487e11055296e03982e31326296c0e541f783ee1cda080c1af00e60b8c49080050202295a24cc3ed088a1262367c6cf0c9d299e3cd8756930b01cc4c280f7124129861dc830694af163c2ad8542936b15040d783170e8a0ecc4da420184021d6a50ac5f30b390806100874e893b21ec00242f38902121c3da849d0f7108061798a150402022c43087470ea60d8c1b58357063e262c340c74d0e921d2c38a83b90d01293e41f879e81e30a1c3aa40b5816a03c411a424384861ef2179c2f30e9d25ee409897a949b11042f94a4b8d2e1b7a520c697102d0bce179874692f719f43fa83050a46149c2d8897b084d0bce17987569287290452387530e921d3422682670ae6250c1854a478a8e1d6250cc44d04ce2862179c08b05e529061dc874c925329043a942f385e624a41b0874a92530bcc49483b914961d32494c2f304020c7c49485110a2a1d4c3a4874b089a0d343a682671452017450c830509be138438a85b10cfa033c108868f05522afc38c882a925308043a982f3148e292c18f86a58e921c543a68267089a033c50c857314521b5436f84df09c219f434b86a512521c641548a8694970d343a54a4794462852520c7490e8a1d34133844d1432263a51ec387128628f2509ca130e990bce04582f2947b15cc2208a3b959e1d42179c9c705e628544c98355063e073408d898b0e9a0ee416c84fd89fa1c524e3c54b0ead0bce176836d00e6080450a831f1476271c0d7875705e6082c3a249c785da080450a8a3b06da01cc18f81cb04121d5c179c2730ea61d2422685730daa1b5c40987ef138e0bcc1c98714938f0b5c29189c7063928ee176836d145b01cc511c057143b264c07e81cc936b16244da467f8aa219fa50cc6ff0df619bc40783050a2a15ca340c267019e0e4c34087a2942b1d3c50482010eae1d6c3a9835706d60d8c3a682870e961d542e98a1384d61d6233fc24b0cfd28462c18538930b06bc4908985039505ae3d783630f2d03fe0b580fe94131e6c3a3417382e62602502c54908b215ca501c0cf121127c61dc838684031d1c100874e929b1b542b941d78e9a1d241388a5303ae1a4c3a8880f0add080610089f102460c7c3ad89f70e9a0ee44a689f70e9a048c2b8831f06da1d2c00d84770a9627f409f86d50ae6280c3a2820b0e7601940e68ad70355280e09181af124202e40358197159e27fe4ff875493ef048c4efc07311aa277a4a6c3610e9209c40eb87510a92115c2b986d50cfa204c4c789f70e8a148c4a6892093ff11443a849fd877219f44098387131e0194490874493ef0ee409188830b5a082426981c90a7e26024f8c9f10e8d1c66066871893e31e6c10047a38772291a3cdc1df0e4519ae2be866a8e770ee44c1880511311a6e1dc898f0df21bfc3fb866f11321e8c39d88670f35080610084310ead10e621b843907fe05a2218c123031611d42184201863e27843ab836304021d3c3a3875b0e9a1d2c38a83b9019e0e4c1ee868f0d3619f440986451132263c0328745035e072c10487830eb2174c3c2823c84030d8c0c5836b0e9e1d6c391874d0e921d2c13587590402174c39b875501a621043a849ef82a2042a4f6c24b152d27ae16c86f90dfe1fbc3378a6081a7119c06949e186ae1d5a4efc99315aa00124eec0e30c2526ee20089ba914f229c3ad49d7824628e24e7c51d0a32193a4e4c0eb01be00d24dfc07310f126f61ab8a9a8b6f16dc18a485b8a3a146c287840510b60bda2dac4b50b691f960cb87e48f4301743d049bb824e10da4acc94712b126e600d884681e300cc07849b7802e00d24d4c1891465268e1ab8994929f047c13986cd129d0f9e1b4899500e629bc2bc827311a20c6c2a083e7118a04ec04749958246252c29a88c493230a7c1318918931b11d42458272886310dc21c853f039a01ac2184931824611d44a58ac1121a14d44988271017224bc01a498b80ae00123e5c7cb104504b62bc85350a6623140e5831702de02f409680350006005c50847cb957210be217899311891c463e585670ad21eaa386c7110ace1c324c4c33d139d260621d889d086913a623884e908711f1e3e385610ac61eaa3e3c7af0ada1f1a1fcc3f90cf125f6175800485930b241ed497187fa150a37ac1af0de91f2e4b887ca92f7043c4bbc209039d25c62b687b292c713a421a493785c624da267c3f9099e222a3f8c7f1080900fe01f8043027d255e23a84730e51252e23a8578926f0d24342493394960732495c51b0a1e12d4492c455080d0aa61ee82a907c124860d781cc904f11d4413431184ce0c4248dc10f1295244e2a384b108a21f62487c2c108920e442a7857d1529241e1338304920b160c18748f5896e0e7c03e48ef8972166a473c1131301238617380048c67153c12584b10c660bba46cc1f30e89)) (q (ReplayFast.packedGroup 6 0x694348887513da1d4238bc5d30eaa154c537857915361d2421e88750ea2092c1f681f90e8a28ac4d946f788ea2432367c69b0e8d1ac622088e48d371f54296c0410e85103e4f1859888131024289840e88f310040da8a5688e7291c3ab40b589b202d21f0c6b514d50bce53f8a3f0b5d098e199874884870ee423c4211808208064508722834b174c069413b84a22592096c6770a421fc207ec9930c250106020875a816b1fd440984250a4226aa051c55110850106096820101462a6c12180b50f021dfc07e87790082006c139877714fa0a3c3bd40fd84862a745418487034901061218a9b008209d4108824300821dec3bc8a9b0efe1e041478776816b080409680a304862a6c07e87b50f6e02d43d38263002a006c3c5828f0f322a74243813b05e61ee435686fb13661dc4144c1af1181098e100812d0146090c07e80b50f6e098c54e8a83090e1eec3dc4263848602d413a8a9b0f32098c108878a84c7090c05a87a715361ed414787b6816b29f405a8041003609ca121c9f7126103f6051812d04021d4c131874b0486002400a801b04e61d2453e833301fa1a02131ca9d150602d4243864c848704b405182011536010413a82110e961d3454d87510ea60a3c3a44041953601cc53e808f131a09cc2bc85350a66184c18b803100820f3c48c829d04c503f6100812d145a028c54d8a2300ca01ac037803504721d1410583e1121a090c21e80fd0f561e5c3c487ad04960b044d986f705110f8611c87450b122a6c2e983e100221a6a1f0c7ab0f521e5c3c480050f62040c42984bf0e790846245884681fb0ee44c7873b0dfe1e7433780fc82e7121c1f040fd913203f2051c0a30e9d02d6039871c81471d1c3ab80b5025a291c05189f702e61d341dc832b042105ce02e852c814702d40b980a308e61906195874c88e71d341dc8a4704231c545688758814702d40b980a300ba1f6a051c05d016a05cc096874d0772028c00a801b1252250c03281c7006a015c11688550009028e05a81730e9a0ee4523812d00ae028c0328753147a1d2a051c201014505ce096820100e628b4430883502e6075e19a874a82e7291c3a587150eb20e442be86cf140502d605a874681b71134133821081730f745258572816b036c05a8757025a27dc3a683b90e2a033c4c98123039a02e40e4806b03ae00540028035080205ca0ebc123039208240e6806b01720cac3f2875503ae11dc09f8acf02ee1d4411e86410add036e100812d016a27dc09180db14721ebc032806b0f420ee409182d906420c1c40186fb131e1d140d7880709a62b1c4c040db80ba048c53987db0e9a1d2c4fe83b905b21b542b984730ea215bc22b87550e92006c3f280db156511ce0918993101a134c403410180e6235450e40b58eae02d42ac855b0a6614d410081010ea21c643a9844107da01cc53e8317039a09941d9810f084e1d2c38a86b1066a2902080c0b50ab615140968201145a1f6c3a6858f020215cc220875282030ee413a855b0daa19f4409898f0202006c38b806500de0e1c183876d0a4608e401a879d135611cc3cf47178a6a277404741018daa204c4c7858f07721d4c22081008b1f15643a842958036096c241829487c3065c09f410183ee099c0fc876a81fb0c2c1338786816b04b410081010b1e006c07e80b504ea1d5c3a9874d0e2a152422083b90656033c2b986d50dbe204c34b8a7107c206bc15c8717052e1df6244875488e71224239471d90c220d224ec19709391c6620188750e9a0ee43ab87530fb611042b9874b0e2a290436f40b581fa04b42c7801b0202100c100807314fa21840478265106a21d405a810f0eae1d4c3a583ed08820cd4213880b0ae51a964058426816b248405a81ce81fb04b40808057102a017402b840310ea1d5c3a9874d0e961f6c22085730daa03f44fe458f820208041398a7d0eae1d4c3a4874d0fbe152422082670772084638e8572820304b4100877d0422040413a87510553006c2418105052e00144c9806b011e0104309410184021d4400d8073011e104c05a82a900b20402209c0731326072a154c483003601cc04781af0b1e184c020829900c2104c0288542842308041398a7d0e9a0ee43ab87530e921c543ef844d04ce286406786a5145207dc28884df09c21a3c2d8871904220aa23bec12d0efa1d4240ac07314391df602b8ace8e3b07dc36a464d81e21d4a096c12d0e9d11e61908816825b04b43a341f78cfa235c4bd41a584e61df453e877a825b29a40968a9d034a179c23684790c9a09cc55c87590e9a1d242be8ae707720ca4501871e834b0804534812d034a174c54e871d08321d344f487850eaa0ee419481f714e21bfc34b8a53019e1c7e02e871483ef174c3aa8419153a27a416081a50e9a0ca45498751087a07e438a80cf14a61a5433481f70a111c762e987850e3a1d14538820b0e02191402e88150e291c7654e85d30ea603c423f87510eaa13643c2874d087a06bc38b86c10a0607de25a81f68e2f13643fa881315b2232c45246538e3a1c7c41f8716834b01640808a5a825b1d2c09681a5142504b61008a69025a2a4c0d2807314fa179c137846d0af214d429981cb062e08241d9874b0ea21d243ac8391124e23342fb86fe825b080453481a5025a14b6509874a890b09ac3a6447385a20a5a096c07314fa) (q (ReplayFast.packedGroup 6 0x262c38a86cf0181022e021854b089a0ce42b986d50e0a174c13083510e9a099c0388755011603062ec87588117010c130870506a21d342a58339089a15cc36a826703ee1b5c3fb802b0d9e022c38a404380561c142e982610b4e0bb411b80c10246010c065879302d30d9c23b801b147204fc035806f159e065c0b4889109e600d414f82cf12b905a623b89d50009032e17682370b4e0984021812f024609dc51c807300d61d3413882d9064605743df824b051e1f3422981690196148400885b50e7d0a3e2388235937600120b4c27704e2057411a87be8197204c2d784d313020fac2fe899b0a2d010e09183690bbe1cec4ca8ac108ea252c13885310a6a006c3758a77027e05a4460804313210306015870504c20bb406080cb0ead071e0e382028197177c39d85d510ea032c13a828f0f1a1e443ca869b0f1d0a3e39d8369091626e2065c36907ce01cc0658535129e0732060c0c10ead08d633880a283ef14843fa85a903ed063603988d1027721844be408b8116288a060c27704e600ac38282610e76175406580c10f821f2406bc28f0f61032e1b483e70a662342060c7530afa0bb4130870500561cec43a85df0ba60f4c06087a90f7a0b64191826709b2112436885370d0201c42d184b70c2a18f436086e707861b3c357823d0a0e00ec06b40c18d360a3c3d6402b8e0a174c1308a670baa1d642a7857d00561d742ef80c102761ca4397868312ae1ccc4d7889b0a661b9c37986ed0992204c32286750e5a16bc49384d309ae13744ea80cb13161c4a065c2d90a9e0e7417b825112ca032c0c6823c827703041308a670bbe1d7420c85d50eb215f42a787510e921d543c289e9135e1154258899f0a62134c26b84dd0c7227543a682d9131604ec38a40c18e4609dc1308a670bbe1d742ea87590afa116c3a887550f0a12c44cf84dd046a1d340398ad7049615f44c587150d9e1b9c37986ed0d96204c3228675057a0b1411e888901820bca11ac7550f0a2b0a015c75314ce098438283690baa1d642a7802b046a21bc23f8748846b299c3a8869b03eb177c3aa402b94ce098438283690ec221bc21e85df04ee09cc2d3823705da153c015807312d623441e5854105d623140e5806102de08d40fa82dc805715f42a785d304c20f4c300872d0e661a0416c832304ce1364368886b0a6e185403885a3096e1bf431e86c10dce0f0c33286cf0d5e0aac11e802b01ad18062be854f0e9a1d5416c832304ce13643688601105a168c25b84a712c91d8613b827314ce09841b487610a6623443a8828f0e991d862bc85df091d1d761b48a92830f238c370413b873a1b3c37386f30dda204c3228675124e061c09d82f68e770da454d471990d625cc4b345a98b52108a38bc489106d061e06581868d3710fc34d46cf8a9e1ff2366c3390ae51a6e25886d080ab048c4a5834f116229e402a8ad28d0315f42a7844910d61b4437c84b7094e1fdc323838b0b390aae13384d9089214dc283850308460aac16283f3105519b603580048c9b1b345338367003619322e9c20d0ba61d0a335c4d9087e1d8a329c121023a1b34326c04b0009174e2e9870485bb1d4c39b82dd0ea9142e3a9850b0ea9174e1058745035e08240e581c900d603dc002458783be1d5a285c4d90a161d22296c4b909b22802285c32304ce24ec50d8428893b12d432e42dd89721b42130c2610e9d098e38282dd04c509862d3823704c2010416ec705001a077416ac7550b421c8a164c2eb00ee0c5a15ac00d0ea90986130826383c21d5a130c0410e0908462f886e50cda0b220d2c2db05ba0262054c5230b0a02a2097ca730ead038e2c383b70b610106020875a80e313643fa881314a101063a7874701c601c410880410d360d8c2ab8827034a09d43ac8743041a098400d848b025e0a5c285887b106909863a687490cd61c7a0d2c2b51045038e03882110082156c34d8363104e174c0d280e3025e19320fcc6530e3504be1b1801b091623f414b8257025d038e0d2855b14de283c40f8a9b01760f3c14e83a504c22912038c74b0e8e084436780e3008207e42f387590722153c135895b0dce204c3a1820d124e0ecc3a6836b0916006c537860d0a660c5c038849c83f31b3c07181f9041a284c108835715361d642be83910a9e256c37386ed0c5a204c33a89270b5e0ecc269852d04c60b52296c475090e1f1216ac5790a6214cc18b83150e921d440328273049610d4177810f0a56070a0fcc0410ed209ac3b0835703f10ad624385e684871f543a141f9808208442a7839112b61bb433a8a9b0eca23343ae40e381c61d2a0d2c98d10d9038e0718746825f0b540198043025e00fa071c6cf0aa60844071832106661daa071c52d041a084436780e30d02174c37b81a50e9a1d541218752834b174c10680cf0726154c38c40e38a5a083410886cf0eee174c37b871704ea1c542e981f9034a1d343a2801b091623f439d829700ca0ad416a80e3011d1c5e10886cf0eee174c37b87150e2e1d4a3bbc35706d6062c0d2c7150e9a1d244e181f914e21bfc37e866f0cd21e8c1338753034a174c3a887718eaa1ace22984b505821aca3b5c74d14de1d22121c8a5105e090a38cc75514de2a6c3a488750ea2236c125868f0d22204c3f7893d0f891a061c9809d06ae0dac0c586810e9a1d243a982d90486) (ReplayFast.packedGroup 6 0x10de35d8966886303dc510404181da272402043cd8b7e17241e644278ac6099c2268426885f1af427244118a7616fa1ffc39911b50d6e0d989788043008405040c191760302091c12309d106b60d682bd0eb50cee2c7875886271b243ab430d8a660c5c2ff831c85ef0a6444e8290857b078415e401980320a4a16dc22f03910b562238424857b03f43ab4135858e0f8a07ec07f026a03f20d6c1e100a505160d68145112d0a262a48457065e15ca13cc75304de1d32131c74b0057014c2af802a846b1364054422d8afa23aa029c0530ead082e2c48091077a22540f54055952609ca029c05500a601fc13185d50e9d077626184af0ccd07461c582db0c9d01563ab805300aa0772060c4cd082d02961f9842280ab03041ad80550aaa02940e841f5941e1d32060c0c100a607760e8807f0b4e08dc2d085e683a303f402940dd821e1d9a02ac7590ea201540298237061101560ee81d100a601fc06e805505aa169c11b84f50bcd01562ab807f0ea6015439140dd80a601fc31781f501b907760ee8052840f027402f41d180a601fc06080dd84c61d3a060c5df0181032e2a684bf120103063a580690ea902ae08287be8117119411a40538eae169c11b87050156030454d870500a6030411b85a701ba0104045875d0ea5022e2d3823701ba010406585a7046e0374020872303ea15f420c85a7046e037402084f509b206240e8844b0e86022c139874915721d3413382f7040e10a4211810f0a26149c1f98a01096e082c3e280710dfe1b043378507058a259402c830d00ca2b2a105c209041610440e4420789b215f43fa86ad0d821bec28185071356129c25b82c512c9030638280530ea2169c11b80dd0082030406540dd8b4e159c2b588a70ea61f2c3a140c18aae03742ef80c10c5e1d5206ec2370402169c2ef8a9d0f0a1d5421e866b0ea627a43e588a70e9a12c42a6857d0ec6166c4798ac309ae16ac37382bd058a0824105867d15121d1416f81af03960194186827b060d014e029874a81570d5c1b488a700810296240857880a71d5c029856b0ace147428780690b4e1c143aa8743114e1d4c039835708da177c56b857914fa1d3c299826f062e1d244c583b3066613f2034c0a503c20372023c0ab008e01a2031c09d00c5037606e80a5001a1d3c2ea875681fb077439140dd814a01fc27a85a7046e014c28c851d0ace15ac2af87590eae1d0c3a988a701fa1c8c23a80dd0bce0154298853514ed037609188d5040e09e423a84f5035e08e4490828909e600fc1ff8acf126610dc3a886f704de0c4c06e874907d20cec1c1863281fb0774052c0530abe15ac2b385a7014a1c143ab85d50aa61d0c3a988a700e60d5c488842f0af10296029855f0ad6159c2d38705014a03f20a5c431129503f63ab87430e461d4c4d188a6814b1c1407e80530ad6159c28d85190a3e143c27a85a7046e062411687450eb2161c3a984450ea212c422a88e90c1e1d8c47986e70de61bb426b84dd0c6a191435181eb112e08f41f880a5029600ec31144458eba179a116c1890a3a146428787590b0e1d0c3a988a7035e23240398357045a08ac56b8a930ea2262c25884550e2a0e7432788f310b60ae4122827f0e9209bc21fc9b7052103f6029820b0e8a08242b585690ace169c21f84450e8606bc46481c901fa1cb2222c7070e1a2084381443f80a6082c3a28209046e1c144508569035e23243a643c383020f0a1fcc54f0fb10d3e197834e87cf15741fc432389520c8a155c32105550f1e19489ea878b10fc32e43c3888a12721b2c54d117d01562ef8054816b159c05a40718ace01c21a7c56d143107f62b681fc8647162c24b42f7889620b216ec54b0d990aae2b487a28553159c473429f8a9a21da147c54b1291063e2b6818e84c30d24503424388ca133a111c557104d074e032893a82d3088c38a40fd82461eaa060c7050ea60da44a540a38d1a0f12045c36508fe21ba029c02b03c21d5c13080cb046e00ac03f81dd0e4616843aa830904c2153c02984750246015429885350aaa10d40e4875109a6082425880fc80a700ac11b8309132608dc01587530afa153c03f81dd0e46014c3a4833b0b421d5418482610d361d4454d834f0e9a099c045810f0392073410480650f8a201449d408b8e92099c224850b11ba2992015c02b048609842e9802b0146074c1b4875d0bbe175404584750af2151429887510eaa1d640608749003605a20fbc2b9123106361e3874482d315f4258826111361b9c40985af09a6194c21a40fd8afa29542d740c184c21d743a885df0eaa114c2ea89e50eb1028e015824304c2177c3aa87530116028c130836915360302065c5d50eb1030617688750ea21a6c3ac85d504c1028e01581d2811700ac021c237040100ae13085a705da1c1401580430116048c05181690e91028e09189df067209dc2a5874d04e205743a884570d9a1b5c3f780a28153060c518408b808600ac38285d304c2022c3a48367003602a4039808f01da03f2054c01b04c20d9c3a9854b0ae20f4c176874d04ea0c9415487170fae1d443aa857309b21c6434d86d50dae162440987ef0e8a16cc11c864d0006018404e80a88117010c3a9854b00561c142e982770672113413985730daa1b5c3fb808b018206343a640c18cfa0984133807103ee24ec3aa806510c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc1e386710d1e19bc3a482ef07b60aac00d847712bd1a262b281d503b2076c3a587050e461d1c344869b0e921ddc1448a3a8eef07543a386d5102620443c1874503e61d6234dc32b000a04740818199159e1cdc3aa87510ade12d422886d50a32287a344c1db00b21c12328c5490a961d2c382872310fe20d201dc03b07b517be2f7868889d70cfc2b9417f82fe1942090c4eb02421a6a3b4c561089615241f684b50fd228123b2c083086910be19f84571429016e112895500b501062c580730082184a0b1c163085d19763f7884b13e9189e1b48a9a8793153450541558cba050e0358ace817311341d983c9067e033c05c4093865e0ee406d4039910e20644b04027902618d42be84b50302115447b860f0c4e24ac25683f102aa102450085290a4e00e44e08007015a29fc013814301260e342d583748ec712d455840938126025c2f645bf92e616b2166c2cd052d0dee2dc850c86370d9c03985bf04de0c6c094837a8cc301cc077808f1326005c11288c887470b941d186848a4b0b8c29246498c9219823b0c7470ebb00ac3a5475382e21c123a7c209042607243a1410b8006042a0aec15d154e2354138473f844a072a393c79b0e4d1bae0ec87428dd30b3c148467389b605ec28343cb866a152c1c8867286f70d541e58035136e0b3c14b437793ce15e217ec37706f60bf22f4c4690106222a292c26f0a49036e2b380da80e3159c03841618b120582056c58901591466288851881830a7406045e78ace1baa2b4c56d120d13f622584fc893b15a424e4199891206620cfc3550dd103ae075819e89e715ac279404180660102239c59708e50f4e1e985e686db0f4c1b6437187a60dc22f2c3d30bd10f3e1e983ce875f0f4c1d743e987d21d3a076c0ed0e9d0386070874e87470e8c3a740ef81de1d3a1a3c3470e9d0d461a8874e86cf0d9c3a742d385a61d3a167c2cf0e9d0b36166874e87970f2c3a743c987921d3a1d3c3a70e9d17362e6874e87530ea43a745e38bca1d3a1aec35d0e9d0da61b4874e8bb317643a745c38b861d3a2eec5e30e9d17462e8874e81d303a43a745c98b921d3a268c5dd0e9d0d661ac874e898f131c44543898ab213441c4473b8b122362399c33f12cd06660d0891e83170aec1ca83e2803b11ec2c388450039034e069818b0bfd064e0cc819300691cc61ce8a148e5f01ac37a47298366234a20cc401023a106228cc5190a42231a38bc5830a8e23bc3f385a88e2728141b286d68247048c346801b04e11c462aa836b107901561ab80550d790b6e0d782da8e1b2a9c497822501891c1e08288348def020c2a146eb8afa112c25c818109b2267a374c26f00d91b4621d846904e1061e0c181870ae512be1a485b480f70b8c137807a87cf12bc1f346cf9392023a331c4010362150a261c3610985188e2c4871880e31fd426c844704ce29d403845d5824e17544a881c88c03204c1a9888f13ce188c298860087df099c2b6893b0cc60fba0f2c67d0fea07920cfc19f12811b3617185428d7b0d5c52f40a7877a029c1ee452586920c520fec1810a05006624482d1003101c6133844d09b207f4032897700e111b6292852b11f104b61c8854f08a6092c25888ed025910662368752861b1064186412382461d4a045c08b0ea51aee3fd87528297052c3a9415d82ba1d4a23cc4790ea507e620c81f8887310e43a9412b82561d4a069c0d30ea5098613087528d5f2b5c3a946ad88321f1a34dc80d0ea5031606287528d1b1f943a9468388321c42340c8730ea50f9e1f387528cd726ec3a9465d93ae1d4a329c9810ea519363e587528c7b22bc3a9422384461d4a07fc41901fd18e64a587528487090c3a9463388321cc2033c0670ea518ae20c87c48c4720243a944c989921d4a30ac93f0ea518064d8875289cf139c3a945ff95261d4a2fdc99d0ea517ae45c87528bbf27cc3a9438987121d4a2eac9d50ea5174e44287528b7f230c3a945b590d21d4a094c1290ea504860908752823b04743a94127824e1d4a137c26f0ea513ae275875289db13b43a9440188021d4a247c419091d119e233875288d711ac3a9447788ee1d4a234c4690ea511be2378752887710ec3a94435886a1d4a219c4330ea513be20c84ee84eb106413a448d88321232139c41904e511962328752825b092c2a88333072218cc09682ee81a303441f1402b835a00aa2d4c45d05b9007e05d801e8b47160c47745a1803601cc2c588591391166e1958a608b1f0e4443243ff819e0ffa14ac361052914ee1c9853a8b170d544a241d18b0207422c3c47b1115154e25c86c68a77030c1ee45378726218a28fc39d051d085e12284088417085c105436590961fdc1b243198fce01f2036c2eb00da0c6228bc39909c9050e2c481eb112e024404981428a1f17843aa450b8ac61d321e6c1470e090abe0f0870482ab13040aa82af08110dfe26985eb06fe0f3227ec4db022210a2279c58913a113a603986f4890f121c2bc44e5897201f2267c54f0fde1fdc37444c38d0a12be08288e0893b0ee418540ad842e07ac05685b0814b13540524497841217ea240c451053d11d6315840888e30724497894682c308540f481610b5d11b6238896286970d2c52243c58a9212d41e2445b8fea204c3b38a5910d626ac087826504120ecc3f94445873228521b2c4bf06c9) (ReplayFast.packedGroup 6 0x1cc430804106aa02341398aa704bd02363a6804106ae02343ab40b98e9600ac3ad408d81721d3402b8041069a1d2c0468714817320543a6408d8e9a01041aa874902ea0e4c080854b0e9a00ac039808d063a04e43ad85bd01722a9c21d853f118902e62b080b8811b1d34039813a80831d340398861008201b400240418e9a264c4628aa7017a01cc046813910c209cc002860d039e15842dd8040839f1d340398861000a183409c810100a616ec3ad40bd82721d34039808f003600544c988c5023e2a9c05e803482eb04e43a6807306a2264c462811f154e05ac3098035099e02f605e827312d505ae00a80ed011d04f60eb85728273104c3a6413784ca1a92080c0390e8d03e64c5871481af10541bd40ab889a1d2201cc039011204da01cc0f9020204e40b5806b000a03e40758851027e035c2448105020602ac01c81e5066a04e40b5806b00ca10f42a582ed07ba1584030842b03e20824114813d02ea228c3ad8573039e1b543d6867d13e1035e07c80eb10a204fc1ee80ab0072079409c816b00d610f408282ed0ac201841e581ff0f82035c3ca41e581f203ac428813f015615c41ee81e5020a0da40f2874d015600e419280f901d6214409f848905da041421e83dd0ac215c426885d10ea20fb413e875483cb04e4336816a827303e40e680f901d6214409f803905da02ac2b883dd020a04e40cc836d083904e6082831f01f203ac428813f087a02ac01c854b07ba15842b8848d06ce10ac1048229043e15cc36a881309861d6c4c188a50ee903ee169848c81f303e408d866c81f309040e5811b035500e601c874b106a03dc55e887a81d7089c55d403987ba10f407d85a10912120c13a874b06c201640758291057204e407c8005015621741ee81030856082410f813d007205d43aa84b50e82073e2b084b509b21cf419583da82eb1f0c3d487bd0ee60cac311403991461f0c3de80390ee504f62b0869f1096204c36b81f9098504e61ee85a104ea0d841488059059e089411d40f9845208ea075c05906c2120c24485a1027204f421e8245000a0a3412b80f9020603ac055885d0b420f742b081750c8215ca0bac6d71096217c3a840eb87ba03bc55982fb00ba0fa401485d107a203ac1508225006a13bc0ba40fb82721d240f281cf015629cc09c857107ba001407d8105118a12343cb85cf0f4a024c2f141cf81560f740d9806b11aa29cc0e789cb0f2e082410f87a5065e1db404985890bc61c643cf41e580b2079400280ab07ba15c4082848d08fb173c3ad41e587ba09cc55c87490e9a01640f28005015615c41ee810506d3178c24641e581560f7441f80930a920a2a0b1c1e502c606520fcc32b0ae505ae42c86ce81571d5c0b580ab0e9105ae1ee801b0b42122c541871106d609d442340ab815601cc42c81371392278404740ab8eae07e40358acf03f202ac2f083dd0b961a0c1b48363063e01940b584fb08fa102e133867f127505ae055836907ba05ac3d4824b0aa20fb4221840b0d4e1a8c2fb86ed119e1c6c0f881ff0e8a163c3d840ab89b602aa27dc7c3107e1ef226dc08903f102ae0fc806f10a201ac13b83dd09f602ac00284db10f502ae05581f900de21440358565027201d42e5874515360f742eb87510a1e15a448287d28ad320fc31787b08acb21ec54e898b00c113ee2f08756815702ac0fc44db800a041424640ab80d60f742f184d10ba217743e687cf0fa2001431780aa83f321644e48137011e1d5c18f836303f20da209bc137002a08940e741f98bc2172c1ee81f90f2e11f652787a483f321843ad83dd04ee262c0fc83930d0608dc3a68267077228942a7883283f307e4390428b8eaa11f43a840b184ce15b431a867d0fea07942b48427085202c429084db03d617c404b828a899f006c1b3808e89871eb43d989610edd12761ce84ce883b178c1b3848c87bb264c1208ac887b715cc36a88130b5e14642c48738839b264c33681cc84fb04bc3ac84b1080e1a8c42586ed0dae08b42b987d0841f264c2f5411d88020474575420d821e10f4269841d0ec9070636a867d093906f61ee8749041e1d640de820d0e8e084c3a28a470aca07042be83b9065607c438a8399116a111437386f10cfa1a5c185827d07b50f7610787590afa06f4106874704261d14195856504d61d2c1ee875103b2076c3918705003622f43aa81a1091207bc42443dd880609dc10787590afa291c0de83b90656159417684c3010611a41ee888b0706128c2cc81d90382076c37382950cfa28d2261c2ff04ea07640ed829487bb0f7420dc1d90e450f7626183c783b61c121c3c3610d09083e0de820d0426083a155c6db0e8d00ee01d83dc841f1d140f98746837b0ee417f81d903b6083c13a81bd055614442a48883069e0a52155c2ab0afa0f1c3ac42ab837a0bfc107827503b607641dc832b0aca220c37d834f101e15cc22082958e961c143918749052a1d420dec32b0aca152c34487590afa13ec4a682d90a96083c1dc856511061be437f866f070e0aac0de841b0c351a262a583c7841e075419587470d120f1c36a468992ce19462ed8754878f204c40888d8841f07643918565065607540ed86510d121c141e387590e8e1cec0ec872303b61c142b2832b03aa194434483c70eb21d1c27d8671041e254a1e3c2d9077215f4493839109f6)) (q (ReplayFast.packedGroup 6 0x2dc2aa8751025a143a09ac64904a9048e1db8a36823f061444f411b837a1d0a08bc743037a1d3207dc341067e1c3a076c2c50a11039e1cc886281c30d641d140d581aa04d206ec3fd036a150a06dc45709d6266436b403d8a0600f428040d788c60b72054c5a5015100ce4db858a80230b641b380330ff2004201acaa708ee00d201ec03d01cd02f60d8897081732b2406e81c88163049c200846f15d502ae23b811c8153156437b40978aae0d7c1bb40918afa13e44d0408f922e1b0a044c3a5116d021e37686a30fd9021616c8321077217ea013c54d045a1b9c37986ed0c521a8c013404190fa168a01fc0c9010a22d201ac227044a2144496402982ba2b3a00cc48901210056138843a802300d44db80ed0dd2023c13281d28013006403f800904c61d6c43a874b0ea2004402085c90b9a170c3ab87550eb2158c1928451096215cc36b884b0fee00544ac81af0af5005602082ff053e0054122824b0e920d9c16782f680130064008804105fe016402e80050012022403780870206025c05480ab007e10ac2b880b10ea2110442e83ed04ea1cdc1ae802903461d5424684b50522091417d840507d21a8c2dd86c5046a1d6a014c045056e00a41f4829d0b760f42058c2cf01f502ae02987570b921d6a01fc01910ba010417f80a904ea025c0048059000a040c39b811b0ea204fc01f81a30e921d54197876312cd02a604b800900b20014044806f02061cdc08d805d00220d7400c875100820bfc31f868d0802194c3ab875509a6158c22884b501521b0c362884b101e0a243a482cf08ee085c14c409780b20014044806f0206017401a80390472080a044c00900b2001402e801106ba00e40b5808f01c200d408181c68013016400281b101e600643a8804105fe06e4098800900360054044874912b21abc453875b07da110c133805310ba0cbc14480db0daa1b7c1df87f50cb61c2c211828509c2137c12481170c42199a00cc019020a001402c875c8123006c1b382cc80330044020875b0c4e1d5c00c810f02362a9c00281b300d61cbc438895903961d1401b801501da05ac07c8209099e0c7c1ae809d0e9202ac3a5812f05b2025c3aa82d3032e042404888ac812f099c2b189670daa1fd455580b08123100c3aa828b032e13341bd40198e522b3a008c01900d62b3c02080970eae0cac00c806f00ca1d44008875b012200d400a80b9017a2a9c346813f0eaa10e42b78265038102e602080110eb60ee404b875710ba0cac2b1801900ca10f42b986d50cfa204c183898f0a461d144fd85b1035e082405c4091808200443ad83b90ea2025c3ab885d0656158c00c806f00d60194048843d0ae61b5433e8813060e263c291874513f606bc11580b99592024c26c877d0e91024602082ff0122006c1388749000a024c3354091823e010417f8891027e05dc0cb819302ce1d5439b83c50ca614fc5644011803201ac04880b90ea2025c3ab885d00820cac00c806f05fe02f4553812300221d5439b856f08a212d436b86dd109619a420380a907d6134c21a40bd802a1d4404b875710ba010419585630056006403582ff04ea11042b986d50dba1fd4334803f0e92063c0878011027e1cdc0d18770807f00541b08297000a046c01f40b9812e1d5c42e80410656158c015801900d610f405c84890eaa017400287150856040c0678209030e1cda05cc041012e1d5c195856310ba10f42b986d710961b5433e85a70ea20064037806505fe1d2405c87550246099c0ca830b09a60ecc1dd80bd006e058c24a88a2817b251c208895881731d2402080970eae0cac2b1885d087a15cc36e86690ea200643598737002301ac008409780560bb40208571016e0d8c54f8a8300a6121c3a887490eb61d5419482c10b821d64258808d89e21c7a015c01900d60014082801900d6001408d806f012e1d2c015875b0362256400a81730eaa00dc020806508560bfc3a8808d0e920dac24588470b7209d435d4097803201ac05c81c5012e001205cc01900d608ea04bc07f00321d2c02083210eae050c131875b0ea2158c0978065036210ac08182090e6e025c3aa84710832102c3a440978ac60c842b78451096a060c36a86dd030e19f433483d9113102464a3823a811b0b04020832105b2092c09686c902960fbc1f68915094a12cc0bf8a908033006442a81ab0395008e354871480330234553811b0412010409880b90dea251c3a2803701f2033c38e874b05b20c841c980190a2614a429083f507e6025c17786710cf619d431a86450bf21a4c05e81e9047a1f841f1809102b21b4c0118190812f144c29085390eb20fb43a883eb06760914084873707260c8406782ff04ea025c12382a70e920f8c47e82f50d261d5c4e2880f12cd025e1f980cf01ae190c31b823d017a05e404b80911055035e289839306420b645464019811a046c05c80f90e3a1d2c1c98041019e1bd43a28aa7021e00643ab85c114221d6200cc0410e960c8416c8947002a08cc2b682ff04ea0824539813b0e9205d406b86e10dae1b7c32287ef0d2e08f417783e3048a0ae400c82930eaa10f456e40d794e604f44b3843d08821d543a8801905a2065c06b41758d561fd43f786d505de259c12280190ea904ee539856d084e11343fa86d5027902f6294852103d502e638e80b8811b21840e640418e9a) (q (ReplayFast.packedGroup 6 0x17040378758801715b409f870502c6099c3a5836300d62a6c39185c70eaa112420185c9058217043ac805d0cb21994334831114c6029449c800b096e003c09a82df0be9035609f870500861d2c1b1806b15361c8c0b18277018e09cc2e587471572224a007c13f0e0a0d8c0358a9b0e46058c13b82730b92172c3a385c70eaa0ecc00781f480bb04fc38281630b8e1d542e485c10eb2172c3a3869507fe1c5409f805d0e09031e09f870500861d2c1b1806b0b8e1d540b185c9058217043ac85cb0e8e119c11187230f0a11842e9869507fe1c7a021c5c70eaa04fc38281630b920b042e0875904ee172c3a3812d0a9e0e443a880c700861cdc0c184b911e201f423084490dde1c8c33489bd0a0a09c42698142818f17043ac85c70eaa172409f870502c604b43a882770b960b643a68055137a0802021c5c10eb2171c3aa85c9027e1c140b1812d0ea209dc2e58747018e1d3402a89bd0085031e09f870502c6031c12382450b821d642e387550b9204b43a883910582172c3a3810904ce15b42fa80d5001f0ed41dd856d04ce112416081571352127c26a8a910586285c007415788921b0436287f50cae02940ae41098b821d642e387550b9204fc3828163025a1d4423381570d01031e2e087590b8e1d542e4813f0e0a058c0968751018e03560848722818f17242e587470b8e1d5409f870502c617043ac83910a9e0bbc33a869311b6031c06a86770cd21964338812d0ea20b040c48461135224e432a828309a6129c25b800b04ca050c24f841f0842099c41586030e9a160435e85fd03521d0a0b1c74906d600aa0aec64709fa003c301413f8b9604fa0acc71503e2168c3a2414b95c21cda0a1c08308ce10ca09fc2bd0e8d03fe0ce873681fb06b438240798ae201e407f40cf801a1d6a03cc06b0e0a01e43a385cb0eb604f415a4079824a04f42cb823701fa0f4a035c751005609dc03c81430af2049409e8ae70eaa12c40a5812d05821d2c06785cb0e8e0024247864d00d5033e0158125027a1d540a5812d0e960b04258875b0afa033c326813e829715c407f41438ea200ac2b88313016e04f408e87550eb604b402985dd0e8d01e63a8802b00f2050c09dc747027617720a1c02b0ae2014c3ad811d816e15c4189813d0b9204b43aa40798ae201e407fc5dd0b92047203cc125027a03fc2e5874700f20ecc3a8802b0eaa04b43a582c102861a4438f839907bd050e096874b09621fdc037807c80f303fc2e5874700561d44092813d0eaa04b43a582c1096215e403c820081ff00ac3a88125027a1d54096874b058212c457385970eb60f4c2be80cf0c721c8c07f813f8e9a0ca41dc806f14b903fe2be87430ad600ac096874b058212c422980ff04261d1409f83830b321bbc334855301bd04fe52282450fc6037e0f78736803f00c406f801e827b15c42f085c7023b04743a341258eb215c42e08833023b014c3ad40ff825a1d2c258857d01fe1be43fb806f0b3103fe16084b108a615f42d7892709ba0ecc1db83bd141e099407f897f04920e5420740ff924e0ef41db857d0b5e137436186c50fee195c2cc839507aa003c17940cf8eaa00ac13b8a7b01e21b0404bc2e3111d023638f874a80f32634507806b8e9a0ca4046402b8e9200ac035837680df0e6438f406b8e9200ac035883d0ea101ae03c87470e9200ac5368723130e15c403c874700a61d6c04b80cf045e16440d783ed0b821d642e48749005629b439185c70eaa112c3c284e905b61bd407f806f0d16047415c806b048a0dfc1e4411d8962153428488f10d860e641b28168819f15c403c874700a61d6c2e087590b8e1d54482874480d71d2446481c9039601ac440409780f21d240158a6d040100ae2ba80790e8e06b438285350ae2014c3ad8749012e1d0c0158017128e07240e5806b80d601bc0028125136d00ae2b880790e8e014c3ad85c9016e1d240d68705012e1d0c067874d06420b642aa87510b8e1d542ab802b0e4611543c2831309620e442a2807d11e21bb415c867512ea0a62067c5330a6a132403988c90b760c3204bc571062615543a880790e8e014c3ad85c70eaa12c405b85c9072206b438285330a6215143a480970e4601f409e86ed0de219d434b811d019e04fc3a682790b6e18f209fc2d906420bbc1f1824503ed047608e881b0e99033e06780f8827b12c42cf807c812f06e445080798bc201e201dc03b02ca084203cc0790e861d5411b87490ae2172c41985dd0eb615f42b5813d13d2025c2ff837711521d2c3a885310a660e4425885990dce1804042874c827b172c3ad82370ae220cc2be85dd0eaa136409e85450a66155405b8751072212c42cc86e71026223c4fd874c827b1d542e5875b09b208dc2b888330afa177403c87430e9204f43aa87490e9a1dac4d687230c661d44573811307da12c415485770d560e0c1c8884b0e961014122834a827b27ec37e86650af2122c23f872305521d4203cc7550e92175c3ac807913d211fc57387510bae1d6421e85cb0bba15d43ad857d09b204f43a689fb109a1be209ec57d07da12c422d869f0dce10142cc824507060e44522874a80f3175c3ac87550af221bc2a285310a6a14cc05b85cb0bba1d443ad8391096215f42cc86e7027a02143a682790b6a0c5430a807905420f3a09ec4ff111e1d3209dc5710626) (ReplayFast.packedGroup 6 0xd8412d80650eaa13640be810f026603ac42b8507057210fa0ebc17909a222320e9c10102f204b4195832f064a1d24446874b013e1d540e985e703ab13443ac41d38e96073e0638834820304040e7817910ba1c640e987548203073c0bc81bb0201074e0bc81bb8bc62232080c1790ea21d5426c888d0c561bf433280f10ece0c0c09982b10c31006617f827502f2158439181010ea221741f681cf00321d5426c871901ba18ac3a386f90dfa00e4332874301e21d9c18081bb0c35073e0bc85610656213c0d541018e460bfc13a807f02f2002c2018707014e04bc38c8755003206f406e81010e85029e0bc832f064a0a5201dc6d510261b7c34b80a70075007626587050e920d8400e4025857600920dac1b7036a00120e6c71f0e0901ee1a480ab00f5072e4c483390e11071e2a3857d12d1071618c8572838311340adc55f0afa06320abc6eb0e4502760ad8157086900c6018809d0a4900962608397004a092415941af83b205e20d6c5db056906ae0bc875110ba20a208ac35504e902ee2af83b108b212d40c089c1027a0e8201ec4d90dce1bbc3fa88130cd204544d5803d10d5027605d81a28083084c0204061813a01820d4c09d075d03960728714834f0eb438a41a58b4e17920d1c5a7079d0676118875a833708cc3ad419789da1d6a0cac2290eb5064e2e2875a832306c42ea40b58ace02d206ac55f01a902462a6809081b7154406d418f8a9210ba038c32f00e106362a38a148317151c22240b7889602da0c4c45f03f9023e2a3808e830f151c21b417d8ac20b520afc54902bd049622a812482e7158c2cd416b88d20c6a0b0c57d0b5d057619b8536828b0d9c33040e187f6131a02fc05f02f1032600588aa8183170c3ad40a1813a051204fc55d01c20d6412d847b11660a8c060853d02f9026600d81a102d5011e26b80a48027058404c81ea800f15f419e83910b3a1bc434b855f0dce204c05386ed0cea1bcc2fc863503c627641f280c90a5605cc04f80a102c2011c0038012817b096c2ae808302ba096445982a30e0a0b942ae83870e860de405e89ee810b0214338828e816302c40cf80048307152c2c1873082ff01cc357883482fb15741d3825c825304a421a417980161d5a035c06b0e8500fe2a385a308ba17ca009c013007d05d618f83250cc21cb20b9c393093a193c34886d70a3a0f8c2b9828105e100f6059803c82db22d438f416b8912053a0b4c1f10e29015e02b871482cb060425c816482cf0b0405740e981d21c520b2c4611271058e22c871282bf115c27541518abe2702018c2e3095d0046018801081330264308860282170544085415d84861cda0adc1511419055e0a8816c829f0544424414982a2053a0a2c1510409050e0cd8736827f0ce422b824b11fe0b72095c26f025502ae0cf80ab0009040e0818736827b152c2af85730dae1fbc1c2413b8abe136422380d4826b16144e6412d80561c12007c583001d049625a86c6823b00d406240ed830a03b2044c55b0111044e1ac8684822314240af850082131c540ff810781ba1d1a078c5610d610376005875703c21c14005875703aa1e6c06cc0090e8503562df857281a707543a340cd8c0e185c06c40b58896136416082c7057e19f43fa88130246033405a85b30b5a044429085230b0a28fc211864700da192a066c44b09b20b0416382bf07720ef430583f30dca020427e4049837a0cfc10981a70abe160c2a3895b142a1b9c378844d08ba18d44098697028a07a40f580ad01c616bc0b081490cbe138c0c586b90d6e1afc1fb86110be217f406681a500920b82029c0530e8d033e2be80c907720cb448440c7820e1cda05bc1810a5902462588090815f12e42a9881d00f9029625c8502812f0fcc191408f8abe2934433407988ba13aa036c3bb015d01ae00587d50e8d017e3a884570e9101761a380968057002c3ab8343005613440f087468057002c3ab8343035a1d1c01580438ba21d6a015c00b0eae0cf43a583310e9a0b8c1a2874906860c7c03f802b0ea2038434283a9074e0a8c0f1872302b6126c02f804f0d3100ae00587570eb206b43a3833d0e960cc43a682e306860c7c015804300ab178c3aa40438afa08b444786e68057002c3ab83310e9a0d143a481ad0e8e051c03381708017002c09e8754803f0824493400f8722153c2ce400b8ae2002c3ad80530e8e177427a802b04ee002c3ad80550e0a010c078835700d62a6c02a870500161d6c015827709ea010c078835700d609cc03681250afa15c40298747001e1c8c02e874b141e0b8c55c881f0766007c3a1806513560f3c00281130e020df431880dd0319017602a870500161d6c015827709ea010c078835709b2159c13981250afa0b04199839110620ecc18a82d7121e12dc253817d011e28ca021c1250016015438284f5005609dc02183630e96034c096875080ab002c06740438bfe01e2015c74900560d7c3a583530e9a289c005875b0ae2014c3a385e10eaa20cc27b86751035003e2b8800b0eb60c4c05b800f0e9200ac1a98485144d003e2b8800b0eb6014c09d400b827e1c140b1800b0aaa04743a8400b8b9204fc382816304ee172c005831f065201ac3a68a9b00aa0802005c5cb0e8e04fc38285c700861d2c1b1806b018e2a6c06a874d001e1e14005400f827e1c14021874b0b92)))) (q (q (ReplayFast.packedGroup 6 0x1d24018806b002a15f404781790ae21d4447583cd0dce00d43fa89930171021e3a4808702021c8a043c75102f2023c27a89ff00d6005400487490afa157c25a808701761cac0ab817511790406080835d00d600542be808f02f213d44ff87510a9212d400d88eb028e1bb423b86a3029e05dc47982b9126a1202080c06b002a15f404781790abe1d4445e806b002a15f40bc8751011e12d419587490e3e145c1eb810881771d2c3a8808f02f201ac2af80150afa22f40bc8749064a00c423b801b063e09e4423408787f21d2a004c06b002a15f404781790abe1d44004806d8e0a00ac45e4031828e0052004c009035900b63b0806a804b023c035817909ea27fc3a884dd04d1005606e802d0eb21d1c2688277011e01ac0bc84f513fe157c2b88751096a0cfc0af82c10daa1b7c36e88130cb61a5c3348a7b023e049408885010e46134c26b80310e96156c036874300722a9c57480150e8a0ec404382a5004a09240d3828303d60bfc35a408790562adc36d406d80d605e42b881b9037a1d341e680310e960b8c3a8808f096a01ac0bc855f02be1b743348a7b058213d44ff8501023e1b7c34b86d5102618d419f871f106a2adc012847914fe082c3a24031811e01ac27a817913fe1d4425a855f018900b606e802d02021d62016c08f00d605e43a88549005a0f0c3ac8749035e1d0c043874b00da00c43a6406d8ea205e42a4808f00d60f0c27a89ff0abe12d41dc832b0ade146436a86d70dba035433e8813109619a426e888300da2492043c08f03021d44035817909ea27fc2af8549096a0cd409e8a050daa1b8436b86df0dba204c314884b010e1a5c33480bb07e212b4204829b0312047c09282530c4a137453f86e5029a14ec0a9402d805a041c391874300d6023c01c807b801a1c12036c11f0a4e0c140368800805b1d240358179037a06e4016874b0e461d3403d808f00d605e427a89ff0ea2152425a83c50fda05ec0c2869f0d461fd440986c50ece221c0df82bf148500b60bc8751011e12d42a484f513fe01ac2af83350ae61b5c425813d0dba19a408f80870daa204c28c89a70ffe18140168a2e828f01ac2be808f061e1d42099c01b026500c61a485df006103262a6839f0492103a062c24b08ea0b72047c08f013305f43aa408f818a01ac0bc855f0ae21d443aa81d30afa0e64083818f0e920264382812d02e2051c047870c81331d4403588670dda203c2af857d0732063c3a48107097e026439180c902ae07d41fc863b04f206ea019c993118a23240b78227047e00ca0e9c0dd0e8e1d542ed875883771d2c09ccab90e9903163aa817d02f201ac0628751097e1d542af85490ae2041c09c8705025a05c40a3805f156a15ca02fc75108821c3402f413982f20314083806b0afa1d4425f855f0376032409c41bb80d615f42af80390e8606f43a6810302730fe404641038ea21104055805e818b03741558758810f0e3c26081e880fb191c10c406b820605e40f18723020e01ac03e810300fe04b40058179010e075c3a88147032a0314220856101be23ec0c54103810e01ac08381d70ea2040c098817908b21c140fd8157032a052c2a6890b0dda203c31d8138820701f40bc870500d6041c0a580870ea2075c083872308fa1d5401c8687073215342c181bb031e0cac3a4874d061e02aa057c1031069021e3ac806b064e041a03ec1d300d7021c08381d70ea205e4035807d026211640f181570e0a06540c9875908fa0e643aa8365015e1b5c160863b0e921d342648541119101f60bc8571010e041c39181ef03ae05e439181f70eb21d4425f806b073201f4376880f0a92021c083803908fa1a1c4ff84eb0c7605663a4810981561d32035c179020e075c3a8810902b2103422c8759097e15242c1860f06ca076428d86d70e8601ac31d84eb025a1d343a480e5033505660eb817902121d643a885490ae2021c083872303e21d544ff815903df0f340ca80c482b300e434381ef02b215ca0f7c3350119056636b87f702b1021e043875102f207dc09681ef0eb1021e04381d70ea205e40fb87490eb20cfc0f7c4bf03dd07d625f839906de1262043c087020e075c3a8817903ea1c8c3b4832b02ae1d340ca841283f311f43aa41f58eaa07c623e8106810f1d440eb81f50eaa05e42a484b5020e07c40fb8759010e145a0fbc193020d07d604c810683e311f43aa81790e3e1d2c25a833503dd045615c8245022907be2a484410ac2237a08ac299022a0a4a035c5490d4100263a3800900d507ae1b889a483d3094432e40158a7a0b8c00a419d8e9a09843a4419b932623240cd819d006507962b883cc83c3002c0a341d78086041a0e9c1fb020d06ee22884b10389066e0cd896c835b002c39387348063156c17180310b1a198c002413380960182075c547088e13644b3891d0149007641c8722803300740bc813301d6291c38c87550eb2158400c8749089a15cc36a88130f0605f62f18106826700740bc812d065e00643a440eb81d60374080c4d10e8d03ae00e81790772220c1a787490032037438281ad0e8d00760bc89d303a605e42278561003a291c3ac87190eaa15cc36a88130f0606ea00ec07f03a604040bc844f02620bfc13a856103ae06f41dc874311060d3c37f86fd0df61d2433786650cd2203c2b9888d0a2614545398307003a) (ReplayFast.packedGroup 6 0x1d603a857d011e165417482a1010601bc001809b02d202741c088b503da0ecc24b86e6810f00540ab4075835205a201ac00b02f200d4064807509a229a203ac075010e03245044087832600d203ac0cb132600d40658075019202242d2809104e2021c05482410392049c4704087810e0692048c03b0106264c3664089806a031c02283610116024404c808905450336041808b0255032e064815680eb032c03a80348197005410083270069032601380c6810f042c04340c780160f3401a85a50e0a031c0b8407580ea238400281b3015100ae01580fb0e11029e19f8748813f079c10e4035801600d2004c009014d000604f8000818f0f9c00040c582420002024c009009102f642280008177044c000402980520002054c0a9000102e61068000815f05ac00040ad82aa000204cc0e1000102562c3800081230e24000408f88d60002041c0830001022e2348000810f022c0004081926e000203ac0c7000101be567800080db174c000406b898a0002033c1050001019623d800080bf1334000405d882e000202cc3fb0001014e2ac8000808b096c000403d8906000201dc55d000100d6083875908e600d401d801d007a06541ee810b0862001201ec00102f205fc28583dd0e46020c2be803d00b200140d8812700ea07243a282090bc61d5422f81810b4612e4373899f1026134c3688190807b00040bf874d02f2142c03f83dd0e4606e4195803d0bd211a403784a3017a071c22f8754807b00043a683b902f20cac2be850b01061d24138846309d6035436e84d30cd210cc0b284650ea900ee1ee8752806b07843828179005f1d0c20d80278e0e000200fc4b908ba071200ec1cf0001005641c8000801b00740004009880600060bc80dd004e1d2c3a3800d006a0004156875100721c8c22c801500d6157c2a480090afa0e6401e801f0e9a0cac1dc863b0126071c04884ab097a00ea00fc01500d6157c3a8854900120bfc171834d00e600bc18b890b07661b9c4c98813003e232201ec009002a0e64035857d0ea200e439184590abe062c0c7832b033900d63a386eb001a01ac00a80010e8600d40de82ad001a1c8c00a806b0abe1d442a480090afa0e6401e80450eaa12c40e383d70b31011600a8045067e1d240cc80f71069011600480150732056c035403d801200541cc806b0afa00342af8751031e00c201ac75108ae110400a806b023600c2006c74700020c9c00a81e50e0a0d0c004806b0eb20e640f18723001a1d5402f815a801301ac0048053007a077c01e80350372011406c8722808b0abc01ec0090e8d00d6013874b039a0024184402780d60bb43ae874700020c9c0138758806305643914027806201ac2be82ed002a1d440bc80270abe244a018c015072201ac2be875102f2157c19a8459031900be3a689bf0e89005600a817880430c9401a40118dae1fbc36a867d028a1d341928011041d005603580210eba1d1c004801500421d2a00ac03113a60054018802f004201541ce806b0afa157c3a885490ae211442588599038e0f34373831f067a072c4b7845b00ce1c0a018c02f00d6157c3a880310262116400a857d073a055c0c6813f064a1d2401ac1450e9900c6017806b00421d740188015006a015439180390e8601ac2be855f0ea2152400084b1018a16640e38749064a1d3405583ed007900d62f189fe802b00540174031805e00041ce82ac805f01ac0108760804b157c10a84e102c10086083800103f605e402a8001005e1d440128015006a01ac0988459096200c40ab87450a921fac37388130dda1a8c02e838302a21bcc2fc86350abe03bc03f8237106a06c445189030bd602b401b8143002e0b3c06680210089017601780590ea212c4035855f06ba03bc00281b1114617ac09382cf0e9e276c1f4403580621d44000802f055a12c4035857d001613d401281310922157c2a487490e8a055c3f588bd0dce0cbc409874d00ba064441a402f82f2274c012c723005e0092018c00101bd009606e802502f202643a8806b0abe15f4036402f800202ba016c35b107608244ed40278e46009c1c8817900d6157c3a880db02f2009c016802f0eaa0f1c3a4800101fe122438280310e1a1d0a018c391066a01ac2be855f0ea2152422083f90ae6128c25584bd0daa1b7c3fa86970076020407884d309c2143437282b901a100be0168027072205e419a806b0eaa157c3a8802f01b61d22017c039000203fc035855f0ea2122400d81990e8621ec08781bd000a1d340cf835502060fb40d58137108d009e035875d004b1d1c00ac75900020c9a004c1fb000301ac3a881790abe0054000816302f2023c00a800102621e6c3a8854900d60f0c3a3812d004e1d140ec874300ea21e4093866c80031c8c03580150afa023c0bc855f0ea222f4096800900721d0c0438179006a0cbc3a682e30e3e00c441a80f3004a01ac10d8751011e12d40bc854909ea27fc00a857d11d61bb435186e7019603242408527049e09fc36589f9030a16ac10c8a7f00020e3404a8374804b1d4403580150afa023c0bc88eb0dde19a401284b509ea27fc37686a30dce204c316831f006a157c09a85b107660c5c03280cb01921204294827f03861b2c08c81850c3a187c32383c1005d021e01a806b002a15f404781790abe1d4445e83390e9500d604380090e46)) (q (ReplayFast.packedGroup 6 0x1d343a283250305007e1b3813302ad007600182ed002606e400d844709b215f40078237003a12e45768a010dce06140bd8813135621ac05080b3013d006e00380548023001c0214001801e018c012800700021d54239800f00360e0c008401b81760b9c1034011800605e409687230ac2111c08681c4800f002c3ac81790006006c3568007001e004400f8003089e0e64018874a803f02f4001844f0a8e0e643a6832b031607142c18029029500460038035000e00bc0ab8003001e00542a3839900361ab408b874b066a00440fc401b8eb205e4003801b0066055a00dc0030a8e158400783990072005400d847d0eaa004419a80128037000c00d803d0072151c1cc83550afa256c37686f10cea1a5c0098335030e1d540d0887b000a012c05f83e3022a0be2003c7590ea61d5c0018473001e0e6400386ad0fba005400887550e0a1d34067847c8023009c00140078eb21d4c00883cd08e6003c3ab874b03720bfc3828067000a06cc03b835b00b621e40ca8037000e1d12008c3cd001e0d24022820700760d6c1648227032a0bf40d1400f801605e43ac800f00221c7c09781fb0086023400f85e300061d540ec81810e860084075401f806a0d9c0748041003e1c92020c043000607ec2f1875500821032008c1790eb20044012c1310ea500460018a470ac2003c11b812d0e4607ec008874b079a06e4021857d0bc61d5422384b901d604ec38c8967038e06140bd80b3043a203c1c5839b012e20aa007c179001e291c04681fb0eb2000c19a856101ca009400b8035089e15cc3a6826b08fa015a01ac0390e45005e039858b002e264c39f402580060e4419a8561004a1d54013c447009100960ab80e500ca006c0d0847d10f609ac3a6800506aa012a009c157004e1d2a007c7570eb2000c01a8391066a07ec1e6816905da04bc3a2800f0b061bb40c386750ea61d543718067000a11f400181b30ac2160c00786ed0cea1b9c409863507220cd401283b110361d3402d835b006e08242f880e30026077423640358e9600443a94029894612e404a875480470164151401180ce008a001c00b0eae00440018029015a2822008c0030052004402380ad006a0c9c0858060808f1b6c0084031866a273c1e54011800600a40568a09005200d409780030022011c01c80350e961d64391839d00621d24231804d008611f40b38754809b00e439180310e92118c01a874b06720e7406f87450b0620940c14031806a1d2c1ce80390e46022c23e80310eaa272422f819b0a161d34192857303060132023c0110052000c0238039006a1d2c3ac87230e920e74231833902b5011e00880030052013c0578039006a1d2c3ac87230e9a0e7419285e3008e1d52027c003005200e401a874b0eb21c8c02783350722011e22f815a8023000c0148011008e11f40b481fb006a1d2c3ac87490eaa01743a283390a1600fa028c4b91569011e2af80110052000c01c8035025e1d2c3ac87230e9215f423180d706721b5436b86dd0cfa1fdc33480510bc61d54216805d0e9a07ec0c080a50b4612e4076804709ba1d144b286d910f1017603986af01f101460088749006a1d2c3ac8029000600e4391833908c60e440ad40118052000c01a812f00a21d64072819b0a1611f401c80350e961c8c3aa845f03f61d3419285730022015e1c883350eaa12e43af40518eb2157c0148003007200d4097874b0e46014405785e300221d343aa832508be15ca028c029000600e439180350e9615f42af804f08be09b41fc404f806a1d2c1c8857d0116020c3aa80b1010a1d32014c029009d00c60418197025100a60148031000500a600180290ea500c608e8752800705e40018031018200d400180310bb2014400184d1006101463a5875500d21d1a026c6d70e8a1fdc27280de806300c43a180d30006010a018c157009a1d6401a875d0e8e1d2c1ce8743025e1a1c001895b0dda19d440781db0e0a00c43a485a900a900c609880350e9609dc28f8030809b055c0268106809f03f43a3404d809a000c0b48687006a1d2c3ac87490e8a07ec38b8054809b041c00183cd01d20d9c00fc01b009601ba001c179020e000c36d803500c2013c02880a88007055c0018759003e1d3400a80350e960e4423e875509ca1bb433a828e803f1d6401a874b07220cd41e68131025e1a1c00182ff0062005423e801f0ea9012625c81c48007041c0018035025e055c1e687430bb61d5404780150262014c2af8035037a1d34018874b067e117403c82c1027a1b5436f86dd1026196c036806702f6061400282eb015206d43a2821307620f841794003820e045c02b855f05fe000c2518157079a1d64098857d00921d5401a874b006211741fc404980be01ac1514003810e00d41e680750eb201243ac857d02ae023c02b83cd00ea021c01a812f0abe020c3a58749066a0e440b488b503161b9c37986ed08ba204c33a87550dc603140da808900c2013432782f903a2000c2958527048a0934123805d0a5e07b40a081490926139c2f6810f0c1102260ab81a1066a157c2be818b07220824110816101c6134c05c850d05960a8c24985930942050432782f90a56149c126824701ea17b203ac0ab0199015e01a812f079a021c08b855f02ae1d6403780750142015a03ac035036e01d2024c74b0e861d143a483910091) (q (ReplayFast.packedGroup 5 0x1e007800700121c8c01c80030eb21d0c0f987450b12084c00c4009800a003c003847300aa0034001807f000209cc0048014800f00140ea80030026001c000800f05fe1a74239801580a2259a008c0030afa13642b086d50dae204c3fb816113562a642bf88f50021004e3aa80050bc5004605985ee801f001400087490e460154006801100721d0c268800309b211342b08a470eb2003c2be8aed09721b9c4fc87f5102609ec43581bf0851004600180010e921134002812d09a2003e5238759000612e42be856101d61c6409d81c702f6061405983730be2028a002c179000a064c00780110006291c2b080010eb21d2439180790dae1b743fb866902ca037c3a2890b03f500460018a47001e000400880390056259c36f86970ac21d643a487050582039c0b48745007e0052008c0050326291c007875902ae000c2b080010e9201e436b87f7067e005401f85170819003e00281f8800f00543a9400582f2001c00289c7001e000c19a89670daa204c22386dd0cd21b7c34b80010e92004c3828327003a004439180390e85004e00087490582057436d400f8ca2001e0bc8003000a0cd400087590e920e440e040058e9600140078007000600041398ab9000600041438650800f001c002c74b0006003c0008273000a2ae400181790e921d345238092800b1d4c00787570006019c5238567000209cc3ac8749089a024c275874d0daa204c0168004801f003c1e68003000205e43a587430e920cfc226871f0ca21364160832700261a3c3608ab714f6141c33984bb09520614372882b0186294a009c00309b213d40bc844d0ace1fd440980110d8a203c39985110a2618ac0df84248023000c2b384d902460b0453d85070ce612ec254818500fa290a007c74b0eb2000c0bc80010e92113405385670a8e15cc36b87f702da0f32000c00f0bae0002007c01f02f200040c98011001e004c00d812f0006006c01c80010e961c8c0108335002e259c05f80e50daa1b7c1c980b51245006e000801b0043000c26c84470ac21d341dc80210a22144c28a89ab00321bfc37e82090cde19940b9891b08490086001874d065600e4391844712ce0c9c36a86dd0cd20072009c00f004204bc000819300060044009833512ce1b54409800309b200043a184f311b1007600184d9003900460088754804300bc007c001001e134200fc4d10001003e000800f0325007605a81810a0d006e2d2805305c602041d283ab004619e2008c5db0001003e00080078bb601ec3aa4001800e17743ac801108e600040bc80030ace001c077800f0036007400f8039028a1d2c01080b70e450086001844701be) (ReplayFast.packedGroup 2 0x107001605e400080050085000600281d5000600240038131000a0004139857d08e60154006818109721d240ab80eb0c320c7c19783b312d61d32006c00300aa04c42b0800104e61d240ab81fb001a16a44b3874b065e04e2006c0030daa01c40084009804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464210 : (runProg 6 (evenMask 217) (s2464210,get4 s2464210 0) p2464210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h64 h74 h82 h94 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2464210 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u94 Z1546 94),(R u121 Z2529 121),Z3382⟩,⟨(R u28 Z552 28),Z1830,Z2688,Z3719⟩,⟨(R u65 Z853 65),Z2172,(R Z2880 u64 64),Z3886⟩,⟨Z1195,Z2325,(R u57 Z3111 57),Z4074⟩⟩,⟨⟨Z247,Z1581,Z2611,Z3506⟩,⟨(R (R Z678 u10 10) u30 30),(R u101 Z1901 101),Z2748,Z3776⟩,⟨Z950,Z2224,(R u57 Z2923 57),Z3979⟩,⟨Z1226,Z2353,(R Z3183 u30 30),Z4137⟩⟩,⟨⟨(R u71 Z369 71),(R u128 (R u94 Z1636 94) 128),Z2649,Z3616⟩,⟨Z761,Z2028,Z2772,Z3826⟩,⟨Z1023,Z2241,(R u121 Z2944 121),Z4016⟩,⟨(R u28 Z1347 28),Z2398,(R u128 Z3291 128),Z4156⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R Z1761 u66 66) u97 97),Z2666,Z3665⟩,⟨Z791,(R Z2086 u33 33),Z2824,Z3864⟩,⟨(R u7 Z1145 7),Z2264,(R u57 Z3001 57),Z4042⟩,⟨(R u28 Z1413 28),(R Z2460 u64 64),(R u128 Z3308 128),(R u28 Z1413 28)⟩⟩⟩,⟨⟨⟨Z141,Z1553,(R Z2564 u18 18),Z3388⟩,⟨(R u74 Z574 74),Z1844,Z2692,Z3754⟩,⟨(R u82 Z903 82),Z2194,(R Z2885 u64 64),Z3948⟩,⟨Z1200,Z2333,(R u57 Z3118 57),Z4106⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1586,Z2619,Z3534⟩,⟨(R u7 Z714 7),(R u37 Z1907 37),Z2757,Z3784⟩,⟨Z961,Z2228,(R u57 Z2927 57),Z3987⟩,⟨(R u57 Z1250 57),Z2368,Z3225,Z4141⟩⟩,⟨⟨(R u1 Z405 1),Z1724,Z2653,Z3635⟩,⟨Z771,(R Z2034 u39 39),Z2786,Z3830⟩,⟨Z1032,Z2251,(R u57 Z2948 57),(R (R Z4022 u26 26) u90 90)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2414,(R u128 Z3296 128),Z4160⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2676,Z3675⟩,⟨Z800,(R u121 Z2102 121),Z2837,Z3874⟩,⟨(R u71 Z1165 71),Z2268,(R u57 Z3011 57),Z4048⟩,⟨(R Z1469 u30 30),Z2483,(R u128 Z3315 128),(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨Z161,Z1563,Z2570,Z3443⟩,⟨Z602,Z1866,Z2699,Z3759⟩,⟨Z924,Z2205,(R u57 Z2915 57),Z3959⟩,⟨Z1205,Z2341,(R u121 Z3144 121),Z4110⟩⟩,⟨⟨(R u71 Z320 71),Z1597,Z2632,Z3579⟩,⟨(R u7 Z723 7),(R u37 Z1913 37),Z2764,Z3791⟩,⟨Z970,Z2233,(R u121 Z2932 121),Z3994⟩,⟨(R u121 Z1276 121),Z2381,(R Z3234 u64 64),Z4145⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1729,Z2658,Z3651⟩,⟨Z776,Z2056,Z2796,Z3837⟩,⟨Z1076,Z2256,(R u57 Z2954 57),(R (R Z4028 u26 26) u90 90)⟩,⟨(R u28 Z1399 28),(R Z2434 u103 103),(R u128 Z3300 128),Z4166⟩⟩,⟨⟨Z526,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2680,Z3707⟩,⟨Z808,(R Z2139 u10 10),(R Z2855 u103 103),Z3878⟩,⟨(R u71 Z1174 71),Z2274,Z3052,Z4058⟩,⟨(R u94 Z1529 94),(R u57 Z2497 57),Z3328,(R u94 Z1529 94)⟩⟩⟩,⟨⟨⟨Z186,Z1571,Z2594,Z3481⟩,⟨(R Z621 u5 5),Z1870,(R u101 Z2729 101),Z3763⟩,⟨(R Z940 u3 3),(R Z2220 u123 123),(R u57 Z2919 57),Z3971⟩,⟨Z1220,Z2345,(R Z3179 u64 64),Z4133⟩⟩,⟨⟨(R u7 Z338 7),(R u28 Z1611 28),(R Z2645 u123 123),Z3610⟩,⟨(R u71 Z748 71),Z2011,Z2768,Z3821⟩,⟨(R u82 Z1000 82),Z2237,(R u121 Z2940 121),Z4001⟩,⟨Z1341,Z2388,(R u128 Z3246 128),Z4149⟩⟩,⟨⟨(R u74 Z470 74),Z1750,Z2662,Z3656⟩,⟨Z783,(R u57 Z2067 57),Z2811,Z3860⟩,⟨(R u7 Z1132 7),Z2260,(R u121 Z2977 121),(R (R Z4032 u26 26) u90 90)⟩,⟨(R u28 Z1403 28),Z2444,(R u128 Z3304 128),(R u28 Z1403 28)⟩⟩,⟨⟨Z538,Z1819,Z2684,Z3713⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z2143 u10 10),Z2863,Z3882⟩,⟨Z1184,(R u101 Z2310 101),(R (R Z3102 u92 92) u123 123),Z4070⟩,⟨(R u94 Z1536 94),(R u121 Z2516 121),Z3339,(R u94 Z1536 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u94 (R Z1547 u90 90) 94),Z2541,Z3384⟩,⟨(R u28 Z563 28),Z1839,Z2689,Z3722⟩,⟨(R u82 Z891 82),Z2175,(R Z2881 u64 64),Z3940⟩,⟨Z1197,Z2329,(R u57 Z3112 57),Z4075⟩⟩,⟨⟨Z264,Z1582,Z2615,Z3519⟩,⟨(R u94 (R u74 Z690 74) 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2753,Z3778⟩,⟨Z952,Z2225,(R u57 Z2924 57),(R (R Z3981 u26 26) u90 90)⟩,⟨Z1227,Z2356,(R (R Z3184 u30 30) u64 64),Z4138⟩⟩,⟨⟨(R u71 Z370 71),(R u128 Z1641 128),Z2650,Z3618⟩,⟨Z762,Z2029,Z2773,Z3827⟩,⟨Z1025,Z2242,(R (R u121 Z2945 121) u123 123),(R (R Z4017 u26 26) u90 90)⟩,⟨Z1367,Z2401,(R u128 Z3293 128),Z4157⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R Z1763 u66 66) u97 97),Z2667,Z3666⟩,⟨Z795,(R u121 Z2093 121),(R Z2829 u39 39),Z3866⟩,⟨(R u7 Z1148 7),Z2265,(R u57 Z3002 57),Z4043⟩,⟨(R u28 Z1414 28),(R Z2461 u64 64),(R u128 Z3309 128),(R u28 Z1414 28)⟩⟩⟩,⟨⟨⟨Z157,Z1557,(R Z2565 u18 18),Z3390⟩,⟨(R u74 Z576 74),Z1853,Z2693,Z3756⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2195,(R u128 Z2905 128),Z3952⟩,⟨Z1201,Z2335,(R u57 Z3123 57),Z4107⟩⟩,⟨⟨(R u7 Z305 7),Z1590,Z2620,Z3545⟩,⟨(R u7 Z716 7),(R u37 Z1908 37),Z2758,Z3786⟩,⟨(R Z964 u67 67),Z2229,(R u57 Z2928 57),Z3990⟩,⟨(R u57 Z1251 57),Z2372,Z3231,Z4142⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1726,Z2654,Z3644⟩,⟨Z772,Z2053,Z2790,Z3832⟩,⟨(R Z1046 u5 5),Z2252,(R u57 Z2949 57),(R (R Z4025 u26 26) u90 90)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2415,(R u128 Z3297 128),Z4161⟩⟩,⟨⟨Z522,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2677,Z3689⟩,⟨Z801,(R u121 Z2106 121),Z2839,Z3875⟩,⟨(R u71 Z1167 71),Z2269,(R u57 Z3012 57),Z4053⟩,⟨(R Z1470 u30 30),Z2488,Z3319,(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1566,(R u82 Z2577 82),Z3458⟩,⟨Z605,Z1867,Z2700,Z3760⟩,⟨Z926,Z2214,(R u57 Z2916 57),Z3960⟩,⟨Z1209,Z2342,(R u121 Z3149 121),Z4111⟩⟩,⟨⟨(R u71 Z321 71),Z1598,(R Z2641 u123 123),Z3585⟩,⟨(R u7 Z725 7),Z1931,Z2765,Z3801⟩,⟨(R u28 Z975 28),Z2234,(R u121 Z2933 121),Z3995⟩,⟨(R u121 Z1277 121),Z2382,(R Z3235 u64 64),Z4146⟩⟩,⟨⟨(R u65 Z424 65),Z1732,Z2659,Z3652⟩,⟨Z777,Z2057,Z2806,Z3854⟩,⟨(R Z1099 u18 18),Z2257,(R u121 Z2973 121),(R (R Z4029 u26 26) u90 90)⟩,⟨(R u28 Z1400 28),Z2435,(R u128 Z3301 128),Z4167⟩⟩,⟨⟨Z529,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2681,Z3708⟩,⟨Z811,(R Z2140 u10 10),(R Z2856 u103 103),Z3879⟩,⟨(R u71 Z1175 71),(R u37 Z2278 37),(R Z3073 u64 64),Z4059⟩,⟨(R u94 Z1530 94),(R u57 Z2499 57),Z3331,(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨Z187,Z1572,Z2597,Z3486⟩,⟨Z644,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2734 101),Z3764⟩,⟨Z945,(R Z2221 u123 123),(R u57 Z2920 57),Z3972⟩,⟨Z1222,Z2346,(R (R Z3180 u30 30) u64 64),Z4134⟩⟩,⟨⟨(R u7 Z343 7),(R u28 Z1623 28),(R Z2646 u123 123),Z3613⟩,⟨(R u71 Z749 71),Z2022,Z2769,Z3823⟩,⟨Z1006,Z2238,(R u121 Z2941 121),Z4008⟩,⟨(R u28 Z1343 28),Z2389,(R u128 Z3247 128),Z4153⟩⟩,⟨⟨(R u74 Z473 74),Z1752,Z2663,Z3658⟩,⟨Z785,(R u57 Z2070 57),Z2813,Z3861⟩,⟨(R u7 Z1135 7),Z2261,(R u121 Z2978 121),(R (R Z4033 u26 26) u90 90)⟩,⟨(R u28 Z1404 28),(R Z2456 u64 64),(R u128 Z3305 128),(R u28 Z1404 28)⟩⟩,⟨⟨(R Z540 u67 67),Z1823,Z2685,Z3715⟩,⟨(R u82 (R u65 Z845 65) 82),(R u74 Z2161 74),Z2869,Z3883⟩,⟨Z1186,(R u101 Z2313 101),Z3105,Z4071⟩,⟨(R u94 Z1540 94),(R u121 Z2519 121),Z3341,(R u94 Z1540 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u94 (R Z1551 u90 90) 94),Z2562,Z3385⟩,⟨(R Z568 u10 10),Z1842,Z2690,Z3733⟩,⟨(R u82 Z894 82),Z2191,(R Z2883 u64 64),(R (R Z3942 u26 26) u90 90)⟩,⟨Z1198,Z2330,(R u57 Z3116 57),Z4078⟩⟩,⟨⟨Z267,Z1584,Z2616,Z3524⟩,⟨(R u7 Z707 7),Z1905,Z2754,Z3780⟩,⟨Z954,Z2226,(R u57 Z2925 57),Z3982⟩,⟨Z1235,Z2361,(R u128 (R u94 Z3188 94) 128),Z4139⟩⟩,⟨⟨Z386,Z1712,Z2651,Z3619⟩,⟨Z765,Z2030,Z2780,Z3828⟩,⟨Z1028,Z2243,Z2946,(R (R Z4018 u26 26) u90 90)⟩,⟨Z1384,(R Z2404 u39 39),(R u128 Z3294 128),Z4158⟩⟩,⟨⟨Z493,Z1765,Z2674,Z3668⟩,⟨Z796,(R u121 Z2096 121),(R Z2830 u39 39),Z3868⟩,⟨(R u7 Z1149 7),Z2266,(R u57 Z3003 57),Z4044⟩,⟨(R u28 (R Z1416 u26 26) 28),(R u128 Z2469 128),(R u128 Z3310 128),(R u28 (R Z1416 u26 26) 28)⟩⟩⟩,⟨⟨⟨Z159,Z1560,(R Z2566 u18 18),Z3427⟩,⟨(R u74 Z583 74),Z1856,Z2694,Z3757⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2196,Z2908,Z3955⟩,⟨Z1202,Z2339,(R u121 Z3137 121),Z4108⟩⟩,⟨⟨(R u7 Z314 7),Z1591,Z2624,Z3572⟩,⟨(R u7 Z720 7),(R u37 Z1910 37),Z2760,Z3787⟩,⟨(R Z966 u67 67),Z2230,(R u57 Z2929 57),Z3991⟩,⟨(R u57 Z1253 57),Z2374,(R Z3232 u64 64),Z4143⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1727,Z2655,Z3645⟩,⟨Z773,Z2054,Z2791,Z3833⟩,⟨(R Z1049 u5 5),Z2253,(R u57 Z2951 57),(R (R Z4026 u26 26) u90 90)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z2430 u103 103),(R u128 Z3298 128),Z4162⟩⟩,⟨⟨Z523,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2678,Z3696⟩,⟨Z802,Z2117,Z2850,Z3876⟩,⟨(R u71 Z1171 71),Z2270,(R u57 Z3013 57),Z4056⟩,⟨Z1499,(R u57 Z2490 57),Z3321,Z1499⟩⟩⟩,⟨⟨⟨Z184,Z1568,(R u82 Z2586 82),Z3470⟩,⟨Z606,Z1868,(R u37 Z2703 37),Z3761⟩,⟨Z935,(R Z2217 u123 123),(R u57 Z2917 57),(R (R Z3962 u26 26) u90 90)⟩,⟨Z1213,Z2343,(R u121 Z3150 121),Z4112⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1603,(R Z2642 u123 123),Z3589⟩,⟨(R u71 Z739 71),(R u101 Z1932 101),Z2766,Z3805⟩,⟨(R u82 Z997 82),Z2235,(R u121 Z2934 121),Z3996⟩,⟨(R u121 Z1279 121),Z2383,(R Z3236 u64 64),Z4147⟩⟩,⟨⟨(R u65 Z428 65),(R Z1737 u33 33),Z2660,Z3653⟩,⟨Z778,(R Z2061 u103 103),Z2807,Z3858⟩,⟨(R (R Z1102 u18 18) u30 30),Z2258,(R u121 Z2974 121),(R (R Z4030 u26 26) u90 90)⟩,⟨(R u28 Z1401 28),Z2436,(R u128 Z3302 128),(R u28 Z1401 28)⟩⟩,⟨⟨Z531,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2682,Z3710⟩,⟨(R Z833 u18 18),(R Z2141 u10 10),Z2859,Z3880⟩,⟨Z1177,Z2299,(R u128 Z3089 128),Z4061⟩,⟨(R u94 Z1534 94),(R u57 Z2503 57),Z3333,(R u94 Z1534 94)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1574,Z2601,Z3500⟩,⟨Z652,(R u101 Z1891 101),(R u101 Z2740 101),Z3769⟩,⟨Z947,(R Z2222 u123 123),(R u57 Z2921 57),Z3975⟩,⟨Z1223,Z2348,(R (R Z3181 u30 30) u64 64),Z4135⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1630 u30 30) u64 64),Z2647,Z3614⟩,⟨(R u71 Z751 71),Z2023,Z2770,Z3824⟩,⟨(R u82 Z1009 82),Z2239,(R u121 Z2942 121),Z4009⟩,⟨(R u28 Z1344 28),Z2392,Z3257,Z4154⟩⟩,⟨⟨(R u74 Z479 74),Z1755,Z2664,Z3661⟩,⟨Z788,(R u57 Z2074 57),Z2815,Z3862⟩,⟨(R u7 Z1137 7),Z2262,(R u121 Z2980 121),Z4038⟩,⟨(R u28 Z1411 28),(R Z2458 u64 64),(R u128 Z3306 128),(R u28 Z1411 28)⟩⟩,⟨⟨(R Z541 u67 67),Z1824,Z2686,Z3716⟩,⟨(R u82 (R u65 Z847 65) 82),Z2164,Z2875,Z3884⟩,⟨Z1189,(R u101 Z2316 101),(R u57 Z3106 57),Z4072⟩,⟨(R u94 Z1541 94),(R u121 Z2523 121),Z3351,(R u94 Z1541 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u94 (R Z1552 u90 90) 94),(R Z2563 u18 18),Z3386⟩,⟨(R u74 Z573 74),Z1843,Z2691,Z3746⟩,⟨(R u82 Z897 82),Z2193,(R Z2884 u64 64),Z3943⟩,⟨Z1199,Z2332,(R u57 Z3117 57),Z4105⟩⟩,⟨⟨(R Z269 u5 5),Z1585,Z2618,Z3531⟩,⟨(R u7 Z713 7),(R u37 Z1906 37),Z2755,Z3782⟩,⟨Z958,Z2227,(R u57 Z2926 57),Z3984⟩,⟨(R u57 Z1248 57),Z2366,Z3211,Z4140⟩⟩,⟨⟨(R u1 Z398 1),Z1723,Z2652,Z3620⟩,⟨Z768,Z2031,Z2784,Z3829⟩,⟨Z1030,Z2250,(R u57 Z2947 57),(R (R Z4019 u26 26) u90 90)⟩,⟨(R Z1388 u92 92),(R Z2406 u39 39),(R u128 Z3295 128),Z4159⟩⟩,⟨⟨Z503,Z1773,Z2675,Z3670⟩,⟨Z799,(R u121 Z2100 121),Z2833,Z3873⟩,⟨(R u71 Z1163 71),Z2267,(R u57 Z3010 57),Z4045⟩,⟨Z1447,(R u128 Z2471 128),(R u128 Z3314 128),Z1447⟩⟩⟩,⟨⟨⟨Z160,Z1562,(R Z2567 u18 18),Z3437⟩,⟨(R Z597 u92 92),Z1865,Z2696,Z3758⟩,⟨Z917,Z2203,(R u57 Z2914 57),Z3957⟩,⟨Z1203,Z2340,(R u121 Z3138 121),Z4109⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1592,Z2630,Z3575⟩,⟨(R u7 Z722 7),(R u37 Z1912 37),Z2762,Z3789⟩,⟨(R Z969 u67 67),Z2231,(R u121 Z2931 121),Z3993⟩,⟨(R u121 Z1274 121),Z2378,(R Z3233 u64 64),Z4144⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1728,Z2656,Z3647⟩,⟨Z774,Z2055,Z2792,Z3835⟩,⟨(R Z1072 u69 69),Z2255,(R u57 Z2952 57),(R (R Z4027 u26 26) u90 90)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z2432 u103 103),(R u128 Z3299 128),Z4165⟩⟩,⟨⟨Z525,Z1799,Z2679,Z3699⟩,⟨Z803,Z2138,(R Z2853 u103 103),Z3877⟩,⟨(R u71 Z1172 71),Z2271,(R u57 Z3014 57),Z4057⟩,⟨(R u94 Z1528 94),(R u57 Z2493 57),Z3324,(R u94 Z1528 94)⟩⟩⟩,⟨⟨⟨Z185,Z1569,Z2588,Z3472⟩,⟨Z609,Z1869,Z2722,Z3762⟩,⟨(R Z938 u3 3),(R Z2219 u123 123),(R u57 Z2918 57),Z3968⟩,⟨Z1215,Z2344,Z3158,Z4132⟩⟩,⟨⟨Z334,Z1606,(R Z2644 u123 123),Z3595⟩,⟨(R u71 Z742 71),(R u101 Z1940 101),Z2767,Z3820⟩,⟨(R u82 Z999 82),Z2236,(R u121 Z2939 121),(R (R Z3999 u26 26) u90 90)⟩,⟨(R u121 Z1280 121),Z2385,(R u128 Z3245 128),Z4148⟩⟩,⟨⟨(R u74 Z467 74),Z1749,Z2661,Z3654⟩,⟨Z780,Z2064,Z2808,Z3859⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2259,(R u121 Z2975 121),(R (R Z4031 u26 26) u90 90)⟩,⟨(R u28 Z1402 28),Z2440,(R u128 Z3303 128),(R u28 Z1402 28)⟩⟩,⟨⟨Z535,Z1818,Z2683,Z3712⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z2142 u10 10),Z2862,Z3881⟩,⟨Z1182,(R u101 Z2304 101),(R u128 Z3095 128),Z4067⟩,⟨(R u94 Z1535 94),(R Z2511 u33 33),Z3337,(R u94 Z1535 94)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1580,Z2606,Z3505⟩,⟨(R (R Z675 u10 10) u30 30),(R u101 Z1892 101),(R u101 Z2742 101),Z3775⟩,⟨Z948,Z2223,(R u57 Z2922 57),Z3976⟩,⟨Z1225,Z2349,(R (R Z3182 u30 30) u64 64),Z4136⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1635 94),Z2648,Z3615⟩,⟨Z758,Z2025,Z2771,Z3825⟩,⟨(R Z1021 u92 92),Z2240,(R u121 Z2943 121),Z4014⟩,⟨(R u28 Z1346 28),Z2394,(R Z3263 u123 123),Z4155⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R Z1760 u66 66) u97 97),Z2665,Z3663⟩,⟨Z790,(R u57 Z2076 57),Z2817,Z3863⟩,⟨(R u7 Z1139 7),Z2263,(R u57 Z3000 57),Z4041⟩,⟨(R u28 Z1412 28),(R Z2459 u64 64),(R u128 Z3307 128),(R u28 Z1412 28)⟩⟩,⟨⟨Z546,Z1829,Z2687,Z3718⟩,⟨(R u65 Z849 65),Z2170,Z2878,Z3885⟩,⟨Z1191,(R u101 Z2317 101),(R u57 Z3110 57),Z4073⟩,⟨(R u94 Z1542 94),(R u121 Z2525 121),Z3372,(R u94 Z1542 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464210 ok2464210)
