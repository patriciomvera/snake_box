import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522841) (lf 155653) (lf 155653)) (lf 106113677861009) (lf 33539064504365) (lf 1008927827197329612)) (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (lf 88859811120685952352403462) (lf 55531042086981) (lf 61029808365639)) (node (node (lf 117108257235091) (lf 1572871) (lf 117108257235091) (lf 117108257235091)) (lf 103915460059301) (lf 13758931085) (lf 1957999)) (node (node (lf 50031738724379) (lf 1597632) (lf 50031738724379) (lf 50031738724379)) (lf 12148170915) (lf 122610110881943) (lf 8255266875))) (node (node (node (lf 2483101701) (lf 3522857) (lf 2483101701) (lf 2483101701)) (lf 24741763391523) (lf 103916399599773) (lf 1843297)) (node (node (lf 2214731785) (lf 3318163) (lf 2214731785) (lf 2214731785)) (lf 57727112241189) (lf 12027664488512300269574) (lf 7047274597)) (node (node (lf 7822230220957885309074) (lf 123155503644696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7449485359) (lf 15101206733) (lf 1657385143260479536)) (node (node (lf 51131384569877) (lf 2080963) (lf 51131384569877) (lf 51131384569877)) (lf 11363464594523139899412) (lf 119311441764505) (lf 17114718431))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88253503491431971867082756) (lf 106115691405471) (lf 7181475939)) (node (node (lf 1812111379) (lf 3178857) (lf 1812111379) (lf 1812111379)) (lf 1044928033423917192) (lf 1044953874766020804) (lf 8255299691)) (node (node (lf 100615985488019) (lf 117659019165736) (lf 100615985488019) (lf 100615985488019)) (lf 8781505959783715651750) (lf 14698569875) (lf 2023651)) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (lf 93696104703966975552176150) (lf 14967087323) (lf 3260675))) (node (node (node (lf 92919001325701) (lf 3195205) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436549) (lf 12953575613) (lf 59930162274341)) (node (node (lf 29139004465171) (lf 3539315) (lf 29139004465171) (lf 29139004465171)) (lf 129205167038635) (lf 1053962173398220994) (lf 7315742765)) (node (node (lf 88520954929301) (lf 123157382692916) (lf 88520954929301) (lf 88520954929301)) (lf 106114751733905) (lf 121510599237781) (lf 16712130775)) (node (lf 14966841503) (lf 1531963) (lf 6510321749) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (lf 2886000675) (lf 4094124077) (lf 1826911)) (node (node (lf 9961593105864873607174) (lf 3359063) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005338443943) (lf 14295867589) (lf 108203214755541699262988326)) (node (node (lf 86321931657349) (lf 14228185172) (lf 86321931657349) (lf 86321931657349)) (lf 130304812916909) (lf 8707854109071898083468) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 14362869846) (lf 102815008792731) (lf 102815008792731)) (lf 12282388627) (lf 8191327264458147414166) (lf 16846250171))) (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 103915996946589) (lf 53332555800657)) (node (node (lf 5436219409) (lf 3490145) (lf 5436219409) (lf 5436219409)) (lf 26940786647049) (lf 14027382981) (lf 1621353597059760168)) (node (node (lf 30238247673875) (lf 94568469331996) (lf 30238247673875) (lf 30238247673875)) (lf 4228243495) (lf 1728595) (lf 1007735)) (node (node (lf 88521223397525) (lf 2080847) (lf 88521223397525) (lf 88521223397525)) (lf 103366241173668) (lf 15101272277) (lf 17114800353))) (node (node (node (lf 581639) (lf 3522871) (lf 581639) (lf 581639)) (lf 99517413499043) (lf 140200686117047) (lf 106993846205060452603936802)) (node (node (lf 10403094675) (lf 3244399) (lf 10403094675) (lf 10403094675)) (lf 32438747504683) (lf 1044953874766020744) (lf 16040960235)) (node (node (lf 7895918115861830975622) (lf 16644374568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3288719401) (lf 48933972254741) (lf 2056403)) (node (node (lf 6375596059) (lf 17047535718) (lf 6375596059) (lf 6375596059)) (lf 100617327796375) (lf 14967070931) (lf 3449251))) (node (node (node (lf 10268844169) (lf 3211591) (lf 10268844169) (lf 10268844169)) (lf 8412526037914533249156) (lf 12953559201) (lf 13134568224772871192612)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (lf 1053944579064422562) (lf 5436448781) (lf 893005)) (node (node (lf 119307817394327) (lf 102266795671606) (lf 119307817394327) (lf 119307817394327)) (lf 1466419) (lf 990909030104334484) (lf 17114783927)) (node (lf 53328528793625) (lf 94905178124557991190806554) (lf 6510321693) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (lf 12013838499) (lf 4094074909) (lf 12913148743045081579550)) (node (node (lf 1433759) (lf 3490135) (lf 1433759) (lf 1433759)) (lf 127005875298467) (lf 14295801989) (lf 131407143297191)) (node (node (lf 117108257235077) (lf 2031751) (lf 117108257235077) (lf 117108257235077)) (lf 8707709976289488486564) (lf 909391) (lf 1144045712696787118)) (node (node (lf 120409073868947) (lf 2031808) (lf 120409073868947) (lf 120409073868947)) (lf 33538661834789) (lf 9076798001593970114710) (lf 208915397443676))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 864795044384964764) (lf 12986944728738600452128)) (node (node (lf 11879456905) (lf 3391845) (lf 11879456905) (lf 11879456905)) (lf 89464347826474012186542088) (lf 15638077639) (lf 16712016103)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (lf 12819243183) (lf 6107619411) (lf 1007715)) (node (node (lf 121506572230805) (lf 16644735060) (lf 121506572230805) (lf 121506572230805)) (lf 103366241058964) (lf 136903762026649) (lf 17047683296))) (node (node (node (lf 1630343) (lf 3326269) (lf 1630343) (lf 1630343)) (lf 95119098552453) (lf 105015911309471) (lf 15772475619)) (node (node (lf 12013723795) (lf 3375473) (lf 12013723795) (lf 12013723795)) (lf 58827831894059) (lf 876635) (lf 16040943787)) (node (node (lf 31337759301653) (lf 13087637548) (lf 31337759301653) (lf 31337759301653)) (lf 3288670225) (lf 12544182333624451366932) (lf 1728691)) (node (lf 10805829787) (lf 1107986125593821334) (lf 9224371956933029675162) (lf 3383707))) (node (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (lf 30239321546787) (lf 581699) (lf 1062977070778040516)) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (lf 90673421238059478307651620) (lf 6241755149) (lf 59930162339885)) (node (node (lf 7969714099905612644488) (lf 123157516910646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 48934106488855) (lf 16712130793)) (node (lf 10625473221738958618640) (lf 138001260044443) (lf 6241755165) (lf 3227927)))) (node (node (node (node (lf 873787397950718084) (lf 3375401) (lf 873787397950718084) (lf 873787397950718084)) (lf 15235080355) (lf 106115557187757) (lf 140202699612319)) (node (node (lf 1140957193) (lf 3162463) (lf 1140957193) (lf 1140957193)) (lf 8486322024707362447494) (lf 125907840311429) (lf 9076843046387410583718)) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (lf 8707709976289488437388) (lf 1958095) (lf 7449944145)) (node (node (lf 18143888236565) (lf 15033983072) (lf 18143888236565) (lf 18143888236565)) (lf 33538661720085) (lf 53332287348761) (lf 1711434935858593852))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (lf 29140078338053) (lf 1432179320012783646) (lf 15101206689)) (node (node (lf 14027202705) (lf 3539301) (lf 14027202705) (lf 14027202705)) (lf 128104984289447) (lf 15638143173) (lf 136904835899561)) (node (node (lf 118207768879251) (lf 98967321215016) (lf 118207768879251) (lf 118207768879251)) (lf 16040452267) (lf 14698586323) (lf 811059)) (node (node (lf 8117414157133615939732) (lf 17047404630) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638307680295) (lf 1794139) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 3326271) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125905424130181) (lf 140200551833775) (lf 1876069)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (lf 10994736881380318601250) (lf 1925325) (lf 7315742821)) (node (node (lf 84628054252200188107210772) (lf 17047060524) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106114751783081) (lf 119311307530389) (lf 7986798647)) (node (lf 12819095707) (lf 31339772813337) (lf 53332555816989) (lf 3178765))) (node (node (node (lf 9887797112474236461060) (lf 3227987) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540153895) (lf 1630403) (lf 1062977070777794724)) (node (node (lf 46732801122309) (lf 3383707) (lf 46732801122309) (lf 46732801122309)) (lf 97318390292645) (lf 14832771277) (lf 130307833233612)) (node (node (lf 972865490711117960) (lf 13893058618) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959840803) (lf 103366625961301253300994070) (lf 2056315)) (node (lf 88521223381137) (lf 9224227824150619963546) (lf 123709890928845) (lf 3408153))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 286725) (lf 286725)) (lf 123705863905425) (lf 33539064504349) (lf 1008927827197329564)) (node (node (lf 95118293049477) (lf 3473749) (lf 95118293049477) (lf 95118293049477)) (lf 100616656707747) (lf 55531042021381) (lf 108203214782563847118798918)) (node (node (lf 99516339626131) (lf 1572999) (lf 99516339626131) (lf 99516339626131)) (lf 130303739125925) (lf 15906611405) (lf 7449960551)) (node (node (lf 10404368998033204142098) (lf 1572943) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148170899) (lf 119311441649815) (lf 17114816747))) (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (lf 29139809902627) (lf 106115557138605) (lf 53332690051105)) (node (node (lf 3288473609) (lf 3375457) (lf 3288473609) (lf 3288473609)) (lf 57727649128487) (lf 12027736546106338197510) (lf 57731273498665)) (node (node (lf 7822230218758660702340) (lf 126454038577176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3154468903) (lf 14027432081) (lf 1657385143260282928)) (node (node (lf 85837127663781805736280084) (lf 14362001487) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11363464596172608667668) (lf 16711885015) (lf 17114718399))) (node (node (node (lf 73735) (lf 3359031) (lf 73735) (lf 73735)) (lf 95119098552483) (lf 140200686117051) (lf 6778806307)) (node (node (lf 5570224147) (lf 3359083) (lf 5570224147) (lf 5570224147)) (lf 1044931881915957384) (lf 972891882010476680) (lf 7449960491)) (node (node (lf 118209782145171) (lf 123156577386536) (lf 118209782145171) (lf 118209782145171)) (lf 1450033) (lf 8043744303020015894674) (lf 2023635)) (node (node (lf 2214846487) (lf 16644866148) (lf 2214846487) (lf 2214846487)) (lf 93696104730989123407757334) (lf 14832853203) (lf 3293443))) (node (node (node (lf 10268778629) (lf 3227973) (lf 10268778629) (lf 10268778629)) (lf 6641602578041397330052) (lf 12953575601) (lf 13134568226422340206660)) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (lf 129205167022243) (lf 1679437) (lf 893029)) (node (node (lf 84122774184073) (lf 125356405981236) (lf 84122774184073) (lf 84122774184073)) (lf 797232803100295312) (lf 990910679573217476) (lf 16712130743)) (node (lf 8191210140627843104918) (lf 94905178124558541550665770) (lf 53332555767837) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (lf 87650737709102135901454371) (lf 4094124061) (lf 53332690034775)) (node (node (lf 1302673) (lf 3408215) (lf 1302673) (lf 1302673)) (lf 127005875314855) (lf 15369609413) (lf 108203214782563847118569510)) (node (node (lf 99516339658901) (lf 14362001415) (lf 99516339658901) (lf 99516339658901)) (lf 130304812884133) (lf 663631) (lf 140203773452463)) (node (node (lf 102814874558611) (lf 15033958496) (lf 102814874558611) (lf 102814874558611)) (lf 12550824099) (lf 9076798002144061571222) (lf 16846119099))) (node (node (node (lf 4630683653) (lf 3440941) (lf 4630683653) (lf 4630683653)) (lf 55528894275619) (lf 864795044787683484) (lf 53332555735073)) (node (node (lf 9731940489) (lf 3514795) (lf 9731940489) (lf 9731940489)) (lf 89462576903014139050622984) (lf 14564253893) (lf 136904835916005)) (node (node (lf 30238650343447) (lf 102265050841116) (lf 30238650343447) (lf 30238650343447)) (lf 7449468967) (lf 5839167571) (lf 974947)) (node (node (lf 88521223397517) (lf 2080975) (lf 88521223397517) (lf 88521223397517)) (lf 103366241173652) (lf 136904298930389) (lf 17114800321))) (node (node (node (lf 1122439) (lf 3211577) (lf 1122439) (lf 1122439)) (lf 125905692565667) (lf 140200686117039) (lf 15504023779)) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (lf 32438613270563) (lf 1044953874766004360) (lf 15906726115)) (node (node (lf 7896026205551422750854) (lf 17047027752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 26941055115281) (lf 51132995510293) (lf 2056371)) (node (node (lf 4228112407) (lf 2081016) (lf 4228112407) (lf 4228112407)) (lf 855784546461073558) (lf 14967070875) (lf 3482023))) (node (node (node (lf 11342585993) (lf 3227975) (lf 11342585993) (lf 11342585993)) (lf 8412526040113556504708) (lf 12953460897) (lf 13134568226422339960868)) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (lf 1417261) (lf 6241755205) (lf 892973)) (node (node (lf 119307280507017) (lf 12886392886) (lf 119307280507017) (lf 119307280507017)) (lf 3691421747) (lf 990910679573102740) (lf 16577781975)) (node (lf 53328528777241) (lf 105015911211163) (lf 6241820749) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3359011) (lf 1335443) (lf 1335443)) (lf 15235063971) (lf 4094009373) (lf 123710025195735)) (node (node (lf 1695903) (lf 3539287) (lf 1695903) (lf 1695903)) (lf 127005875364007) (lf 15369543813) (lf 9076870068535266394310)) (node (node (lf 117110136316053) (lf 2080775) (lf 117110136316053) (lf 117110136316053)) (lf 8707655931444491223180) (lf 1712335) (lf 1144045712428351662)) (node (node (lf 981871590655615122) (lf 2080960) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538930286629) (lf 1777753) (lf 208915397443644))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 1564735) (lf 12986944728738332016672)) (node (node (lf 14026940553) (lf 3424613) (lf 14026940553) (lf 14026940553)) (lf 89464347826477860678582280) (lf 15638143175) (lf 136904835915945)) (node (node (lf 84023517438318590189256710) (lf 16644276252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040468655) (lf 5839151123) (lf 1007699)) (node (node (lf 121506572181645) (lf 17047388244) (lf 121506572181645) (lf 121506572181645)) (lf 1499191) (lf 16711950553) (lf 17047486656))) (node (node (node (lf 1122313) (lf 3211583) (lf 1122313) (lf 1122313)) (lf 125905692598437) (lf 140200551866551) (lf 15504007331)) (node (node (lf 14161207443) (lf 3408241) (lf 14161207443) (lf 14161207443)) (lf 10994520702001000833058) (lf 12175328519692063703106) (lf 15772442795)) (node (node (lf 31338296188951) (lf 123156845821996) (lf 31338296188951) (lf 31338296188951)) (lf 11215841098488869093392) (lf 12544200348022960848916) (lf 1126035161941164210)) (node (lf 10805829783) (lf 1107989974220062870) (lf 1810525) (lf 3178761))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 24740957921293) (lf 24740957921293)) (lf 56627600613411) (lf 680003) (lf 1062977070778040484)) (node (node (lf 29139004465157) (lf 3473789) (lf 29139004465157) (lf 29139004465157)) (lf 90673421184014633310388236) (lf 7315496973) (lf 7315497005)) (node (node (lf 972865490711134356) (lf 16644489270) (lf 972865490711134356) (lf 972865490711134356)) (lf 3959873587) (lf 52232641470535) (lf 16712130777)) (node (lf 106113677910173) (lf 7010609527555859234970) (lf 123709890978005) (lf 3277079)))) (node (node (node (node (lf 1089541) (lf 3408169) (lf 1089541) (lf 1089541)) (lf 15235113123) (lf 106115557187741) (lf 140202699579551)) (node (node (lf 2214731789) (lf 3211615) (lf 2214731789) (lf 2214731789)) (lf 8486322024707295297670) (lf 125908377182341) (lf 9076870068535266164902)) (node (node (lf 117110136283269) (lf 12886147096) (lf 117110136283269) (lf 117110136283269)) (lf 1433647) (lf 1712209) (lf 7449747505)) (node (node (lf 51129505521691) (lf 2031683) (lf 51129505521691) (lf 51129505521691)) (lf 11363464596172608782372) (lf 53332287332377) (lf 208914457788476))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (lf 55528894341157) (lf 1432179319744348190) (lf 8302034753247350751392)) (node (node (lf 7674638256168252833928) (lf 3359079) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 792726454291169416) (lf 15637979273) (lf 15638241449)) (node (node (lf 100615985504407) (lf 100066832859176) (lf 100615985504407) (lf 100615985504407)) (lf 12819226791) (lf 14295916691) (lf 679987)) (node (node (lf 8117414157133615939724) (lf 125359358771296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 93694038668630720082395158) (lf 6241869851) (lf 3195139))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 99517413499013) (lf 140200551833759) (lf 57731139264581)) (node (node (lf 15944596496403) (lf 3539313) (lf 15944596496403) (lf 15944596496403)) (lf 102816082665643) (lf 1794243) (lf 893035)) (node (node (lf 84628054252196339615170568) (lf 12886376500) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106114751766697) (lf 121510330785989) (lf 7986667575)) (node (lf 14966579355) (lf 31339772715033) (lf 6241869909) (lf 3244301))) (node (node (node (lf 9887797121270329483268) (lf 3277139) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540137507) (lf 1728707) (lf 1892455)) (node (node (lf 83418980732527781374738436) (lf 10470088732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915728511147) (lf 15906513101) (lf 130307833233580)) (node (node (lf 1269787) (lf 16644522042) (lf 1269787) (lf 1269787)) (lf 3959840787) (lf 103367511432038939215151126) (lf 1007723)) (node (lf 106113677893785) (lf 9224218816401005428890) (lf 123709890928797) (lf 3424537))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454609) (lf 4094124085) (lf 1008927827197264028)) (node (node (lf 112711552966797) (lf 3490133) (lf 112711552966797) (lf 112711552966797)) (lf 127004935774371) (lf 11953868503918561476612) (lf 108203214782563847118798886)) (node (node (lf 117108525670547) (lf 1597575) (lf 117108525670547) (lf 117108525670547)) (lf 130303739125901) (lf 14832738445) (lf 7449927727)) (node (node (lf 10404369013426501156891) (lf 1695936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12550856883) (lf 122609976533143) (lf 17114816731))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (lf 55528088969251) (lf 106115557138589) (lf 53332690018385)) (node (node (lf 3288604689) (lf 3408225) (lf 3288604689) (lf 3288604689)) (lf 57728185999399) (lf 15503909063) (lf 7047274537)) (node (node (lf 7822230220957885309060) (lf 16644243480) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228243499) (lf 15101206673) (lf 1657385142991847472)) (node (node (lf 85837127663780156267462668) (lf 2031695) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 99517816152213) (lf 14564384921) (lf 140204578824415))) (node (node (node (lf 188423) (lf 3408183) (lf 188423) (lf 188423)) (lf 99517145063587) (lf 106115691372719) (lf 7181492323)) (node (node (lf 82814444134824463330082835) (lf 3457387) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1044931881915941000) (lf 1044949476048404616) (lf 7181459499)) (node (node (lf 118209782210711) (lf 125355600674856) (lf 118209782210711) (lf 118209782210711)) (lf 26941189365801) (lf 1744981) (lf 2023603)) (node (node (lf 4228128799) (lf 17047519332) (lf 4228128799) (lf 4228128799)) (lf 93696104730988573316399126) (lf 16846135515) (lf 3326211))) (node (node (node (lf 11342520453) (lf 3342661) (lf 11342520453) (lf 11342520453)) (lf 8412526040113757855906) (lf 12953575585) (lf 13134568226422340206628)) (node (node (lf 46732801122323) (lf 3449251) (lf 46732801122323) (lf 46732801122323)) (lf 1053937981860438178) (lf 5436448837) (lf 7315693645)) (node (node (lf 119307280507029) (lf 16644472884) (lf 119307280507029) (lf 119307280507029)) (lf 864788446912544912) (lf 990910679573217428) (lf 17114783975)) (node (lf 1318945) (lf 94905178124558541550665754) (lf 6510321741) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1597573) (lf 1597573)) (lf 11208532131) (lf 33538661785629) (lf 53332690034719)) (node (node (lf 1433745) (lf 3424599) (lf 1433745) (lf 1433745)) (lf 100617059360931) (lf 13758931077) (lf 108203214782563297027211302)) (node (node (lf 117108525703317) (lf 15033491552) (lf 117108525703317) (lf 117108525703317)) (lf 130303739076749) (lf 647239) (lf 1144045712696983758)) (node (node (lf 120409073885339) (lf 15302393956) (lf 120409073885339) (lf 120409073885339)) (lf 12550824083) (lf 9076770979996205891734) (lf 1144052309766652090))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (lf 29140078370853) (lf 864795044787617948) (lf 12986944728738600517712)) (node (node (lf 10805715085) (lf 3342691) (lf 10805715085) (lf 10805715085)) (lf 89464347826477860678582308) (lf 13356277897) (lf 15638257893)) (node (node (lf 47832447000599) (lf 12886179868) (lf 47832447000599) (lf 47832447000599)) (lf 7449600047) (lf 6107603027) (lf 974931)) (node (node (lf 103914654638235) (lf 117661971955796) (lf 103914654638235) (lf 103914654638235)) (lf 99517749035156) (lf 16711885013) (lf 17114603713))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (lf 125906229436579) (lf 140200686117023) (lf 15772459235)) (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (lf 58826892337187) (lf 876621) (lf 15906726059)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (lf 3288703017) (lf 12544200349672429731908) (lf 1859795)) (node (lf 6375596055) (lf 1107989974220161190) (lf 14698569883) (lf 3514795))) (node (node (node (lf 11342651529) (lf 3342663) (lf 11342651529) (lf 11342651529)) (lf 8412526040113757855876) (lf 869299194305052832) (lf 128108474425509)) (node (node (lf 29138736029701) (lf 3391869) (lf 29138736029701) (lf 29138736029701)) (lf 59926672416811) (lf 7315497029) (lf 7315693645)) (node (node (lf 88520954912905) (lf 12214362166) (lf 88520954912905) (lf 88520954912905)) (lf 3959857203) (lf 1761367) (lf 16577781943)) (node (lf 53328528777233) (lf 138001528610971) (lf 51132995575837) (lf 3473683)))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 11658617006051033448476) (lf 140202833862815)) (node (node (lf 927837191354318982) (lf 3359067) (lf 927837191354318982) (lf 927837191354318982)) (lf 6715398561535624495238) (lf 125908377247941) (lf 9076870068535266394278)) (node (node (lf 99516339626117) (lf 2080903) (lf 99516339626117) (lf 99516339626117)) (lf 8707709976289488486540) (lf 1695943) (lf 7449976913)) (node (node (lf 981886983952621714) (lf 14228676692) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538930286613) (lf 53332287348821) (lf 208915397312572))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (lf 55528894308389) (lf 34638576148527) (lf 12986944727638820388896)) (node (node (lf 11879587985) (lf 3457381) (lf 11879587985) (lf 11879587985)) (lf 89464347826477860678565896) (lf 14564253833) (lf 15638257833)) (node (node (lf 84023517546408279781031942) (lf 17046929436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11745452199) (lf 102157552558725185994768402) (lf 1007667)) (node (node (lf 121508719730837) (lf 123159664394326) (lf 121508719730837) (lf 121508719730837)) (lf 34638441930791) (lf 15101272217) (lf 16644833472))) (node (node (node (lf 22541666164741) (lf 3277119) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063557) (lf 140200551866543) (lf 15772442787)) (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (lf 10994736874783114616866) (lf 1679555) (lf 9224444023324234498218)) (node (node (lf 31338296188949) (lf 125355869110316) (lf 31338296188949) (lf 31338296188949)) (lf 97318524526761) (lf 12544200349672429617172) (lf 2023543)) (node (lf 12819112095) (lf 9076653868811560468630) (lf 53332555817045) (lf 3211529))) (node (node (node (lf 24740957888517) (lf 3342667) (lf 24740957888517) (lf 24740957888517)) (lf 30239724216359) (lf 811075) (lf 1044961022799544484)) (node (node (lf 46731190509573) (lf 3506557) (lf 46731190509573) (lf 46731190509573)) (lf 90673421238057828838834188) (lf 100344827939109294114897932) (lf 130307900350637)) (node (node (lf 972861642219094152) (lf 17047142454) (lf 972861642219094152) (lf 972861642219094152)) (lf 3691405347) (lf 52232641372183) (lf 16712016089)) (node (lf 106113677910169) (lf 9224227824150620029098) (lf 123709890977949) (lf 3326231)))) (node (node (node (node (lf 872488965) (lf 3457321) (lf 872488965) (lf 872488965)) (lf 8338730055520019054755) (lf 103916399665325) (lf 8265145767599913156766)) (node (node (lf 3288473613) (lf 3244383) (lf 3288473613) (lf 3288473613)) (lf 1384489) (lf 8412670172895966150788) (lf 9076870067985174806694)) (node (node (lf 6641530511650192507012) (lf 116558433779736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719399) (lf 6510223437) (lf 7315726417)) (node (node (lf 15944730714125) (lf 2031811) (lf 15944730714125) (lf 15944730714125)) (lf 11363464596172608782356) (lf 14564384981) (lf 17114816703))) (node (node (node (lf 13221666949) (lf 3473717) (lf 13221666949) (lf 13221666949)) (lf 55528357404677) (lf 106115691405495) (lf 1859683)) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (lf 1044931881915957412) (lf 15638077577) (lf 16712016041)) (node (node (lf 118208171548823) (lf 12886278184) (lf 118208171548823) (lf 118208171548823)) (lf 16040452263) (lf 14698602707) (lf 13651140118577370775602)) (node (node (lf 8117414155484147122316) (lf 16644833376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 93696104730989123407855654) (lf 6376087579) (lf 3227907))) (node (node (node (lf 84122371432581) (lf 3547567) (lf 84122371432581) (lf 84122371432581)) (lf 125906229502117) (lf 9371810785588751483038) (lf 59930162520133)) (node (node (lf 29138736029715) (lf 3359091) (lf 29138736029715) (lf 29138736029715)) (lf 102815948431523) (lf 1925315) (lf 7315742821)) (node (node (lf 84628054252200188107210760) (lf 116560312827956) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 97318390276241) (lf 121510330785941) (lf 17114800375)) (node (lf 12819095703) (lf 31339638497305) (lf 6241869853) (lf 3293453))) (node (node (node (lf 86321394720901) (lf 3375445) (lf 86321394720901) (lf 86321394720901)) (lf 56628540203047) (lf 1859779) (lf 61029942616163)) (node (node (lf 86321931657363) (lf 11543830572) (lf 86321931657363) (lf 86321931657363)) (lf 97318390292621) (lf 14832738501) (lf 130307833036972)) (node (node (lf 32437673631771) (lf 17047175226) (lf 32437673631771) (lf 32437673631771)) (lf 12282405043) (lf 103367511405016791359471638) (lf 1007707)) (node (lf 106113677893777) (lf 9224227823600260169882) (lf 123709890863261) (lf 3473689))))) (node (node (node (node (node (lf 1106053) (lf 3326235) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 33539064438813) (lf 1008927826794610844)) (node (node (lf 918820095555379332) (lf 3539285) (lf 918820095555379332) (lf 918820095555379332)) (lf 100617059377319) (lf 11953940561512599404548) (lf 108202919607636519910162470)) (node (node (lf 117110136283283) (lf 1695879) (lf 117110136283283) (lf 117110136283283)) (lf 130304007577765) (lf 15906480269) (lf 13503516619794991923246)) (node (node (lf 10404369013426501148690) (lf 14228652116) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12282388643) (lf 9076798002144061571270) (lf 17114816699))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (lf 29140078338083) (lf 106115557073053) (lf 53332689952801)) (node (node (lf 5436088337) (lf 3440993) (lf 5436088337) (lf 5436088337)) (lf 57727112241161) (lf 8486466157489704943750) (lf 7047258153)) (node (node (lf 1237015) (lf 17046896664) (lf 1237015) (lf 1237015)) (lf 7449468971) (lf 1008921229322190992) (lf 1657384043480219696)) (node (node (lf 85837127663781805736230924) (lf 2031823) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103915996881045) (lf 136903762043033) (lf 9408965512754617893054))) (node (node (node (lf 319495) (lf 3473719) (lf 319495) (lf 319495)) (lf 125905424130211) (lf 106115691372703) (lf 6913024035)) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (lf 1400875) (lf 1044953874094915720) (lf 109412288176133265261609002)) (node (node (lf 6715326495144419672198) (lf 126455112319016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288719405) (lf 46734814781461) (lf 2056419)) (node (node (lf 4228112411) (lf 16644882534) (lf 4228112411) (lf 4228112411)) (lf 105015642841255) (lf 14832853147) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 3162439) (lf 92919001391241) (lf 92919001391241)) (lf 8412490009117514285188) (lf 12953559217) (lf 13134550210374361710628)) (node (node (lf 15944596496389) (lf 3187075) (lf 15944596496389) (lf 15944596496389)) (lf 1053944578930204834) (lf 6241787981) (lf 7315693613)) (node (node (lf 88520954929289) (lf 17047126068) (lf 88520954929289) (lf 88520954929289)) (lf 864788446912512144) (lf 972894631594852500) (lf 17114783959)) (node (lf 18144022470681) (lf 94905178115550791936065562) (lf 53332555702301) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (lf 11476967587) (lf 4094074925) (lf 53332690001951)) (node (node (lf 1302663) (lf 3473751) (lf 1302663) (lf 1302663)) (lf 127005338427555) (lf 15369674949) (lf 131407277777095)) (node (node (lf 99516071190661) (lf 2031623) (lf 99516071190661) (lf 99516071190661)) (lf 6936768500368374268044) (lf 778319) (lf 1076488969238724782)) (node (node (lf 102815008776339) (lf 15436611686) (lf 102815008776339) (lf 102815008776339)) (lf 1482805) (lf 9076798002144061472918) (lf 8255152189))) (node (node (node (lf 10000343173) (lf 3522861) (lf 10000343173) (lf 10000343173)) (lf 24741763391493) (lf 851282596235411612) (lf 12986944728738600517664)) (node (node (lf 10805715081) (lf 3375461) (lf 10805715081) (lf 10805715081)) (lf 89464347790445215167578120) (lf 14564335815) (lf 128108608659625)) (node (node (lf 47832446984211) (lf 13087506460) (lf 47832446984211) (lf 47832446984211)) (lf 11879702695) (lf 5704933395) (lf 974899)) (node (node (lf 121506840682651) (lf 123159530176596) (lf 121506840682651) (lf 121506840682651)) (lf 846776247694688404) (lf 14564368537) (lf 16711950529))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (lf 99517413531813) (lf 105015911309487) (lf 15369789603)) (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (lf 58827831877675) (lf 876611) (lf 16846282987)) (node (node (lf 18143619768341) (lf 12886310956) (lf 18143619768341) (lf 18143619768341)) (lf 3288702993) (lf 12544200349672429731860) (lf 1859763)) (node (lf 6375858207) (lf 1107989974220161174) (lf 16846119067) (lf 3547567))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1368103) (lf 565315) (lf 128108474179749)) (node (node (lf 46730922074117) (lf 3416479) (lf 46730922074117) (lf 46730922074117)) (lf 59926403964965) (lf 5167947789) (lf 7315693613)) (node (node (lf 720660063086346376) (lf 117659958689846) (lf 720660063086346376) (lf 720660063086346376)) (lf 3557187619) (lf 52232775720983) (lf 16577650871)) (node (lf 53328528744465) (lf 102816351084699) (lf 6241820701) (lf 3178773)))) (node (node (node (node (lf 1597603) (lf 3227943) (lf 1597603) (lf 1597603)) (lf 12013854883) (lf 106115557187765) (lf 140202699612375)) (node (node (lf 1187857) (lf 3490139) (lf 1187857) (lf 1187857)) (lf 8486285992611741450374) (lf 117111747289221) (lf 8781695141208057757862)) (node (node (lf 117108525670533) (lf 92369177608216) (lf 117108525670533) (lf 117108525670533)) (lf 8707709974640019669132) (lf 1827023) (lf 7449976881)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 31339638464533) (lf 48934106603545) (lf 1711434935858593852))) (node (node (node (lf 11074117765) (lf 3375413) (lf 11074117765) (lf 11074117765)) (lf 55528088969221) (lf 34638576148511) (lf 15101305041)) (node (node (lf 14027071633) (lf 3506533) (lf 14027071633) (lf 14027071633)) (lf 97318121824421) (lf 15637995657) (lf 16712016101)) (node (node (lf 100615582834835) (lf 94569274638376) (lf 100615582834835) (lf 100615582834835)) (lf 12819226795) (lf 14430150867) (lf 811091)) (node (node (lf 6936696433977169445004) (lf 16644751446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 65425170178103) (lf 16711884953) (lf 3162371))) (node (node (node (lf 22541666230281) (lf 3309887) (lf 22541666230281) (lf 22541666230281)) (lf 125906229469349) (lf 140200551866527) (lf 8634112179769926238370)) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (lf 10994736881380318609451) (lf 1794253) (lf 1941613)) (node (node (lf 84628054144109948558278664) (lf 16644407340) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106114751783085) (lf 119311307530437) (lf 7986798679)) (node (lf 10671579287) (lf 31339772813353) (lf 6510321755) (lf 3227913))) (node (node (node (lf 9887652997286160605188) (lf 3490125) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 56628003282983) (lf 1614019) (lf 1062975421309026468)) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (lf 90673421238059478307602444) (lf 14027432133) (lf 130307497500845)) (node (node (lf 972865490711134344) (lf 12886425658) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691405331) (lf 103367511432038939215151174) (lf 136905708339416)) (node (lf 123708011454623) (lf 9224227824150620029082) (lf 121510733455517) (lf 3375385)))) (node (node (node (node (lf 1409359877) (lf 3506473) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 103916399665309) (lf 9371954918371161129118)) (node (node (lf 5435957261) (lf 3277151) (lf 5435957261) (lf 5435957261)) (lf 22542605918217) (lf 1630279) (lf 1908841)) (node (node (lf 7822122132367603810436) (lf 117657945423896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228259887) (lf 6510223377) (lf 1657385143260479568)) (node (node (lf 33537319477269) (lf 2080835) (lf 33537319477269) (lf 33537319477269)) (lf 11363446580124630417428) (lf 136903762043093) (lf 17114783935))) (node (node (node (lf 13221798021) (lf 3506485) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 106115691405487) (lf 6913040483)) (node (node (lf 1543675923) (lf 3506535) (lf 1543675923) (lf 1543675923)) (lf 8560081976655523119240) (lf 15638143113) (lf 7449960547)) (node (node (lf 118209782161559) (lf 116559507521576) (lf 118209782161559) (lf 118209782161559)) (lf 16040583343) (lf 14430134419) (lf 2056439)) (node (node (lf 8117414157133615890572) (lf 17047486560) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 93696104730989123407855638) (lf 104576584825608357357961242) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 3178821) (lf 92918464454789) (lf 92918464454789)) (lf 125905692565637) (lf 9371810785588483047582) (lf 57731139018789)) (node (node (lf 46730922074131) (lf 3424627) (lf 46730922074131) (lf 46730922074131)) (lf 129204227498147) (lf 1925339) (lf 59930565189677)) (node (node (lf 84628054252200188107194376) (lf 117659824472116) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106114751766673) (lf 117112149942421) (lf 16712130791)) (node (lf 14966579351) (lf 1405154423445291048) (lf 53332555767885) (lf 3326221))) (node (node (node (lf 95117487743109) (lf 3391829) (lf 95117487743109) (lf 95117487743109)) (lf 88859811084653856798556166) (lf 1613893) (lf 57731273482311)) (node (node (lf 99516071190675) (lf 12483354682) (lf 99516071190675) (lf 99516071190675)) (lf 130304007577771) (lf 15906480325) (lf 130307430383788)) (node (node (lf 32437539397651) (lf 1572931) (lf 32437539397651) (lf 32437539397651)) (lf 12550840499) (lf 103367511432038939215052822) (lf 1007675)) (node (lf 123708011454621) (lf 1548349) (lf 121510330736797) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e363c4826c971710145514b89875a1d442b34b87884a0ec25c2c7350e721e645c1c8b50cc92e0620f83a896ff16dc35e8b7d80da131a5bdc6450c8e277a5bcc5e10a9d2dde399854e96eb0dac5884b73825604a44f84b71846a27f61b5839e90ff10144fe4839907221fc5b7c39f15071cec2a7481d950620725b6c79916d72a842a74b699166198a5b0c6b916c12d9e3c98b65947a1c9a5b1c12d0eb60efa5b0c6e313892d7e35c867496bb0d7c1ab809490630d4c418808895371e4445aca9b1169279e21183a88fff2a2c3ff48018dc61e4a3fdc8e50ff51f3e3e788008fc71f8c04449d993ce0e823e8c7d10eb604b44ec47cb8f9620725adc28b07992d6606383aa96af095c1d44b5584ba0eba5a9c14307a121ce43984d296a3288c43f4b4f9162206a5a6c7490e7e2d2e09f858c96931af45a3c5b70eed188e3118158968b014c15a4b2b819e2caa5a1c13f079d2d063578672967f03c42a84b3d891619c259dc34308d9059e0b382ba96730a0c1e64b37892a19da59ac22f05692cce0428318966309d421a83bc965f0cd410a82e8965b19cc4e24b2b83ae0652594c8ab0ffd2c9e24986748f9320ec41e87c90f9623c445a8b258f321cc43324b2388020db45064b21827e0f4258fc64b0ed61294356869895e31d7c3588af0963b1d6413c83bc96371994398879296331a8c13c82ac962b1d4c1fe853916292c5e1fa83f30f162c560eb819290df147428f84d300f221bc47387d8962703c41d1488991f22222136c385087a0fda132c265001609b2588c40f0735298e20b8a6290ab1f9c4658854961f1ae43f7c259058103ee00280fb0f6e239c3f74b0d8c96123c35686749617096424d86748c27184c29e8586961304ec04a4a2194422132583c9f511d52c163678752960704442b347b98f7221bc2694b018c7e199257fc51f0e4d2bf635a84a695f70fdc2e587a695f30db420283a115ef28043c94af591ca23c2579c6c90e220cfc19c83f495e31294553874d0d312bbe295857a95db279c1cd4aeb92ca08d44e14ae9867a0ccc1614aa191e2220647288808f9b20ec41f87c90f9a23c44428aa095670d6c5594ae78e6a1e52572cad7012a062422883f695af0b6c56b4ae386b211b419d82c295c3123c3384adf8ede0f3a56ec4a50b212b6e327867290e321c42694ad9883a0fda56bc44f07e920363e6880c95ab095c1d64ad38ed20f3a568c45508ae0252567c96b08a6264a559c24305752a4616e83fa83ab10fc54841d183a20fdc1fd81d515652b361aa80949597114c1e741718b5e04340b845bb8b7a16ec3184ac98896113404a4ac7858608341624ac58bc218d2561c43d079d2b0635e8aba957f0a1c04a4abd943e154255dc7630eed2ae616e8310956f287c1d04ab5871a0e2c00c4ab3866e0252558c24705812abe3258670955b09241d7480991de2022555c76908b60f3a540ca81098e1324245852695531e1c1fe4aa7894a1dac2c64aa58a76159a551c77f0f292a862a987330f291a4634887a6953f1d7c3b084a6952f2a5c5394a9d85ee29fc3c94a9b91b223ca54cc48f0ce92a5e26484c70912149a54ac019152711dc23c84c68a0f0c3c1888507010d2a462208094951f0a1c542ca85088a2a363a283d2951722ac47a4a8986622a1e0ea8094950b11141e54a838f9620f2540c5130a2a1322407c7cf101d29fe479882d91b220b253ec359012922c647788b094f709141d44a7988860fda53bc381075129d629c856494e7132426384f7093929c63e488a694df10442f481a694bf1d343278a5f0acd29b6295855094d71d9c2c54a69894a1a62533c38301fe0eaa532c6b70eed208e474882294c70dfc1d44995932a0062530c5b70b5e26c252fc101003122ce47288b294bb16dc2d289b694b71aec12b82c094b30e0c1d54a578e9e19d252ac1db0325294e42188f90fed29463828703149f022426987e311d221c2526c3cd07a207740a44a4b8e8a0eb2524c47f0acd291e3a685570ce917ee2fd8564915322ac4544a458eea19bc2b34a438b621dda520c62f11db23b447788a4947f14dc2c64a3d93f6234a51dc383020e0eaa51cc137079d21263e78848946f0df41e748bb91761a1251ac64b0d5e1a52519c1d7019e051a518c5370b1528be1be828b079a1a6434d8651067e1c42516c5390ea528ae1ce88418f9e2102514c5370b0d289e0ad8a259072288e47787f891bb1cf43ca88dd144323e44754a1f93fe20fa50ec5ef0f29286e46e873c9433022402d87e111ce1f4a50bc119075d28563ac86850e720f02509c5d30f21284604083188fd721b43e3c0890f8e1faa507c5e90c5d2836116839a9417103c11d839a9413085414d4a0781b20eaa502c2350735280e1b68799073a28064ee88f093ff1f3444249fd86da0e724fdc8ef11d927e62a0875293ef23e445d49f591f2210a4f9c1a7034601d40bf817d13e3001404487bb11d21f8a4f7c09713db069c0d1807b02fe27ae3ed87bf800a1ef63df87bc93d319944f3c83d13cb236445a49e386d60e724f0c8ef10fd277e00284d30f7a238c43949dd8f9220ea4edc77f0f25276642183be93af23bc41c48318fc2239c41849d5849e0ea24e9c42107d60c5226ec4dd003127463ad812d0b3215f24e7c27d0e0a1a122f3c51d0bce18d22ecc5d90c1618ba4e6c48f0ac5) (q (ReplayFast.packedGroup 6 0x126c01f86f906312a4e1c283cb079e1cfc3b683f505ba0a5a53cc2dd100a005a517c525017526864eb8844933b1e2c2e843eb88320fac2318314933319343a94995870a114c5544981871a0e2c26d4951831a1e2c57e436f86de0dc43df4501925e2fac18a85010ad124be28184ff0ad124363c5819107ed11460c4845107e524261c28453120f1e1c1fa490580be02ea47ec78714f123ee20c835706be23a247cc641115923be32188ac91d3075404a818907e523662e3878b11b2239e1c583fa91cb1d242b348e38ea215a2470c36b077d237e1b583bc91b31e2c26d8191071a0fea34bc6970e821a6a0c8c19109b5235e4c282e1001a261416e82e1002a2252465ca81152523162108ab491871db451748ab88422b92049c77f15f1023e047809291431d6c5de4019921a006244bc911112d22564818894913324244ca489191f6224243dc91510f5216e47e885a8a2b145456b44e1920e138223cc05108f11c3e19f8a968a4f145429344a7809e1c3a251c515094d11c6286847089431434250447188e2128a250c4710941138648284e0802f005c270400d801a138200ac01509c100664cc8018912f267400c489593020062448c92f003121ee4d0801890b7254400c44db89b6006223cc479003111ee23d801889ab135400c447788ee006223ec47d00311f1642d87c490b3216c42c485190b62142414c85b1051201e42d88068feb216c3fa47df90b61f7a044c8a10111001645080048fbb22843ee47c191961f0229ac8e30a69205e47188168fe3238c3f8486b91c621aa438c8e910e11eee47487ba90c323a443047e191ce1f82401c8e71005219e473889890bb239c433482190ba2082417c85d105d204e4728812909f23bc42747e991561fa227ac8ab09e921e645588908fdb23643f6487791b2235a363c8f90d8d16fe47c85be841723e4105473d91c21cf2409c8df0e791b1e46186c68fdb231436345bf912a16fa3f4c8970b7d14d643c85348fcb21ec29a44f590ee13d2105c813041503163f680c481131fa404447e18fc202223e1c7e5011100163e180048f831f0400247c58f8a001254bc7a30d921c424f9c40713e50e561ca8b4495272a4c54b4ab589b62ad257dc04516e521be285886e95cb0e145724af388ea2dea28cc51915e507463c58afa8127024c0e84a5f88fa297a539ca9314e528660218a18977b165c60149cf8eb2273a57ec43d17792bc62d18af095af11e457e4a9f870a2b5a52dc06d14b50a06023828084ff011c13f453588e614d2243c46f090d1c1e28887068c23143c308448588de121202dc04300b5016602180588947012425144a18092128209ac045026904ce0228132946f114c5ff4a098ec628da293c479153d01be025806e8a27144c2934149809a05220a5c04d0295051e02681468e1f0cd45044299809e0a6214bc04f052d187e28c870e852b013c14a429b809e0a6a28bc5170c3d150e23d85428e1b146438647118a321c42389c5190e25195e23e86568c3b145c30e44a788f2129a5dbc339176d05b6025816c946701345194c098c7e1a12603cb770f2930163b584a50d25300e295812d0af52df62528b7c87f30fe4044458f8bde163a600c51d0e3d2ffe3b487870f4d2ff61b8836f04661efa5fdc26f025a0f025fcc7410ced2fde14483408f771eec0024bf580ce2aca426c8f910992a2605a8a8897e71ce43324bf182860f3a348c69107a9286e1ae8094915b23e450d4649800a19243e2885b11592fbe16e83f4900b1e241fa42df85be08723dec0f90307060c00287bd10092fb63b78145079d2a0e541839c97d7140c282831497d3094415d4be796d61e525a2c0d907322d140bc48ff91fe02541c28979809a013c1e548ff92f223fa5f2c06d02f12f861c2842117c12f8e1c28be18f122f7e17083f49023086410b875283e302240f887e111ce20422c7c41101ee20ea2c4c5890e86163a42ac34906a21f9e21c885501110fe646587e687e70fe43a583f297bb0c6436b879097b708d44aa4bd986d62c7255ac5c717ae06dc0418ab497af17142e383f6893b11dc24e48bb91f222ea5eac39f103b20741564bd38a56153a5e8c0330ce92f3e28c85150d352afe1e783cd02762afa5e6c28707992f2e2e185c10b0d2f26223844501292f1e5c287c907352f1611d822d12892f0e02780510d3528361b58a0c94fb0d8453e4bc182760f3a22dc45908b602525dfc13f02ed2ef61c2841b07ed2a2e3758885910a2a2c3cd46078a5615f2301c60709ae180a3f7c0650fdd2bd6397872d174120ee41d839c91ff23fc04a483b90762bd43ca4bbb824e18242c54bb98ede1d4a5dbc6d105c92ed612182dd061d2ece16e821c976301ac1614baf86da10141d04bad8a62182c2bb4bab91e21e423dbc8e70f6e0012431c8e310c52ea603682c28faf238c3eb4a718eca194c3a9488d94e222325d3c58d0b1e14f430f416d815e00bc0b6806e974b27243ac8974974726e43ad897497430e745cfca1f0a9d21d63bf85e90f29134e43a84d29733166c0788b98973b0dfc20e83ae944708d435382b49073166c07885e102be288c41c4b9b85ca0ff25a7c63f0d462c645a78664908723e442183c09733057c5cbca2507392e561b583c0972714dc2ce8564950f0f441e7833b150d2e462c584b50b212e3e5bc8aa10f29) (ReplayFast.packedGroup 6 0x1e8c19f845c9a93168c6874d478f2223b4316488d911a15da6a2c4711759350e1be8cc50756087c1ff86651a8322d43cd4d3f8e6a1e4269ec113171134ee2618d3988fe198a5d3c42318711cf639887948cc31cf4456884110fa23ac1d085530cc21e622c4c58d0b0e077c063814683c316242c68ba70ea207845f647e18fc234de3ec80789a6b14ac2bb4d338a6e158a698c10b07552c0e2488b029807147c6014c4f846a313a697c73b0e5a2dea696c36b01e2188c6094a058dce1c82092c36b1409048609080090249294e1e08a5302b534ae4f0888a9a532d440ac4d27893600ec33c4d2592fa1eac4bb4d238c9e093454c4d21939e2bea68fc1eb02b1347627e86789a37092c12f84dc9a332c1c1e04d13875a2e241c183811a25345e3a885649a2b16bc2b34d13893611da51ec797147a1c8a688c3fd07ea106c0c947f387820ef43e081cb0fe604ca686c59b1a19343e35e87769a1b0dac07883d916f2287c1ce4d0b81d617bc5b58a1c9a1325dc2058c97081224b465bccb7129d341e12b86749a0b1cb4295852f0d121eec43484a099ff0cd467f4d03847e0e7a55ec02100462af25f7c38b17dd34061c6818b07ed33fe10a82e499fb093c1bf841d075133ee1be83cc95870e145614abd957a0e7a3f5c6850d0609dc3f54cf9965222a40ac8bbb0c5d1fae3f584a081cf0154073815e96132f241e683cf05262c22652c6df194933de1be83d099eb14c429989de99e71dbc09f8a3e99e30e1c1c4847699df08c41a686e7169d0dd61ba83770f751f5624288610fa933b624786750e9a159a495c425125533ae51e872099d31fec4534ce799b21bbc672c9e511e61e4a671c793147a1c7a670c6e3046a337e3c98a01073532ae07585ef1956287266ec3731112166c29588a1197e1d6c30588ad0a9a037c077864109021ee2638c40518e2336e5008b8a99b31bbc6264cd791e222042f0852b197e310c49a80d919ab10941d54cd38ebe1a643498cd1867a0a522a8c551199f2d440ad4ccd8cc61cdc2a64ccb8dd60d345b34cc98a56165c2f0879111e222042a780f112cd295e12e8a5713cd24a63b08c3a90b724a4605885a954f050c29f8aa694db165c5364cc78b3617846558790998b0df41d64cb7885232da661c3db12d533061c18381112d32fe2cb8bd2997b166c28f81ef15891afe35f88ac997705f40f381a2997307ac5624a518e4e1c8428f851d14a132d62f0879111e222044598cb4996f0df461c83ab007609246224cb586fa30e41d5821f01b2199439b8b7898e30f746384cb3910222cc3358663043e1cdc1d880d90aa132c62cd8b78995f10dc21a87c2995b15041c18752995723c44408554995323c4440854c994f12944da4a1186be2842652c6411899070e0e181cd0c5d328e0e283be91330454081889899430cac19082ac943b1dfc2058a1c96630dcc5984c7b86e604ac63d4c9f84de0f3264ec8730c861efa64dc76d0ca60a4434a49e784ba279a64cc2230f75325e202895a992b07a4095815c95a7112456940199262040c08a801899271ba43c84c918a16143c3164c8f88e611bc2a64c8d8c9222b2637c64318dd322e32586ad0ce5322629e875295bb1dac56e4c878e061a0a642c8890af9320e64187bf166b015459a4c83844209c41564b7b877a2dec1df4c818c9e11f263fc64f0ced31f642f88670c2131ee21b83be98f31da41be8449079931de3568c0498eb0d443e14c7386960ad2638c36d182531be112866498db07b431a4c6b855a0084159496d98ce0dcc4b645d58baa18ba392c37d0755144628585110e49139e27384e50aa923be23d847d0ea51ee626987b90f8a217c1bc88ef090d31a6239846f0aa130d63b586ad186913ae3f087e310be1eec297854f0aa213ac2434c6788e611d44564c65834e1554038847f0081318e08a8c6184b60ec2615c5b318552d661be83cd07a229342308b5898bf10cc2364281902e0a0236cc6d90c82199262ec48b0d5a19c262dc665055a18f4137869498b30244045836698af0bdc1788079059e1ee43ec4c5590c61f6a60bc985182d314e358898e98a31d743b1897497b708b45ed4c4f8c7e1a8c3324c4d84621992625c3cd07a20774624c0c70291311e44487f6988b040c44a4c438b3603ac2f1854e98830d344a74c3f86760a5a61ec64b0d5619ca61dc6b70b461dda61cc37d075130de3498699067a1c4261ac4a50c962c7c349833d0e220a54364820d0ce530ce07280f913bd30c62ea85df09a530be3808720985b168c615c6b10eed30a63e1886b08e1309e3ac82790d46309a311c12d0a56166c41b883f11122ca44ff8622984f18fc34446239142188c2a74c258d621a525dec00d177926864d0839e9847015c0f7815e98430f6c0af815900ae2bea60fc2cb0c8e082a60ec0550561306e1a5807305ed3066297854e982f005c00a800d1129305608a8103112d304e078839c981b16242c687a1181930461c08c0f84920ea2606c74d0d25302e1c181030755300e28e8a4e8d871b0c413c005104e0b525ffc4a509852dee13a8b7a977b005c00a889696f709c457d4b73869a1c9a1b1c08b06c52d163b287090d252bf60eb80cf02952be62108081061d2b962108a1095af1c2432886d491ff0d741aa88fe956b10f420c8aa908da0d5c5ae813b15252aa61ad846c952f))) (q (q (ReplayFast.packedGroup 6 0x1bbc51d8dbf07fe3502622c5650ac6041c23b485b8282257c35e854519221ddc3ae8761135a374442d87610eba26e242dc993137e093c12a8245188a216a6e8c7af132532460a086bd068637544af85930b66168c3b9824f04aa09146e88de30a5631144c58425082e375c4984c458a560ffc12782570bc237946f38795171e23ac47888f501d622044548c8f192225ac480898d125a33746228d249bcf17841ff877f1a4a107c4c6894f125a1bbc4428c429bcb14ac3d58dd89ba337446f1c9891bc31eac4dc4dd19ba2262c6efc7ab137d374642d8cd799ae37446edc3ab01b22e3c3bc877f11de349406480cd07ee0fec3a986d3066e0b9266bc895129e0e0c20983ab020624b242dc7ab10b634941bf83ab19ae376c6eec95910f6104c08189349bb717843cd86eb12b1216e2f0852b0efe342c42d84090f2a376c66b4c459b86091412a841f06fe31126eac04b009e0b0a622cc450755372e3d5891a9b7f1b8c4b14db98f2223c445986690a8e23724b1c63f0d4219924b0c77f171d05060a0895f92361eac493495d9baa1dda3cbc3890f2d1ffe4ae896112be258c3718cc88f2f2f243ff41418f2e372c35e8343058a019415e804f1b7205044d589931bba259c1ec897505060a1c5e4887b012a0e246df4ddd9a9235744dc89b30a5637641d482171bb70e0c43d4dd9884a105c49a8dd79a1634926eac5b30f6505063cb8dcb0d7a0d0c1628065057a36e43d487ab028235246ae8987131626242f08dd307520eb41ff80d919fb32fc5c788810efe23c4692879b19fa1bac4a74dd3842e37461c188949b9f10a41d84141930a370c143804f028202526e1cdc312d50506141814115570e2444a414185062aac0a088948fff36fc04a47979b961af41a182c500a61d143ae876118a226e41ec812d1326259c1d483ad07fe108c212841701b2256449a8d250efe1bac3d789bf0bd207ac3cb87ff02ad37362f0854c9b971af42c987770eba1d844938dc99372264c2cc8dc78f5e26fa6e2c63f0d421a124d6c91d0f5e261c48d891f8b2e262248ec91d123e26bc2cc89ac923f166c2cb89b4923b24744908595123d370e4ad83d9123537063d785129b7f05041e74dbd8d7a36ee03682c49b731af46dbc06b058936d63b489ca9a97075c0a444b38d2a12cc34e4c2b821a16bc2b542d190e60b443e14bcf870e0a441e84bc382e600bc0bb4b6b927a0f7448d4b59927a2c3e1eb896a960b0e8439d8b6b15cd2ba641f89dd13fe23c46034a1b8bde32fa461c38708f11176004801304d110b615e80b1058109ae14586b30eee10b4616826b143611741e683cb0e9e0da41c383850d3211e469284b50b6e357461582c105862ba40a4821f04a2022c1b287ab161e24d446189670806254c1d089dd11e221d24a9c0f701d22472461c92112a626ec4b080e90dce024a22ec6b30eee286c145833f11861a6402884b50b6e0b04161845d1499230e14588c294370a2c359869517861d3c2db8a4c84d710b4359877705162f3c004800f00260e241e883cd03ba2c146a58695096a192c16082c304d60cc450d4b058516034e1c483cd067e1e8c1e880d311862c143884b5387122d4a22ec387070a118c23c845d04a2022c1b248c38e9e19441e687a30e21160e025828b0d662f3c6a586990e8e1d3c32983d1079a23bc0ee833f00be0252216c6b30eee0a2c5e7837d07a20f342168b590b06352c3d188c296b30a2c1be83d1009a1acc5a38a4c885b0a2c1be83cd07a201340638143026e33141d58b59049e36d4229842c9b6b30ac3d94ad986fe2b62546c75f0d661dda1e5ca8d07951a6e3b586b5094a1a6a6d9c33706760872644c7850ece322253bc24d14ed36c620383e492472c745b18922853f0a7c1e04daf96ee1e4250bc429142d36b611a837101ba0e7a6d5c77b0dba1e4a6bac7370cc532763208c9c87a70d841ac8bc9012a04ec1e945dd8bba35d2584c76d161136a62768da78f6e217c2424da582f2074c0ba4da381c20e726d0c22b0f7d367e11a866a9b3b07f40f980949b37192c58f8cd1180933ce2528cf29b3334944bd4d978b3e1dda6cac5370b3e15926c9c77b0dc21e4a6c8c5e1173d363e1b580f11342237a6c6c5e10b362e7a513c597025a0dac0788a2718251ff64f287fc9b1704b43e7884902ba07145b149f184ea09c44f8429f853e056a0a3c1df028d30b63af8c2c9b1327d44fb83c10d12049c24f858c981b12946064d2f87b634ba6c3c59b0bc218ba6c2c3750fc5360e39d857c9b03037c07787ba9aff036c3df4d7d8ec235226b7c77d175a35bc3ca4d7b8d721dda6bcc7430acd35de2eb8d758efa1e526b9c9e10a9935c63af86ab0eed35be4fd888a911b22343164d6d8c1e182c5274d6b869a2d926b4c7e30f861eec1b780dd0739288e37182351446206c4eb88b117e72fcc1cd4b018dc608d45804b6596ca1e6a6b3c6eb0f3535963318d638e621e425cfc0f1173e23dc478884111022a0a5cfc0f115ce1e546098733173d358606c81789abf1a9c11a82ac85a70b4c3634cd586fa33526aec6bd1aa1356e36d877b0f252ff61d18bfd07392e3e29585e1171d356629580f116f1290652087949aaf00bc01d82c09aab00cc01f82c09aa71ae412982bc9aa316b43bb4d4f84a2020c18c830f0d9a0ba26a6c1eb141d352e359869a88bb) (ReplayFast.packedGroup 6 0x371a6c7c75d122a26ac39f874507fe1014208830f1a4a24d404081d507e934a62478dbd1366249c0a88d2c97571d0436b86eb0ce6094c4ac4b9f8b3605340a88d911a5207941ff8993173e25d41b58915135603c40a681510d7a1784202840f1a4a25641ad846d086607540358db70586087c129826f073e27146c789dd0dc61ca45d54d29973e25d40a681511a5235f44dc4d298b3603c46ac812d1a512e7e7078d250b3605340a885e1080a2e7a707c763122a26ac2cd814d02a2264c4f589350bc210445cf4153981624c40a9887a9c1b26c429b89b68a1301fc004803f00620c0417c830307ee02ec28481af0325382e1fe81d71a2125ee2028e0b087a25ea705c3ff081e11b41ad89569c130ffc3cd47ef8fde0f34703c389112d38163b789a712221aec6db87971bf2225c3a78b269b6f0d846db4e03822e225a700c23b12ad37fe21e8385079937ee31087b096a71dbc5454a698d6a1db414584a514d21a641b083591bf529ee1ad89a712222d4c53d889717d301945f44a7b967229ec5594a7f99ae0af4121889694d30a2c35a8a7f14d11fbe35d87ee94ff1d3c3a0828b0d6a29fa6fec3dd12c937ee3a78df8949b35245264df997922fb404a4df7870a0a1c22783cc9beb20841574def829a05426f6c23b0dce258a6f3c36100be0b126eec96507b225ca6edc3d907ba24ea6ecc00b005e355c01e82c50cea0cbc325829a9bab194c14286949b2f1d846cb46c7859e1b1a0eec3d103ba0f326e5c52b0bde03ac5b64dc98a861d4a4ecc6e7047627644b14ccd8f3223c444088b31999352e207823b074135062b3856508fe174c6a086629a93013402783d091db23b43cd4d4395162652695c28708b20f3245fc7570dc618fc34488bd117e27ec43c8d078f261ccc2be4cfd8dc633946df4cd7857a00c41614c9184a6253a61dc35d00be09441624b39870e2ce24afc53b018e15a20a8c15107bf09ac6e3899284d71ea43d5898a82a330ec3b186bd0eee30ec3b18d5d07be257c2c985a302a2264c4d989b91ab2220445388f110fa27dc29585e101e224544d58763171634941c289eb087a0f3449a826b04de10440f5849d13922e3c56287570e621c5438e868482a3168c2c9895f07be30ec3b18d5d0f56261c4c480f11ab2178466b888111e22e2c6928787070a0f341e7828b1516263c1fb875707fe05445c78609192133763bf8b6c99af112422989871a4a3424078896087bf0f7c6f44c918ec61de43bf87a71a4a0e141e683cf05160a1c545861f0da20ff261dc95f07be379a5c6c28b07a12536202840912992a2e0678d4a94ff37541e682c314f701ac5e449eb870a10f420d83cf079a0a1c1418df106b60d8404a88e903ae2e3417249ad80ca0964162485b89f6144a1c9c5e107260e5c3cd8aa116f1212e03c82cb13d50f7e00c89271b9600666be838f00321af414e885b07661d8c55d83df1aba164c2d9884b14f62aec2c98763131225fc48089871316178454583ff187603640758d81198a24b410f8257049e107c4c6894f1a4a1b8c165877f0f3229fc178485b9afa006435e885b135a29ec4c4897f1202260c4c3896b132614ac3ad875d0f52262c2f08a8b07fe30ec075892d0852107c4a78d250dd61dfc1b9879b11ba23ac478863d1102153466e847f1a0e263261dc5e119f92a2e2958a8b07520ec41c1838106fe225469281151a1624b2545c903048a09541278cd694f735f43d587af137226cc48a89bf0a5617846ec8a7b1516091412a824f10f60e0c6ed8ddd07552a2e6ec8a6307520ec469283830702342c43d8115126929ee3a2875f07520eac5ab89c9043e03646f989c490b735f42d68d5d0e821d143a1875d0ebe26e44e489931b92245425187af192226fc4e286e30d42216c1d48a3b048a095443d485b9226267c4d483ff084a105c49a8d2503d617a443a877f1482216c4794931870229ea0a9c11502a5216e307860b10ee29422c1c41f0755127607585ef110a153a0aac47f14d9054e12a83b082a314ac0a8815502a634ac5bc41518b32178431788a3114a22244f08aef02a232fa0a0c4ff093900661a1885b1516160c35e8abb0b661d8c6a4814104ae09146ae895f043e350c3d589c50f560d0c2c186bd157616cc2c987631aba37b44d98c3b0bc217bc498801919a930ee350863f0dc630ec6f94ded8f5627226a1c98d131e1b8c31f86a11b7e22dc4ff89871312262c29585e1196230ee06c8d429517216c3b18d5d12be050410f8de91bda261c07889930f52262c2cd85e11bde34941c28453079a0a2c4c78df3131a30ec1298989129e35642078a8a9be71b8c6df88b7116627fc4788dae9bdb37a41a18dec9be3106c6ce846c9bdf2ebc2028ae89bdb1ebc3d587631aba26cc4df8ded0b0627226f6c5e10b3603c410f8deb1ab226e449489c50dc636fc45a8dae9bd7087c441888113ca23c46df89c504a625642078d6695570e1c55545838d7a1d8c3bb828b058612d434b80d30b0534ae6958aee9bd3259c3d5895a90b7257c42d8de79b861eac6f14de5894a131a6f1c96707b225d26e0cc5107b2259a1a0c46d06823672648c6bd091e2b844e684c70982140c0358dc090b7216c0a0824f04ae095412286bd0686375410f8c910b5a375e4c387ab136532463bb87430eba1d7c4d98c450ba627144ac887b1392)) (q (ReplayFast.packedGroup 6 0xbc35e84c6949301cc3a18a48921b1d7403987430b5a24345818926949312442b3490d8eba31443af89c90ec226e4524896707ae16b413c890d138a0dac03987550e8604b41e088450922275c2b380d916e1292652480730e8a046c1d64a498e8601cc01f803b0ee6159a486c0730e86126c486803b1c4d01ce3ae8b9700e62714486c7410bf71adc54c4073972e1d742fd894b00e61d844dc875f139226a44898c510eaa1d0c3a2890d124e16c4086856708fe29241d6896694931a8c31f827906d60f5c11a8667115e22e44fa89f7108220841e088df0d0a0e6c15682b102620cb420280a30fcd24363ae875f139217ec4a586a30c7e314413c876113721d543a1812d07b616b4486896706d608d41e0884513ae22c45b8866701b22922486cb970eba01cc3a28a17121a25625cbc75d0ebe272462885fb129609e403985450ec226e43aa8b971756271431f86a31a0e249c0968d8f1b5136b617083fa9b53252c1ed89c5043e244c4cf896704d20dac10383c1108a275c4588b711b5a199c33280ed1b51341e3ae875f139217ec4a58bab138a1a8c31f8b97043e314413c8073032e15143aa8743029a16c4086856708fe199c45788b913ea21044108d8f12ce0f5c68382b09b1f09242148c0b10f5341e4e2894b1226267c4b3826906d62dc410383c1017e007c07d4bab972e1d740398743049621ec0828e28972f1d742fd89150a4e2e5c5d585ad0d6e123c26084c7016601ba5d5cb9700e61d0c2d8810d1c252e5e3ae8959043e17ec03987430e8a27141328119121a249c2d883ab0aca0ffc2e98b96921b1d742fd894b0ebe272462883db19dd17ee3ae890d138a01cc3af89c918a217ec06c8119021a04144b3815110f60dac5d5821f04860e7c4ac883d17bf27946f64bab8eba3744628875d0ec226e403985fb021a249c096890d138a04644b3815101b224542938755137e16644c9836b0d7a16b44d58db71196014c529815b04de1fe415e89d706b6282c4ac45fb8eba16b43af89c9121a271431f80730e86159c2b284fd0bee36445d58a4b12ce1a8437185fb1a8208ec20289591a4a264c170835b1b1d2eae10f85fa972f1bbc71145fb8eba24344e280730e8616b42b2856709fa17dc6c885fb0ba61d7c4e4863f122a149c3b089b9135631443aa873f0e8a1a843718dbf1932350445788b3124e05441ff89f511e204b40a9879112ce1dfc20788e11a4a25642198bde921b1d0c4868e2896c320dc4ee8d06921b01cc3ae810510f6091c707407398a21d74039896706d624d470f8e11137e1d844dc8763121a249c6f180e9172e2eaa486cb61121a1d7470889150a4e26ac2d88c998d7a01b40bc88cb016e13225d5cde31c592d864868c510eba01cc4b3836b126a387c70889bf01b232641d089dd11e220f44f2875d0ebe27242f48dbf0f3627145b08baa99331d740398967043e24343a08e2b12b208ec64c89c49c571d740398e2b1b82249c4c9821f121a0d6c6de4e2b843e03644868c510eba01cc4b3836b126a387c70889bf122a149c3b089b9073a20fc5948e2b1c5a2dfc4934e2d825a166468f4e2b8eba24d470f890d01b201cc4b38e0f138a11fc3ae875f139218fc628836b073a20f44f286a10dc6198a64cc6b9153124363ae8c510ebe27243b089b900e6259c4a583d704f20dac49a8e1f1c2226fc4d489130eaa1d042f48e2b193220dc41e89dd13ea1f2c41688f111be0f04098890d045a38b413c8345064a0ab458c82f10d3e271436b8ae0921b31443ae807312ce252c1eb875f139209e43aa8c99106e27d446f843306d60f0471589351c2226fc4c985e90ec226e42d68959121a38bc598897c921b1d746288761137204b449389150e7e1d0c3a2841907ea0b74170887b121a04046c884890acd38be1eb836b1352244c41b89dd13ea23c446f83c1026238b65c587e69c571d7449a8e11137e387c0398967129617a4628875f13920f5c13c81ed193220fc41e880d0f9638ac06c81a7013a026435282b29c571d7449a8e11137e387c039896712961d7c4e48c990bd216b43a18567091e271411a86a31c431b8c3e44c998eba24d470f807312ce252c62883d70b5a0dac3a18125073a271406c8e128ffb0e741cd80f3193101ce3fe875d1c42256437587450eaa1d746288761137224d470889bf1c3e1ff4710895900e60eb410f85e90e86388c4e28e298b5a384a711c75d0ebe27243a18e2308fe389e2d685669c4b1ccc4e84e239c461dfc69284171325388e31f8669116a1e62039c0d9020e044c43d8927040e04b42cc807307b600644a5407383d617a44d48913133e05643fb87f913ea20240d380731326105c4be837313e610d41df4e218eba108c4c947fd8eba1d143fe895914760ea4124887a8ffb1d7470889bf126a1d844dc875f139231443a28a3b07560ea443d80d90226087c1268245124e27144a5812d0b3207ac1ed863f0dde1a8c0ac87fd0cc9387e3ae83ff0822259c70a83ff0eba1d141d4824908262562683c88911e2341a69ccd390ac5387636b879a9c3728043cd4e198116019c0a581769c2f17cc2fc80169c2b28ec43d4e13891e159a708c75d1ba1383e35c8741153134a63ae8d29132536464d58017002a21ea694c7410d72094c33a875d0ec226e43af8c510ec61d141ad89e71aa6259c2538d8f1a52) (ReplayFast.packedGroup 6 0x1e3647784dd09b61e325a2c23304461efa59fc38b0ca6090c5d94b2d88420fda580c84911712b5e2f180f70a5616545d04abd8f121b341fe499d831a2672528c74d0ce122fe35088be88e711cc55e4a238d4e288a01cc49700711bfe1ec8d2c824b0f5c09246fb8df6136437f47b988de1ee2275cc6909d514462888a50853f0f6c14f4abd8e6e341254bc3db19052a1e1ed8b7a94f71dbc53d403980722a5a27bc04309ed034e3b680d28a17142c601450f8a1e35b24f8c04713e129e62398d2e94a703e455e4797801e1e5a525c595171d29263528b00945f11bc6d34a278eca303250cc00b1a9d28462398cf491d3106c47449bf871629e24d6cd49150d21d6205887493431ab46cd49618b363562465c3d716e122661bc8c1e910b1aec4d6481f8ed234aa40cc76f16951e3e3258c5c8ee3109c508408f8116023a3b0c7631b691c6e6fe89488c73046444c46238f062b5a2a8c6511689152e4d38bbc8a2b014428a452780a2149a251c0510945149621081bf0372020c0c5887a86cb26ac0068d9082970204517402d8a5a14bc3e2802c80e7085414b402d90da134c2508c8680331d7403989b302960064078852512cd00663ae83651296052c0a6802d00323702016c75d13260d944a5802d00e626cc3b089b9029631442a8854b12cd15461b5839f0c46371a2a5c52b02a624d43d789bf1c5a2d446214153884a054a1b2c75d132600b403989b30ec226e40a5859718a204b4295875f13921d543a2827907b60d944b385250a960ea41d5803b0aa224d4605887b049a09244e28cef12b115463aa8c510eba244c4d48761137201cc4d9814b005a1d7c4e482790d4a154429589931886371a2a8c3db025a21f444389f5111220841e083c311420ab41b981cf10a9152e1ff8423084a105c4ac893512fa1bac2f78cdc8a4b1d744c9814b00e626cc3a280d901d60eac212893489ef015c02a8d8486cb0dac07889a1078100b63ae89930eba1d844dc814b00e626cc2cb802d12ce087c3a283a9149603641ff87710a561d045318423084a25f44ac8a49126900b63ae802d02aa08d435b89c482ab1af44a5402d82961d7403989b301e231441ec836b043e1d844dc8597025a2454293875f139226a43aa8155129613dc23f802d06ca294c02984c70b662e7c4df43658eba1d7c4e487410cea271431f894b029601cc4d980f118a20f641b587611372165c096852b0eaa09bc13e82c100a6056c51387f7115a1f440a5875d00e626cc0788761137226a462883650f1e32fa1b2c0f107b2165c096887d110e22243e788a102b20d940ad44f781e20f641b58597025a14ac2a88b3f004221f444389f511121f3c5b183c11142056413e8365839e0c260508a1882ab052c3ae8073136603c462883d906d6087c3b089b9025a1d7c4e487550e8209e411a83c1138a211433a89e102a9052e3ae89270b6e1d743af89c918a2052c4a5827900e626cc442896706d60c24493876113721d5470889bf0ee20d944eb89e11162149440c881f13ea27dc45483c1024e152c4e284f7073e036407b8173126a07ec4c9454b8b2a1a9413c863f046a2dc43328dc50cce1a2438a854b0aea18b2292c36511621d743af89c90296252c352888512ce149458089c48a4b0d944f089d70eba1dc470889bf0ebe27240a5894b0d4a314413c888512ce0dac1848927122a149c27b82b1073e014c06c84c9150202dc0bc44f78eba01cc4d98761137216542958741043e19d423f8dcc86cb1d743b88e11137e1d7c4e4814b12961a946288279110a259c1b58309124e01cc4d989150a4e1d844dc89a91226267c3aa8741108a206c46983c1024e04c40978365138a13dc10f8223045a08cc33a86730f7e256424584930dae1bd46c885b914a20d2463a44f78562014c4c9817704022a021b2c36b04f221141e08131114a206c45e85950d4a18fc11a8dc50d12273c15687030aea0d4438d862d0f8e30c20a5c75d124e01cc48a85270ec21d8c3b885b716fe01b426484f7137e1ebc292863902f205dc01e80c7029629cc43d80911a520d9456344f78c422dfc2db806d099213dc4658513016e3862465c5b700da13244d5800916fe13dc03685b70a26326405b80c702ed22163b8875d124e1d1446583ad07520364085893512c20ffc3ae8761137201cc4d9852b0e8219d4339847f0dae17bc442855291971d74465896192c22712465c75d0ee6095c465894a86131dcc1844a498efe17bc5b686d70dde2cb2184c75d124e3144184894b07ae259c465c75d13261d7c4e48c5104f2249c03989b30e8a25844e289e712b21ebc352834d137e1bac2f088cb043e0934130887b14ce03fc1ff84690f3605e447b80531be925863ae80731366264c3b089b90ebe27243a287af137e1b8c2ca85e11196087c6df8df3116603644788e090755232e3ae807313661d844dc85950e8a0eb41d48a6301b20ffc4b0897c861301cc3ae89150a4e1d1446589670d7a01b42648309121b29cc087825507590c2635e87450e82095c52d86731b7a0ea41848467065e02e41b248cb8eba1d844dc807313662454293875f1392264c486852b13561af45bf806d0f5e232c23f89bf1b6e17842ca8deb0a9924363ae8993122a149c03086bd16fe1ebc264848d007e36dc28940738b5a1d74486894b00e624542938a49007a)))) (q (q (q (ReplayFast.packedGroup 6 0xc346c8870f131a06f4353814b12d60dac0b8893b16b2194c1c5899106660c3c18b821d028209bc1978bd506ce036405a80b1017206fc28186010b661ac42654333841a1c3c3af8710837b1c3c49d893c829724ec32981710022002c548838b00260a443b6814b037a252448b86b106661a645ff833f894a37220dec42105ba00440058a91061a3644387898d05ba0e2c3298291043a1db40a58307128a1c3c4c8414b88420b741c5865305220c3418a876d1212052c252869d0a322ffc19f83cc8297052c1e8838b05ba194c148821d04921db4210845102e20c34008800b1522004c2a187531232113c1f68095037a07e409143d185ba00440058a9108422fac0d78d4e82970b741868421062a1db4148865302e200440058a9107a22fac42d80170f121b244558c9b0d3a12dc0a543d18842004400582dd0716194c148821d04920c3418a876d08a224240b88013037606fc0918919089e0fb404a851919361a741e88163096202ea48cc76d0fff0a441e647b187ae25ca387c38b05ba1c3c21089070f5e272a387c7ff00220b74210830d11f60e2c483831515f2194c3d8846d0e1e245e3af8c2490b72fac30047ff884200440058a9105ba23ec49d830d061e092410f8d9102e20c540a086d715f20e2c4838653040e07940ff81fb1b3a07f442d806f063610fc5f783f30e7e1de448b8a8b07aa1ffa48bc56d122e2b444de491792960c3c10f83150dae249c48b8b2112c9245e1ee8839164226c241cc0f10bc2166c3c888f711e221044408b6e8fff24743ff8921107224fc48b8cc9128120e649383dd136603c46648839132e015448c4921923a26ec4a189af12e224844da80f107ae04b4465895d944a056248cc5e119922ecc4d1896f0ff230823ffc7ff12311c461098421128a1ac434a86990d9212943888bef0f0e2572388c01100162a440b880130a860e2c19f8bff14e21c424a2c42100220b74186831511f6251416e89091325251612182dd061a108418a801111f631644a2862385ba0c3421083150022002c5488017137e188c6ac49459b4e0b741868421062a084c26c89450f0e2cfa4a2c2070716108416e8171043e00440058a91061a0c5447d84e318661a9c1218c5900260fd454483311ab20d9c4b580b101722514697847f1642150c53849458dc622e4459884111e22512619c6a70dc61cc43be877b0cca22e442089871202260c4bf896b1866232a6d3c24905ba00441868421062a23ec4ad4a9b8ba62a6a59fcb3f18492c3e587895a9b1f1d8c6ff4d6d8a0606ea653c52b025a15f2647c7390e560ef25ffc7890f0e1c4259fc3330e212c862d18bfe95a3329c3588698959b1d8c5904a17991e03943dd47d380b21edc3e9494781e224920b8c2dd08420e2c0b88991120e272a4a2c8cb0f2203642e981be861b00440058a910842021418689be92770a1459f493980222ed41ae8acc8fa30c5418786d7043e19923b9c6e3138505c6210838b05ba16b46b6874907f61dcc3a683f51b4e083418680111b1e07646e08315127205c450b8d5d00162a446c8821f0866119449d8ad108a607e43e8493b8ee600441c582dd084216b46b6874907ea1d341868da7041a363c1fd81d91b820c5449c817108ca264a49cc6b10e1e1a520b8c17105ba0e2c21085ad1ada1d241fa830d0022363c6d3821f0ee635740058a911b2210cc50b8da915a2110c22980690fa3370c6e68939128225144a3893b122e36fc1b587d1115d36a62d6801100162a441c58a171b1e35b43a482dd08420fd41868d910ee635746d38171138215144c9843d03aa01a46d44d9b9602263a0b8c4210b5a35b41c582dd0e920fd41868d9b0022363c1fd81d91b820c546d3820d0ee61d346ae800b1522364450b8daf09f6005c3648dc7098e1a7434f8171121210f44c941718866151457e81711b52110c49e8dcd931e370c580c95b131a25ac5808a489b53252c4ba89c51372249c4e4875b04f218fc0968da89b8f12c434a84a29b8316b45448331012a02c405c8d9b1b5f132c26186b10945369e21087730b5a35b43a6838b05ba1d241fa830d07f607646c78011061e36cc5448095016202e46a886b10946130c6cdc55f0ab606fa6c8c24b1b0a0c5a59bc24b0dee2cda6c7c5370b3e35b26c2c6f51b09117e1b58b62861b0b74008800b152210841c580850102005c0ea8ad10caa239c3c481d91156117c6d9833f061a1b523b9c7430ee635b250bc249142d361637b80169adb00440058a91071634b400b86550f1200643a94d59866235624e0cd6d0d4e1a944e04d6d928a1a844a34b0186d62c0458e4d5991f6117a0d8c5630362159a6a7c8e7002d34be371866a9a5b12242ff856295f3083410a828f15f223a2695c08b029134a639487929a0f264c682c7a9131533d64eb89fb15ce0e7266ec37f07553266079836e990f28941d14a91884206343c589811521320e2d689cc81bf037c60c49078886241a63ac43f07e531a64b987ab12e931762f08c7098a3126c4714c318bc22e5a60fc5e10aa9303637782311539300e12683ae83df07bc02b815c977b12c45144bb393c227ec6d74bab93c22dba5cbc40f0dde08ec5c748e78f12239a5c7c77f175e28043cc4b7f85b60c3a5bdc78b031a0fda402c6cd10092dc60fe807d037d2d461c083aa8ddb1bb45a5c5e50f35) (ReplayFast.packedGroup 6 0x337e05c839a99230a445264be192e61d644e34bd5892215aa5cfc3871c0d2d4e2a585ff092a15a2580c5450e521cbc2478b53138e1d5c4db8e0d0b3a2c042b385d301b220ea5a9c7290e5e1ab43258b0d15c2087c36b8cde967f23fc4c84ae591fe272a48ec5e112392a4e02680510b1927ae394872f19c123fe47f8a9313d60f7a549cc9b0f562e924f5c8ff15261acc4f58ae50f5635f464c4ae5973e26ca4f5cb3f1b2e1eac64c48ff95261cb4394875513d61eac6838b53130e2f54078859b0bc22de41ff8405081e303c6848d4f1102253c1c28453016a34041fb88f11a9222540c487911156094447f86d715c927ae549872d0e521d5448a899315f22d4c4d980f10b3617845f384051b3210444f5893496a71d546ae4a9b9536272259fc9750eb21d6c4e48b5313712a4e54983de95f31ebc6ef4a939526376c396872917c21eac59f898701e2166c2f08b7912d624f444388810eb22b4442088f1131e26344fe8af90f212cfe5f087ab152624f46ed896b19321d643ad8d97131e1aac59f4be1952625d43ac875b139230b44dc4a9b8eae26e2549c3df029a1cb439487550c422a6c078859b0bc22de45f3888711020ffc2028411081e21044788d990f220e1436b86e31a922f843d5878708a6303c4a7898d11562a7c6808a93125234aa5f0c72f12961ecc62c8935138a0f7421e89510d6e0e7c5f08365043e122c33c4bdb879e2a2c1fb4a9b829a2f6c35b86b115361eac5b5898f0eae261c59f893c95371ca44a589b3138a27241ee86e315a21d5c52480d9153626e25edc7551aa2375a14ac20d05292f164c48757131d28ae6948d4111ee0364515496f8eb21d5c4b74937978a2f6c49b455b8e9a156c33b4c838dae1bac6488c3c828f051c2c34bd58e5a1ca46838bd5130d29462478a511905205629b8b00816b205405a4a69902a29a253ec81514f9361640a8d849b37205470b4171902a05c26c8c8151be10f4e40a83d293d720544f54797902a1e5a6b6c8151bf1078640a81e09ab320546ce4b09902a2c22006c8150019005640a801496bb20545ae48ff902a23fa47dc81511f523a640a88e8802f205400b4ab5902a2ad25e4c8151791116e40a845a959320545644abf902a2afa4d6c815135922ae40a88aa83ab20540ea4095902a02524f4c9e90735353e1c787871a27325c6cc4cd580ca12346f24c9b92d61d644c74c9992d61d6c4c44c6d8f0e0e2c5384c59881e25620cac1b7037e171c0ca4c33846a1b8c332459f810a0c3c5f5803b037d06c62cf81b0984b103c4a744998dee1262610c117092e15aa24cc25f093219e2607c41112592f6620289911bfe36625eac0f10bc2166c5f34b6f8ac600f42b2491d923a32c25a9c6b31b2d2d0e2028ce0967f1cac3948989131a08d43538ad10dc603643328a9b95363652590c465079d2c062ce89cc95f3087c36b8c3c95a31cac39782350d4e1b8c4f4839e959b049c5614aa1907e27fc6584a91943e0e7a544c6a70cc9291640a80b5112e001c5ae4a25892611da506c3851b3127c64e389b7163e270a4dfc5ad1377123c2b549b58a3e31b24d3c1fb1551250e06e80ed0f8920564a189a68483001440a8240935f16b467649ab8dd21e6a4d1c6e90be21e6a4cbc9f1078106863758792833f06840cf862e930b0f345a983ca92e307ec236494599320e8a4a1c9ab0f56261249fc06302f124e608985b11486344c5228921849a098429d847a923b2a843c8491982162e1a473c6430415216e10a82948e2708b41d147118ede2d0a387c0590fae1f0a386c25d1739188e13c81408a33093c1d8445182323352227c3d7169d0fb611a83d705610f461eb8bd8878702fc1e043bb87ae28321a0c37702520f02198c26f1599052e3588c04816b052c05a870f12b610841c58c0e861b072c0ac414b88420b741868909029613643868993087a0d02186c14b09b205c4210801100160b74186838b00260cc447d8907062a0c3c5f584fb04921c341a081d503fa02ec0df806902450d0616e8421061a004447d830f041a0d02198c14b0842004416e830d06620eec1e18a8907a2090c49c8317031235b21e8c33112790f0e5da893c87770cc421082dd061a0fcc0c483ba866310841c58c0f084200440058a9105ba0c346c8833117de0cce3c38992866310cc1e8414b884200440058a9105ba0c346c88017137e19543c4843306660c5c18a86d5049223ec19883c302961c4c48483d1961e366a0a5c33305ba1084008800b1522005c47381890296188a1e1c2dd084200440058a91002e239c0c4830d06660c5447d83bb927224f2199c421061a0b74008800b1522005c473818912720e2c199893d120e252a199c38b0666092421083a88667108418682dd0022002c5488d910666108410f830f11f6263411a895a86671084008800b152226fc21982dd061a3644199895b016a263c4c9890906cf2c3c58043338022002c54886d708420c3416e89bf086636441c589070e1e10f4199897507ae259a199c9c50666258c4e4433392ce22bc4e4832f93ea2f644ba41bd8d4e08dc2418d2e82830f0c39783ba816b1c3c210801100162a4416e830d1b2206f405a8235131902e641e89dd13ca23c458d40b5837a1c3c210801100162a4416e830d1b22263405a8343061e0ccc4c840b5884200440058a9105ba)) (q (ReplayFast.packedGroup 6 0x2c342478ae1043e1b5c0fc89330bd210443c888f710820e8406c81790ace01a44aa41f9821a159c0fc89558ea223fa49bc6ad144d1ebe24d85a784be19da233c04f1395078648883cf07962e7c1498bc300a308040fa8094809f0c0c17487550f56013c4938a9b174a119c2d387af0f5604fc0f08051174634943bb8d7d096e05dc0ba820103ea11a42328b2108d6036404a83cb11860cd401a803b061e24da027c2e906061eac638804f060524de49b80930dd61b8c4aa404f985a013a5d1c13f1585013e3d5804f19aa1ca43aa8777151a1a7c4e2894b11561b8c672404f8f560ba44938ba3080a34946c78385009e2c241008ab518b1335617487ab1ae231c62db892686070c0c4c84a7b84b2091c44b46af8d5e1694252806d163e289c2638285027228924cec6f70dea152a181c30314f6326a466c8c513390016383800511990c0e181899098ab042407e8896986704fc5ec80950ea236ba168c7290e5e0f941f1817f030205f43df82d0967f0a2c5ec80950e9e1c2c28a4b018ada26c47068b010b421d4c2b38111173d12c62b685e1136238342d084b0960326c4706849b1b4d0c0e5808b3f0606169c5604bdd812a116c5f64b3f967e2f125eccd4908b62afa558c2831561219e12c807d00811f6643387d8967f0ba448d85b715192c064c982e90e521d5453d8bc5123624f44c7813f15963424494898d046a33f253dc6b105d2246c3aa8b46945301740bc48ff9a92116c1e683cf052604ec04a41f980d207e23f7c069012907e60fc81788d0f33ac3c944b18ba617a42b2810d1265119e4948a9a8607246c174c8ff139626443d688ff060626f423389c713220e3c38d8ddd0e5a1cac394875512f61fbc4e187730d4233f43c9839711d623dc47889f7101e22044598cb10cc611fc47f84670eae15b41818e0d136226441c7871b13961ca43aa8ddd12f6271c67e823b12ae0d6c1cb821f0d42112459c8af5003624440328a7b058a09bc14382e90c36025404b807f0082045c49981eb14de13bc03d8c5509090ba62ce835b08921cac3aa8a290b16127c25881450d0e0254380807f146e1e9c482878308d20ba43e847ef8eaa23fc1c783030e3626446ee89cb08ce1d5c2248b3915ea09643f782871c092bd65cf8bf1112d119e18188ff0eaa0e3c6ee871b139626442248ae5122229a42334ae585162a8659c87ee88cf0c0c47f89910eaa0e3c38d8ddd12f61ca43b9879311ee21043aa838f11fe0c0c38d899113963774224828b079605341e683890292074c545897b173e1cbc35a80651432355c1608467043e00dc1d081b701d224ca181cb3f18e20c0a28ac69d0a2a1a52515c1051c051e961c78d1286071e9418188ff0eaa26f44d880f10b3628ac4e3875912e626444bd8aa0945723fc3d289b101e226f42cd8a2b1543178457a4a2b967e23fc57287a5136203c44de859b15420c0c39687290e5e0ffc61985e1196210142078933110e22046cc8957108223c4221893b1a020d6c1cf8897043e020c5ee47a591fe1e943ab8b3f138e2c042ce88ff13861d54181875912e625ec29b872b0e5e1dcc3508a2a96031d5447f8303167e1e944e3875912e62c044bdc911082225ec5ec8933050e35623abc9b70eae271a50cc74f05161a6466b88c28f4b286459f8ae519aa23fc1818aa70f4a25cc47f83030ee634a447b884113c6036407489330a6e167425286b51a5a15942a88da98bee152a66ac755029a1e9429b859d094a123c2c48566954f24441ff8411080a103c4998d9912ae1e1c221893b1a020d6c44b811704a2020c18782e105b6356461081be8f4b0c0c3aa87a494332cfc572830311fe0534394872f0eaa26dc3ad8973051611246ff83cd079636643a58751173e0e246d48149138602443b98bd90f2623dc4208a0b10fe255c074835b1266109c50c4a938f0626623d2c28b0a6e167455384a50d6a1a6c54985870d32154430b87a50e9e194c4778cd50019371e2b284ab0ad13706229838507a936be30d858a9b531abc3258b0b1b4f2e7c3a94d9d87ee2a2c1ea4d2d8a6e16746964d4f8a7e1d4a461c38911850c0e47f8303129130ce396872f18650c0e1818b3f18e31eb45724c338bde10445d04495893612542708be1802a005c23b48ab8e5630ca181c8ff139626f418180f10b3622ac550c72d0e5e1e1c6cc85e1080a2e82455c0f111fe2cfc1c7872d0e5e22ac5758aa1073d22ae2cd80f111fe1cb439785e119622e84443888107fe103c42088f112ae0e7c10f88ff13961ca43978c710b1e3664499844317de34043c888970dae001c24986790ee21ab44558be093d7193c3a9430391fe26c44f583029a57125437b867893d72cfc47f89b10a6e16743aa8a9311fe272c1c7872b0e5234ac4e18aeb0ee62b4435389eb01b203a433283ff080a103c49988b31b32255c478844302e21e442e9856b0f0e340424884769a572c042478411080a103c2b389331b32255c08b810502e2225a181c303167d30862fb85ff0a9525e62ff8c20860723fc4db875b12e61d5c4e388ff139611241c7872b0e521cbc18189c315d61dcc6708ad10d4e19941ff8411080a103c06c88b3126636644ab88f10f0e05c413683851a022a7c3c8818912f2225c2e98b7101290c0e580864b161a1ab41ff8405081e2b846cc895706062422565c3851595) (ReplayFast.packedGroup 6 0x313631f86a318992d6e3b68b5a95b7093456d4c15982a24ca630c95718c224ca638c41d04ba0ea25fbc0ef17ed318605a8c14988f0b1c1784c3f8c0e311c0ad43e9858e0fa2619c01d0fc130a61bf83f4983337b44c74c09925226225fbc05502bd2fd6443884113f9177e2ef851d0c692f4e39a83a0979f19343394bab93ae2eaa51fc371147d2e961b7839a9707042c6e74a0b8d6e19e433984931901248650586ef1c35242e3a4878b0f12242a087c48f161a24842b340ff81fe043c43d4b3f8222297a55cc6b30ca62ae259dc60710d211c2590c38301fe0eb2580c0d907612bae07c848315ae287c2aa4a3f81ca28fa56bc0f91a052b4649882cd15930ec41d58383042d2ae6142869895631b8c3538791116a367a4bcc999071a22520b8c17108421d443a485390a7611ec1fa897905c200320ecc3f503b20fea553c6b715c12a6e0878936950b124c33c4a83843e258a540c0e5183107660ec819294ff043c63049f9871a27e2537c6b1168d29161c6818b1b5a00522c1c10b06fe160a51fc52f1741289e13c8c08944b092455c49e9893e1a224aaca73007e131a333c2370ccd25161268261112d24de1248894808b01140238140921712542b44133800204ca461c6990d260834668457d814a15f2333c4830ccd119e23383ae80e70b6c03948ab8b2a26c2433c06d091e1aec263483b9222270c35d84c71562289240cc111112d1fbe03686bb156213242638493152a33c409b8177016e26b23aac7350e6227a2397c1cb0af5150e2e6854286070c0c1b88da28e5317a467a46af8c7e1a8c66c46338ede04fc0ba8173015e26b22bec0a90c6508561c282148a671d444618818817f14cc05f857c84ab37b44ac4245848a095444a469b987e33da347c0f715ae1cd452545a193ae278454144b1870a0fd41e683d5866a01ca10ac2150961012e02587ee842b0f5410a83f48a1b06540ec81b689630f541fa8335052d119e126826111290ede2f180f717a50c0e5a28302872b1434614433d808a0124303890a860725141cd42e98eda2f3a166c0ff021e225a10bc24504aa225a0fcc031007e13120f0c013192105a6083811b11dd058e3c18785002d049602882931509013e174804f124a2444181838f0e521d540928757138e1d644e58973089204fc5d183cf1b322e7c2028163138633f45758949151e01842d28177040230ca0b1c04f060604944e389cb0eaa0ba4492875912e61d5c5d18d99080a112409f83cf173e1d2c3a783cb0f5a26f4488872f09622c045c588f71082203c0b181e5040207ec0fa846908d602544998287066a03dc4a483a114de087c1168071061e255a0b1c7570b4a2f0a092c2e9009e249448883030e521d5423387ad137a04942a285e102c6270c3b9879111e222cc0b4894900da1ad40b589730eb626dc52e84a5144e2df4539813d007e29f4162416b85160f4c16141698d4e22aa0b1c04f0606119c3d689bd024a0ba449289110e52192c0b1820103f607d404a89330e1603dc2088a4b18ee26da0b1c04f0606119c3d6812505d224940b485a508ce0c0c3d6804f024a05a417489250eaa2c840b581e102c6192c48884a50d5e1ab44d08b1f09922a042a882170a4632242a541e188ce0c0c3d68125126e05a20b5c04f05d22494488817902e604f432586ad163e3014034833d012905a602789bd05d2249418187290eaa26dc3ad897302d205ac06c816514962b0c4aa416b8d5a05a4181804f136e1d6c4b984490b2a1784174892512221cb4394875503c2049c09b816b02761ffc24981f914961e5407b80e511d623dc4788933111220bc440854d059a25244338b3e859b192c33d872d00361964487899b134a19d4338821f04be1b5c4ab834d05ee0bc4277848710be218c42e87b708e20b342bc860b10e507e61ff8405081e10442368d9912ae291449941e1879e05bc0318b9e82d30c0c02789b70eb625cc22482e9124a1ca43aa81e1026e1ffc031817901b20424525841112650496027830308ce1eb44de82e9124a24443948755136207e44e1877302d216845908973072a08040fd81f5126602542f484110e161e4447b8841024a2524144869a872b013c3aa830305d224942d08b2112e614dc4e189110e521cbc1ca8949154e1e4c47588f7109a210441d80d9022204041ce8d4b112e0edc4ab828512762acc1ad8a7f17ea36640b18ac907c628fc2c582c70d1e186c5fb8094907716845f2439585d2013c49283030e521cbc3d886a71156338456888b907fe10144108d99072a110c59d4169809e270c4d882e9124a2444181872b0eaa26dc3ad8973089220ec10081fb03ea05a447f8933167e07843a88411129205843538d409077013c4db875b12e626c4174892506061d54530883a927f2e0c3c9483b8892078409b87ff022224fa0fcc04f136207e402782e9124a0c0c23387ad137a244441d86af129120ee3aa8303009e0ba449285a1164212c4394872f15361ec406c810d1266104441d4b21889204fc0f04a9b809e0ba449285370b42384a0fcc04f13620ba449289b714c207e20b4c20103ea05a404a8293079525562028d988fff2e7c3ff889683f3119c181804f0eb625cc3d689bd05d224943aa81f908920784100816111fe1d445cf849b0acd07e6027875b12e6192c174804f124a1ca439787550d5a))) (q (q (ReplayFast.packedGroup 6 0x202c12180d907fe087c009820d0422248c1d1883d13ca253c123898d0a4e2ae460c49239b2e248c218c10d0861248e6e187631499202e01d88950202202c484c1511321202e01d8895020a24b42d583ff0666256c06c821f0746277447889910862094c4c686e30f36264c2f48d048e7f1bdc37a80148cdf1e9463640b98dc633f405c8bd285cf1d1c32682e705ca0cdc1fb45ab8b562644336c0191ab916ae2d58c1b0666256c01d821f0cde19b444a864f0496083c108894f0dd6264439f801901b228b43c9809311ee25dc42081d9074604345b5473f927a036439a877f0742264c00c8977106e24243a98a2d07ea27d44b58b590a6e15640ec8433131235c408689228cdb0334065899100321d4c3368d508cdf0ccc4ad803b0cdd16ae60d833312b600ec4c885ab0cdf366c60745ab8ef21cfc3a4833312b600ec06c821f0b5623dc42083a3175e2dac4bb81010b621e243c388951016368a2d5c03b0f2a1e4c2d586eb125a33844a745ab8ba617a44c585ab0eee19bc2b14d9b984a3386082824b1129306e49e833312b600ec10f898d04ca09a422e820f0426084460d810d016a2dac4bb836d0f4a1dfc6704c1b92b603644c88c1b161e1d8c6cd8a2d03b225dc37180929b371a9c3bc8c0f0dc6200405c88f1074222cc39c8a8898371a9c06c8c1b181e31b637180b8983724b420883a29017366c3d943339c6a00ec083889504920e9c1d2824d041e253c4c68119022603644058977127a246c1998c1a9017087c06c81131c6a0464496803b020e2254103824d0492253c49e898d123624044c1897f1016306e4c589910f531ea44c9480b83d617a460d4333925a07ac37785e908260ccc3c583fb02f6068c40588b3189a263c4c9853918d90cce19981d89837101c377877f0f3223dc407882f183627cc164834505e138d608382449c6715ec2bb8131009122661a6889882870df40a14e31931a253c4bb86ef13b52c6e3778b1a9c5f26344a78231127938ae130824d08f538a64a7840912ed388e3bf8cfc8ba314e42fb85d09c3f2c34126826108f117463c285d08407080c02887b29c330a2c5ad874f0d3100e62108083008200e4170830e979f1bd45e74e178efe36625f8c38917e101c603881a692bb25744f1431384a20c4a708c6a11385383e5c58a0110fd2eee0ac8bbb1a99382628186fc9c0f08ec67e4c819902278a6d0c23f1b41380e240850e9bfb0454081887a9bf3361433b4df59ac619926f8c7910e622a226f5c7f913c2286e0758a1a89e7069c279879892d30dac1b689688b2314f430b85909b071d6c6c1433b86760a5a5d0c453079927561be89d48da30db45d043398da20ce430f4ddf89c2377a6f2c52d0a9d377e00a8d2891331a9c11882ac84e708841398898862701fc1894dad8bc6068a186c1c506193206096895c933b26744ab4adf81d6292a52ac0d91495050e0a18ade8fd3172c52a41d18ed228dc0e88a548bd717ac3f448e78da233fa3f4c6f30f35176e3be85db0fd10b5e16b88e6935717ac4d542398efa32020cdc7891b5906660cd81990a9d089e11380f904720e8a113c7bf06de089c58843bf86fa1c4213ec3bd077e09f413d8afa9bb708346254a33820e2512504cadb128a2a1444b406f8b5a1adc03740b3813a069a037c48f098e1304059806f006200bc676433b8ec60df462580910676312450445918b2228cc2e84b818236041c44b4825870a095c5c042d5904a0b526ecc6f30dc2134a5f3c5db0a5a2f9a039c38500e60f3a6e8c78b0ea5373e3c584949b9b19143414d83825a27d44448d8280e72a2c0394dc9822e06fa6c1cd8316c531165b78c448c730ec41d483810c7120660808818967f123c35d8a99167e33b26e0c11117a936be01f84769b471d243c4878b092a158a514c11114512e363b18da287d305ec1f4476d8eda2e32369c6d30436195a2a1c0d70a8534a6006801711dd344e02584c299ab315469447e98a5a1fa2372c4810dca3352016c52b0059142626b850898671adc6894a1781f2285a0b5c76d02d5010e0218c32944f1d6451343b78b2a0eda5ecc76917b107863b681e096fb1ad45be4c7186fe31c25d1c76f174500b6396802c8a13022c2844d138842344a330c04f0cc135be2eb8d6e92f71da44bd4ae58eda2b92348c7690d2124362db890c9243103c4904c33813230ca347c4110d1d327623a8c9c8fff1db43ff4525816a14925c7c2591bb1289e3518a2683c30e1c0f048ff8eda23fa50cc74514312df62d28b7c889f08d42274395880a2e3a024c0490729369e2d78b02944b10745124a4588422912679c59d19e5294635b8a50966f193c59b48e1809e238246fc04f11bd2ae63af8ab895971da46e0485b8ed22b2a28cc4230a31149e2938d50866b0cd442d4da38eda271a1cec0e506e30dc41ce404d809a051404a4d7586ea0efa6a4c933083e255c63085189a5b1db41e64d29837e020c44b4d138cf2282c2458a4499ef0dac6094c85906e14ac2cb8c8484ff096c5ce4073870a0f3425883f30f1201cc67f4209841209fa675c46f08ea198a672c78b1a01335e50083a2948b29143c4801495eb1dbc59c8af499ab35d42a9413d827a05da486c6bd1a1e01b43a285271219334603381789923096c12488968bdb17b4240854c9913087c5804c818bb61e5263bc2171291) (ReplayFast.packedGroup 6 0xccc4c74cf39c3e263a669ce19131d01ce33d8072993737544c7476d8eda263a5adcb5b131d043e087898e896319ec25842158cf60852461c8c3131d322e679898e85d30ba44c741e183c2263a47fc8ff131d2f1633d8bc48eaf19ec3ab4a35946a263a572cae5131d320e641898e943328644c74125824a263a348c691131d1ffe3ff898e98b719ec64d4b7d96fa263a0b5c16b131d145628a898e8297052c4c743d58cf60f5248bc917131d2a36546898e94d329a44c74add95ba263a49dc93b131d12ce259898e81a7034c4c74c05980a263a61bcc37131d2abe557898e985b30b44c749a19342263a61ecd71131d30d6669898e96132c244c7478f8f1e263a58fcc8b131d2c3661e898e95e3316c4c745518aa2263a538cc35131d2456538898e92232c344c7476b95e2263a3b2cb1f131d0a3e147898e85270a4c4c742898512263a142c285131d0a46148898e894b12944c7470b8e16263a384c709131d194e329898e85170a2c4c746ab8d56263a3afc765131d1ad63b5898e8d631d7c4c746ad8d6a263a34ec6b1131d1a66356898e894f19ec25342998cf60a6214bc67b052d187e33d861e853719ec14d46978d3a263a34ac697131d1a4e34a898e8caf1a644c746518d26263a325c67b0cad128e328898e8023192c4c7400f8cf6128a003c011000e003c44a89110f56245247ec37f082e23f2681c0ed1a0506863bf81a09c3b01b409f8bbf151e0142198c6bd066137e63a78981007a169a6f8c43d070a0fd26f7c8f5116e37c26f5c9ff16ed2a8e2f08aa2851b0a341e648678b5e219a5dfc5a5177d373e0d4845c97cf1df45f34dcd881e35ae3758d6a9b93103411683a31b4727746cdc8f1180d365e1b684050735364e20d843d12e134b66ac845d05b606ac18a49c786da0f9a088c0d902220e8c52f89dd0ce223c470e498f938e263a683c74907e934163be85d70f2133863758b7298570d3459a4b57806202ea0d0c4090341241e1bf890683cf04ac0f3815893930dfc5ab49c793921eac4e3455f8a72157c615469b86fa004c09b869b079d28861f28a210f25337e0418dc898eb108422e81ba98db178449049af8d6e26ba625cd8518fd30ae3a6853b1bf211ea58dc9fb116208c458d4b25916227ec5924c1b8056121a60cc5ff091230aa1b8c0dd06e12d063c58c16950b01b435a82c08f67192c5a045eb9b2617ac11c88728c2714f42c386130c2e1eca184c6bb1509008609680f106d6013c43e888713ea21043e7845f07820e7c0ad8159061a0ca414f80210611303e12c8de6827314fc09c858c877f11241df4c078bd21b725f0c44914712c1e1e88b0717152f4e3a88dde975f12442448be0927f2cfc35d88671616091c23c44e189c2005c006801508ee11ec2b146f18de20bdc277866a8eab337c3aa8739127d09de38282770d152e861a882b2970704fc42d4b598dee1bd460b4b47845a0ab258ac6210f652b563bf88ac959703a4716499786e631ec4cb42fb87ee0bec1fe433f9bd60cfa556c92d0816027a54dc3811559290e04f892c819303241fb49c19476225249ccdef198624f220fc41f125924de1d582650751240e45a86ae8f531e246e742d18f520b444c381130f661d744818939131a1b8c54d88f1116624dc3a883ad043e36fc4e049378eba240c1688987127226343718a430d3e24dc2d881131a8218fc4e0ca6f131d262e1a88349149d0b46168837b8d6e0cc600c8b4685a31514480898312fe26344868a6f127a263c351863f126e1ea44c585e10f661b8c54d88eb11e221344fb88b319b206f46df866318de253c10f848113822e0c0168977125a1dfc16888dd06d20dcc1bd83ad12d61f1406c886d149612844c483310d110b464818901130625fc64d8bc5077e10cc22d809705a12a6e54d8d06926f0ffc5658a67138225dc205892d1706096c49b4a9b92062a6c1ff8acb138225dc3bf840b0f2224b42e985e1170634c44c382490ea216c46224a9b8f261e6c3bf85e9153625da565c94f082638a454dc583125929be3af8a6e93830dfc20e83ab0752299c54d46dd8dd6104c3cd44e78ef61b743c8409f83d6166c2f780eb130625fc53288a50c6a283c27388871102203c4788dad034e287411c879b0f2a072404f84e90ef6134c3ef8807030e0004375807a89cf03ac2cd85ef0aaa07ac5bb879511ee203c0d3802714ca229431a88f11886286c273899111661cdc4c488bd1202260c4bf8c2d125235f44c789c1131a24f401686e318dd2ae62d1858a94cb27844fd8c0692471e243a94909870a34b240ec7691741202e116836b07ae09e440e8b10900b364c3cd85e510e51ace3818dcc8cdf075440245ab85c223ec18a445d8842356416d8c7488630df456a442b8d6e2d1a19dc37d0ec60cec625433f81d638b2171c2e307e90cce0098653067d0c060bf8a2e84cb264400c8265131a09a62d68a6484cb10c449e86a7132609a42d583330862196413283ff12b6036410f810d08422dac33783a284d33414496899308620ccc01d865904d20844109820d0b560994180845d127a0ffc4ad80d9043e10ac2f48787157225ac71088ca88630ccc40582430b5610c448489230666256c4058247131a090c4a785ab07fe036410f83a3107a27944c886b31831248e491899095732b2c3b484531629248e199895b0b56)) (q (ReplayFast.packedGroup 6 0x26cc50d89b8979739845e589b29cc325d44e5890d124e264c0a983df02a235f449a833f1371397e4c98d3b95f2272a486c90d13951c5628d87151a7502365df813f011a26b2486cbcb06f624325e5c66d139523165e588c486f70dec4e54227873a089a72ec10901fa21ea5e5c387071221ea2c8c7851796164272dc30d0fcd276e20489da944f28442bd417f82fe06044ef498b84ba2c7a37cca270a221c0c4c5420589ae137c37c41f783ee081401c4a038efe280a72cc06b057d395e2db869d099532062088c809ca72e34729471180d2297c3884e558a7217cc4e640db82fe036c0d14e45884a302a68fc6b50a6e347a3eac48510c621ca02dc7d500b5007600e84e900f5260e4c18e448e1f260c387480593062012010c983004117ae4c185ea9317260c4c549979306265a6ecc9831bb1277e4c189de84fb260c13e40439306010a64ec983193907c64c181f0805b260c01644f7930613da418c983106129e64c18a789ad3260c6b447e193061f82508c98314211f9e4c187e69a43260c69047eb93061faa657c983195d2a1e4c18a8689d7260c2754a4f9306293a3dcc9830f71315e4c18c5690e3260c43844d39306134a3e3c9830f8d0fe64c183f88fc7260c3f1408993060222439c98310e51f0e4c187c290ab260c42a4af393062bca57dc98315f527ce4c189f2928f251c4d840098012004c1314e53851628d2719ca5f079d38c61e781370ffd0d8e04883629c53093408384d4823b065c08e4def810202522e7c103022a253c2148c11112917362e685cf0ea51ace3088983113a226c435887109421aca590c25716413706007806e8b9317042e4856295c31a640088ae09a3f129468f4bbb83d62eea4cbc3db132d09f63ac827c9ae31d6c719402187b20082696c6e31bdd28863bf8a2099ef1eac6b84c8187b232025a1ce291c612b2e3bf8b4292bb0f644ae41d188a60742433c5af10cd26f61ec8aca84ef1a9413b41398b4a04e222fc3d908bd080e1ec8cf6811b023410146218b5e3702302c6210c09180631086008f6b18843da45138c42144a28bc6210a2d1876310861c8c071884301463b8c7626f2102c205137907de0fb89bc8beb17d44de45f38be626f22dac5b5137918de31b89bc8c2b18544de45f98bf226f22fec5fd1379148629089bc8f5b1eb44de41ff83fe26f22d4c5a9137923a6048808b11d134762818d1c93531ad42528656934b094c3d945b38b6626f24c1c983134a1eac4d44af7881e2bda683c6350c5e02a42874b2d831a2cb2421c12d108512be3288c370d922aba254c4af0952159a01fc48f0b5e00fa66fc37d08460eaa13fc11b04fd00ce71d8cdf03e62f24696803305b6238c68385689ca31b8c35382350ea92ff610f80d9135d2e965fe8b4501f22e92727c41911f60c3a5bfc41903e62f2455f8b7e9c9b392c696846c9c970be447d47c9970a1f221aec76308550d561ae83550071059e028828702ce2a3a724c6b5094a1622723cb8d1bfd391654b82b300ae1f0a721c6bb164d2b561b98ad499a308046684e4184022c220b5c6ad00da05aa59fc3851039219e247806d167e219c1238259001e2a5429b81010acd38fe13786569c7b193c23e4ced8b6e30f2523c48f19da291c2b449bd87be26f271dc8fb157e0bf40c48c749c7310442f7879a9c6f10144ed47c98f920e8271ac5ad19e71ac434e8776821f33cc083810e8273129409c42198e8208641e64e2b80ce05da462ca5f118911163a1875100a2080422288c4927f16bc49f4e21812a0fda5a3c34d168d317e1378c5f0779387e2318a7d1c3b04ec1e54e19827600e2201c403074137e61eb8cee9bab0a2401c4b1980760472387c27907ae0dac02783c107a2072c58c83ed063e028c38741d980260b7405a81d89b9f0bac37d4b718a6e1ad43a9466f91c62dc43374007800e38726d7c0071bf136460038dce9a5b001c6964111800e04422afc0070abd31d60038c748407001c10145ab800e16aa6b6c0071c5519be003866e88bb001c22e4baf800e2eba6acc0071b5d24fe003893e9a53001c6944b3f800e2cfa619c007186531160038c4482e3001c0b8410f800e043a505c00714151fbe00387ee919b001c4664bdd800e2f72028c00700a10496003812482d7001c0b54169800e05a2534c00714d129f60038a7c8f1b001c3c64d1b800e36421e9c00707a533c60038d6c9793001c6ac4bc3800e33c25aec0071a352c260038b0891df001c4774191800e06424c0c00713012afe0038b5c88ef001c23b447d800e11f226dc00709b52a560038a9489bb001c26e447b800e11ea46cc00711b123ee00388fa89ab001c26a48e9800e23a255ac0071569297e0038bc888b7001c22d48c5800e2afa0eac0071189025600381d4807f001c52f4039800e0252019c007022e126c01f80330df62d7401c45338a6604fc5e149d387ae278a389c0110d5619d2284c40d0e250fbe003842109f2140c0418189035e2d742cf831913a60b6c1f883ef0a1202526b8c775186d347e2ce858696db03a468f458d81d210444f14147828e163239dc5ef01ee104439d83a1107e27744ff88f116ee1e6239dc7350e762db24c7c7ab11291a6e3d5887a8cf719ec34d46d38cf61b4a19cc67b06712426484898e94df29bc4c747b38f66263a19dc67b06752a16542898e8667) (ReplayFast.packedGroup 6 0x5ac03680070d7a357421585b7001e2552222c44503f6138408683ee89c3170422289b109c231543b08b3889c311140fd816b02ca138453d89c30c7e0a7463b8965000e1d5c036821f0fde145c09d8a7d1b2636641b685c112e216d41ff842712ae17843bf86ef1b71170622489ca8b6b111403687ef027629f46c981fb02f2145c003897107fe199a222c29d02ca138463b8965000e26dc10f89330b82366422289b101ee100c41f89ff076e059a222c29d02ca138463b896506da29ec4e1816b0a8a111406c88c5048619bc4ab44458b5e0fbc2da84451b4e2e7c40f89ca8b8313840b285c11ab2225c40e803b0b5e16d46bc8df6903b059427085c1112e09444ab893314f6270c14e8c7712ca001c4db816b1362059c1db8bdf11051fbe54786cb80a205ba2e0c38502ca083440e89ca89c30e2409b85c088070db420144b989ba136c26a860509c1059e3d68d3a82cb059c0b5816509720a1c14180510b6a0364365800f119a245c5ec84490ed21eb43d5836108da0b3440c88c518aa0ffc4b288ab0a561784525893315d21cd434783a107261fbc3b9491782ca12e414182870b6a059c02886cb119a272c1ef80ff1cba1d8c6bd8967126a271414f85e90dc61e6c4788881076e23ee6ae89b2919b37844db46cb827e38ac5e545b580a2334470c81728973387c03682ba82cb01b40b28e1f057505965308a5d0a5605ac2db80070eae243c4cd85b500da164c0b3826f050e0a0c2e08127026e04ec0b2889714fa00e44428de7012e270c25c804100fa01fc49989570bc6301c47588f1111227dc440857b1b8a153438187051c05170656989ca87a7170430e43c78ea61e9c29c861c82cf01b41e982bb058a059c1e483c708da05dc365816e918b20644d847eb8bde2992365c77507fe0e143658dfb0b691b2e06c87750f5a001c333ca611b3226dc3bf8a4a87a701b41c2837d0e8a0da43a7816b14fa0f4c0fa813b057205bc33387ab0fd619d436547eb807a2f0a365c0d912ca0d6c4e189570cde3662333ca7d03ea01b409d816f01b21d141e982b906b60e141be83690e9e05ac333803d0cea259c4be89c512b219be20089d88ccf1d141b088c48c5b2e7c58445fd92ca36643b980928beb1aec52345eb8a7611ea113c9fb044e17aa2d5c653050a26a22cfc26f0a4b049c5ca45178b6a2f92275c2890579029e05381f10c5d136626c841f882e107a26cc92b12ed067e2f0887d11462de4053862f033e07c2064c0cb0191117612c8e42814f029c3174441802219ca1f7c06d0b5e05e2053c0a70c590e46083811b09a90dd606c8d4a86cb0b0c1628289043e01446b083a0865f1bbc73042ff8516391a14fc405082231644be802f12690a561c18d4e83ff29dc6058dfd10f609845c3418f86ea35d41de812904e21eea0b8c38d1c42063c01c40b589ce31bc3c887310cc6199c24089de80670d7c03f8318805f00cc0ff80b5005e136426f8a4510f60b840418e4f04b6259c20c87891be225d4128894b07ae16ac37a89c51ab200ec36486cb11f60a7c4d989cb05fe0a542d68e27122e05c45248433065e22ba17fc43f08d90a7e019802f09b2137c2a286011a7507fe0d7845c806702d401784d909be291443d82e10106393c128894b04b6259c20c85ab0dea27146ac803b0cde14944d981fb03fe37ac493402f88320a7c71d80331b2200bc1b2878b031a31d4040808313023882017c0b5010a06ec0c5818910f600ec2cf802f06320b6c27d80bb007100ce14f80b5083214940fd845d03fe2f240d58927031610fc5bf887b04b6097c1288967138a252c0198deb13650a7e20c83ef08ba0e4428183650b86170414f88cd1bde06da14fc3910a060d944a889750bea1b5c1f7845d09d626cc2e980b5083203646fe81b31cba259c493804f06d6272c2cd8de3040a2ecc41c8845043e393c17f829f1296317c6a9439187de117427589b3016a10642208771012a0e441f9835b05fa252c0db8dfd1396259c72e89270a2e0d943c58b2d0bea36bc6f589c48a2f10643b8809507220d6c4a584d70bfa37ac61989c488830fbc22e80b50832087c72587eb08662f3404a8441087a272c0408975036e03646fe803b12ce21ec07e80cd018e249c6f189fd106e27d422f89b915220d942fe84f90a2e2e4405d4a918b822ae21f7c18d07de0d923f5c4191c990fbe05a818b07de21ea275c5ff0bee0d921c8c0b516660c64188808305c221ec6728364853f259c6f589c51cca256462e897d07ba36342088935016a0ffc2cd85e101e2013c00c899f12262ecc42288bd0ff2308c41c821f044608cc1c8829f123a33243c88cc70a5214bc4dc88f111ea11fc3e285a319f22204389886d03d213ac2508276853f264c078814d00321de43988b77053e09b4561892915150a7e119822307ba0a74078804f133e244c4ba8a8700420a7c18689b915f6268438286a50fd520e62cd85e101e220e439a8a9116ed37ae1ee859b0bc203c411a86e31a5a37ac41c4e6587ba398e2078d8c983b08dc60e4e6184761d525cac04f172913de0e784f69743015c5d04d7d8ea20e0c0a34cf188660f42476c5e9082223b45074bcd8032272a486c6bb1531054e4c98153126a264c4868e5e97971dbc52f8bcd19e124365e5890d12b2093c5d3490d980e23c444089cb121a249c00c8d5d1afa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e52061c6ab155d02be3bd87030d0d022e0458956815b123c6bc408b92b21eac4a7407d818604b429a405f929228ec4988c7717020ec2026c9cb009a0df44a481dd05060a1c4c8814505fe19bc49284490f5a0484057807d0ada050c57a8c7700be379c254869f13621e840458d99082e346c0e888fc8117022c0568aa281170ffc2058c15076101f609080af01162644026837d15a607743d6866f1516187447e84df165e01f2090c991009a2524224814503ba0a1c3d6837d15a61da4141866f124a00e45ee879703a6075c4db8c7708da23f425483ff084a36644d889330efe2b7a057c08b1322013417f8949089207743d6837d15a60a0c3378925088a01f42b6814315ea01ac63b8de70d3e02bc1ff83b1120e30542058d98815f12a44d885e106fa02b4551879b1b321dcc20b8825162d02b62f0859b133623ac47b88f111ea27dc4078881115202b406c8c1516f237940f58d4d0e5a36b42f381c90d6502b6478888111ee203c2cd8b87126603ac0f58c6480fb264402682ff12920df4569866f18920c2428c8d9912ae1dfc204807d0862270a03eccfd043e3312026c94903ba0a0c1438991028a0bfc337892512ca04844d889cb089225ec02689b703be1eb42cc8259088a0c246cc877f00fa270c15c877303ee33f4307831308da087c37d80ad061d01f66cc896508921eb403e846d179202bc49980e910ea23dc4208403043e0f1e35d82c48613350c42d407d80fa094c35d8db680fb25944bd84490ed2255c2178a2b00fa2e7c44b8ad30a76033c54985d116a507de4a4866f05fe05144c881dd139611244b281211362249402681df0f5a096422289b70b3225ec13789c305721dcc31f86a103d2183c0fb88ed151624cc4ca84271b321bec1894259811611243b48283050e0f4c30e84df0c3e09641e4830886271dfc71b8cfd11ea087c11d88a912ae35343b88932861305243c284df078e257c247864a84b3137c4bd8ad310b62e7c6cc8b2f0efe22144e1820519fa0c4c70041df929207741418991050e272c3b48797112e00e40e082ff0cde24940a281211362013400789b7110a019424882590986077c3d685990571077e0ef861515a6144c3a884f916dd09664a4866f05fe05144c881dd1396270c35089650c7e07044928121136201344db897b009e09bc487899b0b2616a415c860903be2b4c42d83691b321dcc3bf8e3719fa23ac47988f5047627dc45688771152371429882588573252433782ff028a26440ee89cb13861a844b2863f124a04844d8804d136e25ec224804f04de243c4cd84450ee607dc0938a8b117e26546cc836d0efe38dc67e88eb11e623d411d89f7115a21dc4548dc50a6215cc12cc5110e0a15f441841f788921da40278ad310b61d2c6cc87a71c6e1c0445d88ea809b0a1c29b81f70072013430d859d14d507de3b4844917e22bd44b2804f050e09bc02f825908da2f240fb80b7126613842f480e91b322e2c47588f713ee2104201821f1b6e22142ce84910d3e270c261863f13d109662248af50ed209642138419187601fc4998d990f5a11a443a81eb0bd2241447a851b115218d431885930c122ef212cc44915ea017c045876917e225944bd8283050e255c3d6807d085e0ae41c28787146e111430f84df1a2101f602f8a2b1a3601f412c8d990a2a270a15cc95712ca24cc2178c0710b623c42c28581116637b441d42b7899616740074121939624944b280f112f61eb42cd85e115d2048410f8b0482432494143896501e225ec3d68449050604845e48d1b08da3664213877f12ae292c61889b71c0a270a090c96512f624942cd80f10bc2299445284490ed215141438933024207ac6a68609088a0adc6cc838515861e1c4ca8a37019e382c26f861e856f17843bf8b8b149623dc47889b7101e220457a806518c907760ee89491322051417f85c1056e255c6da83cd17d22e7a15bc5c1056e270c6da8aa0856f259411d840f13962cfc7118d9883bb264463c89ca828b264417f866f129229f4223835b12ae0d0c49289cb0ed205141e58cfb03ba077c4b287e91c2210020a2ca7d088e1da459c836106b21e5c44b801b06b6255c1a182b705720c244e1814515a6216c1be8d9912ca253428ac77f1c0d051635086eb088e243c4cd8127028a077c0eb89b70eae11144ca87ad1b3216643bf840903421a1c5b38cfd11d61c14381851f0a3a08a4444850f144d0c26223876916721e5c44b80651c0a124c184800f098a13ec28987ac88030e146cc84010e961d14375877f13961db43d344a99702331217fc991129219bc40e895705fe36645c6828b14d21ab44db881f19f62d6c1e58cd312ca1d3c1b48751173e28640938515003601946ab8d5506861c042548ae5138512a6200804f093e249411d84a9128e26c464283a08953127c4cd84a91b8e132c2e985930b5208ec3738401009e1dfc5cb879b01d223dc51e8d6f105e147c28e8c56903f111c52f8a7d17612076356835b171a0a2c50c82c3079a01ac52f47ef876e03dc55b47e98e9e11745cf476d8e021a1a01ec03d02f119be4a480071321096624d82590081199e0c0817d149d16d639c873107c9145e1be876c89c31e1c229838507ea0fdc3f4844586721da43d38a370f062cba12ac25512cd05ae2238e1c800f001c22241658bc237ca003c76302ca) (ReplayFast.packedGroup 6 0x16dc2d989870dfe246a00ac49f09ae00546f480c30b5a16dc4c386391235030e3af8776802f280471b4015893e180c096801508fe123c4c385970a5609ac30385e11ae6222a00ac7130186097437e400d802e003400a8478821f09e434f875f04de164400886930e161c243808657093e196415182a1054a09d4023899113e20ee449280510f5a067c08741d5928a0ec20cfc78500221d7c34f819f0a5616542f0866f0a6a1b3c4b286c10116075406c8bf50a9d1b3e6568a088d831bac2078e1b16e907562f0898b03aa259435fcd990aff336c6cb45358bc2165429585b909ae266c36b86fd0a6a03640ea8d990efe1e4447b88f1108222046cb854d12ca11fc52b41d58f0a110c386841917de2594347893303aa340466a45358bc2153c5d9888111a623c439187910ef6142a0cfc4d7002226c45308ae1153214e437e8e1304962312087c2790d3e1d7c137859100221a4c4c883b9124a1eb432c89f10e121c0432b82a305420a941388275008e152c245857f033e26c45708c19021e140c4998965137617a42088110833f138c3ad899b093e19642a2852b0b2a1784337819f0a6a17842ca84e31336127c35f457f89c624943ad899b093e19642c98a610bc219bc2bf86bf8a3e02fc36b878e817f14ac39188d111a622244f089fb176615343c880bf00561ace3df80288cdf1784295875b0262183c303888d1126222c444871d109227ec45187910c5e1cd4651457f924a29842f0852b0b5e164c4cd819f0a6b1f8c28788610ef61b6c3c888f111022de460d854c833f26c4455852b0bc234d4446888b11121c744fd819f0f350ee64c887ad04de164432c827913e204b43ad869f0ebe004434987090cae127c15382a1054a16641dc89d10c0e14a439989b115c22a6436b85350ff2275c4fd8a131b8e03644fe8a3312c914d60ae815b03d603644998dc7125e36a21dcc26f0b22196413c89f10b3226442bf83b9025a266c34f875f00221a4c38082a705460a84152827104ea011c449888b111e21043e78d8b13f621dc0ae815b03de1f8c3f38d8113622b8454c86d71b2e1c8c4b2862b04ba14d43cd457f84de164432c827913e204b43ad899b0d3e1d7c00886930e02195c24f82a705460a941388275008e1eb42cc8d830fee23444758c9502ba056c0f787e31b0226c457086d70e4618ac313857f1126212469f8b628c7304b40788597187d16463538590828f051c045459193861eac4c6456193721d944e2455d937a03a4643455b84f21a9c1ed8c1d17421b8c6378afb06921c1439045318eb2362225cc253011512b6563829a88b70c9c1f141478ac212e458a875d08b634940a38d5d1279116e1bf841d173a09fc3c3816905ba23640ec4147897215840a3898d0432116c2d6842f135e1adc0838a990c9e136a22dc4b916b226bc0838a0a843314e45ac855a828f15840a387510aba0eb20a3c4b90dc61dfc2e9879111ee1f3c47589f70d4e2c543ae82d1123625fc480856105d618e4496840b03d6051c2d6842f0b8a086422d8d411c4e18f431f8a2d0d3a14c41c08383095a2a5222dc96b1236330c06c81071c5a136c4c48381122a164424f8c268433102c37186a70efe1e4447888b318de23dc407875d06fa33143a98e3501b205a431e821919fa069c331845b046e13bc4f7414785a2246c496840b03d61b8c353877f0ba61e4447888b318de23dc40789010a8a18140a384e3198a38d406c863f19fa068c3318237060118e62a284290c71051e4b582d11236330c371877f0ba61e44479887711ee203c3e788eb13ee1a9c4bf8901125a181420581eb09c613f42d68e2701b2041c71681a3197626240c086f9094a051a2b0c25d0492096c10f84b91382107469289c107fe1582301c2d1123515864c6877f19fa38d225cc42318222be43d58561147612e412d887a897328ec2a283b10c7212e22b0c4231822180c7228c630c9512e608d85610971192e26a84db0c0118c6209849c8c3f183c39746159bd225922e8c5e51925169e2d3808a8aaf155c3ba86b10022126c67b865117861b3c4cc44af802212ba2e5c6b10d5607222e0c5e10f2116ae20c808a89930a441e640b78fbe134a01ec4c914e6131c05b803c89331d443a4853d0a7e0fd45f788ef05c2126400640b58f221df405a45858bc2278445889fb01be341405a45818b2a15322bec01911f515ce31f8481005914d6204808a84ab09544e245318ea6374c32b4515869e2bfa0eec24703b913861c7871b124913461c784a99bba2492248c36d09a20b3c3c089c707c6071c0c142e3809a25ca16bc78907160b8a00fc9f51abe0bfc00f835105ad111e28f81ed0c6111161448ba8885f124408d856683b7172c0ed861c880316a472a43cb8d821afa1e4c50f1ae10b5e4fa836b172a237c0e587e30f86208c3dd8da105ad0f1e03683c687871c243d34377902e1f0a189c64f07161d4a184cd6d075d0c0e0e5885480531dec3be8872803f007c01482b085ff0ddc1e140a98e421c7c054883085730e1c4f5425993460962141c3850ed211247058ac284b310442ee83031ab621ca0a4c149151602445cd41f7891e14dc40a85670ba6036470741df8d5a16aa0eec64f1219074e5c684a3124507465318d98839300443288c3711861b245864145984633a465e41438b3600844b0412184f2)) (q (ReplayFast.packedGroup 6 0x247220ec745076603642d18c2d0eee35f424f85e10dc62ecc45e8c2702a90e9e0668301049e0e9c4c687ab13890e9e12d83df074e245c08d83a8874f096c3a78146849f022c6eb40cd8116375c066838307be093c4c6811b04ba0ea2127c0cd07061eac3b889c4819b0f7c2cd8249020603341c180d90bc21b8c5d987f9114a0e9c3d58917043e093c6f98c2d126a26e419f83db12950e9e2cd83b3104a24b458a833f0eba26242d18bba86030534124808b023e10a4466869b0b9d092612484230f5623f216fc4830ae5092604583df0c06261c08d88930492096c52c889484930f7c301808b130e046c1d841478d6e2c9a08dc3ff0852290a045c08b084610746cc877f07fe09243ae8269131a200447888b30236087c6df8e3482370f7c0a3808b083a3664211811b198a25ac1b9882507fe1dfc124875d04d2263440088eb13ea16b4301856b14ea36544838d17175e262464c8bfb05bd046e2d6808b0846046c0838895040e0e9c1ef8429125a17a430181eb083a36641ff82490eba1ddc0a3869f0d7a24f406c877f1202151471a855f131a1b8c4008cfd0c7e23dc4788237101e22cc0d381a30cc613bc180408b8116051c1ef408b90f624ac51d808b076124ae47189050ad121ee124887b0f5624da2afc55f139921ee083811b04920e044c7424990f6096c124892b08463852491c37f083a0ea243dc9231256108c51d83b1023621ea495cb1507bd248e1ef8381162a245e21183a8922b1d2420e827f03b217aa482c893120a0eba483c5ad188a1d443a485eb02d22f52482c25b0bd5156e2ad83c091fb23341d583b10706096c43d48ef903e2252476c9291319209649c860288332094339408b8492356201ac0350115094e129808a85d7106404542198432022a0a4c2eb0291126624c808a84ab0bac12a402f805e022a3d7c7af011500ce019808a86c70bac1b148e799be022a46cca7f011509fe13f808a83b3076404542fb85f6022a1aac35501150026175800891af2694045455f8abe022a466cc11011522fe49d808a917736bc04548a385d63822450cb5901150b9e17582e68e7f1cfc04542df85be022a449ca9b011522361758b4291170bac717488593aa022a433cbcf0115066e0cd808a90c30bac473485b9922022a429cc710115213e1758c24909334ac04545198a32022a386c70d011520ee5aa808a904b361404547d18fa2022a40fcbef0115207659b808a902f2b6404547f3974e022a3f4cc3b01151ef61758cfe8f5b2d74045477594ae022a3b8c9e701151db61758c408ed3235c04547359552022a397cabf01150fae1f5808a8e5b2fac04545018a02022a38ecab501151bf65da808a8df70bac5db46f997c6022a37bcb9d01151bd654f808a8d9f2acc04540818102022a03fc07f01150c16182808a85f30be404542fd85fa022a1abc35701150b86170808a8cdf0bac37e4307860e022a32ac6f50115020e041808a85bb0b74045435b86b6022a133c2eb04cd098e175826285cb0bac1724317862e022a18ac31501150216042808a8a0f1bdc04543118622022a18cc31901150c2e185808a883b1074045425184a2022a121c24301150926124808a84b7096c045425f84be022a127c24f01150d7e1af808a884f109c04544218842022a214c4290115108e211808a845f32bc6d8422180ae31ca0e7c43d0961050613c8341045e08843dd8869039e323c0a08689025a12820e7c22104f20d0411787bb065a073c1e0812b15f60d2c4c141cf865a214c434873906e61a2425088a1039e10e216fc65505bd0cae078830f8bc2383a16dc0e50f79018616d808a806b0c3c46f8b950866049c4d38aa90402141c030803502e90bbe195832d11bd0a7e35d886683e30c3c04540a5853e264a050c1f10142029415942ed88121dfc1b98279163a2114423884f13f61f2c1f1879905de0bb415642ff86d60bfc111839a8c7305dc063817885ff0dac1cd89e304660bfa01fc74d1b4e00fa317cc4b011516f60898b891ada159a12cc9fb04b10bfe17f87f28b230e04601433b9bb60cea2b0c34d140913a63738b7287731b5c375867704bb097404540b784c21a64593401d83d62ca440688a902be069c0d1862f0c6a026400e84e90b7a02da190c41316350ba639383210e3d094e35d82531b750a965c689b714ba12945df813f0a6604e45a6806305d223ba150c12d1b022cea00ac5910c7209ac1508de9054a005433789b301d624d4353842503fe2712153cd9909b23372152c66f002a26cc135863904f21ac434f8af90eee164400a82a7054a168c4dc85e107710a863378591002a0a9c15082a504f209bc37c89fd0d4e20fc59489b30d9e158237cc66f0b22005407889b28d9f04b42cb815a8cdf09ac13c8e348c7300544c9459184f209ac3588015124e1a9c29ac42b1389135e35389c2883310646488b9d1922289418c8035112d0ee60968597199e32fa135c0151395092e3758af71621067e1308cc0821f14e44e640c39316022a05fc24b0115011e70989bb0ea214ec29c85031a5100562c8810f0f5609e434f875f04de004434987090e02195c24f82a705460a941388275008e0ecc4bf87651932262400a8c1709c61e3c36b8b59033e180c09680c30b2616b42d989870bc219bc61f80bf1b02147c3f1419f8ebe37a461287770b5a) (ReplayFast.packedGroup 6 0x73a12cc1b11396252c35286a7138a00bc1d980190d3e072425289b913660f7c0a98967014a00bc37f81cf86f6249a0d8c9cb036226cc2d681ce84ab1ba45a541cf836226cc4e58019039e35744a541cf82a6259c4e581b11366397c0e780a5124e0064017836b053a09544e2806f093e096413c800f0a6e205470985d301b2278c41b89dd0a6223c439e425982a6259c052802f06d60ecc0278a7112222b844dc821f0dae16640968b610735073e1bd89c5039e252c12ac15312ce029472841cf939615f40d8c9cb03620f7a0e2c427063906c60ca89271396054c4b380a506f62714371832f1ca21d544a5821f1b7a0d6c58a41a591d623dc4fa884105fd06564e580cf82a6259c1ef80a51b1902e62498b7c8163123c49f81010a76345204dc5a50d6a15ea017c9931396006472f802f12ea252c003892702a6259c05281511aba36344d940898d4202e2039c36d0efe092a02ec9fb047100be4e58993011225d402e83df02a6259c052892707ba39444e289750032022418e829d1b1a26cc230802f1a4a106c6c7843d039e0f5403987490f5206c41f9402f81120c740a98967014a0f7472889c51b1a26cc0178e3711ee21042568bfd1b2d00be0a9896707ba02946c689b31ca2271436b86eb005e349404d85d314a1026e0a9896707ba02946c689b31ca227145c58e0f11ee036442081ff1b2d017600c805d0dc614d202ec31d132601741ef802f016226cc2f0809b1a4902c621381fb021a16c40b9813702761cbc0ca89710102297a04dc3df003226cc29a877f02a6259c05286a7046a2ac467e80b10f921524616833c80bb1bac0a98967014a264c00c829d07be026c3cd8e370f26178469287791366106c0e7810d0b62017204dc01902a623c4459842b0b6e09546794089939602242f483de81130ea44e586db0dd21bac0a9896712ea033c1ff899f1226264c2d58d2506da1dfc5c588eb11ee09644268841101e100c119822302fe271c1f281a3034a0c940e2809b0876022442b43a9939625d406783ff083a27140a9896700321e6c47b884104b2264c1d48e0f0a1216ac6924259939625d406783ff083a271400c815312ce03a412c441d82a610744b340cf9396054c4b38411019e271420ec6a7046a1b8c10989b307be17a43cd88f11166292471a4213882217bc07b87c8819f272c06789cb02a6259c4d980f70bde10444c983df0426383c6c6868f1a4a249c5d189b88427054c4b380190751033e0a989670032065c14e899307be11840678d2504260ea61ee82598856249a109c5e902a6259c5c588f710820db42088e0f17fa0e6a0ffc21f135d075e20889d704b1054e4e58153124e075c16841539cbe264c0ff89cb011600640a989c5180e23c444088b30d6e116c6a889b282a707fc4e581531296022c11885e9180e34b447889ff1166116c3578e35136507fe4e5808b02a6252c1a68019133e244c18e842503fe271411886a70dce107406c81191bfa26cc1c0859b0752084c106858502ca33cc4698c2f096510764e5815312960c7421281ff138a022c7228725054e0eac5c38cdd12ea0e04133801b006e14345e4831b07b61a9c1a68913083a1dfc6738b1b1996303439588450a3e147463d87e08a1b0654286836308d9075e045815315f2197418e84251c8a160c0fd810b123207fc698821104ce00dc01881b7032a075c0b7465d8116006460388f1116614d4045815312961abc537445b8116054c4a58a1b137224a461686af13890c7622d893285df0bbc390831d063e237a067c385087a37fc56183d507e6033c58b465b870227aa2dec48f0b5e044c55285bc8c5f16bc69e45d58cca198c11e8229145d173e29c89148b970984714425386b6094a2bdc6ad00da077c09c8a9484730e7411c89ab1ab62e94439455793f622c466c86ef1ac5007e11a836b13ea190c13888df04160c9400f452784ea0f22264c78111f112be30585d4882b105442884d288c330f435586b10a4e172c2ab84ae88b724b43d58934867b107455188f1110223ac44485e10c8218fc23a87370e561ce419e854d0cb6197424089b9083a2a8c47a88a911e621dc4758889109a17843bf84610a3e01241a48687065a116a024c50f1a6a15ec0e1804888c32d9c6a382e906a2143a058c6e3100222d454440ab8e3a0e14720405d8d621eac57c8e371b320e146c78ac316120a4409d8137040205e438e805d0156301c44840ab83f62c24058805d0156364c0ca878d08c213222b9c0bf0c5d157e1c18107107507360e68610895b0e8c43f822d005e25f2101c0f10bde10442aa8a1f040510762028409011637a21d3c0e90e510c0625682c2849f1664124c0e91901046e1b6804f109a22b436289c681ff022c44b40cd87b60cfa045c11b1326022c08d89b3023603344ba842301fe046c12483df06fa1fcc4428771043e03644e285e10b361b8c6f98c2d049e27fc696894a849f17842cd8b77197e32d4353894081ff03fc493811b81fe03343d5896b0492022c1ef8603130e32dc08d8aad1872366412d878708a6032408f40ff829a180c12484230f56233407f40cd819a180c066824908461eac46680ff124d0336066830104b6248c6cc824f04920334180811507be2ab41d383df049e166c12480cd0602096c0a687ab122e157c20e89b88abf0364295877f0dc6))) (q (q (ReplayFast.packedGroup 6 0x114c00a45f78f3a00522f8c75f0029178e3c280148b9f1e0c00a45a98ece00522cbc787002915762ce8a30880f0f6c4c14251880e0942150c75b0541133e11a870e805b1cdc01641a587ae0692248c4cf09210bae38c8714831f022c1754045808a063a113c40f044d0b6e07b82da815f1b6c05743a788220e9a08dc781023511d623a864887b30f642ae458d880a280a2b0c5971b9500862cb80208ab30db4565450d87b21632051c5e3014513ee3c0850c895f1654257446f88de1f52274c6a709d113ce3538560883302fc20c43098ea20c2202dc02300b511463a28d7c865f103c19742e78b3632e210dc21b05cd109e0458d48883b1e2c4fc437987ba0de2090c3d7024107661c581d8816f004405b43c784ae0f1a0e9c38503a50f0e0458c608647193420e42e586fe173a155c41713910a0e045885a82731ad409c428197060052104c323041109ae3b78bf084c7022c213420f927226420fcc391125d02c601f80b0834b013c0d241a7864e1b0a02ec9d700b905fe2f5875282db17c427941498346069c03a817e819731dc1d840a381d607ac0d3409184f21dfc2028d97106e20f44ee89f513ee1f2c47888df172a0ab415880a3195e024438b8792812321ac02786850d161cdc32384a10ae2294c3df4009802a0a7431d86150d4a123c008875f15c2244400484df0a721e143a982110bee0c7404885691a2a174c451892509c2097c0748e0f13023662048c2110a8a231406540098d4a244457080150ebe0044247869f053a2674048820d0d261c2433788a309f600242d484cb137605b43d0845080131a94570899d002a1a7c008875f1222024410686930e1219bc27d88a30cb227c41078211040e0a7431d8009069a185410f86d7091e052406c80931b321e1c18985590996014c0fc8b3f0f6107e6207899b074620f44ee87cb105a23c415582f11aee20141358323050105264ce840f0a8a0a7433389bb0e92298449284e100e626446cc84431a220a0c474865c81231a94570899d1222087c00a875f0c7618542a2869f053a098c018803b0cce1d440a480910f62138447f899114c208045144149891e16a426586371375024614e80150c761854352875f15c2244410f899d04c600ec33387490ea20724004848f0a8a01cc6cc809114c2043402386c10d9a1ed414189728123087c0398d99136e103c00a86a50ebe1a7c492899108860f0c337814909f607e404887a70d221bec4b98d1111d2157418e40918c3a076c04882e507f90f0e3af83c303b62af2333c99d091e34542b484e10ba6228c3608a9300e628344b945f7945617dc2b4465d863a15744b9463b802a1a7c35289111a4600443af80b715c209742f58b81198224bc549866e8be715b40368a5d1b7616d653e81f5027916c627f866e8843108418e45a7804a21ba2c1c04f0efe0db4633457b802a1eac4e1437981d21422166c61512e637744f142a393b638dc2138614807b26dc0ef84a50d6a1ab4166806d14ba2df46d2803d0af637546aa420b8462190c165837918de082c15182f08afb159468b89048aa32dec18e453586e616d41f38435104d109e29a8427132114d616689910846236466083aa837f06fc18e44d7809e1dfc1b6881286671d6c1b9881282c7264435389c3002202dc66084d7002a1d7c34f84b30b7a1dc46cc89b1069a1bac3bf85ef0f3223ac47b882f0a6a093456d8675091619bc0b184df0666154229ac9c30b7a26c42598d99002202dc66087710ebe243c4cd82cd112e0eb405e8be10272087c4b989b705ee0bc43ad83730a5601d416782cb1919135e20589911b3212cc26b40ff8826236453388cd01fd143636f86c68967298c20b8a671289005e00b887e895b16cc61e44618f1e305a15bc2b70989116e610831c88a316a434f863b0be617e42a586a713862444570820d0d921a4a213c42311990e96228831c8197084451580cb074a2c6220ec6550f5d100e19a86d4877f10246cc43bb8cea0eb423f80d9183d0ea61c28dd086f717dc18e4375881e0eea1b2c2930d250cf624985a6864b0a2c5c68a4c85ff120424187b884a30f8c6d882c90ccd089e4eb822684731d3c0188bd0816b0d5412881f0803f08d40e788cb01ca178435386e3009e341427380b513be22bc45c8821003d073e371883d13ba27944788a890e62170208cc1190639072629b859d1c2502361be83bf0ede02320d8c93d032b25240aac7ab0029054e2f0879a811b1c44046402f805e3662052c83711d608e2017c583063900560a98967005e272c00c801507ae252c05288fa821b174c2f4856b019f043418e40a582a6259c017801507b2249c4e580190a6a397c2f089cb02a6259c052802f002a0f6449383d71296264c1b586e302aa1e6c2db806d11ee23c442088b3019e11ac1ad837502f1033e0368dbb15060d9200ac9cb039226cc06789cb002a06540e789c505fe36f40e489b302a6259c017836b13260f7c636835a832b07244d980150362272c00c86a1138a065449385b71af5033e067892685ff272c0e789c502a6259c052802f06d6087c1cd89dd11e207244d986e304b31e6c2f083de839f07244d989cb032a33b449341c9939619b400ac15312ce02940d8869f13960064017836b0766252c35380150d4a27140e484a513720964488821f073620dc4fa8b95025a) (ReplayFast.packedGroup 6 0x4c4ad823507be178469688790dc6034c48d85b70d4e013c4bf89010b822ac447888f308fe120445988771cae131c54486d90a36127c25287370e4e0ba44c483510a1e16542bb414b8c6605e40b9800f097a12ec09b813b1a26225422c828c8283018c084817881df256c480896b161e0dac56b84ce81a7004c4ad809f127a37ac1ef409f8026256c35e83df0032027c4b58331123605446c683ff0f4a213c1c2859701de114c6fb881f131209ac5f680390fd2225204fc0191692004c4ad836b013e263437183df0bc2013c4bf890112360544078859b0286383c5d98aeb1312211445e87f9114a32f40698141077a238413781270ed5050607885e10dc6166c5d988a5197a234c3fc8845107208ac1b58aeb1c1e013c18687e7063e0cb417783290e46197c1a0851d0d66331a069c6a10c7e09f44e78e5a813f0f7c198891b01a6027c35c801312b605446c683ff081e10443d280ef1312168c560814102961d3c1c6838b08ba22520a5c59707f60fdc19b84a708ae00e41aa8e588283062c0c688a1141503be48d80190026256c2b6814312d60e142cb845317b5034e00c84b90026256c375884f043e2d2448d815101a5027e009895b0d62320c5a4891b02a2027c10f84b9109e034e58989dd11e2096204fc01108ba1ac435c84410e2613fc04f84a50b46077c0a588950d9214fc60b86170b0d027e23f801312b61ac45a4891b01e2004422e898914da00844b5828b1ca62f0c0698a4c8027022c3018141029e0ffc00986ab002207842cd86eb02a623c4440809f04ae0eec1c18381016e225204fc1e10c06053c04f83ff01161bac0a988f5115232f42cd85e111e2220406f88f7105e13643bf8013028225fc480893d0eda30b44c4852b14961534077847f0e26087c54e82f109de212a0f0c013028212b2009c14f013e2634045841f111a23d445488f11166220447b882f09b21dfc37383ff0c0625fc48083df0b36178465e80df00261db43538231037a31bc60686f10f6e34da009c14f013e2634045841f111a23d44548603028213641ef8cbd0bc2166c34e88f1110223dc41788eb11121dfc00986e707fe0b444bf8901127a2a3461689890a56292c2a680ef090205944b5837d198a145c1458325024e034c34a849f096a15e4161860b0686087c62b41658a560ccc32182a0813f050412285b319e5004e0a783ff0282180c009816519e6027c2d94013829e03641ff814105a21514009800b023e13643bf8c2d19e6262452585b2829f050404582d10436053c61c820f04c230b40f042618076099c44a80c70a2d083e10d814f1872050430182610115053e10d81410c06022c107814f131a09861268c3d02ca0c4c2d9414f8436083c10f8141029e2a3449881650b66091630183130115083e301820f12d6086c0a08245151a24c40b28c2d0b660cfc4c442458436022c122898d1116053e49e814f0282022c3588603041e24f434e83df0d4e1b9c4bf89010b361614189881b02ca22643298e3e829f0504252814e848b050435584410e2613fc12284ab1879091600886ab0d62022c32886c90cdd086e1d8872502821ac410f8245127a29641d5874f07022254130898d0d3a30b4461814f9932180c107808b0eda1b9c4b58141029e1814279888f0e020c720a7c96b11a2222430241418c06022c1ef814f028224f449883130cda059608a810311290506045876d053a053c30183df0b360b444bf89010dd61784189816513122f1410d896b041e050465f80df01b20cec153421b8e4a0a5461c416581161db40a780190c060f7c2cd821b0e4a30e449480d9043e05944c6421b86261bac4bf890112d6083c62d814104350c4e209809e828309e4352887d110e220c4fa888913ee208443b82ad02821c8210dc20f12d633bc4c685e10b3625fc48080df067625dc1bf85970436119c06c811516f222542948312867709e435281a105da23dc21b84351042101a0a7c01907be022c1ff814f0b46343c49e86eb02a623c44598c4d11d9053e4c4852b178a0ffc30183df0b36022c48086eb0bc2054c04f88eb11e223cc47a84d911122204454877f1962037c2a680ef08620cec257860b029e2bba218c9890a561bac0a988f1110232c406c85e10b3615343bf88f5115223ac4448bc50902177c272898d029e181c3438ccb19c624f434084308d0f1a9433f893d08632b54218896a86771ee457982cf0e061fb214ac37d0ec60cea10dc37f052a062c10d83fa8cdb0ec4122c3ab07060912302c4a5123e127c2528ca713110c7635386b10f9627946298af0832f065c302411f832e047a043c197010d064e0cb8192836f06dc18e41bb83760c720dcc1b9063910a6214831c83e707cc18e408181020c720d9c1b30639020e041831c8213042418e4117822e0c7208ac115063906a60d4831c836b06d418e41fd83fa0c720fdc1fb0639106e20d831c884b109418e40fd81fa0c72082c1050639040e081831c8217042c18e4085810a0c722ffc5ff063906360c6831c835b06b418e41af835e0c720c4c189063906ae0d5831c8317062c18e40158f4e0052333c7090029186630c801488ab115400a445788ae0052226c44d0029112e225801488b3116400a46178c2e005230dc61b0029197638580148887110c00a46498f3e0052224c449002918ee3d1801488a7)) (q (ReplayFast.packedGroup 6 0x36fc33184e30a3a108410f847f0e4e0d0c035800f0a6e34cc2b3837b03661da40f841318ef60dac371863f0d4204c44688c01023504c6371863f0d42013c4fa888913ee273c341849f00fa138c28e871f11a622c4331847f00d7131c260806b0a2501f63bd8733009e00a4269886b10b212842cc845f0c3e10e202dc00b130e035c37180bd12b638dc4bb8597014a0f7c6828ac112d60dac350833102a20cbc48d829d0c7e013c4bf85d10f221e4c2e985e907fe01f4381805b11a2234c45688b10a5234e203ec0bd12b60dac371804f014a002c4c3897f10e6046c4fa88ad0a5201f45b7856511c2041421988ee823720dc4578d0308de198a02dc6e30f261e442e88d051c6e1a84197863f0e3e147c314862b02361fdc4578dbf0cc60e6402d815e82371a84390863f009e27d44fb82ef1b8a0d4c13d883310460b4c43840d780321b8c05e895b127a313c45988f1046a029400589871c6e25dc2cb80d7070a114c3bb84b1079a0f7c1ff83d50f36394404483fd0ba617a45b580d9035a18840a540d78dc602f44ad8c4f115e27d432c890112d60d9c22783030241034e21082dd03b206341fd40bd814a02f449e80191a1d02f600c808b0016261c05380bd131a1abc45988f1013e0f7a05ec00b04d2261a053c00b1c6a261a052c00b0b5a261a04fc1a1180e046415340918b2e114c00a401f83b60052009c00b130e16b424786b70026007c5538a9904ca15ac2b385c30a06065a00fc00b130e1adc3a08d5080271adc0058987091e16b420080130982003c40a81c90bf2099460b864d0ce9004e005898708021adc24785ad0a42305c3268a9904ca18dc2b5400b802602443a0800b131a1adc2d987768027002c4c68c090026256c04f800b131a02443a0801f0d1e1784009895b001626340488741014a22044788b8b12ee15b4327874f0e8e034c04f893d014e246c7328143084225ac37a8453052e3672053c0a51102229c43e89f713ea16542f0800b131a024431e809f127a034c352801312b6013c480814d06ba25ac13c8121139e1a240988575014d0296005898d01221d04009895b12c204e2048c09f127a034c352800b131a004c4ad80910eda202c4b5835d123639941ef409181ae25dc005898d028e1adc069809f127a004c4ad87a503c216e40cd8aab161e2aac4b582790efe256c1b686a5009e25fc48080a50b1e27d442689f707a22cc421b820f112a02f4048823304462d140c1811a841f27d41e88437009e2cc44fb884d04f21dfc1b68207042219cc36b879311ee21046cb89d3073a08cc16d8b45023711cc1f3811b05a9066e00c8013013e24f40cd8b0f12d607842dc80d712ee1dfc4ad87a5001626340a380d3009e25fc48080a50bc627d4426875307be0f4409085290a7a150423d85e1086e2b544c482070afe383c16d8645025e08cc29a419b81ae25dc3bf801312b61e941b6800b131a1adc04f819b043e19cc36b879311ee21041ae891b16d6304a0cdc0d70026256c3d2819b12ed078606b801312b61e944bb800b131a1adc04f893d01a61a94450820f0ce602f410f809103371d8c005898d013e004c4ad819b003e365a0cdc9dd11e22a8c1ef409192b60db44bf890112d62c3c04840d78016263435b80d3013e24f4009895b033603dc10d838d0bde006420e88a103c219c43c482e108fe1d4c29480d70aa60ff443e843313ea0f44567421b801626340a386b701a6027c10788950f16260416e80bf043a00642e683fd1b66114c14c419b801626340a386b70842066c107878b031a26041fd82dd1129066e210800b131a1adc1c6818b0336078400c841c83c3228459e8c1681a7002c4c6801312b6004406983ff109e1e9420881e1071a0e2c10d41e180221aac35881e1041e1e2c0c683fb05ba086e44a814784be051a107c8a108320cf444a41e1802210740c588a1033611820b9c18b033503be0778752829f14ac2c040d380162634009895b187a034c2d98d8d19da246a09cc42b123503be2a183f681a7002c4c6801312b61ac404f801f88562daa005c00b01a629bc48d400b80160f7c04f893d0026256c3718153116a2922005c09f127a004c4ad800b1492002c06983df013e24f43538013115e22e445989f51082208447880ef0ec60ffc37185c1029e3422005c00b01a6246c2db83ff07be027c49e801312b608d4358884f0f4a1784696859713fe007c55887330a9a16544c484a50272184c025c1d91129007e009895b01a6246c3d28597192e0f7c427869d0d620ffc04f893d08fe05cc029801f12d60e1437a84531782012a00fc481090608d42f08d2d115221e40e786e30d4e013c4bf890107ae232c00f85470a9223ac47b88f111e627d441088b310ee0bbc1f682b515121b6413783510c7a26a4024898880170ffc1ef80d3013e24f4009895b046a1a9c2f086e3039e1e940058a49115e22e445989f5104223c407787910ec6053e3bc84530961002e04f893d0026256c11a83df0bc234b44ff80d31236018c2db800b0d621a740a7873302e611fc246854d0b2a262425282810c2630d42518c1682e7027c49e801312b608d4371814f0e622a2445988d50ef61ccc34e83df0bc234b443c80d3123616dc353804f1202395c263851b093e129438f872705d2262438383510b2a15dc467860f0f8d053e34e809f127a) (ReplayFast.packedGroup 6 0x10240d0877f06e60a044758cfd115a27dc11482de84fb0dcc657827c83a300bc00c81ad0c2a07440aa86a3053a138419741d1835a00bc00c8615047637b445c884102aa022630a82e3009a12a45ba402f835a1b9c00c808902aa07441098949046236fc45988f1180e276c0174089842606b404482c90c2902260e88019042606b435086e70c2a08ec6f688b9116620bc47888d505320ecc0aa82e313360d342078089015e341427485a705ed0a6630a81951bf231a20e8c1ad0d421b9c109801905320554003863f12e6266c487875905a2185460388eb11e227dc45989630cc6087c114847f0c5e26c416f8ad503a10b4614c82c99bda22cc6cd42c3819e0fba14cc1fb02aa0a6430a82a1884a2b4214cc6e7047637b420788b3011223c406c829707de26c214bc40f02a5055e0938156852b0bd40ce83e6851b0b7c62141498f7e038c0a440fd821203f444b41c38386183c577428b8106225a140c79b199a23c43988b6884f7114c13d411b9a0a18d4273811b1ac909ee0c683f68427059c00c4021936e18544b98021136108261f183e5059208240be837682d704ec0b58297070e0f3a087c4170b2e30a202bc2350d4e1b8c10940138dde103c11d86a7069a035c0878a231056015c02a82f709e201e43ed886306de12140094275988e086a134c08b04c62492132cca90f31066e210819b017200e2107c37f041d098664f82ae835f06bc01c424593f609143cd414b894612940a5420f8852083a12cc59701a5083e107819b007109164fd88b11aca1e4427384810efa1dfc20a4043856a0ab413a8042844b1cc4298421d88a6242210dc44308360fd210cc421036e0fdc282808313021802108c421031a0624300803900c21cb20c1c3e70b76060a0d7c597103e018405c83f3071a06bc0d581a911c635640f841458b36051203fc081037e06dc0c6818b0c021cb403f82dd0c95012e0c4804a81a70e2c06941bb831a01ac0dd8095060a0fca010c0f1004232fa107c37f017107fe2ff8085037d055e029815683df062c0db41e19c42062401c41c7823233720dac1fd007106b62bd898c8337165c22b81848173165c22a80b8830b10840c483f6810f0c541888037010d04a61fc81ef00ae04a43e08271044a0ac20a8c435195e35fc4f9414b8be2199c2e784030d2d01fe03f850309f22d5c18c403384be141c019414788460d7c224846c817301841fa409b8172026a0a1cbff071a04e60c583f682631114028411b89ca11ba087c9dd11662fca06bc23b178d03164f1850905c502f61be8bb8815b019c053c44d089600e2052c29d009901f62f887470bc6173c006865080ef27d41a0896d1662101a037c5e30b9e152a035c0810375012e0dd82fd07e500660058990802708d45768d9e8017029c052800b130e012c4c6801300d600643a48e1280d7004c052800b130e01ac2b585670a72305c05685fe80d7012c4c6800b091e261a00cc04b131a002c4c38019091e004c03b804b131a029400589870ad6159c2e98d6700d50066025898d0026002c4c389af11ee210403780bd12b601f45b5801900ee012c4c6800b130e087c1cd8369133214dc6e0407d80de012c4c6801300ee02f44ad80a50016261c35c8abb12d6370c1b5807d11ee21040ff839a80fb002c4c3804b131a193435c80c5002601dc03e879a818b1b5c37584b90ce501be198804b131a0d7449e86a5017a256c4b580c50096263432684df0016261c4508aa6802701bc025898d014a002c4c3801306f6043a037c00b130e0994025898d00de19342fd40c58eda202a037c00b130e012c4c68c17092a01bc056c04b00262632037c00b130e0994025898d014a033c08281170bfe2254699864f001e2d7c03740778096263405e895b0016261c20887a5109e02b40828117112a207403b40ad817a256c42787a508220ffc025898d014a002c4c380ad013a031460b84950bfe15aa062c3230f1207642f58978813b0dec53a407d8ba626fa03bc38b01a61e245a0406b8a761eb410c405b88a6024419c83f4809702f44ad80a50016261c350863f0dc6035c19886bd1582054448d896b065e0f7c02d88f711e223cc42088b310ee14346df8663043e11fc02584e30a3a01ac393800f068614dc699856706f606cc0da8c170fa21b3418c404b8dc618fc05e895b0d42016c47888b30cc611fc6df822b014a002c4c380d7158225ac1b583311236054447b88411a061434475804f12fe24042428a2f10c60dc401483ff0f4a22b402585290bfe158a02dc0d70d7a002c05283df158225ac198891b02a21b8c31f86a1017a256c027897f120238dc682805b0e661dec0988705023627d444489f700ee01f4344827b013a36fc331823f08dd02762698943100e0dac45c89e51082143468189df0252031447081c7030901de4bf800b014a02f44ad80d70d7a0cc40a8891b158225ac1ef86e31c6e341402d81310e0a25dc1b586a1065e0a7431f84e30bca147412a83ff0822012c23f8663117222dc459884109ea23546818727013a01dc1a987dd1069012e2cb80d70d7a002c4c380a507be1a8405e895b06620544197806b001e14dc699856706f6041408b804a8237016c3bd800b130e035c35e86e3017a256c71b8977014a0f7c6828ac112d60dac350833102a20cbc48d863f106e22bc468811b0a1a)))) (q (q (q (ReplayFast.packedGroup 6 0x6ba03cc155129224944d8805983f60b0a021c545000200640e282130c2a05544a489250ee60d6c0fd87350866110c05386490bee01b46cc8081017610142918043009a25a40bd8a20808702040fd81c500d606dc30080fd0b862044367403186be07f403f402f8d5a36ea014c5f10946199c34940038c36064a000c02f069a06b435386e7046200041098003082617a46038321170a2d9469688eb11ee23c440d88d30a3e14744ff884d105e22cc27982f105ee33ac54486d90cd631bc19380750e621cdc38388c9118e233c43187d7104621c442c848505b2060462183e50b7e016430682b5055e0ed421d40039b9e084c0d6802f053a000c0008019005200c421281190e4a31a42a2834d0d4e08c414e8155124a0f6c03c8ce10a3a03044db875b038e027c15383bf11d623dc3bf8c0d13ea208402140d78e92178c2e7854b175e17fc2b440c18296347c5c98617011317fc2a5404398f6010a03cc34d0d4e1b9c11888db11a6208445889fb0aae2cd436c866b1a0a17942374029800600642128213035a00bc1a686a70dce08c400085f102aa266c48789b10bc2155c69688d313fe3384279851d00f224942cd80df005225cc2248cfb0522305439240298bc2155c40d823107b62a5c65088c900521c1c2e088b5194901e6017800300320a74018403788da00541b181db07a606e2018c42503f6042c1d58cdd07620e041338031006e05bc0df81b70b8e2caa01ec6ad07de01441ac8130805f000c0008019042606b40d886e7005e00f40aa899b121e0b8c0268925082617a460381eb11d623dc47888f513ea21343e7880f110222cc45486ad011226c403c805f136a18d42f38d4d082e18246cc8d1f0efe036c4db875b025a176430780c1086a142c32084fb0e321752060c37304120f12044c1eb0bd203ac2cd849d158a286c6c385550a52146c4db860908fe129456e8157098901e64d889250b2616644db8e0d1a3e077c30b8e490ace31142448196807b00bc0018019036200040aa82e3007a26c40898088807b084c60388f1110200640038003000217c42a280c11b321ab401e806d0b2e110c20b837f07ee01e42b6852b15fa076c5bc801501b2197436540c18426301c47a88a911e222044758889109a0dcc3bf85e9035a243c4cd800300021514356803d00f21d6c29589b50bda13241e4843504a100be0018019036200042f88213035a10940aa86ad005e249406081b1084a05540a1805f1362166c35682e3121e266c32e86670c7603ec06b41438e9624c460a83aa8183326c06040fb82aa1094087837f02861ef40f082170859035e6cc83bf0efe068447588f11112035c4db81651495035e0d8842503be030660a8ac8805f006400181b102aa0a82009c1f30369000e00c81550026000c14e8615005e138430a8003002600bc3d882130bd206b4377890f081a08ec0008057069a1a9c60389b10f9223ac47b88f11b9a322c07980e1105e22cc28e89b70baa327417b860b0e621cdc0ce85be805f084c2f481ad0dde103435380d68027000c0d686150032084c0178155053a266c487892509c237ac009402f8032055400c81fb00060a7430a80010be2084c0d6840f005e36642cb8443083611b41b18e510f620e1413d821d174637c4048c61d10c20242017c615081e06b4377890f133600640fd814d000608ec000821307c21dfc017834d0d4e156415185fd19ce2a745b387b111d61cdc3208643004a21bc15280fb0bae182c06085be805f1dfc20786ef121e07ec11d804f0a8a17840e78c310f320dd407280f911d623dc4788973109a2224417888111660a9410588ab0a56053c50b849105fe21a46a240038032065400c81550c2a000c01781ad0426013417184a90bd20dac490402f8032055420681ad0476000400c821305c60dac01789b1180e23dc42083a101b20222002c6430009022603686ad14c20fbc6d28a7d0261000e00c80030329009e0aa8018800700640aa81ad0c2a08ec109899b009a1bbc207802701122494254883d13ba20b44f288f113b61e4c3768dab1a0a20e40014027803207ec01382c31361009e00c81fb081e06b4377823b042617840138d990886106c236879b068629f447b8189105e311c1f9402784261784171836b081e06b4377890f133608ec02780010efe30c43cc80d901ca03e447588f1110236e439b86410c8601b435680790a9a1f140bc82ff10da29742388d6e80071cc42698669105211bc001802705ee0bd41a382d8805f10340d6823b0002006410985450fde26dc52e806d0d5a00ba03cc06d0b26006410985450b2a26dc017c4a512aa17ca000c1d1005e006410981ad02a20a7411886a302aa266c48789250ee61abc0be834d117222cc212882f104223c446a81a11a0a13cc28a87271b321c0c28e85970886043c1bf84d310e60fdc16383d50fbe0bcc03c8001152e26144b9417d9206301a0a8c63f0dce1a840d481551336243c4928c07082623ac478815113ee22044598d991b7e198c20b8229051a017c4d8415183d61a84373863f1336243c1718c070bd21dfc1b988eb11ee23cc67e89f7101e21dc114823d139e036c28a81510f7628840be87e2835306c421281551336243c49282e300be26c42cd85e1050236642cb844306fe0fdc0c4818b14fa032c0d4846c85031d6435086e70c7e) (ReplayFast.packedGroup 6 0x16603083f280af01cc6cc4031929210944988030807b252402c8924805f29bc031802e8063305452c80ca805f01a43164005823217fc24b892a800300640008005011600bc4b988e70ec211241be83cf018e0a0c3f9402f8426021c01881ad0002001404580570032108c02f89b100f200f41ed83b303d617a435386e3029a036403d85991c5a1fe43fd88b113f600bc4538237023501ee4d889b71c1a16747244079800a000404581ad0426006404380570062017c4d883db03d617a435386e3121e266c211807b1b32165c17280790886043c1bf881704fe0eb444982e10da6087c0c887531b7e2d3c696854b0b5222cc1a488a909c626dc478859909ce341a03cc5970116243c4cd842301b22e041038079103d01ee1ed8373015621d203cc4330886029c6cc8097011d017e1ed81eb0bd21a9c371808b121e266c075859b067e05142c289b70ff2229446985a902b2057c50785e7024e182403d8d990b2e110c08780150e020ce43908add055214a469689ff188500c602b80870032000400284230116084c0d6805f0be201e44d8803118d2112467d8293052230541d882830f2e07f40a34079803200040028423023200f61d88a3b050500c62118545007a36641e18030807b0e3c35386e30bc200f44528cbd108a022c2cd890f1336108c3bf83730b8223c444088b301be06f463787bf195e2a1c53c872b123a3224544405f8116243c4cd829d0846024c02f8c690ec233ec1ea810f1b321dfc0548079136102a635386e3071e17842cd85c1007a23c445e88b3196631bc4b182df043e2c0448e405f8846022c1ed80a91362017c08c8d990dee165c40b818b050502a613c83db0c7e1a9c371808b1336108c1c785450bc200f442288bd103630745d080a901663664018c031041d02ce1ed86e30efe0dcc05585c0815309e41ed87590682022c4cd8c150786081c6cc8d21132d024e045899b08460e3c21984430892029c23284631b3225cc04b808101520f6c02fc08b136204641b9877f0d4e1b8c487899b0eb2024c21a80ab0f2234142e9892b0afa11fc2c9805e815709e43ac88eb11ee23c447989f5104222cc43b855a81530dcc3bf86a70dc617842e0803d11d623c4422884d116606f453c8a87123a1cac06c87d107d206da049c08b0c7e2c7442288b113f6198c2e0879108fe26c42e981191255023e1b9877f08160f6c13c8b1d108a211c40489fb0f9605b460e89ec80bf0dcc1ed863f04f2198c45788b913ea22b43e7882118f60f041a08c1d025204b43f24057810e006400080050846022c10981ad0362017c1ad8519136203642f0859b0ee62ecc4528cbd012607ac2ef807b1b32165c221837f102e032402b818f011e08140c9407b8bc2166c5d988a51a9a102c3bf887519562f9c2b088f70906203c65d80a30c221f6403d40938116178406c890f133606c41c78427182a3664103877f0f22331c48e88f1090614ac29788b3136e09046df81de810f0004134800480f30464473403d916233ac12240058c2a001400c8213035a00f4208807907ba394203cc4110bd21b8c3cd88f7108214340aa82e280e306ac1f9403d800200640e28005042606b401e83dd02aa37ac2ac89b11b32027c2cb825908d60d7c1ab803502e2010e08b8896807b000400c81c5000a084c0d6803d1b32110c12c805703e607f401c819b00c20e340aa83f3112e25240d580b4807b1b8c0e2877f080a0db471b88eb11ee23cc47a89f5109a160c42088771152010c02b81e503e607f4397803902aa01344a482e3121e0c6c1b6804f059a377463d80dd01da0e6c10f822b1ad2147c01e869f0d4213aa02bc46d02aa0d6c4a44043838a10cc22480a7144202040fe817b036e055406c82cc807b02a40d38182805f27ec4588df4800b00bc00c80bb0c2a006401e8155035a1a9c3718235042617a4208879b11e222cc332873118de34bc5248ceb0f9203840798b2511a6394402b80010032243c3d887c5015621946cc84850a3a338c1748004807b000400c81ad038a05540fd8773007a36642cb844304b211b407e8034807b08d42ac877f080a024c3d88cfd01b21124236835f0e5e18b409d806302dd00d60e2835f0e5e0d5c0c48171051606da017c0430032185405d807900320654000801906b600bc6cc8597088616ac40f873502aa2314100805103ea26c405c80610ea20e341f9850103260814043402f8032000410981ad02aa26c401e802e800b1b8c1ca80e10dc60e5436c866501e60012017c9b105c60db41ad84110bd21b8c3cd88f1116623dc40788eb13ea013c0368a61005e079423480c1000e0d6c2088dbf043e0aec13784a7006a07c41cb8070805f01b4171890f0efe0d6c2f486e30f3623c445988f7101e23ac4fb89f507de05dc06c8819024e090c367802f04de18fc3448685078a273c24f82eb086e2d9c41881ed016503063568130807b0064000835b035a1a84017803d0486206203cc01900f202ee0aa892480f303dc20882130bd2000400c80791b32110c2d5815512921dcc39a879b03ca014447b8061101e0fcc0bd8dac80f3084c0d68001003206c4371841102a623c4459888111d6160c4fb80f7012608ac11f821f06da1dfc2f4835b1b761a7c3728155005e243c31f802d0cc1010e00c804300f1027e0e2844308da110c0e281f303fa)) (q (ReplayFast.packedGroup 6 0x24940108e6512e600344d8892512920f5c6c68c5d082200e46cc4085838a023c02f82170c02021418b8319036e0fc416e803481230714047805f0172180405f823b010a07bc26a405f838a1e2c0c68219015606da01cc011033e066c602819501a60a3c5ff4029801a26c42f08011053a1ab4014824101ae00e401881311b32017c36b847f0efe102c49287990b3603ac4788881183d00a600689b10c2a013c2f88029012212a4028823500e21bac47588f111e622244408877013502e60da860081371ab414e800d13621784008809b00da26dc2958595029e2de423f80d902de049c303849f08e21944262885d0e02146c46080df0e3d024630a800d136225cc05c809108221a3c6c689b70136249205cc029001a26c42f0899b121e103c03886c1044e363447b821f108a2494420805113c60364542806d04de14940b7409180521ab400689b10bc2071405c8051012102e60e2823706b617c430a86ad001a004449289470042383c6cc85970886083c45f81df042e10743a9889704720b12056c07f0421029e06580e081230d6c11b8735015a0b12014c5f10cba00a2038c6eb052d017e00881bd037e035c1428131016e11da01cc0d7035500be0c681bb004f07f40f9809500bd007e35a8011033e129446181a6801b009c00c8167003e00e40488071089217c4006840f009a366403380090efe0414665851b005d0246224800d191617c400883850172165c10e8ac3026e04ec0488e0a8073007c224803880cf2e7c7184039801a16bc0ea819d017e08ec183830b0bd611b40fa8161024900a614481ac803f084c0148973003e36640d088f7108201c41ba80391291007e0148071081e00e44a487b11322110c00f403980fa003200fc5970be2003400880c10b5e07540cf819d021a087c4618111094a07d40238751003d00a64c880390be2003400885af033e067401488c3017e08ec29c8479020207d201cc5f1001a00443568143046e0d6c12982c5057a14e42f1806705120a143a980a70072014426d80d501a218640f1402f8b5e067c01784ca801b009c0068071124a2644094816707660b8c116840f08920f740048b8d0022075436b834d00e636640cf83850b2e2dc400f816511b623dc3908c070e02086c3de869282cb165c1168841105e0de413a401f8b2e199c00f8abc825300345c6801103aa085c29c85e30ea62e7c11d819c801b266c006807b82ce2642006c97300e20dac2688925033a087c00680d9073e20dc41e89dd11121f2c478807b0252301c0214129881e087c4878207025208344a48009044205946158b4704aa356c2cc8a110a4d01ee10f89250a8a02fc021841107b201ea006c00d043e24942688b75106e22244fa836b0be200440cf81c9136e04b45ca826f0cae127c712824a801b087c492800d08220f640e489b6801b17c40064029847602fc11b85f10022230c23c818301f62ebc2e78667080600a2006c23b017e17ac11b8011018207540cf856902260504461837b0019095e076856711ca05045e94253826205ec5d74071804e01c2000ce3d000100ce01980008137026c000424d8646000211cc2390001091e2598000848b0cf4000424387760002004c009000109061558000847f157c00040b3816611d20e4c1c9000108f632d80008477097c00042378972000211ac253000100fe01f8000846320ec000422b8f5a0002114c25d0001085e4ce8000841f235c000420b8f5e0002104c849000108164298000817f02fc0004047808e00020fcc3b9000107de3b8800083eb384c00040b7816e00020f8ca7b0001079615c800083bf126400041dd861200020edc1dd000107661e3800083ab2b8400041d183ee00020e7c90d0001071e2fa8000837f2c8400040c3818600020deca5b000106e614f8000836b347400041af8b9600020d6ca35000106ae3d980008023004400041a9917600020d3cb1f0001067e34c8000833b2444000419b934200020cac7650001064e2b980008223044400041918f1e00020c7c90b0001060e39f800082ff303c000417d98fe00020bdc867000105e64a2800082ef20540004165816627c20afc70d0001055e54c800082a72e3c00041518eea00020a5cd270001051e5fc800082872c2c00041418caa0002098c675000104a612380008237093400041178926000208ac0b3090d044e2838000820b126c00040fb8ce20002079c673000103b633b800081c319e400040df81661aa206ec64f0001036e326800081af095c00040cb89160002060c48f000102ee35d8000817314e41d440b58b7a0002058c00114ce075203ec0b1000101c64c880b50c2a01c40b380010be2002400880b90dd60d3460388f310ee2b8448886991a4602dc390819f0bd61c043a981f900f902e6000825d122101c600084250232164400085f10232004448880b701ae067c0bf4005800204642c8855f1076225c1918c51000a01c205ac0010c2a252412b891081671964000407186f6152a030c1c503e607f439780950072018403883148157020404a40a9840226b204bc1fb0b2622ac0a089b7173e1c445df404b838a012c397408f837e06e40428083031606342a5808f112d024e12d8115075d022e211808b11ce23345c0408f8f120762021c1050085021e06986fd0f161e24042854a80f336dc5e5405f8072) (ReplayFast.packedGroup 6 0x1e443e1812d15f621ac63584a10e2e1a2a00bc59b0bc2307c5bc8cbf08fe14a44db81930b52178c11e4015845204c407980b108fe1b5c6608cc701b208c2009c0490e9e0374049847c8023002c0028011002a0ecc009890f1336249430a8d99077e01342f080f10b360f7459186d1147e16842c688370a5a14ac3fc86e10de6376413989df0fea01545fb815b03d204d2009c015002200140098949124a02e430a4013838a02ec1ad8237057a36dc1438a5f00261cd200ac4a900220014492861506563662008c0050022249430a80151cca013200ac615124a12a47314011883600142a28011087a020437c82170a9601842cb80328023002c00289250b36185407885e10836151425489730042005c4a48011042e018401486010a0a13f400a821f017e08ec5d58897108a062c1e8843307e60be4236401580160c6418b814706721cbc231859700290046005859b01e2178420d85450f16063400880d3004e017c00f821f04762eac44b884519e20322013c41b004d007e0058011031a0dac027859b01e217844cd890f08360f842a280850366007c36b8839176608cc42288a511a632f43528a8702420bbc0e587e6803f1e2c18c81a908c60bea00bc41b01760d6c11b800d010e05ec2a5878b031a005c21f8058802f002c05d829b1cb20afc0b88065112d004620d802f00c200a2002c0051361003611b80bb0226029a002c00b018200341d28425023207244b780110ad2174c2ff837b0a9624940188973000a26dc1ed8279025a005c6cc83bf0efe0dcc1e0884513f61e5200bc42502320dfc3c483af02f2110c09c40118a760772006c00d003e249430a804d0e36004400b822d00e6366421e841b0102010c16b8088808705dc0268011002e08b42078009124a266c060806701b20e8c41e89dd0f9620b443b88f10dd60d346708c2b1ab635dc43782f68023013402181c9002208b402b85d30bfe0dec2a586bf087a1e243b0805080af0134008822d00860724060806700ad004602180c1038a00442e985ff06f6085c2a580db049a1374076809102e6087c35f4067887a15a40c7874300a3002c20d826d1516085200fc00b001a12a44cd89250c2a25cc4a4800904f2007c103801706ea08b44058837107a0d141a589f50f960484158805515f5005e06e80c1038a02fc0c980ed0a720dec36b802f0ad2366406c8016803f002c13c80090182010c0e489b7025a0484422884713ae1f2c1ba80110bfe0dec10b854b01b603b410f8d97055a36641a1809e802315a43a1856911c61d343a485390bd6082c12681131bbd003614e804d0952003430a81db053a0b8c021801f0022036c2e981cf043e1b0200fc1db0086116c008c0c1038e15a429d81f0801b076c05d823702ae08240bd87410e8e1d3c6ef837b0086071a005c00d00160554006c991002202dc00f837d001a26c45c6803703ee104c0288d990efe112403387ff124a09ac3758561136d0146008801f171a10f420b8ac301361ffa01bc42518721c940818178806716ac21e83850dea09b40c281e103161cbc03f8033024500464c8807b0022059c4c8800d1362178430a840f003e0134116819f053a243c5c680ab0ada14ac2ca8449012a019c028801b00e21bac1a688f711e21cec417888105e22a040568109006e3662056c2cb059e02cc26b40ab803e26dc05582a4802301ec0cf80110162264400f8b8d0892019a03dc0ad00f502c608b823b026102b630a80c3015a1d2405840c3924a007c026800d1cca26c2058c925003e013400689b1016202e662e8d988163007c5c680110752074c10b81910a9502b6008801f0c2a00340cf8947009a0a7427089b10bc202b4492859b13222e343a9852916f2221c420887f1b3202c41ff841b018a16aa058c43d00222e343a9819f001a37c40778c05032a21840ef40ad973e0e1408b8d9901f61b5c2c640ab827e049204dc0c70e49005630d8014806f11245c683850b2e106c10e83f510c200da04acb8d002219741b24091871208ac0764081870a10f420d8550803f264400f816680d7109408580b08097062c0bc8a62805316ac014846d012a02041f5806a80930e0c0818230807309c411182ac80530d7c04a804a803f264401480390122252400689b10bc225cc4cd890f0022067c05b8cc1069a1bac00f89b70a5616543ad809b08261b7431888eb11ee23c447988f5124a2134444882f110221dc454824702c62de44da8d9904862d9439083730efe087c28e83cb052a0c9c024409b801a26c401480390122007c4db80b71982109404d8d99077e1dfc5038a4a803f067c008819b180a007c08d86670b6204c204dc5f1001a00442cb8443043603bc19a8194812308a413482630be200344d88011033e02dc061813119821b5c10b847f075a178c65680d9112e047c66382591c2d023e1e1815e807300a44a4800d136217844b9861507ae00e411686c0807300a401c894912e618541eb836b001a26c42f0809101ee1a3c2c78e0f136e1de46cc84430b56207c0cd403583f607142cb844304b203f401a808f015a0862048c14d07ae00344d885e11336243c0cf80911b321dfc202857f1716383c119822311e203943e2888110ca026c4db852b0666053c05984cd0229026e2b6819504de0692048c1fb04b203f404840399292185400689b10bc2))) (q (q (ReplayFast.packedGroup 6 0x185c10b4017801600444d880f70822266c48785e90ada053413c89d3034a20dc4fa812107a2072c07b84111c721e542ee87cd0ef613b443988630fe204cc08a4013800a000400889b10c2a03dc208829d017608d42f982e3043e0dac6d183a08023002c2d2814d037202d429b89490c2a2c0c00880150ede04fc5cf80a88023002c20880090392036429b899b121e17a42b689730f6209e40d2836b13a61e5441b85a9044900361ff80fe8007169403685b503b100060018001000a00340088925136225244db8a1b110223c4066897306fa301c0fb40118016003400180010eae00144db800b124a25240088973011616640f580091336243c60386eb069a23cc47a8877115217646a6860f0a210046005812d04f20f6c2cc801300223662009c00b04f20f6c0f58009133617a420b85970886004c36e88eb11ee23d44fa89f70f9e22a450a8623078205746a6870509ed004e11f827f103e225a008c87506e63462006c00b000600043ab8005053a02ec06b8241001a24944d889b705c6366450d852b06e6102c3bf887d115a158431e86d701e5003606b81db001a1d043a3874f02d20eb2001c001000a000c4928615136e07ac38d8599049225cc3b080e90bd20e9c70787f91b322b345b64003800a000414e89250c2a0b8c4db81eb049d0006002800300220004009892500160df40fb84130ede0ecc0f5890f13360b8c4d8859b01d6112467d826b07aa05e40878cc51b32047c00d87eb143a342c45e88a511d61a942ef82730059004e1be80bb01ae01e2000c0c10a6e05dc0e4859d085e041c00080bd0b8a065c1c88503035e05f2008c0030022004c49289731292002c00289b101d6166c13c83db0eb207ac4cd890f0ada005c20987eb17ce211445e87f9114a0d0461180e702b2079c6a681cd113a226c44f886b0f7e01141fc84a10c8e0cb434640178016266c3528017040a366200bc00b01d6166c2f4840b143a342c3f588f50e6e22f400e87030d09004e00880030ada001405d8241124a26c46cc877f081603ac2cd81eb0bd228746558a4117ce1fac47b847f114a203c0a882e7014632ec272807518fa0452008c003000a030429b817703921674217810700022e04660817902fa140c0cb85c50b521d4a006c0d7039d000e0028003001a185420884e1124a36344d8400d814a0032001c00d076600140e480d90022185427082e31b92002c00281c9001a00443b7861509c216740bb81d11b320e1421e85ab17ae165c02d83f70192000a008c00b039205dc06080bb002204740a5806502fe140c28982b680231124135400d801600142f484a9001a18542088953121e266c4928973136207ac68682cd06d6166c10185a117321ccc297852d107e27744ae884500462034478812b014605b40d181150132217c431880304fa061a006c005001a002c2ce81c90a6e16a42c4849f01b212a42f48615009e10440e88cf5121e24944b98949108a22f440d836b04f2002458e812104ee2e8409587e6801b072406c859d02ee030425480050bd202ec0a985a9023a031c2ae85c9032e00340da84130dba185410f8cd6800b05540b3800500d6002c00281fb121e18540278011081e004c2a285e1002e00540268097136e08b429586a5069a1bac0388dcd11d623dc47888f311ea147428f8889105e220443b88a905ee0bc45bc87210386009419387e0802f004c2f08973002e08b43d886c0802f25cc00985e11336243c0fd8949017601b403888eb11ee27d442080170042106c6cc801f0b2a002c03888f10efe14ac1998647081e292c44085e1029e00ac47a88a911d622240278a810386009c3df834f068e1f0a00fc94900da02ec4db8a5d003d008600581fb002617844b98949017601b403888eb13ea23dc42080171336243c5718301068629f40e080211b3200a4013c595001601c4478877f0a560ccc323840f149622042f0814f005623cc43b86eb1502009c39085150f7e1c143e14029936e297409e402780161dfc03888f310ee23c444088f7105e23ac44486eb0bc2103c027852b029e292c19983930056191433f867d05ee2eb44378722802f103c360801713c50086005830114fa11341b08597031205c41f981f1094e0b0200fc63903e217ca009c00b081e053453089b10182033c0e4803d1a2a04346bc800f001208b43a8834d0dd63734405879b0a3625cc47b84c30892208402982608023002c30a804f1336243c002814d046a00440098949136225cc3d882790bc20dac35280351b3210143bf8b8b160e0c3c02e81a5086a10dc07280f9103622942958595014223742ef84af15e5005e06c821f02de167c16040158ede04fc5df85a500d214cc719401380160714002823503f61d84224846d06ae05ac397401183f6071406085af019e00fc0fa88e51af207fc04e87510a76377c1158256800b00140088425121e00dc492803118d2178400980171b320dfc00a401780161a941a6875907b609e43bf81a105da23ac47b8437104201da00ac4250886165c02583f68027002c3ac892507b609e4114808f0092004c6cc877f06e6005400b8b51075e225c08b8083008207e425b84bf0b8211444758843136d005e005808f1b321a941b9877f0eb20f6c13c85e11336243c06c8c15028a081c00b887d110e22044fa89f7104223c45988c7b0782) (ReplayFast.packedGroup 4 0x1dfc29585e91496287446e80f501c623ac47888f50c8e1f143df884d110222a4432814f022a139431a81ed033208ba004c6150822004400489b1076e03dc443884113a625cc1db888111e2104414e85e915ce2e2c3f78d99045a0052004c615002210442f480c10b5e002400987610892005c1168c07069a35ac47b851b1042130c0298063055e2e7c64f40178ec216bc00b81130282085c03780470a72079440c4017807e03040768245017e2e7c51c8896802b002c22487610b2e16ac25840138c2a0044004899b121e05344b987b100160dac13c84110bd2075c0098845117a229409083d1039604bc2b7857104ee1a24398879511ee21043fe84470fc5004e00585e903ae211440d88a502420f444da81cb025e004c1a488550f862d142bf4013801609e401c8c6b0fa60aca008c94900fa08d44d883b71102366a001c0010026000c04689728007000400980050016243c4cd80111362098c00680030362091c6cc83730efe17a450e88eb11ee23c447988f5109a09cc407888110ee1a94375834d19961454057851d04a210dc65785110a5a06042ed86250c4e09942a7802b0291004e0028001002226c42f485a50c2a03dc0098949002e25cc00a8ba30ede04fc1008d99135a1d3c3a88b9f0b16045c0318175007603b436b8395045a)) (q (ReplayFast.packedGroup 1 0x344d88d990efe004400387610cf605e452a8cc48023002c000800500061d5c00789b70012091c6cc800d016a26c445582631336243c4b9800b06e6) (ReplayFast.packedGroup 0 0x32059c0aa800b0006003c3ab8001000a26dc00480b5048e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h56 h58 h60 h62 h63 h92 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R u1 Z5 1),(R u1 Z5 1)⟩,Z801,Z1505,(R Z2376 u126 126)⟩,⟨⟨Z287,Z3710,Z287,Z287⟩,Z943,Z1729,Z2606⟩,⟨⟨Z470,(R Z3909 u32 32),Z470,Z470⟩,Z1107,(R u101 Z1938 101),Z2806⟩,⟨⟨Z609,(R Z4066 u32 32),Z609,Z609⟩,(R u121 Z1270 121),Z2203,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3515,(R u1 Z38 1),(R u1 Z38 1)⟩,Z865,Z1534,Z2435⟩,⟨⟨(R u7 Z339 7),Z3756,(R u7 Z339 7),(R u7 Z339 7)⟩,Z974,(R Z1787 u36 36),(R u56 Z2648 56)⟩,⟨⟨Z489,Z3953,Z489,Z489⟩,(R u7 Z1139 7),(R u100 Z2048 100),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z671,(R Z4102 u63 63),Z671,Z671⟩,(R Z1313 u58 58),Z2253,(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z87,Z3570,Z87,Z87⟩,Z885,Z1582,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z392 1),Z3793,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1020 u92 92),(R u100 Z1865 100),(R u37 Z2714 37)⟩,⟨⟨Z531,Z3991,Z531,Z531⟩,Z1177,(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨Z705,Z4153,Z705,Z705⟩,Z1365,(R u101 Z2304 101),Z3323⟩⟩,⟨⟨⟨Z181,Z3633,Z181,Z181⟩,Z910,(R u128 Z1636 128),Z2560⟩,⟨⟨Z446,Z3841,Z446,Z446⟩,Z1058,(R u101 (R Z1904 u69 69) 101),(R u62 Z2762 62)⟩,⟨⟨Z573,Z4027,Z573,Z573⟩,Z1225,Z2156,(R u121 Z3028 121)⟩,⟨(R u71 Z751 71),Z1447,(R u62 Z2341 62),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z823 1),(R u62 Z1509 62),Z2382⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3716,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z950,(R u100 Z1749 100),Z2618⟩,⟨⟨Z477,Z3922,Z477,Z477⟩,Z1117,Z1957,Z2843⟩,⟨⟨Z628,(R Z4071 u32 32),Z628,Z628⟩,(R u121 Z1277 121),Z2218,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,Z1543,Z2446⟩,⟨⟨(R u7 Z344 7),Z3762,(R u7 Z344 7),(R u7 Z344 7)⟩,Z982,(R u100 Z1845 100),(R (R Z2671 u36 36) u60 60)⟩,⟨⟨Z496,Z3961,Z496,Z496⟩,(R u7 Z1146 7),Z2064,(R u57 Z2919 57)⟩,⟨⟨Z679,(R Z4130 u63 63),Z679,Z679⟩,(R (R Z1336 u92 92) u122 122),(R u100 Z2260 100),(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3579,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z895,Z1586,Z2511⟩,⟨⟨(R u65 Z418 65),Z3821,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1025,(R u100 Z1869 100),(R u101 Z2729 101)⟩,⟨⟨Z541,(R Z3996 u60 60),Z541,Z541⟩,(R u56 Z1189 56),Z2132,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z720 7),(R Z4161 u63 63),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1381,(R u101 Z2313 101),Z3333⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3644,(R u100 Z185 100),(R u100 Z185 100)⟩,Z914,(R u128 Z1648 128),(R Z2566 u58 58)⟩,⟨⟨Z452,Z3868,Z452,Z452⟩,(R Z1075 u69 69),(R u37 Z1909 37),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨Z579,Z4034,Z579,Z579⟩,Z1235,(R Z2168 u122 122),(R u121 Z3038 121)⟩,⟨Z765,Z1473,(R u62 Z2345 62),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z845 65),(R u62 Z1519 62),(R Z2408 u63 63)⟩,⟨⟨(R u71 Z330 71),Z3722,(R u71 Z330 71),(R u71 Z330 71)⟩,Z958,(R u100 Z1753 100),Z2639⟩,⟨⟨Z481,(R Z3934 u60 60),Z481,Z481⟩,Z1124,(R u37 (R u7 Z1974 7) 37),(R Z2856 u120 120)⟩,⟨⟨Z644,(R (R Z4076 u32 32) u60 60),Z644,Z644⟩,Z1293,Z2222,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,Z877,(R Z1552 u126 126),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z366 71),Z3776,(R u71 Z366 71),(R u71 Z366 71)⟩,Z994,(R u100 Z1850 100),(R u100 Z2681 100)⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,(R u71 Z1163 71),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨Z685,(R Z4137 u60 60),Z685,Z685⟩,(R (R Z1340 u92 92) u122 122),Z2265,(R u128 (R (R Z3311 u120 120) u126 126) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3604,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z902,Z1591,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z427 65),Z3826,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1038,(R u37 Z1885 37),(R u101 Z2742 101)⟩,⟨⟨Z549,Z4004,Z549,Z549⟩,(R u56 Z1201 56),(R Z2141 u58 58),(R u121 Z2944 121)⟩,⟨(R u71 Z733 71),(R Z1391 u92 92),Z2325,Z3341⟩⟩,⟨⟨⟨Z247,Z3663,Z247,Z247⟩,Z919,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122)⟩,⟨⟨Z456,Z3876,Z456,Z456⟩,Z1098,(R u37 Z1914 37),Z2772⟩,⟨⟨Z594,Z4043,Z594,Z594⟩,(R u57 Z1245 57),Z2179,(R u128 Z3083 128)⟩,⟨(R Z779 u32 32),Z1493,(R u62 Z2349 62),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3508,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z853 65),Z1528,Z2424⟩,⟨⟨(R u7 Z335 7),Z3750,(R u7 Z335 7),(R u7 Z335 7)⟩,Z968,Z1757,Z2644⟩,⟨⟨Z485,Z3942,Z485,Z485⟩,Z1128,(R u101 (R u71 Z2000 71) 101),(R u56 Z2865 56)⟩,⟨⟨Z653,Z4090,Z653,Z653⟩,Z1305,Z2230,(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,Z881,(R (R Z1577 u32 32) u63 63),(R u128 Z2481 128)⟩,⟨⟨(R u71 Z370 71),Z3783,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1003,(R u100 Z1858 100),Z2688⟩,⟨⟨Z523,Z3981,Z523,Z523⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z701,(R Z4146 u63 63),Z701,Z701⟩,Z1352,Z2276,Z3318⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3612,(R Z163 u36 36),(R Z163 u36 36)⟩,Z906,Z1597,Z2541⟩,⟨⟨Z440,Z3830,Z440,Z440⟩,(R Z1049 u5 5),(R u101 Z1892 101),(R u56 Z2754 56)⟩,⟨⟨Z569,(R Z4016 u63 63),Z569,Z569⟩,Z1213,Z2147,(R u57 Z3014 57)⟩,⟨(R u71 Z745 71),Z1397,Z2333,Z3372⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3701,(R Z269 u5 5),(R Z269 u5 5)⟩,Z926,(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122)⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,Z1103,(R u101 Z1933 101),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R Z598 u92 92),Z4055,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1253 57),Z2192,Z3105⟩,⟨Z795,Z1497,Z2366,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R u1 Z6 1),(R u1 Z6 1)⟩,Z802,Z1506,(R Z2378 u126 126)⟩,⟨⟨Z290,Z3712,Z290,Z290⟩,Z945,Z1732,Z2615⟩,⟨⟨Z472,(R Z3910 u32 32),Z472,Z472⟩,Z1109,(R u101 Z1939 101),(R u56 Z2807 56)⟩,⟨⟨(R Z621 u5 5),(R Z4068 u32 32),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1271 121),Z2205,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,Z866,Z1537,Z2439⟩,⟨⟨(R u7 Z340 7),Z3758,(R u7 Z340 7),(R u7 Z340 7)⟩,Z977,(R Z1788 u36 36),Z2651⟩,⟨⟨Z490,Z3955,Z490,Z490⟩,(R u7 Z1141 7),(R u100 Z2050 100),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z675,Z4116,Z675,Z675⟩,(R Z1314 u58 58),(R u100 Z2257 100),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3572,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z891,Z1583,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z402 1),Z3801,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1021 u92 92),(R u100 Z1866 100),(R u37 Z2716 37)⟩,⟨⟨Z535,Z3992,Z535,Z535⟩,Z1182,Z2112,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z710 7),(R Z4155 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1366,(R u101 Z2307 101),Z3325⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3635,(R u100 Z182 100),(R u100 Z182 100)⟩,Z911,(R u128 Z1641 128),(R Z2562 u58 58)⟩,⟨⟨Z447,Z3854,Z447,Z447⟩,Z1067,Z1905,(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨Z574,Z4028,Z574,Z574⟩,(R Z1231 u120 120),(R Z2164 u122 122),(R u121 Z3029 121)⟩,⟨Z754,Z1469,Z2342,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,Z833,(R u62 Z1510 62),Z2383⟩,⟨⟨(R u71 Z320 71),Z3718,(R u71 Z320 71),(R u71 Z320 71)⟩,Z952,(R u100 Z1750 100),Z2619⟩,⟨⟨Z478,Z3923,Z478,Z478⟩,Z1120,(R u37 (R u7 Z1962 7) 37),Z2850⟩,⟨⟨Z631,(R Z4072 u32 32),Z631,Z631⟩,(R u121 Z1279 121),Z2219,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,(R u1 Z44 1),(R u1 Z44 1)⟩,Z873,(R Z1549 u126 126),Z2450⟩,⟨⟨(R u71 Z361 71),Z3763,(R u71 Z361 71),(R u71 Z361 71)⟩,Z991,(R u100 Z1846 100),Z2675⟩,⟨⟨Z499,Z3964,Z499,Z499⟩,(R u7 Z1148 7),(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨Z680,(R Z4131 u63 63),Z680,Z680⟩,(R (R Z1337 u92 92) u122 122),Z2261,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3582,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z897,Z1588,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z421 65),Z3823,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1028,(R u100 Z1870 100),(R u101 Z2732 101)⟩,⟨⟨Z545,(R Z3998 u63 63),Z545,Z545⟩,Z1194,Z2135,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z722 7),(R (R Z4166 u60 60) u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1388 u92 92),(R u101 Z2317 101),Z3335⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3645,(R u100 Z186 100),(R u100 Z186 100)⟩,Z915,(R u128 Z1652 128),(R Z2567 u58 58)⟩,⟨⟨Z453,Z3873,Z453,Z453⟩,Z1076,(R u37 Z1910 37),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨Z581,(R Z4035 u32 32),Z581,Z581⟩,(R u57 Z1239 57),(R Z2169 u122 122),(R u121 Z3039 121)⟩,⟨Z771,Z1487,(R u62 Z2346 62),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3477,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z847 65),(R u62 Z1520 62),Z2409⟩,⟨⟨(R u71 Z331 71),Z3724,(R u71 Z331 71),(R u71 Z331 71)⟩,Z961,(R u100 Z1754 100),Z2641⟩,⟨⟨Z482,(R Z3937 u63 63),Z482,Z482⟩,Z1125,(R u101 (R u71 Z1988 71) 101),(R Z2857 u120 120)⟩,⟨⟨(R Z647 u69 69),(R (R Z4078 u32 32) u63 63),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1299,Z2223,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,Z878,Z1553,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z367 71),Z3778,(R u71 Z367 71),(R u71 Z367 71)⟩,Z995,(R u100 Z1852 100),Z2682⟩,⟨⟨Z515,(R Z3977 u60 60),Z515,Z515⟩,(R u71 Z1165 71),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨Z696,(R Z4139 u63 63),Z696,Z696⟩,Z1341,(R u100 Z2266 100),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨⟨Z141,Z3608,Z141,Z141⟩,Z903,Z1592,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z428 65),Z3827,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1044 u5 5),(R u37 (R Z1888 u5 5) 37),(R u101 Z2745 101)⟩,⟨⟨Z552,Z4010,Z552,Z552⟩,(R Z1203 u32 32),(R Z2142 u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z736 71),(R Z1392 u92 92),Z2329,Z3351⟩⟩,⟨⟨⟨Z261,Z3665,Z261,Z261⟩,Z921,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122)⟩,⟨⟨Z457,Z3877,Z457,Z457⟩,Z1099,(R u37 Z1915 37),(R u62 Z2773 62)⟩,⟨⟨(R Z595 u92 92),(R Z4047 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1248 57),Z2181,(R u128 Z3084 128)⟩,⟨Z787,Z1494,Z2356,Z3427⟩⟩⟩,⟨⟨⟨⟨Z35,Z3509,Z35,Z35⟩,(R u65 Z856 65),Z1529,Z2427⟩,⟨⟨(R u7 Z336 7),Z3752,(R u7 Z336 7),(R u7 Z336 7)⟩,Z969,Z1758,Z2645⟩,⟨⟨Z486,(R Z3945 u32 32),Z486,Z486⟩,Z1129,Z2011,(R u56 Z2869 56)⟩,⟨⟨Z656,(R Z4097 u60 60),Z656,Z656⟩,(R Z1310 u58 58),Z2236,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,Z882,(R (R Z1578 u32 32) u63 63),Z2483⟩,⟨⟨Z386,Z3784,Z386,Z386⟩,(R Z1017 u92 92),(R u100 Z1860 100),(R u100 Z2689 100)⟩,⟨⟨Z525,Z3982,Z525,Z525⟩,(R u71 Z1172 71),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨Z702,Z4147,Z702,Z702⟩,Z1362,(R u37 Z2285 37),Z3319⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3613,(R Z164 u36 36),(R Z164 u36 36)⟩,Z907,Z1598,Z2544⟩,⟨⟨Z441,Z3832,Z441,Z441⟩,Z1051,(R u101 Z1898 101),(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨Z570,(R Z4019 u32 32),Z570,Z570⟩,Z1219,Z2148,(R u57 Z3015 57)⟩,⟨(R u71 Z746 71),Z1402,(R u62 Z2335 62),Z3375⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3703,(R Z270 u5 5),(R Z270 u5 5)⟩,Z932,(R u101 (R u65 Z1703 65) 101),Z2594⟩,⟨⟨Z462,Z3898,Z462,Z462⟩,Z1104,(R u101 Z1934 101),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨Z599,(R Z4062 u60 60),Z599,Z599⟩,(R u57 Z1254 57),Z2193,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z796,Z1498,Z2368,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z804,(R u62 Z1507 62),(R Z2379 u126 126)⟩,⟨⟨Z293,Z3713,Z293,Z293⟩,Z947,(R Z1734 u36 36),Z2616⟩,⟨⟨Z473,Z3914,Z473,Z473⟩,Z1112,(R u101 Z1940 101),(R u56 Z2813 56)⟩,⟨⟨(R Z623 u5 5),(R Z4069 u32 32),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u121 Z1274 121),Z2214,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,Z868,Z1538,Z2440⟩,⟨⟨(R u7 Z342 7),Z3759,(R u7 Z342 7),(R u7 Z342 7)⟩,Z979,(R u100 Z1799 100),(R u56 Z2654 56)⟩,⟨⟨Z492,(R Z3957 u60 60),Z492,Z492⟩,(R u7 Z1143 7),(R u100 Z2055 100),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z677,(R Z4126 u60 60),Z677,Z677⟩,Z1322,(R u100 Z2258 100),Z3251⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3574,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z892,Z1584,(R u57 Z2499 57)⟩,⟨⟨Z410,Z3806,Z410,Z410⟩,(R Z1022 u92 92),(R u100 Z1867 100),(R u37 Z2719 37)⟩,⟨⟨Z538,Z3993,Z538,Z538⟩,Z1183,Z2117,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z713 7),(R Z4157 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1367,(R u101 Z2310 101),Z3327⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3641,(R u100 Z183 100),(R u100 Z183 100)⟩,Z912,(R u128 Z1642 128),(R Z2563 u58 58)⟩,⟨⟨Z450,Z3861,Z450,Z450⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R u56 Z2765 56)⟩,⟨⟨Z576,(R Z4031 u60 60),Z576,Z576⟩,(R Z1232 u120 120),(R Z2166 u122 122),(R u121 Z3036 121)⟩,⟨Z758,Z1470,(R u62 Z2343 62),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z840 65),Z1517,Z2386⟩,⟨⟨(R u71 Z321 71),Z3719,(R u71 Z321 71),(R u71 Z321 71)⟩,Z954,(R u100 Z1751 100),Z2620⟩,⟨⟨Z479,Z3926,Z479,Z479⟩,Z1121,(R u37 (R u7 Z1971 7) 37),(R Z2853 u120 120)⟩,⟨⟨Z635,(R Z4073 u32 32),Z635,Z635⟩,(R u121 Z1280 121),Z2220,(R Z3155 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,Z875,(R Z1550 u126 126),(R Z2456 u64 64)⟩,⟨⟨(R u71 Z362 71),Z3774,(R u71 Z362 71),(R u71 Z362 71)⟩,Z992,(R u100 Z1848 100),(R u100 Z2676 100)⟩,⟨⟨Z503,(R Z3965 u32 32),Z503,Z503⟩,(R u7 Z1149 7),(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z681,Z4132,Z681,Z681⟩,(R (R Z1338 u92 92) u122 122),(R u100 Z2263 100),(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z899,Z1589,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z422 65),Z3824,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1030,(R u37 Z1876 37),(R u101 Z2736 101)⟩,⟨⟨Z546,Z3999,Z546,Z546⟩,(R u56 Z1195 56),(R Z2138 u58 58),(R u121 Z2942 121)⟩,⟨(R u7 Z723 7),(R Z1389 u92 92),(R u101 Z2320 101),Z3337⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3651,(R u100 Z187 100),(R u100 Z187 100)⟩,Z916,(R Z1653 u92 92),Z2571⟩,⟨⟨Z454,Z3874,Z454,Z454⟩,Z1080,(R u37 Z1911 37),(R u62 Z2770 62)⟩,⟨⟨Z583,Z4036,Z583,Z583⟩,(R u57 Z1242 57),Z2170,(R u121 Z3040 121)⟩,⟨Z773,Z1489,Z2347,Z3407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),(R Z1521 u32 32),Z2418⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3733,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z964,Z1755,Z2642⟩,⟨⟨Z483,(R Z3938 u63 63),Z483,Z483⟩,Z1126,(R u101 (R u71 Z1997 71) 101),(R u56 Z2862 56)⟩,⟨⟨(R Z651 u69 69),Z4086,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1300,Z2224,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,Z879,Z1564,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z368 71),Z3780,(R u71 Z368 71),(R u71 Z368 71)⟩,Z996,(R u100 Z1853 100),(R u100 Z2683 100)⟩,⟨⟨Z519,(R Z3979 u63 63),Z519,Z519⟩,(R u71 Z1167 71),Z2086,(R u57 Z2925 57)⟩,⟨⟨Z697,Z4140,Z697,Z697⟩,Z1346,(R u100 Z2267 100),(R u128 (R (R Z3316 u120 120) u126 126) 128)⟩⟩,⟨⟨⟨Z155,Z3610,Z155,Z155⟩,Z904,Z1594,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z430 65),Z3828,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1046 u5 5),(R u101 Z1890 101),Z2748⟩,⟨⟨Z558,Z4011,Z558,Z558⟩,Z1209,(R Z2143 u58 58),Z2999⟩,⟨(R u71 Z739 71),Z1393,Z2330,Z3352⟩⟩,⟨⟨⟨Z264,Z3670,Z264,Z264⟩,Z922,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122)⟩,⟨⟨Z458,Z3878,Z458,Z458⟩,Z1101,Z1931,Z2786⟩,⟨⟨(R Z596 u92 92),(R Z4049 u63 63),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1250 57),Z2188,(R u128 Z3095 128)⟩,⟨Z790,Z1495,Z2359,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3512,(R u1 Z36 1),(R u1 Z36 1)⟩,Z859,Z1531,Z2430⟩,⟨⟨(R u7 Z337 7),Z3753,(R u7 Z337 7),(R u7 Z337 7)⟩,Z970,Z1763,Z2646⟩,⟨⟨Z487,Z3951,Z487,Z487⟩,(R u7 Z1135 7),(R u56 Z2025 56),(R u56 Z2871 56)⟩,⟨⟨Z657,(R Z4098 u60 60),Z657,Z657⟩,(R Z1311 u58 58),(R u100 Z2251 100),(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,Z1580,Z2488⟩,⟨⟨Z387,Z3786,Z387,Z387⟩,(R Z1018 u92 92),(R u100 Z1863 100),(R u100 Z2693 100)⟩,⟨⟨Z526,(R Z3984 u32 32),Z526,Z526⟩,(R u71 Z1174 71),(R u121 Z2102 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z703,(R Z4150 u60 60),Z703,Z703⟩,Z1363,(R u37 Z2291 37),Z3321⟩⟩,⟨⟨⟨Z178,Z3620,Z178,Z178⟩,Z908,Z1603,Z2547⟩,⟨⟨Z443,Z3833,Z443,Z443⟩,Z1054,(R u101 Z1899 101),(R u62 Z2758 62)⟩,⟨⟨Z571,Z4025,Z571,Z571⟩,Z1220,Z2150,(R u121 Z3026 121)⟩,⟨(R u71 Z748 71),Z1408,(R u62 Z2339 62),Z3378⟩⟩,⟨⟨⟨Z284,Z3707,Z284,Z284⟩,Z935,(R u101 (R u65 Z1704 65) 101),Z2595⟩,⟨⟨Z467,Z3902,Z467,Z467⟩,Z1105,(R u101 Z1936 101),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z602,(R Z4064 u63 63),Z602,Z602⟩,(R u121 Z1265 121),Z2194,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z798,Z1499,Z2370,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3449,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1508,(R Z2381 u126 126)⟩,⟨⟨(R Z295 u69 69),Z3715,(R Z295 u69 69),(R Z295 u69 69)⟩,Z948,(R Z1735 u36 36),Z2617⟩,⟨⟨Z476,Z3920,Z476,Z476⟩,Z1115,(R u101 Z1941 101),(R Z2832 u63 63)⟩,⟨⟨(R Z625 u5 5),(R Z4070 u32 32),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1276 121),Z2217,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,Z869,Z1540,Z2444⟩,⟨⟨(R u7 Z343 7),Z3760,(R u7 Z343 7),(R u7 Z343 7)⟩,Z980,Z1817,(R u56 Z2660 56)⟩,⟨⟨Z493,(R Z3959 u63 63),Z493,Z493⟩,(R u7 Z1145 7),(R Z2061 u120 120),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z678,(R Z4127 u60 60),Z678,Z678⟩,Z1331,Z2259,Z3263⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3577,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z894,Z1585,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z415 65),Z3820,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1023,(R u100 Z1868 100),Z2722⟩,⟨⟨Z540,Z3994,Z540,Z540⟩,(R u56 Z1186 56),Z2126,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z719 7),(R Z4159 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1378,(R u101 Z2311 101),Z3328⟩⟩,⟨⟨⟨Z184,Z3642,Z184,Z184⟩,Z913,(R u128 Z1647 128),(R Z2565 u58 58)⟩,⟨⟨Z451,Z3866,Z451,Z451⟩,(R Z1074 u69 69),(R u37 Z1907 37),(R u56 Z2766 56)⟩,⟨⟨Z577,(R Z4033 u63 63),Z577,Z577⟩,(R Z1233 u120 120),(R Z2167 u122 122),(R u121 Z3037 121)⟩,⟨Z759,Z1472,Z2344,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z843 65),(R u62 Z1518 62),Z2389⟩,⟨⟨(R u71 Z327 71),Z3721,(R u71 Z327 71),(R u71 Z327 71)⟩,Z956,(R u100 Z1752 100),Z2626⟩,⟨⟨Z480,(R Z3933 u60 60),Z480,Z480⟩,Z1123,(R u37 (R u7 Z1973 7) 37),(R Z2855 u120 120)⟩,⟨⟨Z637,(R Z4074 u32 32),Z637,Z637⟩,Z1288,Z2221,(R u62 Z3168 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R u65 Z63 65),(R u65 Z63 65)⟩,Z876,(R Z1551 u126 126),(R Z2458 u64 64)⟩,⟨⟨(R u71 Z365 71),Z3775,(R u71 Z365 71),(R u71 Z365 71)⟩,Z993,(R u100 Z1849 100),Z2677⟩,⟨⟨Z509,Z3967,Z509,Z509⟩,(R u71 Z1161 71),(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨Z682,Z4133,Z682,Z682⟩,(R Z1339 u122 122),(R u100 Z2264 100),(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z901,Z1590,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z424 65),Z3825,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1032,(R u37 Z1883 37),(R u101 Z2740 101)⟩,⟨⟨Z547,(R Z4002 u32 32),Z547,Z547⟩,(R u56 Z1198 56),(R Z2140 u58 58),(R u121 Z2943 121)⟩,⟨(R u7 Z725 7),(R Z1390 u92 92),(R u101 Z2322 101),Z3339⟩⟩,⟨⟨⟨Z188,Z3661,Z188,Z188⟩,Z917,(R u37 (R u1 Z1666 1) 37),Z2583⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,Z1083,(R u37 Z1912 37),(R u62 Z2771 62)⟩,⟨⟨(R Z593 u92 92),Z4042,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1244 57),Z2177,(R u121 Z3041 121)⟩,⟨Z776,Z1490,(R u62 Z2348 62),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3501,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z851 65),Z1527,Z2420⟩,⟨⟨Z334,Z3739,Z334,Z334⟩,Z966,Z1756,Z2643⟩,⟨⟨Z484,Z3940,Z484,Z484⟩,Z1127,(R u101 (R u71 Z1999 71) 101),(R u56 Z2863 56)⟩,⟨⟨Z652,Z4087,Z652,Z652⟩,Z1302,Z2227,(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R u65 Z67 65),(R u65 Z67 65)⟩,Z880,Z1565,(R u128 Z2475 128)⟩,⟨⟨(R u71 Z369 71),Z3782,(R u71 Z369 71),(R u71 Z369 71)⟩,Z997,(R u100 Z1854 100),(R u100 Z2687 100)⟩,⟨⟨Z522,Z3980,Z522,Z522⟩,(R u71 Z1169 71),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨Z699,(R Z4144 u60 60),Z699,Z699⟩,Z1348,(R u100 Z2269 100),Z3317⟩⟩,⟨⟨⟨Z158,Z3611,Z158,Z158⟩,Z905,Z1595,Z2537⟩,⟨⟨(R u65 Z431 65),Z3829,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1047 u5 5),(R u101 Z1891 101),Z2753⟩,⟨⟨Z568,(R Z4014 u60 60),Z568,Z568⟩,Z1210,Z2145,(R u57 Z3013 57)⟩,⟨(R u71 Z742 71),Z1396,(R u62 Z2332 62),Z3353⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3677,(R Z268 u5 5),(R Z268 u5 5)⟩,Z924,(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122)⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,Z1102,(R u101 Z1932 101),Z2798⟩,⟨⟨(R Z597 u92 92),(R Z4050 u32 32),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1251 57),Z2191,(R (R Z3102 u92 92) u122 122)⟩,⟨Z794,Z1496,Z2362,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3514,(R u1 Z37 1),(R u1 Z37 1)⟩,Z864,Z1532,Z2432⟩,⟨⟨(R u7 Z338 7),Z3754,(R u7 Z338 7),(R u7 Z338 7)⟩,Z973,Z1765,Z2647⟩,⟨⟨Z488,Z3952,Z488,Z488⟩,(R u7 Z1137 7),(R u56 Z2031 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z664,(R Z4101 u63 63),Z664,Z664⟩,(R Z1312 u58 58),Z2252,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R u65 Z71 65),(R u65 Z71 65)⟩,Z884,Z1581,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z389 1),Z3791,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1019,(R u100 Z1864 100),(R u37 Z2712 37)⟩,⟨⟨Z529,Z3990,Z529,Z529⟩,(R u71 Z1175 71),(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨Z704,(R Z4152 u63 63),Z704,Z704⟩,Z1364,Z2299,Z3322⟩⟩,⟨⟨⟨Z179,Z3632,Z179,Z179⟩,Z909,Z1604,Z2557⟩,⟨⟨Z444,Z3837,Z444,Z444⟩,Z1056,(R u101 Z1901 101),Z2760⟩,⟨⟨Z572,Z4026,Z572,Z572⟩,Z1222,Z2152,(R u121 Z3027 121)⟩,⟨(R u71 Z749 71),(R (R Z1416 u32 32) u60 60),Z2340,Z3380⟩⟩,⟨⟨⟨Z285,Z3708,Z285,Z285⟩,Z940,Z1712,Z2597⟩,⟨⟨Z469,Z3908,Z469,Z469⟩,Z1106,(R u101 Z1937 101),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z605,(R Z4065 u32 32),Z605,Z605⟩,(R u121 Z1268 121),Z2195,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z800,Z1500,Z2373,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
