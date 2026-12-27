import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2461122 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136354877866086) (lf 286739) (lf 286739)) (lf 1499317) (lf 127558718357668) (lf 3490145)) (node (lf 46730922074131) (lf 565315) (lf 139104396091621) (lf 17046683655)) (node (lf 4228112407) (lf 647239) (lf 2072701) (lf 116560312827956)) (node (lf 32438613270563) (lf 1810525) (lf 3260687) (lf 15435874371))) (node (node (lf 10000343173) (lf 172627486793754) (lf 66527500755017) (lf 3506553)) (node (lf 117110136316053) (lf 8412634141899923931268) (lf 132507192090799) (lf 126454038577176)) (node (lf 88521357631641) (lf 123709085524113) (lf 17249067247) (lf 116560447045686)) (node (lf 8707709976289488486564) (lf 139103053766869) (lf 3326251) (lf 131954818023496))) (node (node (lf 9740205138888510980100) (lf 7084401006900703232156) (lf 16175145189) (lf 11543085063)) (node (lf 118209782145171) (lf 12101532530700077006856) (lf 9445818464107210014896) (lf 123155772080156)) (node (lf 11476983971) (lf 990910679573102740) (lf 141304224751857) (lf 117660227125306)) (node (lf 35737416622125) (lf 69825498701911) (lf 3440955) (lf 16644694136))) (node (node (lf 1695919) (lf 140200551833775) (lf 68727060930667) (lf 1105999)) (node (lf 102814874558611) (lf 6241787981) (lf 2039929) (lf 116559775957036)) (node (lf 99517413499013) (lf 136903762043081) (lf 3293443) (lf 125357211287616)) (node (lf 16174686353) (lf 9445746397716005191888) (lf 3490121) (lf 131955757547606)))) (node (node (node (node (lf 1597573) (lf 138554572243056) (lf 1597573) (lf 1597573)) (lf 2039991) (lf 131407277777095) (lf 3424613)) (node (lf 46731190542357) (lf 1613893) (lf 139104396091565) (lf 100065759117336)) (node (lf 12819095707) (lf 1695943) (lf 208915598770268) (lf 126455917625396)) (node (lf 102815948431523) (lf 68725718605853) (lf 3227927) (lf 16643981379))) (node (node (lf 13221666949) (lf 106115557187741) (lf 66528037642313) (lf 3375485)) (node (lf 117110136283269) (lf 98531217821735768159698950) (lf 140203773485287) (lf 139648178307096)) (node (lf 123708011454623) (lf 1744981) (lf 17114718399) (lf 126456051843126)) (node (lf 3288719403) (lf 139103322218709) (lf 3211569) (lf 14227767375))) (node (node (lf 9887797112474236461060) (lf 35738356244511) (lf 136905372803273) (lf 12214255623)) (node (lf 18143619751945) (lf 8560262142083443753096) (lf 9445818463007429755056) (lf 136349911810076)) (node (lf 55528894275619) (lf 122060287959238) (lf 141304224686273) (lf 131953878499386)) (node (lf 62126769446929) (lf 123710025195735) (lf 3375425) (lf 17047347326))) (node (node (lf 5435957257) (lf 1581121) (lf 62129722662957) (lf 14362001415)) (node (lf 10478164982626875817996) (lf 14027432133) (lf 17249018073) (lf 131952938975276)) (node (lf 15503515811) (lf 136904298930389) (lf 3449251) (lf 138551351017536)) (node (lf 20669964308) (lf 9445746397715736690848) (lf 3391829) (lf 125359358771296)))) (node (node (node (node (lf 1597603) (lf 139654889193596) (lf 1597603) (lf 1597603)) (lf 2039989) (lf 127558852591782) (lf 3408241)) (node (lf 46732801187861) (lf 125907840344261) (lf 130307497500845) (lf 13087473688)) (node (lf 35736342749209) (lf 62128917192777) (lf 17249050813) (lf 139650057355316)) (node (lf 1417261) (lf 68725987057741) (lf 3490073) (lf 17046683715))) (node (node (lf 581639) (lf 139101174472885) (lf 15638257893) (lf 3473789)) (node (lf 30238247673875) (lf 1646665) (lf 1974385) (lf 102265050841116)) (node (lf 123708011454621) (lf 186922681532436) (lf 141304359002353) (lf 139650191573046)) (node (lf 12819243183) (lf 139103053717709) (lf 3391797) (lf 15034081376))) (node (node (lf 112711552966797) (lf 69823350956087) (lf 7315742763) (lf 12885426183)) (node (lf 1261021641035644936) (lf 1925325) (lf 991287) (lf 100067101294636)) (node (lf 10773348923200854310916) (lf 122060220711062) (lf 9482770506746634698944) (lf 12885450816)) (node (lf 132503030849709) (lf 140202833862815) (lf 3506497) (lf 126458065109076))) (node (node (lf 11879587985) (lf 1441187619047604256) (lf 68726792429613) (lf 15435874311)) (node (lf 121506840682637) (lf 14832738501) (lf 2072811) (lf 100067638165556)) (node (lf 1368229) (lf 136903761928345) (lf 3383707) (lf 1695811)) (node (lf 12685058197) (lf 59930430971941) (lf 3178845) (lf 138553498501216)))) (node (node (node (lf 4630585349) (lf 2039961) (lf 62129454243941) (lf 3342711)) (node (lf 117108525670547) (lf 125908377247941) (lf 1957999) (lf 116558433779736)) (node (lf 53330676293661) (lf 132506252353741) (lf 1153060608667254972) (lf 13087719478)) (node (lf 11068532859376786292772) (lf 105181121517887267174711324) (lf 3391773) (lf 117661166649416))) (node (node (lf 1122313) (lf 103915996946589) (lf 136904835915977) (lf 3383707)) (node (lf 47832447000599) (lf 12101532530700077023300) (lf 13577312605488242360368) (lf 109961632350236)) (node (lf 1335331) (lf 120960776315076) (lf 141304358969537) (lf 109963645616186)) (node (lf 12819226791) (lf 9298167940976811344076) (lf 3522869) (lf 15436734566))) (node (node (lf 9961593105864873607174) (lf 106115691405487) (lf 1958123) (lf 1597575)) (node (lf 1269787) (lf 1925315) (lf 843863) (lf 13087637548)) (node (lf 12148121765) (lf 119311441764505) (lf 3195139) (lf 13893107776)) (node (lf 16174686381) (lf 1843297) (lf 3342663) (lf 139652204838996))) (node (node (lf 1812127763) (lf 17248559295) (lf 132507057873069) (lf 16643981319)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 2089179) (lf 13087703092)) (node (lf 1908901) (lf 6376087579) (lf 3195149) (lf 14362001475)) (node (lf 1499191) (lf 13134568226422339960868) (lf 3342687) (lf 136354743648356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138553901154406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1581239) (lf 129757741613220) (lf 3514795)) (node (lf 29139004465171) (lf 581699) (lf 132507057823949) (lf 17046757502)) (node (lf 6375858207) (lf 778319) (lf 208915598770268) (lf 117659824472116)) (node (lf 58827831877675) (lf 53332555817045) (lf 3293455) (lf 15436636262))) (node (node (lf 13221568645) (lf 172627285327898) (lf 66528037642341) (lf 3539321)) (node (lf 99516339626117) (lf 8412670172895966150788) (lf 140203907735783) (lf 131951596797976)) (node (lf 106113677910173) (lf 132505178546321) (lf 17249067199) (lf 117659958689846)) (node (lf 8707709976289488486540) (lf 121510733455517) (lf 3440941) (lf 136352864600136))) (node (node (lf 110511187435657) (lf 1564735) (lf 136904835899593) (lf 11543830572)) (node (lf 118209782210711) (lf 8560262142083443769540) (lf 8892402629997261095088) (lf 125354795368476)) (node (lf 93469629776035) (lf 1761367) (lf 141304224751841) (lf 123157785346106)) (node (lf 62126769446959) (lf 53332690001951) (lf 3277119) (lf 16912449615))) (node (node (lf 927837191354318982) (lf 140200551833759) (lf 68726792478821) (lf 1695879)) (node (lf 120409073885339) (lf 6241755205) (lf 25233924200) (lf 117659287601196)) (node (lf 125906229502117) (lf 119311441666201) (lf 3326211) (lf 126456722931776)) (node (lf 132504104607889) (lf 8302034753247350751392) (lf 3195211) (lf 136353804124246)))) (node (node (node (node (lf 1204359) (lf 139654083887216) (lf 1204359) (lf 1204359)) (lf 16711606425) (lf 131407277777063) (lf 3457381)) (node (lf 29138736029701) (lf 55531042054213) (lf 132507057627309) (lf 102264782405656)) (node (lf 14966579355) (lf 1827023) (lf 208915598770268) (lf 131953475846196)) (node (lf 1053937981860438178) (lf 53332555767885) (lf 3277079) (lf 16644595832))) (node (node (lf 1105927) (lf 103916399665325) (lf 132506789404901) (lf 3391869)) (node (lf 6641530511650192507012) (lf 127008023060679) (lf 140203773452463) (lf 94568469331996)) (node (lf 88521223381137) (lf 51132995510293) (lf 17114587327) (lf 131953610063926)) (node (lf 4228259887) (lf 123709890928797) (lf 3309873) (lf 14228774996))) (node (node (lf 95118293082253) (lf 69823350956091) (lf 16712081641) (lf 12214919222)) (node (lf 10330320810210796666888) (lf 12175328519692063703106) (lf 1040505) (lf 138548935098396)) (node (lf 29140078338053) (lf 122060287959190) (lf 141303956250849) (lf 136351925076026)) (node (lf 11215908654132681342992) (lf 140202833862875) (lf 3408193) (lf 117661971955796))) (node (node (lf 5436219409) (lf 1441187619047604256) (lf 68727060930637) (lf 15033171975)) (node (lf 10478164982626875768844) (lf 14832771277) (lf 16712016089) (lf 136350985551916)) (node (lf 15503581351) (lf 136903762026697) (lf 3482023) (lf 139650862661696)) (node (lf 169328347742228) (lf 9445746396616225063072) (lf 3424597) (lf 126458870415456)))) (node (node (node (lf 873787397950718084) (lf 16711590041) (lf 1071984270166769830) (lf 3457393)) (node (lf 46732801122309) (lf 112713432342661) (lf 139104127393965) (lf 109961363914776)) (node (lf 53330676293663) (lf 53331750363153) (lf 16980484317) (lf 102266795671606)) (node (lf 26941055131661) (lf 68725987057693) (lf 3522841) (lf 17047249022))) (node (node (lf 1237127) (lf 106115557073053) (lf 136905372803303) (lf 3506557)) (node (lf 47830433718291) (lf 57729796874309) (lf 62129722499121) (lf 105563585773596)) (node (lf 123705863905425) (lf 1531274456545656852) (lf 141304359002337) (lf 105565599039546)) (node (lf 11745452199) (lf 121510330736797) (lf 3424565) (lf 15301640271))) (node (node (lf 774704907479523460) (lf 69823350956079) (lf 16040960235) (lf 12886007872)) (node (lf 1261025489527685128) (lf 1794255) (lf 1040487) (lf 102266124582956)) (node (lf 11611185315) (lf 123709622509781) (lf 9482770504547611443392) (lf 13087801408)) (node (lf 16174686383) (lf 140202699612375) (lf 3522881) (lf 131955623329876))) (node (node (lf 14027071633) (lf 175926222913568) (lf 68726792233005) (lf 15436144742)) (node (lf 103914386137229) (lf 15906480325) (lf 2072795) (lf 102266661453876)) (node (lf 1450151) (lf 8265118743802991411352) (lf 3178761) (lf 1597519)) (node (lf 12148056213) (lf 1603340847951945796) (lf 3244383) (lf 139653010145376)))) (node (node (node (lf 2483134469) (lf 1116998272919437464) (lf 66527500755045) (lf 3408249)) (node (lf 117110136283283) (lf 117111747289221) (lf 62129856929895) (lf 117657945423896)) (node (lf 35736342700049) (lf 123709085556881) (lf 2089087) (lf 109963377180726)) (node (lf 11068532859376786292748) (lf 123709890978005) (lf 3522845) (lf 123158724870216))) (node (node (lf 40133852209157) (lf 139100905971885) (lf 16712016103) (lf 10200743943)) (node (lf 84023517546408279781031942) (lf 12101424440460528091144) (lf 13577312604388730732592) (lf 13892812828)) (node (lf 2617548835) (lf 120960776315028) (lf 141304358904033) (lf 12482895930)) (node (lf 16040583343) (lf 9298167940976811278492) (lf 3359031) (lf 16107044943))) (node (node (lf 1302673) (lf 106115691405471) (lf 1925291) (lf 13422362631)) (node (lf 10404368998033204142098) (lf 1925339) (lf 843831) (lf 109962706092076)) (node (lf 15369347237) (lf 123709622509769) (lf 3227907) (lf 116561118134336)) (node (lf 132504104607917) (lf 1585320401457348640) (lf 3408201) (lf 123159664394326))) (node (node (lf 10134659219) (lf 17248559265) (lf 139104127639781) (lf 16644104312)) (node (lf 8117414157133615890572) (lf 8707854109071898083468) (lf 2089147) (lf 109963242962996)) (node (lf 1908913) (lf 14967087323) (lf 3162383) (lf 15033172035)) (node (lf 4228309015) (lf 129757943210180) (lf 3408225) (lf 138553766936676))))) (node (node (node (node (node (lf 1106053) (lf 139653412798566) (lf 1106053) (lf 1106053)) (lf 16711688375) (lf 1062977070777794724) (lf 3539297)) (node (lf 46732801122323) (lf 1614019) (lf 132507057823917) (lf 94568200896536)) (node (lf 12819112095) (lf 909391) (lf 25502392428) (lf 123157382692916)) (node (lf 58827831861283) (lf 68725987057755) (lf 3326223) (lf 16107044931))) (node (node (lf 10000375941) (lf 105015911211163) (lf 62129454227529) (lf 3187075)) (node (lf 117108525670533) (lf 1630279) (lf 132507192058031) (lf 136349643374616)) (node (lf 123705863954589) (lf 132506252353681) (lf 141304358887647) (lf 123157516910646)) (node (lf 8707709974640019669132) (lf 139103053766813) (lf 3522861) (lf 138551887888456))) (node (node (lf 13490135177) (lf 35738356244535) (lf 16712016101) (lf 12080021511)) (node (lf 6715326495144419672198) (lf 8560262138234951729288) (lf 9445818464107209818288) (lf 126454307012636)) (node (lf 1351717) (lf 6376054807) (lf 141304224751809) (lf 125356808634426)) (node (lf 35737416605713) (lf 69825498701855) (lf 3326271) (lf 16913129596))) (node (node (lf 2214731785) (lf 7084410014100092207262) (lf 68726792478765) (lf 14227767303)) (node (lf 1286173) (lf 5167947789) (lf 141303956185305) (lf 123156845821996)) (node (lf 125906229436549) (lf 136903762043033) (lf 3350935) (lf 131954281152576)) (node (lf 1482805) (lf 9445746397716005191840) (lf 3244363) (lf 138552827412566)))) (node (node (node (node (lf 1335431) (lf 138555109113976) (lf 1335431) (lf 1335431)) (lf 1581237) (lf 130857454854342) (lf 3539301)) (node (lf 46730922074117) (lf 55530236715013) (lf 139104127590605) (lf 105563317338136)) (node (lf 14966579351) (lf 1958095) (lf 17249050861) (lf 136351522422836)) (node (lf 1053944579064430763) (lf 68725987057749) (lf 3408153) (lf 16912449603))) (node (node (lf 73735) (lf 103916399665309) (lf 136904835916005) (lf 3416479)) (node (lf 7822230218758660702340) (lf 7896134315035445444742) (lf 9372026984762365821102) (lf 98966515908636)) (node (lf 106113677893777) (lf 186923151433796) (lf 1153061708313116862) (lf 136351656640566)) (node (lf 7449485359) (lf 139103322218701) (lf 3326257) (lf 14362001487))) (node (node (lf 112710479126669) (lf 35738356211759) (lf 16175145161) (lf 12482723847)) (node (lf 10330320810210796666888) (lf 1695949) (lf 991335) (lf 139648446742556)) (node (lf 55528894341157) (lf 118761685827734) (lf 141303956250817) (lf 138550948364346)) (node (lf 11216124826914795126800) (lf 140202833862871) (lf 3440961) (lf 123159530176596))) (node (node (lf 10805715085) (lf 175926223028272) (lf 68727060930605) (lf 15301640199)) (node (lf 86322065875085) (lf 15906513101) (lf 140754200363224) (lf 138550008840236)) (node (lf 15503646887) (lf 119311307448473) (lf 3514795) (lf 13422362691)) (node (lf 169328347742228) (lf 1876069) (lf 3490133) (lf 131956428636256)))) (node (node (node (lf 1409359877) (lf 1581209) (lf 130857387475110) (lf 3482023)) (node (lf 117108257235091) (lf 125908377215173) (lf 9298240007368015970476) (lf 10201194520)) (node (lf 35736342732825) (lf 123709085556937) (lf 16980484285) (lf 105565330604086)) (node (lf 59926403964965) (lf 68725718556749) (lf 3195163) (lf 13422420040))) (node (node (lf 1368199) (lf 139101174472877) (lf 132506789404873) (lf 3539325)) (node (lf 30238650343447) (lf 44535120437257) (lf 62129454063665) (lf 10469531676)) (node (lf 123708011454609) (lf 1531274456545656852) (lf 141304358969585) (lf 12482797626)) (node (lf 12819226795) (lf 139103053717661) (lf 3473717) (lf 15302516836))) (node (node (lf 918828891648401540) (lf 69823350956063) (lf 1941739) (lf 1597447)) (node (lf 1261025489527668744) (lf 1925327) (lf 1040471) (lf 105564659515436)) (node (lf 15369281699) (lf 119311441764553) (lf 9482761497348356702400) (lf 109964048269376)) (node (lf 132504104607919) (lf 9371954918371161129118) (lf 3547567) (lf 136353669906516))) (node (node (lf 7674638256168252833928) (lf 12953575601) (lf 132507057873125) (lf 16107044871)) (node (lf 8117414157133615939732) (lf 13758931085) (lf 2072763) (lf 105565196386356)) (node (lf 1908903) (lf 6376104027) (lf 3227913) (lf 14227767363)) (node (lf 103915996881045) (lf 1603340847951945764) (lf 3277151) (lf 126459138850916)))) (node (node (node (lf 2483200005) (lf 1531963) (lf 66528037642343) (lf 3424633)) (node (lf 117108525703317) (lf 125908377182341) (lf 69826572574823) (lf 123155503644696)) (node (lf 53330676293657) (lf 132505178579089) (lf 8523604031) (lf 12214460470)) (node (lf 11068532859376786243596) (lf 139103322218715) (lf 3178789) (lf 125357748158536))) (node (node (lf 40133852274697) (lf 139100905971869) (lf 15638257865) (lf 10201653272)) (node (lf 118208171548823) (lf 12101532526851584983048) (lf 141303419363505) (lf 116558702215196)) (node (lf 2885984291) (lf 118761551593620) (lf 141304358904001) (lf 13893058618)) (node (lf 8781505959783715651750) (lf 1826911) (lf 3359035) (lf 16107823216))) (node (node (lf 1433745) (lf 140200686117039) (lf 1941613) (lf 13422878792)) (node (lf 102815008792731) (lf 1053962173398220994) (lf 712759) (lf 11543371820)) (node (lf 15369412773) (lf 136904298930391) (lf 3252619) (lf 117660629778496)) (node (lf 132503030833297) (lf 1585320401457250336) (lf 3424585) (lf 125358687682646))) (node (node (lf 1220629) (lf 9445602264933595480224) (lf 130307900350637) (lf 16912449543)) (node (lf 2214846491) (lf 1695823) (lf 1925307) (lf 12080242740)) (node (lf 1044931881714614408) (lf 1810651) (lf 3211535) (lf 15301640259)) (node (lf 1396149973036613654) (lf 129757943210148) (lf 3440993) (lf 139653278580836))))) (node (node (node (node (node (lf 1204357) (lf 136355548954736) (lf 1204357) (lf 1204357)) (lf 1499289) (lf 1892455) (lf 3391845)) (node (lf 29139004497941) (lf 1630403) (lf 139104396091597) (lf 98966247473176)) (node (lf 14966595743) (lf 1712335) (lf 25502392412) (lf 125356405981236)) (node (lf 10994736874783114616866) (lf 68725718605909) (lf 3211543) (lf 16107724912))) (node (node (lf 11074183301) (lf 855787295844155546) (lf 66527500738633) (lf 3219847)) (node (lf 117110136348821) (lf 56630687899719) (lf 140203907735727) (lf 138548666662936)) (node (lf 123705863954585) (lf 8265082710607389065360) (lf 17114718431) (lf 125356540198966)) (node (lf 8707709976289488437388) (lf 123709890928845) (lf 3178801) (lf 139651399532616))) (node (node (lf 1155085) (lf 35738356244527) (lf 15638241481) (lf 12080701492)) (node (lf 1253401) (lf 8560262142083443769480) (lf 9445818464106941382832) (lf 131951865233436)) (node (lf 29140078338083) (lf 119311441649815) (lf 141304224686305) (lf 126456320278586)) (node (lf 62126769446957) (lf 105785658223678075989245982) (lf 3350935) (lf 17046683727))) (node (node (lf 3288473609) (lf 9371810785588751483038) (lf 68727060930661) (lf 14228185172)) (node (lf 18143888236557) (lf 7315628109) (lf 17249018089) (lf 126455380754476)) (node (lf 12282290339) (lf 123709622493385) (lf 3416479) (lf 136352327729216)) (node (lf 20669964324) (lf 9445746397716005126304) (lf 3342667) (lf 139652339056726)))) (node (node (node (node (lf 1597587) (lf 139654620758136) (lf 1597587) (lf 1597587)) (lf 1482905) (lf 130857454854310) (lf 3285391)) (node (lf 46732801155093) (lf 117111747322053) (lf 139104127590573) (lf 10201096216)) (node (lf 1318945) (lf 1712209) (lf 17249050845) (lf 138550545711156)) (node (lf 1053944579064422562) (lf 53332555767837) (lf 3424537) (lf 16913031292))) (node (node (lf 188423) (lf 103916399599773) (lf 128108608659657) (lf 3441021)) (node (lf 1237015) (lf 8486430125394151096454) (lf 9372022478413690945710) (lf 100066027552796)) (node (lf 123705863938193) (lf 186923151433748) (lf 141304359002361) (lf 138550679928886)) (node (lf 11879702699) (lf 123709890863261) (lf 3375413) (lf 15033172047))) (node (node (lf 95118293049477) (lf 35738356211743) (lf 16712016073) (lf 12483354682)) (node (lf 1261025489527685140) (lf 1679555) (lf 991319) (lf 98967589650476)) (node (lf 55528894275589) (lf 999917878962077846) (lf 9482770506747171569856) (lf 139650460008506)) (node (lf 11879702701) (lf 123710025162911) (lf 3473729) (lf 125358553464916))) (node (node (lf 14026940557) (lf 175926223028256) (lf 68726792429645) (lf 15301927012)) (node (lf 103914654638229) (lf 14027432077) (lf 2089213) (lf 139649520484396)) (node (lf 127005875298467) (lf 136904298930377) (lf 3547567) (lf 13423370312)) (node (lf 169328347742228) (lf 59930430971973) (lf 3539285) (lf 136354475212896)))) (node (node (node (lf 2483101701) (lf 2040001) (lf 1908841) (lf 3252619)) (node (lf 99516339626131) (lf 117111478853765) (lf 9298226494919463764140) (lf 13892780056)) (node (lf 53328528777241) (lf 132505178579145) (lf 141304224653533) (lf 12214362166)) (node (lf 59926672416805) (lf 68725718556701) (lf 3277083) (lf 116561655005256))) (node (node (lf 1630343) (lf 139101174472861) (lf 16175145191) (lf 3359103)) (node (lf 47830836387863) (lf 57729259970569) (lf 13577312605488510992464) (lf 13087506460)) (node (lf 7084274890716363292816) (lf 119311307415701) (lf 141304358969569) (lf 13087752250)) (node (lf 16040452267) (lf 139103053652125) (lf 3506485) (lf 15435874383))) (node (node (lf 253969) (lf 96114251522628260181950494) (lf 15906726059) (lf 1105987)) (node (lf 14563877013) (lf 1794243) (lf 1040439) (lf 11543273516)) (node (lf 125906229436579) (lf 136903762043093) (lf 3162371) (lf 12885549120)) (node (lf 11879686289) (lf 9371950412022486253726) (lf 3227975) (lf 138552693194836))) (node (node (lf 1812111379) (lf 12953575585) (lf 139104396091627) (lf 16107233392)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 2089195) (lf 12080144436)) (node (lf 11879620745) (lf 6241869851) (lf 3326217) (lf 14228676692)) (node (lf 103366241058964) (lf 1603338648727093284) (lf 3318163) (lf 131956697071716)))) (node (node (node (lf 4630814725) (lf 172627486793770) (lf 62129454243913) (lf 3449251)) (node (lf 117108257235077) (lf 7822338331541218279556) (lf 140203907735787) (lf 125354526933016)) (node (lf 53330676293649) (lf 132506252353737) (lf 1720444884026638398) (lf 13893025846)) (node (lf 6936768500368374268044) (lf 123709890977949) (lf 3195173) (lf 126457259802696))) (node (node (lf 9739988966106397196292) (lf 139100905906333) (lf 136905372803301) (lf 10470088732)) (node (lf 118209782161559) (lf 12101532530700077023240) (lf 9445818464107210014928) (lf 117658213859356)) (node (lf 11476967587) (lf 120960574849172) (lf 141304358772929) (lf 116560715481146)) (node (lf 1450033) (lf 53332690034775) (lf 3391803) (lf 16643981391))) (node (node (lf 1695903) (lf 140200686117023) (lf 62129722712165) (lf 1695751)) (node (lf 120407194837147) (lf 1679437) (lf 13798732086665336766518) (lf 13892943916)) (node (lf 15369281669) (lf 123709622509721) (lf 3260675) (lf 123158187999296)) (node (lf 16174817457) (lf 1585320401323032608) (lf 3457353) (lf 126458199326806))) (node (node (lf 29138736029715) (lf 1597507) (lf 139104127639725) (lf 16912539772)) (node (lf 4228128799) (lf 663631) (lf 1794235) (lf 13893009460)) (node (lf 1400875) (lf 1827035) (lf 3244303) (lf 15302418532)) (node (lf 104465886920854) (lf 1062977070777794724) (lf 3473761) (lf 131956831289446))))))
set_option maxRecDepth 524288 in
private def p2461122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2443a86cd103a1c4427a874f124e079c2d885670b96073c4078519046e1dac10482190e621aa41228858888713bc388892703ce073c4078543088521d62778711124e079c2db856d0bda073c407809110ea1dac2a2892890eb13bc388892703ce16c42b385cb039e203c4958541124a202c0e388750ddd24b60ad83fc925702442db856d0bda24a622187f3071e11141fd82890669110e2db856d0bda110c3d3844512232444198444386de110c276492789de073c407814510e524962a1827302321fca48cc4ef0f261f2448c88bc91c3133c3f384ef11c1248e2118917829a245a0e7c1cf09de133c3f388e191c210f448648e1899a134440288e10e61248611f8051034a069c0bf81bf044609cc48fc0d9021e03da48ec145029a1ff422383fc839f13bc0e7890d899a20120e7c4ef121a073c3884919891a124c3fe885d0ddd2446144828b120d20d621883fc81f308fc07c41cf89de1e9c3c984f10f92207427088bd0d06134439889111232105c41a84310ffa0a2c4668145029a1bbc11f8051086e14640d38553039e20f4092807d01f5246627787930f9222f448c84270ffa12341fe83fb028a0a240f385b70ada081c2f686a91237023c198491989de1e4c27887c9103a22f441a89190ffa0a2c4668145029a1bbc11f805102da14640d3840f097a073c256491987fa051448bc1e70b6224562b389138c36138a41ac4ef0f261f2445e845d091a124c3fe86ef0516053441a83f2922313bc487c4d104061cc2486c4ef0e221b3427784cd100a133c3f380910f261f2445e81e9107a16c42db84170ace15b430d85ed065e0cc41c782890fe6243424683fa921b105c3fe88cf08461e9c405831706b60aac16140f980a203e40d280d902fe088a485c2451213081c398490787f61ff246dc4ef0f261f2445e84f111b52416149802505f5240e388890180fa20f641e84e291ff08343b541b380a2069a0c7c28f06aa0ce20a0c1b30282063a1b2c6030b2104ce1b28888824f049c099439d8a3213c41ce48fd855610bc20848fb838e11b447cc2450a0a23de423826c91eb0474479c87f0a09170e02c82570b02183c2e148f190521412477c295085e1002476c33909e213cc14c82dc91d7057c14e840091d302f41a548e78946131c46c825f07a214b2472c3c90691238e128826c83a7074c031442191c6108436348e389c6105c20e84290d8a1ae426784d10d7e1abc470c2ab02da1042210c4e30842238435c409f813e0cf2470c4170996133426784d10d9a1b1435f86af09460aac0b684128843138c20b84210d8a132c26886cd0d5e237e25188dd82da103a46dc833051e0ce246cc1e303aa018a0f6c1ed11af215c28248d58c3e18ba45dc51908ee121c45d48d3857a01a415c41218242018a468c08f03d1233e271842709961ff2466c83507ed232e25381d3098d232631785eb8c3e17aa463c381067d231614a83fa8b33056c2cc45e38bc60b2a461c153028523061da833a84b713d427d881084b3096412d48bf889213b245ec4f1117713cc16e48b984ba097c03148b790c20cc22ccc48f07f903ae2cc80ea916b076424484c891670f841f58107026d07be0f7887790ee16c2458c24504d522be155834c915b18742b485cd04e521de2b38876915711c428248a9841e081c26886f0914f080c452c4d10d11228e30a86309143081c44fc4d10e29227614a84009137106c1fb4897912e182a44cc285050e0b1212dc25b00c504160d8810500c5225e0f6856b0b69166e2b7859a8c5b18b430342a3858e0b1417482a2912b0f7c2b485fc9127146427888328b2b0aac20845878b0e189c2ca487987be21e42f44891904e172a425c291080516664258598911f084434347778eee004a446c68704221a92445c219042a1d9a304c61f0c111cde39b864f0025222621684ec910f0164165857d0c4e178a1ddc2db077522161d5833a91070da4440c3a9067521fe42382728c03180c300487d87b621ee31588798c5a17ea43bc5cb04e51846422861090eb056c439c44507f918de31c863690e3187c30e486f8862103a0abc15702ca004a436c4f109e6143416e829907f521ae0f485b98ade16e2434c0d110cf16c4432c62d0b19218e22e850490c321542db485f872e141a099c13300c515ce01c80d280830164020857b0c4a15ca2c2c0a703ed159602c85650b0901d6025807490bb05340f34135825204d4031485b89b61e7a42cc11d04dd215e416862e90ab15b42f6485388961322428c1a7034604fc0c7484f823a2122426c84704dd212e31685ca909309bc28388478b962116316862a9087080438d45bb8c7216ea420c61f0b99157600180590ab2189c2be455b800615742ad483f8c2a182a41ec61b1077159c2d881e89073053441bc3f5106b182c2b585b503cd174e2b785d290670e841d882dc875b18b42f4439d873a0eb416e405b80b60174132483180060b2c2ad86170bc920be2e681e7105b15a42d9482b864a07842634563800615942b148298c5618b430d48278c5a16c2412c1d90981208e02c81cd0af618942d34821845e08940d1412f89ee13e416e4125825e0494031481f85160cb216cc2d9002520761d283b705b9206e394841d0e55206614a8338902f205c3fa841d0fed205e211841b0ffd20563a586eb100e0914409c1c704d9) (ReplayFast.packedGroup 6 0x1c4419b883c83eb13bc02987f301ce035c3ec40f389de13c43c987c9117a014c3f980e70fb220cc179833901af0da407c405d89de014c3f9836d0f9213c43c980e70fb220cc45e868309ea035c405848706320e74118823d047603cc19c833b0bca22cc14d809b03ea01740388013031a13242628143081612ba079c4ef01ce1f6402987f30f261f2445e80d71016121c1ce80f301f3219440740d789de014c3f980d70f9213c43c980e70fb220cc45e80f91126124c17986ef06720da44078423046e23fa153c56f0b2508de0e3859881f313bc02987f301ae039c3ec823104761dac37781c701e6203c211859881e707c4441405389de014c40780f304221c42079c4ef00a6203c07984450ffa10ec402844b1016113c3d3831106da1aa411b80d70f9213c43c980e70fb220cc45e84f50e9e0c5c4498569051215f419d83570fce0a9c15c85db0ace03e22bec209042e2104398876b0b6209142b385cb04dd15a627787930f92039c3ec8053101e03cc21d880509e220cc19c835709b21f9a1b8c57d00b10c5e27787c909e21e4c07387d9106622f422e849305e61bbc19f814d00fa225c1fa4237882e03ce2778053101e039c3ec84ed06ae1f9c104823680a713bc3e484f10f26039c3ec8833117a16fc3fe80f30e220dc420b8423084e202c3d3848711760a3c18b823d04760cfc17d890509920784029437189de03cc38887c909e21e4c07387d9106622f41b8833f014e1b342b488931176124c40586ef11fe071c2d1456989de1e4c07387d901e61c443e484f110660dc40f8833e86e313bc07987110b7e1ff407387d90f261f2445e84f50e9e0a2414782f305d21e9c4498231047a08ec3b586cd0dde168c46781bf038e186c30e880b0ace15a426486070b9a0dc2079c4ef0b7e1ff41b686a90f9213c43c980e70fb220cc45e84f50e9e03cc14782f30f4e0cdc41e807d01f2159c30d88ce81e7079427785bf0ffa1f24278879301ce1f6441988bd09ea0cfc03e883d082e108c213880b0f4e121c45d831705f622d426480f303be09022dfc4ef0f9213c43c980e70fb220cc45e848d05320fec449833f0806105c03e81f5107a1c421b6c4ef06da08543b5436d89de086440784ef09ea1d3c1b687a701ae0cdc271861d0ad21734485826e86db13bc07387d906da236a19bc4ef01ce1f643c987c9117a109c40e82990ff9035e08784ef0f9213c43c980e70fb220cc45e80d7101e086410b86a90ed604743f983690bc9035e27787930f9222f407387d901ae13c44198337067617a443a40f98b6216fc0f481e7010e05140a680f88bd313bc43c43378f261f24174810f10660cdc1f587f30bd2226e354887989a2242206bc4ef0f9213c43c980e70fb220cc19c80d710eb1aa42f487f310cb0d4c26787e6908301f40f881e90e21207627787930f9222f420b8429084e202c3fe848707f517a608e890f0ed5035e19c80d7067d17961f582e90671168e08c8599915a138a2b6c2450a250e762a3839c8ad710ac1fe419d8422203a073c4ef01ce0674407451586220f7a289c2010e61039e07384ef0402110e268873087f317941654371882e080410784370e621aa44028115113622c40cb83f2866b091408a826e840b105c27141cf90f20cd20cec21101cd048643285e881cf13bc0e7880f0e221e4c3e488bd02421174243850d091a124c48c880b0ffa1bbc2da814d0ad6182c073876b033a1e9c10584ed06c208143f3823789ba1cc2105c41707e90676145842507f1039e2778711024224642d985690b4616c42b385cb0b5e15c42de87930f9222f424687fd09261bbc0a6848710160be4289851508ba13d43a781cf101e071c0ce8875044209ac06c80e7021e03dc366412189de13d43a787930f9222f438881cf101e24c43b583710a2215042a1880b0fe604842b385cb124e07a42d785710b7a075c139826d023a0914354820b0e61075e0df81c70dde21d410f826f02fe04640d180510d99048627781210f4e0dc428784f50e9e1e4c3e488bd0e2216c42df81e703d2051448e807d012203e637780f90d9906be04781a5823a033a090c4ef039e203c1b885430fe6143c28889310ed613d43a787930f9222f438882370ffa110c3e48683028a0534377856d03d201f4048808f0d9a1aa402881a5034e03ec0d781d7024115b62d98841029a1bbc0a285af0b6e15c42b685bd0bda248436680911251110e27781cf101e0dc42a0880b0e2208dc3fe8425051623321b8c4ef0e22073c407892709de24c43b584f10f261f2438881cf101e08dc3fe81e90b6a15ac30585990d9a207428c823f0dde05341b884ed082e110c3d38449101611a41fa44438dde0dc42768417029a07a42da856b0c160a2c1fb4371829a07a42db856d0bda16d42b5860b0b62159c2c6892f0fe624cc1b889110f4d0dc61b883610d521f9c08e80cf0172110a499c41707ee0a2c22787a68b3313bc27a874f0e22073c40789310ed624cc08a8598926707a42d885670b960824398824504dd24c627781cf042e203a497c36f0f4e24ae145833092530e3c19ac28b066908de27781cf101e1c4411b8927811e166610c86a8846f13bc0e7880f046e150440585450ed61c4427a874f124e079c2d885670b9611142cc86ef038e09b443ac24508870824398423789de110c3f9879309e2)) (q (ReplayFast.packedGroup 6 0x178233bc011001e002430146738022003c004860e89271cf42494439887219ae1b084ec8927124c335466f89ba1c0a249c51909e213cc24980088cd7146427884f30926199e008800f0e6d198e008800f0bc5189600886248cc30e0c154465d8022003c30a429f88020ff4179829e8cb3150421984ec8caf12a420646558696220a329c77b0f5e19ac2ae464383861184443463f86fa0ecc27e800e8c730bdc179833e8c4f096403180dd044d189600785f68c3f0a1419f459d8aae156c2ce83f908de0542009c6770025186633f86248c2f18f430f46158cf61862309c64b0c2d183e32986148c07191c30945f78cce1dda2f2c6730c1d178e31f86028bc319bc2fb45df8d0617922e3c6430bc50c0632e85e085bb198c16e42ad8cc2177a015c02b0b8d0a1e01b828684ff195c13f428386120ab210ac309042900c6180828300610b7632c82dc8023004416e400980120b72007c00f05b9004e3c380128c4b1e3c009461f8d22004a30cc78b0025185e38c80128c2b1d4c00946138df2004a307c7830025180e35b80128bef1dfc00945e58f26004a2f1c6d9002517863b780128bbf1dcc00945c78caa004a16bc2d700250a1e143801284ff09fc00942cf859e004a142c285002517162e385c48b5b171c2d645a18b8e16822bbc5c70aed01662fb8058800717dc00144af8c1e12ba2c4c6170b11175e30b85d68bab189c2f145598c4e15622bcc6270af1158631285608b4b17542d245dd8c3e17722c1c6030bc115fe30a86128af718542ef44df8c32137a02cc58300b115862bd80588abf15fc02c40038ac2000a257c55f0005098e30e8262816300bc058436d88520db2151c89905450106016804088370e9c2f243ff88620ffa1e3c41b07e90aa618183c6807f00b401f403180620aa205dc02f01750a7e142829e864f0c1c19340c5806603121eac30b07a90a8614282a0895b0c3425642ad850e0ab2157c30d095d085614382ae814313bc05040e18a7e0f341f2402781c2080c01382148b7b0aac206433785560cda2c0c58100b1085626880910d5d009e013820301c1009e01384d10e3d009e10a80e1046615c445a802709a21a24389808f099607a439885af0a7e18e413e85bd048622e4110804b01b203da45dc0b90e8115662ac8002804f22d410a80e1046615c419481e5004e09f429f8892916b0854268868911631c94456c08f11430e342be40278466009c12c45ed88ba068210ac21501c116ce11081e70b5e089631c85bc820b01c408240e191421a3404781e9107a16cc2db84170c3e180c31785ed0a0a246c22e828907de0ffc3b040ad872e17a2013c04b044a03ec07b802701c202b2048c397012107461e6831f06b60f8203ac1dd03a2018a021c04300e9089611780f7044a067a453c40b0ec1228e17582f70989225e29e84a30981127624e8746812302442f4459f8c4e167a1a7c2ab069d16063078580912b132c26884cd11061cc439482ab0b21224e26584429107133c191c4d10e4501d619180749083122c262426384c6210243cc4d10da121d625184c690db0f341ad834a90cb056c20043ff82b60ffa420c4c709920bdc22982dc883b1074214879e9067132c48642c385e20bac161412f894614fc215840f0b2200d4143830911ce0c640974263850a0a1c161426184c2098c031483180fa07a240ec47507f915c62b8881d11421a3240ec215114d18761868307098d179e0a685e68b7f16fc30e462b922a18aa305c47108da1fda303c16b0956103a2f3c5e703cd15c604781e90702023c2b845e983d2179e2d985bf91aa141a2d8c0af077a0d2a2d1c1530312067a2c9c1890285155e3128557000515d630b85748b23128c206458f810e03322bec1e90ae32184197456f8726141a165c5e7059515a611581f68acf023c2a2c4e501a9033606684e58b22180c25dc5b703d1126e1d583670681102e211846711e2138a1ebc231062d0e7612181fe86db0c4427188950c390cde02282c4866b126c4184317871a0cba058c0b50162157214dc28b07e508f619782318bda180c319850683eb02bc1de835083af232419741a78a0a184425d40f981f20fca0abc50301f3228c30540d788ce1412050c0d701420672079c61f0b1d028607387d901ae028435480a70d9a13d43a7805d11c21e9c467861d0c3e083410085cd0ed60cd439840d789de039c3ec87930f9222f438880d7051e1e9c079880f066e2402079c4ef00a6150440585430fe615143b584f50e9e1e4c3e488bd01ae0bd407387d9053601f4288850d0d0607a42d785b10ae2159c2de85cb01e61aa404e80950d9a004c49281bf038e1bbc0a981a681e704740eb827281af13bc02987c909e21e4c07387d910660ce406b84e9101d035e03e84ef0f9213c43c980e70fb220cc45e883d066e133c3d3818f0fcd0176029850d09de1f24278879301ce1f6441988bd0d0621b414c88ed0806105c19f84e5101e240c04d815680a713bc3e484f10f26039c3ec883300a61fcc02e87fd01ae23b202ec4ef00a61fcc3e484f10f26039c3ec883300ba0cec44180f880bb13bc3c987c901ce1f64079889300ba014c3f9836d09e220cc45e868309e607d446d83390bca0a6c17480ef01560f8403d810707ae0d341578231101e08ee21d84ec846313bc07387d900fa07d446d805d0f4e) (ReplayFast.packedGroup 6 0x14d410887490de6079c0a288f508ba119c1fe8744834f07ac3a68417089624442278749034e0c4439c458d921e139425c874289cb047413944b984121c4c32780cd871e2482058c0cd0e8202c432784e5071f0d74486829b08760e3a14dc53709d9033605880cd0e7e0da425c874f0a6e13b421d84d90e8d03361048713121e163448c40b1842e1ccc058890f04121c4c3a1811d04e6173407980cd03d61d3448780b1042e1ccc3a1829b0e7e0d5c08e82730b9621144138211126e1bca14dc11d04e6172c4228940819b22ec06940b184121c4c49487410d621d0c1ae80b10e8a11142768537019902c649487410d621d0c058890f04221bcc468882d0c5e16d441f829b11ce07ac3a6854b01ae1d2214dc4171222113c14d87388d6302c448782110de607ac456874c8b1b02e4047886911a102c610487130e7e02c43a1836909ca14dc276843b123902c61048713016202d61ab8920816308243898921016a0824389858d015e0d2c1de80b10e92112c2768535019b135c3a740b183d61d3410b87330c9a1cd439d81c9038602c4282893f019902c631a86330b721804104871304221bcc10b8733121e047439a873b03ce07a400e80b102721cda2c6c90f042e1ccc10886f3023a1ac42c680d28d6307ac3a68643904e211449b458f839203362358642816b243c104871303d61d344948741016a1d0c10b82110e661bcc2bf85670b961cfc413884506ae24da05ac9290e82243c05a8111128d02d61048713121e02d41ae890f04221bcc066858f00fa023c35888850e7d251e10b8732926f07a449b850687ab0514200437b86ae007c1a6857b021a0cec1bd83d4928b152c4734943810202342ac491183d61d34225844512221d224a0c38d0a0d24fe1c28506927b141c28282e7070a0fe249dc26d04e615fc126811f110d24e61e183bf110d24de03e893587020cea45fc36b117d22de1b8855900fe07a243bc87707f6051414488b688c3118428249338c86141239bc1eb0e9a0f6c24e873906d60e041c986b10e6e0cea1ebc38d07ad21f643e850690f721ec28347378132029439b49318876104a497c467084a069a488c4670e891dce03e833a8da70cec345c3810a0d0f061e083c30b85112622489108bfb1414128884c8af70d341a4810d00f603120f5c1eb0a5e13963a784b98412135c389449d86220f72249c1c904e5123e247815b071511fe2bd82b8807300e415f438f889e08520f5c2190d1607ac3a482170e66124c3a1844b04220824379871300a613b412888590b96209c26e88d10e820d5c39f423f8516246a0f5c4930e8624bc39c8311042e1ccc0f581c70da60864108868b0de6047411f873f11a216dc30083df07020e3c3b986b0847f085c39981eb038e1b4c10c868b04221bcc104871309261d0c497873909ba1d0408e83110c9e0d5c23f84ed047e10ec3588215010e0d3405785fc84e3021c27280ce83d7246448784930e8624bc39c8311042e1ccc08e81eb00a609c420b843b093a12e20f5c21703d61cca138c9290e82085c39984930e860474276835704121cfc389808f04a22244138492f889e19ac3a08929841213743894927921209ca448c89103d124961ab84ec922b0da42764493892624542a188e7124313743a0491d89b61d1a48cc2110de5245648a820909b61c4a48ac43b0e8d173e08a832f02430484067449384121c4a23fc915092611fc2e749158a3213c42e7491186de13b22ffc54311cd173e39e83a10b9d045e08b80ce8af715ec2ff41eb83d609ca487c2190d15173e1d886668aff093c089826e8acf04742b341eb8afe173a0ebc089072e075c42f41e1908e141200fc35706910066045801701aa163441383ad03d6007c48d4017802e006445b41d383c2074a33fc54b09da10cc22482148bfb0d5c1a483bd019e17f41ee41cf8cfe073c227843b1006085426c87e5121a134c408490d86ba242e1e683489213172c482c82711a122de45b81ea920702e4067490186ca180406785b107b5073e04487f1022e0e3c225844f088a20243d281cf0ff50b2618f82c891ff0ce419d8029054121061cd83cb07c90c7619e82f1067502ce05b80b30ab907760ee831d108121fe43f850a8bfb03cc2fe463183b608cc13e4611907e18c428244b78a0a184425b48ed8a0a215c0f348e786ba13b246ac38711aa141a470c0c1115d1eae29f87aa91b70e3442748d58c5e17ac19648c98f360aac3ed40fd849203f413740978146025c2fb40fd81fa088245ec7a10fc223f43ff48b58176034a44cc11b04e5140e1ca846b0a0521de21783fc8f5f046c3b747ab879a0f9a348c7c50022002400786188c4b1eac312448189021a423c9c31907cd1206240848d0f7a0044004800f00251a463fb87b5090e004400486908f1f0464137402d805e00b4069478b85520f7217fc2ff06060f72171c32f05c60cc23c3c111049209ba3c1c08f0eed073e18881ce8eff02bc067477b8f82146423b848709e61972312c0090c4919ce3ac86728eef07a412586f88cc7002433140d1805e00b40684773847e124a3b7c87703d11d4e125871983d2047437cc89104dd1ade35b834c8cef1bfc33b46d98e3e0044004800f0c251ade06183d506910e2e21683fc8707158c1c1838b0595199e0048666846b08d424485188cbb002432e4691801e))) (q (q (ReplayFast.packedGroup 6 0x192c09188d9025a07ac10b872d090a037c0d081b712a9037e23c86d9099613e439840d98972051c037c55b1279013e20b872d122e1104393404d898e0bb4260404b842a0d42013c829115500960398269004a076c11a872f009a012c318854d04ba1cb432580270e4201bc028804f027e03d2027c04f013203b43098189044d01be07d80a50132168c309404b809a00940ed80730c961c7c12c804b01ee2084071848b08f21b62026c073009a03d401280fb00961c4c11a872f041a1bc40ed864b0e3e01bc0de863080df036412181090442018c2e08225036a20b431481e70a0a05142f6404d8e2601cc01282350e5e083437881db0c961c7c03e81e9009a012c085404d905a18bc2d7822503b603dc06c822302fe218c0d14025842e1cb406f87310a7a0094039804d01f601bc07a84fb0e26078c13e824301b20974368853d0b66053439380f1099a1ca20cfc83f078d04fe07184fd0db1013610686f1009a0eda06fc217129d03764168868809b0374368807d004a078c039853d09f609f4389824303d216bc2da8225107e088406c80f7009a01bc09f8727029a037a09fc13f031713e436c413f88ea127c26240f1885621d206fc72f0da20fb423880df092e114c10584c681bf082c26440dd80e6152428c8055874a121c27986d8804b097406e87130e3e192c1dc88b904ea090c06f81bd00fa01cc0f485af044a088406c80f7004a015416882f905de1314264825f055e10cc07840dd81be1b44039864b0e3e13ec12c84f50e5e09e4393819f11b2075406e822901ee009402a82d105ea0be40c5813f080509e603e825d08e205340f6419f833e09f206fc07301f6037c17782f901ea09e408483b9837a0ee213cc64b0e3e2364031825f037a09f212fc2790376131206fc64b0e3e037c46c810b837a09f445c83b681bf01cc07a810b01be042436c825f033e0ee60ef827c874b11dc28c425f8a7a127c296407380e6097610686f080e701cc0de83a504be075413e825d076f085c07843a584d215c212fc951074a254c1c0864b0e3e097c03183b708ba11e423a850b0da21c9c31a82db8b72217212fc1df037a01cc13e825f05b50ede0de83a512a60e040f182db093e130428384170c550b6e265873080e701cc0dec53d033f1534078c94f0e6101ce1d2864b0e3e07ac09188d9026203c4096850107020edc16882db0772141c31a85b904ee128416881e700e6115c4aa4073828a12840de819f0da205340ba8727113a01ca1d2c3a50e5d255626284c1089a0c9a1dbc26912a90e961d283b709e21b624aac9530ae315c4390495387660e8c36c45718ae2254610b872c929f132c396494d8b02162c05d446f88c61414283846f12970e144434949879a0d7c1f24947848a217e27d80148b27054c2c94007869215ec086885f000e031249fc44b09d924e60a686ee80e314ec03845cf8112173a333c4fb09ee13e4333493386120c342094877839224ca3a5c42f10ed01c601b80708c9f0bfc32743c186060f02313c303127102ce01780b2802f024c00b42298452189a39dc4310e75121624584848cff00dc33f44498a96112204bc0a7012d08d62a482348ccf1cf4333465d8f82197210ac0370429005600a874a864b1f2400483248b9f0e5c2e7487f823a071c43f41178172045a1fbc39b074e0042146c28d029e0fda496c41902ad0c963e48011001e177a038c4a3064a08541f483e100e2098a494c16d08d310c42084283806e0a0a1fac14d08d20fd2490c4670e4e1174236838b02b61b4248ec0c106a10c4e189811f07bd246618983dc9223118c49e40738982131c1768073064d08ce35782330da1055e19e833b05120e040ab83f290bf0cf419d82f105411846233861110bd243e0ad86d491ff11741fd48bb88da1412440c75b038e1b823a3c7470ed614d43b248698c5e22aa42fc46707eb10641fa47478a7215344054745871a0cb23a1c84510bd00ee045803b01a91d061a988808e7f04641c9887c8e77057c0aa828708211aee41381e68cc71aec331448d86a60ea447f447b8f8211ec246865c8e7310f415584128e6b003c00480aa8b0b08e42c2417983b609f40f584a709821314226817888c7118c282417984fa05e409681b3064d1cce1c986f9810e17a21c4c3890a0d193e0d583df07b601ac081855e8c9b1344389439d84de02bc1ce40838292053c2ac808303d1169e0a4855a8ac305340e641eb825a07aa242c1d9036507ae0918062819b0c7c26340b5890a24b2034c42b0b210196034806507b90056104871309ae0052058c6f903d100563a7894704121c4c3278015019a1d0a00ac73b0e6a19340f5874d04121c4c05a80b100ce00542d3858d0c6a16e42b045a7921e047413785cb104e15860f48918856b1634137401581620054487811d016a019c10487130c9a1cd439d82b50c6a18cc2e985b90c0215fc137824d0ac201042d3873307be0c440e682110de6079c39bc147116d1cce03e82090e2607ac3a68381071a1cfc49086b186ae0cea15ac07d03d61d341048713056a1cfc26e874106ae1b4a2c6c24d049e15942b085a70a0e0e141c889330596073425cc4650a090ad6487808f123102d60f5874d0b1a172c42284b90e8602d44a0873e834f0ad402040b584121c4c05a84b90e86069c0f5874d0b1a172c413890f09da) (ReplayFast.packedGroup 6 0x140413b87ef0e5a19e43c482030ece047427a801505c2092c0f0808b010e01fc2e485cb0ba208944138601043e08840f3813d04be155c25783770be2165c1cc80db078a099217ec4cb04ee135c39682030ece0474269880102da1c640f482430b6e07fc1b2877e85f3033c2d8849c80530ce4014833a85c3080c3a9876685b701f404388c10d9109de26b820904ee0b6c397427789ae082413b84d50e460d5c390808f06ba0f5c39242db89ae082413b84d50e460d5c390835d05b50b46168823e84ef135426b84d304ee082439487230e4210ec17085ff0e5e2344416862f0a0a24844a2872a85c3135c13b82090e42023c39282e107ae1cba170c4d704ee082439082db8e4a132c10b8715023a1e0c17042af838e249a13bc4d509ae134c265851b018e0abc13b82090e3a1c5c32487290e5610ec4a286590e4a0dec10b872f05561c5438d811d04f20e041c98391070a1ac419c86af00fa00a404c87770a8a1c640f48613002a00f41298255105a048c443862f09721b4213bc4d705b60e04104827707520eac39786f90d5d09de10484d709a6135415787290876085c38a84ed05b60e0425883290a361c942a8811d0a0209dc043890109750b6e26984d709aa0abc358807d04121ca421d84ed05f2150c397892105b50be626b82170e2a1ac403e84b10996146c3928551023a1ddc170c4f500290b6e46b81e8855f0824391427b901a1f8c40087a306aa09ec1d482af06710b561aa881885a7051422e838a85a32184468407980f2036c2c380ba859b023c46885b7105a215431783310a0a0a2447f41ef80fa023c0f740ef8e82123401482f3083602ac0778518855f0aac14788e509e2197213ec80d0fe20d743f2427b90021f8c39687a305560d241bf86b684f321f4283851d1099097e08e84d509961ddc12581e100fa01fc2e485cd0ba2097c11280f30c02088401683db06f212bc1e2859701b509de3978721076a1aba13ac82f04e5007e3f288030fae1e94155801e84cb0f6c17083dc84bf1e243bc86b50eea1e341ab88c0846b1f5c36583b307461a42114c3b507420ec433141ef8fca1ac43eb41e1849609ba0bac28907a9018621d84370aa5017e03087c102ea017a0d1c08f0e31017e02f87c509de1f220b9c11d046d01a608f849280bf017c3e0806180d213340b987b880bf07bc030821100bd01860d180610e3d068e26887c080c3080402fc05f04521ee403087b503461c7c0f0840b0f81068e37f805f03461cf403087b508ce141431a85b90ba618a411287710cbe0bf412288f903d2079c07e82210392070c00e814900ee1572030c2290f7201842188234845308a426d827684b30e142c741a389f6068a0f0c16d087624ca0d1c1a30e3e1f24184830d09a61ee40b6893103c1068e26b87c8830f061c111419f8e86186a030c42d00c1017e12f805f0f7a0c1c186819f09ce130c0df85350f9215043e282650eb209643da820903b21c7c36f82510345097e0cf805f0f7a0c1c186825e84cb085c0cf425f889612fa12cc7bd033e0c34183805f087e12fc03082590f71067e0cf82358f82133403489330f71089e08783e684170e342df41e189961f020cfc7c10f7a10dc157417386120c3420a405f8f7a017c0b987c103b2112c30e85350f9205d626b827682e71ef411a8069899a13440b9405f8f7a067c3e0805f02ea01a43e2853104f901a616a82cd0a02125c3e080690f6214ec13e40698a021f0418483d90a9e01a415741758a7a09f20b9c7b902da1c7a02fc05f0f7a05d40b9419f80be1ef4225819f0f8a15040b9c1730c39067e225845d05aa0c1c166830d0a02125c0cf8759041208640b9871f0d2e131c2a585350415067e2a6827a80c30c24186840c80bf1b7c3de819f0f8a0b54166849704f21d6422e82350f82089c3ac844100c2017c185830d0c3a09d410481bf0e3e09940f0825e846b08d4157c4cd0f7109e611a82790f7107062ea81c1038a0dc212fc52d0f91067e3de82350f720b4c16a848104be08d43dc845d055e080437f820903ce1f040cf85b4855f053410086fe84fb132c3e442598a6a096213ac7590c3a06fc104871f04ea07860f088e284f309e413dc44103be187213cc53d04b109de104871e84eb13ec3e4425f89b61c7a12cc4d30f9108d621b8932845313343e04227841208642a585350e3e1a5c105c7b10f9204742fe41ef842e1d620f5c6d109ba1b8a0f1c4db0e5d076e1fa82db0c1907560aa8872837b13743f241b586de0d7414141a384da211c45541898202033a0bcc7cf011e1a7a09fc7d30e161a8c45687ec825b219c067412382d2164a085c7f9100e119c406410987560f8a07dc28f07660ce207bc087022a07ba07ac76b0a6e1d7a078c80f0fde14ec40340ed8ffa14d43fb40e385a20eea040c09912a60cfa039c36b10310156047832e809f02041974025804a09dc4a88073009e1b4411a872f004a04c4325871f04f6015410686f1028a079c416862f0a0a117426581790e61013e03980250262192c38f81eb025a048c46c827b042e083402740df80fa1ac202ac02504f604c438f864b0246236409681eb00e6083406f86d1042e013e37880e3009e0154397404f88ba1cb402785050c6a16e442e84cb0e4e1cc444a8483064e232a071c72d009e1304253889281bf009413d81310e3e)) (q (ReplayFast.packedGroup 6 0x23e409e81a90392194a02cc45d08da0e2c0ad86e4803f082406f853509d2008c08e801f00b20a843c286750e5603b426e87e104f21cac26e87e109b61ffc33a87850f76031c41682670c5e1e8428382ab070215ec35842a180b2007c10480df09d21384039882d03de24dc31a85d3023a094e4a3826e83df01cc41681e703d201fc045871d0e2e19243938467029223d428285590392070c314863506e208942e980fd10bd01ce2e6862f09ca1414283846708d60e1439387b30cda1df42bf887680b3007c08e820901be14d427384e900e61eec3c286750e56136c26e87e103de099c0f481e7054224dc03e808b0c6a18cc35885d30c020e04137857f062606ac02c88b70b56051c0e641ef8ffe1e8445e817111dd01ce00f811d0412139c274802300e607a40f382a1126e01f40a281c9038618d4319889d0ba618040f78311126a0f7a0f7c11d04de07a4043808b00fa138438d87950cb61db435c84dd0afe09144758799116e0054358813904a60c02039c11d0b6e20b41b286010b9a18bc03484e504de14142838461038611ac1c0838500e607bc01682ff093a040c2b288870bf21c5c26e82a883df1c6c3ca865b0eda163200fc11d0412037c29a84e709d214bc01180c70e5e19f43c687c301f2202426d84dd05fa1fec00f87a50622109415881e903ce01f4045807f03de052419e856307020a242ec83df006211fa158c3110b6e20b430085cd0afe01a413981c30aca17e424e83df06ea0aa200fc80306520ac4155801f0af6195c1e9833b05861a4217ec0df0a5e082439784dd0a6a202408e84e709c213ec00a824504de172c2e888270c0207a40f381ef028a22741c085150f490b8601180f5055f1da4456875a8543079c0a288f504c311741fe40df8046037c13087f304121cc426d84dd100a1f9c13bc43b11cd098606f802304c22044104873109b6137445688050fce1f6421d892484c3037c011805281bf008c13086ef0f8e1e443408209042e1cc43b580df102209dc2a5880b08da071c28286350ba616e4139881303ce046c088824d04f7052c39b42778046037c40882090e6213743f384db100a085c3b584e904c21bbc3e387910d02031c3f9811d115a1f641bd82ab0f4e099c0f381e9126e052c0a3807d00fe18d431986b10ab6174c300838104ee09ca06fc02304121cc426e87e7042e1dac27382610dde150c2a087f3101604740e382af04ea09cc3ec8145029a172c3fe882707fa07a428b80de84c3008c104873109b6137440287e70876098421c84ed11ce1e9c1ab87f30fb222b446888110b6e123c42a823f0ff9098601182090e62136c402843b09d20984408827b0a96202c16d87fd08ce141431a85b911a207a43ec807d010e0a8216dc02302b60ff422e849108aa1414192863506fa16e446881e90ee61f62150c8850d9909ee011881109d2082439884db100a10ec26e87e7042e1dac3e387910d02031c3f98551023a22b43ec837b05561e9c05a87fd04ce09e60f481e7126e01f4045807f029218d431986b10ab6174c300838109ca09de327826e84cf04742db882d06ca173431784e504de07ec2c68265807a034a130c0e70142143c19d87d884bf0eac16a405f80be0fda12ac05f0e69074e02f81d28013017c004400f80be003a129c05f0c7d004602f8010820b017c082424b80be0982117c05f117101d602f8074824f017c093413580be04d2031c05f00c5049602f812483c3070c136419589ba1afa07cc1bd0e5d03be23181490b3900860108340804709dc26584d3100213543f184d70e5a09043d180ef101a008c46885b710aa08fc3fc84310599008e265827701de203426b872d04061d9c269880109aa1f8c01182410cf21e243df87d506a6048c0f485af105a03e411285cd0c5e00540f087870a0e1414125811b05ce087c110826d08a20ddc0d48886824701f404388850d9103e626b84cb0e5a2034269880102da13543f185af105a18dc31785070a0a0e0422e83390052097c3fc82a1021622ac17484370dd6048c0ec86150986030424c834b03fe0ef4121851e8047132c13b80ef101a1fbc26b872d0cf21e243df82030ece047413c838500460054170824b03c2022c03f85c90b9608944138845043e079c282813d08a206542ce402384ee132c077880d09ae1cb41018767023a09e41c986c90702135445687d509a620040b687e30cf21e243df82fd00fa0cec19f835505121e8c12f87f901f2201c21b825310ba079c3758145045e07640be848500460a82129c11d0b6e20b430085cd0c5e216412982550a3a246423740f989961fe440684b10216109407c850484bf0a6427e84ff0cb903be07782770996134c40084d50fc6135c39682410f4623442db8855123608fc14487f908620fec279847a848305b40bfc43d0b2903be265827709aa1f8c3ea825f06a60b6c28d84d309ae140413d82b10e5a200406381e504061d9c132880709ea07a400a85af0496089410f817f0752151c3bd835309ea10dc01483390e8205b407780c101320d2c0ff8241079e099c24481bb03621302077c3a906a61854077873b02850996265827709ae1cb410187670faa13543f1825f06a60ea401482db0e82134c400816d09ea005412581e90eee16bc4168115044a1734364821f102602640bf86eb1186185212fc4cb09ae) (ReplayFast.packedGroup 6 0x1fcc02987d9115a039c408405380461fcc00f880f00ba1ff426787e71066224c0b680530816202c21b80b50b2a1e9a05ac02300ba1ff400f880f0f8e1e4434088cf084e099a030c35501f5014e01187f3003e203c02e87fd099e1f9c419889302da2044029825b09e213cc286850f0a2202842a98061064a063c19f840f05ea1e9c14484bd094a109c42889391199017601180b50fb222b402e8810816b008c00f880f1066224c0b68431081e1dac08e87c70f221a0402e8459102206340ff8243037609bc25685cb112202d44138845011601fc37780d903cd0636011801f101e133c3f38833112605b4234843111d60174408840f08b20d1c06082db050e1cec0a18401036e0aec27f818c84ab0e9c1d583530576095419e4013801e004a170c35305760ce216ec2ab12150b4e271861b108a188c2dc81e90a0e01f446342bb853a0a6416e82b5801e004414242b189de228440642a1862a0f82140c5330a76202213ec7d51002085426c82798fc60f341a9834882471f543f183530245099e41e861b011601fc132c8450d76169c4884261852a07bc40084d90fc60d540fdc2d5067a0e0403e85e883df10bc47788c5028a11744764037806600dc1a641e388be0e0a0d2c7fb0fae0b443d2413f8f2e1e5409f87a082e307a42db83650c02033c1a2849c821b119c18440f9916e037e081849c80e70c4408e85b7105a18042e6862f07be1274272806908c20e440e18626806b0514130401f81be007c10481a5011e23442db8855006a0c5c07c8073003e08240d2808f11a216dc42a8035062e03e4416862f12360a2408688e70f3608fc3f4886307f500d60d288d10b6e2154104801f01be00d407c817100e713ac222843b00e6085411f885b04f105c600f8209006a03e40d288d10b6e215406f84e109da246c144810d068613bc13e410d85060c1c17e823f05c20c042348171080103e6227810d09d900d60d288d10b6e215410b8209003e037c07c803509d6111421d82b500e608fc3aa8795027d00d610480df006a13bc0f1403581be085c01a80d189de1da201ac01f018e008c01a820907b2037c0d288d10b6e215404780f903de246c144836501a204740fd84ef0ff608fc3d241fb868608242008171081e128c27787c30e5e1e94158880883df0dcc17e84ed08760b8207cc44f0cd603e20d2c217041200d400f80df0e421d6c3d486650eea069426e843b0f96239c33587cd0f2e04740f787d704ce07a40f3808b00fe051414087cf0292156c48886350ba60a9c272857f04de06ac0fd8265116d0a06270838b08ba094e28286350ba6094a0f7c4ef01bd04361b0836f021907ae0e384e483c7078c40141a58e42136c3e8413f91a220b42e685b706ca023c08e8567034a0064137806904e603d608081ab008100d600f80c7006a082410b871509b613743ae80ed86ae03d2039c7f509b61c9a01dc2fd05c100d606f8035007613ac1ab836b0506082415d82fd0b220b8201dc035003e082415a403581da007c06f84e10046031c104813f023a07bc1ab836b05fa0c1c188803500e60c04079882d0c12119c212892f005a00ec0f481e707e6141425b81c9038601fc0a482810c6a18cc18288b70ac6174c300857f0f0e137c13783c1093900d60f7836b06ae0a0c06f84eb04120bf41708657018e007c09f80ed08d20b4c475803502d205c40e3838b080207ac248828509f2003a0f7c0c701be007c104813f01da13842768445054207ba169c11d11ea0b4c13a43098a0a055c31a807d10d50c1e38d84dd0f310c0639384dd0fb90bf626d81a885c31ca426e87de85771cac26e87e0856b13b449f843b0e56136c3ff413f827e13b421d844f042a09e4150c4db09ba03d213cc7250e52242c0d4c4d90e4504fe1ab8369021b1f6c26e872481db007c06f80c701da07e426d84dd01ea0d5c07cc4ef01f103d627684450876113c10a87df000f001c1a640ed81be082402cc4ef0e5d007e06f80c703ca14bc29c84e90a6a14dc104801f05c203b409f80f50f9a1c9446884db105a1fac317850508ce01643f440f5818e007c06f85350a6e0794297853905c213a4273820901da04fc45687210f5219943ba80f5105a07a40f3808b028a04340bc814908ce23d428281c9038618d445b85d30afd043626d87d10716100422e82f311ea220423e84f90c4903d608e85cd0c5e01a415a84e481db008c397867d0f8603e440487f10fae136c26e811d11a2200c2db82b106ca1e940d780af115d007e10484e709d2037c29c852f0046007c38a87470ed2136c26e87630eba03b43b084670a0a18d42dc81e900fa021c35881570d660e8c1d984250ce61d54155865681db037c29c801f04121c5426e875d09b61d8c2978769004603d43a384e709d203b428286350c5e18cc2dc85dd0c0207a40f3807d010e0514358833d0d6622741c083a307660a243aa86730622195c1ef82a501920aea076c45d08da243c1c5401f8412037c29b853509ce13a429780c7003e1fc43f6872509b613743f587db01da1fa423385050c6a16e40f4807d010e1ac40ab86c107460ecc212879b119222bc1a48657021a003c06240ed803e037c29b82090e4a13743ed84db0fd614d43f6852f0fe2016428286290c6a08942e985b903d2079c03e808b010e01fc35886c10766199c122821f01fa)))) (q (q (q (ReplayFast.packedGroup 6 0x18438d803509c610a4395853d03be128c44b804d08ea062a01ac6230c3616e442281e7006a141206fc03d09a2014c02c82030001018612080de807b03440008053003e1fbc0a1801f09de09a401e853d03be10dc251804d05f900f600f87f9101a19e43c48343080e201c08585050c6a18bc2dc85dd03d221740f3807d0116021c03f81490d92158c2ac85d90b5200c403087a30622109449782bf096e00f40d681ca80c30d54155843d00c20cec32b83a30cb9050e00f84ef101a10c427b84f9057619741fd840108ba18e40a2807d03d9040622e846d07fa056c37540df86aa0aac14a857b0679034600080b30197080c44140b3803e01ce3f184dd0083080c396400180a601cc26684cf09a2034400087570ea219443af87630eba1c54120875500821d8421384e3122e188c30d85b90c5a2114146883d03ce1414283846300fe05241c2859c8103102c3b2404182da10c420784f709f2128c15d876508520b4a000c0d100e6134426784cd00a6010439486710fd61e043db87df023a02cc3ff8001042a1e7c03c807d011601fc07787f5088223ac04085e502ce05540a1840109f2116c15d4081923a0ef41e9887d07020cfc001c4f70575000608e80b3099e13343ef87b70f0219c4268802301021fd4000807d011601fc065882d10e2079c271814907e2000c257855b0a0a23d42d585f50c6a18cc2e9860104de06ac3278561070a015c035878a8167133c26687df0f6e1e04338840b0fea02043cf841d016502061aa829503f50106068807309a2133c0298101008210dc25180df0e4a192438b871d0e661abc2de871b00f2022c03f80ef01021c9a077c42709c6099430d4081894610dc475840f02d2184c27b808109f20aea06fc05301f20106068807309a2010439286490e2e1c74395811d08161c9c0f7871b085202ce271836d0b32188c30d862107220e142e988450c0221dc06f826e808301cc0298101048205b406880410fda1e6c20584290fd2138c21884690c36103c2948643068e07fa020c241004604740598139107a138c2cc807d011601fc311861b0c42174c2dc82a7108a180413781e7005a141428382ff032e0e041c2833f051201043fb878501dd02ce0b6843108d2103c27b84f90a5202cc15d81ff00fa0d1c19e410181a201cc2678053110605b406c87dd081606dc3f040d983de0a0c23440d180a6034403984cd00a60364080805309a2016402980f9886e237a06cc073099a014c06c80f9020313bc40140f980a603e427787f081f313440298059023a04041208139107a1664271808b0c4618842e985b9054e180413781e7005a02ec0d5811d05fe1e3440487fb0f4a07240a480f8817713bc02940418356047427186210c020bfc31182a7005a186c31684d1099e07240c381030b0217d42c582a901760dd406985150081061e24e83dd0f3a12cc1f9413982721fdc21387a0820305b40298431081e12a405984f900fa021c15d8101067d04e621484230f39040619482290469036603984cf00a613bc3f2407380a6007c3df87890cf21d9c3f7811d031e01cc1a181391002136c06c84b1030e1e8c03c808b00fe07340f3814503ea1fe442e8149000612bc2ad85ab0b16244431a85d3054e139413781ab020107d62208266839b007c3df87890cf21fbc029807306861e8c03c807f00fa04742db882d06ca173431784e504de141428381ab05ce0e041c283010ff2244423184710b120b2c2d68101839a015c01e88b480f3047401181e90a8a16bc2db882d007a08941b285cd0c5e033c272826f0a0a141c2b7810103560b9c1c285c3110e01e42288222830f12c400f807306861e243df82610ff2000403e80870d920d54030833b074613dc32e40cb86aa18bc3694001823a008c0f485af0b6e20b411283650b9a18bc272826f0a0a141c2b7891108c606ac1738471070a162416585a10b5a17140e6805700ce095c06580bb00f200040c340d9803e04e440080530ece1fbc0c780730a02047433c87890f7e201c06c807d011601fc0fa87a30622107c16d838107220e1418087f9021618440a48335096d0c0619f829905fb13dc17ac4f90cb90b6e43d851484cf13dc27c82bb080107d600f880700e614041aa82610ff2042c49640d9803e201c28081e9105a18bc282810b04c21e8c10a80d88273014c00f80c703ca04e421b84a311ba086a09cc053003e1d9c3f7818f018e079410d801f00e6201c0dd87a3080e0d0c28086790f12008c0fc816d09be07d4045807f0ac604e413387f9021610940a4883684cf05b421888eb081e14a430a825b818207fa0fac11d016506ee1aa8261055610f41a487f90cae0f4c06b865d0c6a0a3c16185b910620d02039c01f0fc6136426e88010e5a05b403981b7886e05c6251840e816707a42db882d06ca17341ce80ce80e7007c3f184d910021374396816d023a19e43c487bf100e02cc3d18283062205c40398469011601fc0f387f9029224bc06b855b03860724319855f0c020f0c24e40b3803e201c26c880109ba1cb40b68501023a1e243df8261087a1fe408580d711ea18d40df81c3039216e415381e903ce022c0a2814902fa02cc2b9418f803e014c07dc4ef101903660f485b706ca180406781f5093902d60a681c704e9014e00f8023101e224c101805280bb10a441e40538046) (ReplayFast.packedGroup 6 0xfcc03e80870512126c362405d80a6018426684d10e520004011801f004a00f41e680c703ca017440180710fa2023c468883d0b6e20b420b88550c5e246c282828908ba10140af815b02aa1b9c2f2846d123a1ffc10a853b017501c61a9834906960854060829504be111c19e88eb015501860008023003e014c012803d079a0f6403c87f900ba203403087d511a216dc41688550c5e08fc06b87a3100e03c41ad844d063e0f841c0850908ba11c426481d90dd50186030805d00f2007c029880109b61cb433d80010046009401e83cd06520d4c13e834906960204061853b094e113418f806300e20e6c1f04061803e017440680790ff2014c40084db0e5a19ec0008023004a00f41e683d9015a1f5446885b7105a2154317823f01ae1e8c40380f1089a0182056c05d00f2007c029880109b61cb433d80010046009401e83cd06520d4c13e834b0186020429d81d3089a0332040c01f101a1fe400088070216106406b86350c5e16e430481e907e601f4043828909361b2203cc01f00a619ec0008023004a00f41e683d900ba203405a80790faa023c46885b710aa020440380f1093e129c02a80ad07021b2409283e706320bd205dc44106b60c7c1f0838106661424144845d080a0b240bb84c88103007c0008053004600943b3805d101a01e43ea88d1105a18bc2e685af044a023c33c87890f7e140c28383870102217a05ac01f00ba2034029880109b61cb43b3867b0cf21e243df80010046009401e83cd07b213ec00a80790faa023c46885af0b6e20b411288550b9a18bc02a82e3070e020440380f108820182040c0fd0a0a11842c7876f04da046c123888680f30ca4130827c80c314b4415824a80bb007c029802309de0092029c01f00a60794063821a80b323ac309807b09f20c7427b86d880a705b401c807900a6133c02c80610eb61d7404788d10b6e05fc42a8755047e1d8443784a300ba1d92030c16d00c205fc04084a30176032409c80b4819305b42188469054a032416687d2819310c406c842909c620f4311861b0c42174c2dc88450b06079c282814508ba101414482bd05720324259827281b31e5c46885b7105a2154317891b0a0a0a2422e846d07fe1b6a05dc7a50fae2024047805c810301840bf886f0176069404080b5816a20f4205808f0fa502ee21b840e816b031c0bc883c8103105c2074061899e1f943e5808f11a220f42db882d10aa18bc48d8505051211741f787dd10de0ffc25186e308da1f8202cc053099e01e401c800100b21d743b483cd06a60d2403084a9094610243b2805f114d01860b6886f081e1d8421b808080b305b40008059079a0d4c1208349016a190c30d80bb0952128c204806100bf0d4c1e6834b01820d24475805f050d02ee00083530c86186c0b68205081d02d600083cd06a60d24152834b015e1e9405a81e90b6e0d942c180cf021e045436583ab02120ce41f2830f05120a0421482b8816b0d4c03e8087110a1b2a02cc4cf0fca03643ee80590506102c3f084370946104a02cc4cf01b21f741b380b5094601643f040b5887a103a02cc4230219014e03c8039003e203402987d511a216dc42a816d003e016412087a3047e246c3fc828908621004207852904b61cea02cc8d1105a18bc2db8855011e007c02c843d01be218c3a54053803e203402983430652000400f812303d220b431780bb086e10c405a8806817705b405d80df8ff2035c0b8880681770d4c1e6834b01820d24475828709ee017e27c805f05c1014e00f816d101a02ec3d1828308d21fe40298001082210dc403810b01ae18d431785b90c1207a41f9807d010e0a2436483ab067d02ee0b68001003e10f41b384f709f2103c32e85210a4e0e9c15040b581ae1fe203cc039003e008c407881100f21f6404788d1107a16dc416841710aa18bc48d8505051211741f7890680f3008c00f880f099e1f9c0b68001018e07941a9817f0f4e01e4218818d081e11641a583c9014309541704079919e190c30d403989de00e2030c13909c5016600f87a3050608fc23487f880a7105c21284130946201a01cc001003e008c40784cf0fce039c05087410fb10096419880e8033224c4074001803200942688061004a1344000805300721c84047857d071a016201cc2030033009426884cf099a000402980190fd61f6c39287cd02da023c0db87ed107a108c21487e911fa1e6a00cc025099a000401c87d100321d8a01cc0f5004a1344267800100a605b405d82af023a00643eb87cb0f521dd4332813f0f2e01e4045807f01de1f3c2188469081e0a9425187d3016a037c18886e109c616640ad8621037e160c01c817c827f23f439c87cf0946102c3e940f5804a134400087150e42006646885b710aa246c41685cd0c020d94047811d0ace06bc41e827300320bfc13782b700ce03d206fc7d3099e1f2c21180de816b047401280010fa6133c3e58237016a037e21487cf11fa04fa012c01f00a600043ea808f05621fba000c001004a037c26684d10287080c39440dd81ba217206fc01f004a0004020c80109b60102068c1e900fa055a01ec03d099a133c3ef403d8fc613644004025800200f4268802500c3080c3924025807a1344068800100a6031c06f873304061abc030872708161cac21b84a3004a16f4119871b084e245a030c4d10862)) (q (ReplayFast.packedGroup 6 0x5e00b8003004a1cb426e87e309b6200400086a5007200743f78043003e201a021c3cd0cf6128c27c852d09f613dc1a5805b0cba02f418c806307c206c4451401f8006007c3fc803900021a94012872d09b6200426e87e3002e00743f784ef101a1d9c1e689470cf6119c06b86350c5e174c2dc860904de07a4087807d07d202d43d1817f069e0c84059401f800600e400086a5004a1cb426d880109ba1f8c00b801d0fde13bc40683cd0cf6007c25484ab024e0fa44a482eb0cba0e7c42086c901221f5200fc0030072000435280250e5a136c40084dd0fc6005c00e87ef079a19ec29684fb0696016c05e8063037221ba00ec0390006009439684db1002007440384a300a6203400b80010d4a00c43fc8043003e18d42dc885d00ae1baa00fc5071282007c3ea4057886e2092021c039000613e422e85050c6a16e442e86eb091611e432e40318072000c012872d09ba1f8c26d880109f2000435280710a0e18d42dc81e7028a15ac24184750cb9007600187670cf21efc3c48053101a00943968073096213743f184db100200e400e87f90216035c0a781490c6a18bc2e985b90c1201a4050857f03d20dc403e8559016a02143d181bb0fa9007600187670cf21efc3c48053101a00943968073028a13743f184db10020004352803900e2141c31a85d30062007441a4031896213ec40a401d80061d9c029880d004a1cb400086a509ba1f8c03885070c6a174c05086790f7e15fc03483710b3e1e2403985b903d2007431485bb07da00e40c8809d07a6251c1a580af02a204ec0fe40178006009439684dd0fc61d9c26d80010d4a19e43c487bf0072146c05587f900860d641b1835f0faa1e8c3f7828b008220342988807084a0c4400b8827075a18b40f381e9065a0fcc1468149010a078a00bc0010bb617ec15c82c10062005c2ec85d70aee17cc01f8057062619840324043800602ac3fc80390a36010c3f780f10a6614ec406810b01ae18d431785b90c1207a403e80ad016a1e8a056c003004a1cb426d8801087a02b205ac42507e60a24145833d0fa902b6001803900861fbc299880d0a3603c405580250e5a13743f184db1002000435282ab008a06ec19b88e50cae0a8c149865c808700e4277800301561fe4406804301ba1baa021c003004a1cb426d880107b2155401c84a3101a02ac3fc84dd0fc60004352867b03b202b404880410d921e8c45780430e7202ce05e816b00c502b60018039101a000435287d5003e141c31a85b903d201f427b833d06760bc417a40ab8006014c4068039004a1cb426d88010862146c05580f10202141431a85b903ce05141fe840105e60bf2055c00300a6203401c80010d4a009439684db100213743f183d900e2155428386350b72079c0a2856b090611d417a409d892211f432e4081848a0052001c0250002000c10c868909b61a82001c0010006222c3464003804a00e4055821900060274040843b080e000434f869309de1a9c05686990082239c34e40ad868603b2055c039004a000c040843b0002222409988e706ae1a7434c80530d4e00f64a0838d0079014e27780388007027404085350a6e14bc001821900021a9c34e869f0d261a8c02080d708ce109434c863506ae014a001c43b043214bc29b853500021a54347863b0d121a9c34e86a300e605141c5840108ba0a24282862f0bd6000c3a28698800713e4001409d810210e404e8080814309340f0409d88760d8415585bd0a4a0d22040c00104321a2426e869a80f714d429b87ec80e7079c039882d0b9a18bc2bf850504b2141a03cc009001e00442f0407383ce09d44168113023e1734317826d0a0a141c230824d08d6252a021c12b008501c61c687d506b2007a030c3a70cb90176230850307f101560b7841080a716e40684041871a08c440f403d8c6a18bc2dc85eb03ce05d41964039804a00e440784d70e5900e600082190d52135c34440258002082410386a4804710ec2278214803f0e041c9833b013a1b22000c025003e13342688143004a0004011801f09a2032c10180710e3600e439088d10b6e209c42a861b047e1c9c097872b0852138a01cc01f09a200940118001018e032c10180390e5e01c438d81e500ba00f43578727010e109c20581e90e56014c0ef843708ba225a011c025003e080c449401f804a007c02080250002008c00f880f00c21f5403980710f46015416887f880ab007c03087d50002008c407802500e60f3433d84310c0e04d446885b710aa015448d838105121eac03c84a909f2197417683fa80f314fc33d852d09ee13e4117831b0cb901c61ad82dc80c300940008023003e203c29f867b018e079405984ef079a0d4c1a482ab0f4600f4101805d0d92021c0f48061086e128c415822f0a5901863fc880d100e042c212805280bb0d4c09883ab01c1014e1e68353069616d4416883f0c5e0fcc284828907020d04070807b0252031201ec4f709f20282012c01f0046014c0128061099a01743fa803d0fa2023c46885b7105a2154317891b09de200c41e83ef0a0900f60298061099a134439480010046007c012803d079a0d4c1a480370696085406180710a76113418f81d307c20e6c131407180a60004011801f004a00f41e683530692085403084cd09de200c02e87f50ffe205c06b84670c6a18bc2dc860903d2) (ReplayFast.packedGroup 6 0x3fe3148635044a174c110891f04dd023627d808c81fb0bdc1f340fb901a134439740f58032236a021c3af0f25006e281804310ed006600d8039005e0844100801b0072006200dc0010035034e0b1884a804b00e4073401b8072039c00d870f004a091406940ef8e4a13443f740df89a21c92027c211009d036e266870881a7006c01f402580360092046c71309a20052039c4d10e19013e268880c804b13bc27d874c803700e4012801b005f000438840258002006c27d84f709f201cc01281f90dfa191437b87050de619dc08e838d048e092416f887d0a0e18a431a862f0c6608942e982a70bd6180402783df04e600bc03583d7077e16041b8862703ae250c2cb80da805f047401c827300d6160401785f5019e034c154808d034e2352039c00100e500ce27b84f9100e1f8c36480330cb9028e07f818880e7006c37b86450dfa0094121807309f61bcc123824901be03bc38580a3017b133c05e40ef89f213dc33b80330121037e07786ac817b138c266842308521c2438386fb019624a2048c4cf0e05023e219859080e7006c3868209004b006c02484d10036090c42f82470492091437888d1105a18bc04780730c921c5c38e85070122010c28283950d5e1174012846110ee1ebc44340258e5a14dc27c864b0e5613dc36c831901a20f44012407391621bc2024c0010de1010605c812c804b074c429401b8072037c05e8201004a010427b84f90092091c124824508161b6438e87170c921c9c00d80a30da2138c0b18491082e0ff2012c0df004a1d241228072804b0094100804101be19341228725023a0e3410584cd1282138c394862f0c66105c25185eb0c020cb41ef82b3110603b62de871a804b0804076401389ee13e40048025002503be0cf81d7084103b606f80ed0e92091439540ed8082037c121864d048a220c025c4f709f21b6429d83cd006614b435784a30b9e02bc02540338a760f3429680d1094600cc02540d186320ebc06840db81b6061411140d18a5a0f9c253812480970f34436804a817b15b43a7404980920102051c6230c36174c422804308c2140c443887711310216395881b085212a4042871b05220d6c15580d08037071c23685050c6a174c13981150035012606f864c8083037c00a82450129006e282862f0bd618d42d2811b008215e4051819b0092006a051c1830302250c05e40038146000a070c0a302ca07da024c39501c1006e0cd819900360122070c2e50659037e06f803909f6067206fc03909a213ec28940bd817a0b8c44340dd84021b4206cc15903ed034647286d8819b000438340cb8e120aac38140c9852a111c0ae8400803b072400e40a1829a0282062c0010e01030e0e3814d01ed03062398465059502f61c3823c8177080405540b580020162059c0010e0900a6014833a8163045404380b080530ce40148099050902b61ab8006813f0844380406380c6027c055c0010e1901861cd8060814320bc409409f8432024a031c21100c500e600084d7099600e426584d7012b0804108872c807300e4386409380022232042c43110c9020e0da867e80e708043954071838e23dc45d40658e1a018e10786a480bf045404481211255017610c888e80b70804343405984221c3a020c1110081014e0b08568808b18d42dc88d080870e1c283404182360dc2017c02f129900fe100872e807b0804392403984121bc201ac44f0cd500c61cb8848803f15fc0e0893a803b0dc404181e6802f04641c98848800705840fb40018006133400b80010d4213441038728802f000c2688001003e005c00e88830d12192c01a80310e5500d61af83cd094610dc29d81b7105614b40dc88e900c500c600e800309a200c4393801f09de102c39740318006134400e801f1106000434480430e3610a421884ef0e5e00d4271401d840e007c0b681b700021a8c0018001003a1a7c01c840b0d4d0076001800102da005c022801f02fe1a4c214868f0d2a11a415284ef0d4e007434c883d09c6024c30d8621108a160c283832b070e0af4469805d0aea00fa00ec16d10de12a4218805e802f000c26880310e4a007c44180010d12010c38d80390e5e00f43938431006a138c214872b003a128c43781690862220c268835900b2005c1e98654807b000c268803100721c9400f888300021a24021871b0e5e109c02084e30e42186c1ac8642803b00f43904017894621bc0b48359003a184c04a84f7002d00c6103816d008a00e400f800300021a9c018869f081606dc3514031800600e400086a7003e23f4437869309461a8c2148030808b000c2678001040e1a6a021c3630556011421e83370cae0b1c17486d907a60d2201cc4ef003d00c6000869d000600c400f84f909ee000c15d82d280631a641c685bf09c5009627b84f90021007e00184cb0002226a00ec29d013d005e15d833c8007005c00180010d4a09a44454017842e000e00180010d4a009439684dd0fc6005c1af87ef06c61e8c1ac87d50072007c001801d100e000435280250e5a13743f1801706be1fbc01c803101f5007600180010d4a009439684dd0fc6005c1af87ef06c61e8c1ac87d50072007400fc7f9008203ea00ec00300021a94012872d09ba1f8c00b835f0fde1d9c1ac87d509b6200433c87890f7e014c406838d128201cc31781450bd60cb414484310801))) (q (q (ReplayFast.packedGroup 6 0x18bc014403b88da21fa01bc6cb00a21aaa00ec003003a045401d401d8d7a1aac36083690a6e245411d8211088a1b1435681db0d85006601280b5004a00dc0038025003200740348041042201c403f835709ba00f2020c6750f0a1eec108805f0e1500f638186690f5a1de402f401d800e000c35e86af0d8e14d422584ed06ae065200cc00300f6010408a803d003a0224108801900c21f4c48a87ec80c3021c0f485b706ca045400180c7120602dc047806100fd02de05b88bf08921f3205bc215016e1f3405687da816f245448687ca811301ec01e80c70896113c01187d3015a08443f08019017209c2020c6c70896010200ec07b0006111427682110032010408a808703d216dc1b280cf017201841b4801d0fa501863e683570fb500761b489450039010635e89150d81009600386eb0d92203402087f9004a11c408a80a0804b203402087f90dd611c400386c90e5a0224403872d00061f5428d8269018e1fbc078802509b62004251882b009a1644141831f06ce0184459404d8cf60f3427c84f7009a1972059c0db00c313dc0304025804a201a037c2790fa901060038269018e010410d405f810e07a441685cd00de017c3c740418dd61b24406872d02ba010422e846d100e15ac06840418dd6045402080a1838e23ca044c3930a1618d4041c5d3128e1e3a020c0030faa05740fa8806800f01041048006808302ec003c4ef0082001c034c211009101462368088800f001c02080378422020a014c4e500d21632003c00700820844028811d128e09bc03880290002172c42288ab0e0d00a608e826f0b9621140508357006e1414283845d0702075401440a1800219ba044c1c711e901fe29a893e8083001c375872d101a0104055406f89ca172c413884503ce07a425c8147029601fc037405f849e09340e2858d10ae017a020c11d09f60054122826f0b96211402088ab0ff10106122811d04de000c2e588450faa010445d8806808305740538441103a0102041c0010d9d017e13d81e6808313e41fe86390cb9009621b80d0800f13ec00a804100be02cc0388003018e14dc1b480ef122a08ec2228023000e0094041872f0da21bc43948727029a1842041c24509ba1c0c37180a10fb9009622586e9004a0062038c0030189017e108804180061f5439687ef0756000438680a709ba1f8c1a9833a8077084402080b3018e14dc48a836901de10ec2228023000e00ea020c00304d21b843eb888108da23ca01ec7210e4a1cac2258914804b105c225844510121fdc3058838803b1f2c02081e880331c04382870b06d2112c14d4003800600e40178201000600e42218019000600e40174019800600e40ce4003800600e401e80d301ce006200dc0010e1500660018019000601c200cc70501ea1c3a001c0250412009429b80030036020c01e80ef01be09dc0708089022a006426e87170c921c74378871b0e5603ec393805f125602dc2f785d30b7209ac0e1801c81f7006424786d1038e242413540e1803202c438140df804a03bc10a80e08037009429b8003007a006c0e7872f11ce06f200dc02501de006c06f4083804a023c04180e0807b0844012403189a200f43824025800600c401280fb0002080438740fd807e1c3a018c0390006039c08a801901fa045400c8031101903f626880310e5d03ee08a80190061013618c84a3086e013429684bf020a03f2042c0850fc503b6268872a817b1344393404589ba1f8a001c03901ce000c022805080e31fc400c81a280a30004387404580060114104807100021bf432286f70e1a1c2c05e801900a101c607c807081b714ec0e840518c46186c2e9884500a101c600080db0e190116001807101da034c00dc019011e03ec37887170c921c7439589050b9609bc1368111008a006a07dc0010c8e0e3c337408f8106023a076c0ed01a603be1b7844f053503b606980df842a243406f81a90e51037e00080de81c3243401d40df89b61c22069c0f5016501c6055804389a20122019c0010d59000e1088003040203ec0198043009713443574043899e01c411c804b00860c8a038c0f501bd010e29d80428097006426886d100e21caa021c3cd0032012c27c84f70a52134432586d901a6010c22e810f011b2134282404b89a2012a019c6c90e5a08b411c86eb09ba006400a88db0fde00e439688fb01e2201c364867b0fc60f3401984f909ee19740218125037206dc06840338032236c01987ee8007080400184cf0006021626e872c80a309bc13681110035000e07d8051011a006446d800309a21c8c38b86490e3a1c9429d872b081601c439386d101c2138c20b8085085203b440d40e18032188c30d85d3108a0382001c0510a461cb400c88db00061fba070c26d0f0e006a068c4db1001014607d801911b603bc0468019065213e427b80510a5214ac07f872d0c961abc36c80d10a0a1174069872b081601c439386d101c2042207fc01909a20ca433d86c90cba0344282845d01a6201c08588fb01c2042437540d380860c6408284c481a30ebc31a80ff0ba60bbc113826e80a313dc27c80190652000c391872d0c961abc36c83cd01a21cac20580710e4e1b4407081630922034a001c08d0032134427b84f906521b24019865d096223ec1d786eb0006014407f850508ba042c084c16301a7034c0d9817b053d) (ReplayFast.packedGroup 6 0x2205bc0b701720022053c0550f11009601c8025005d021e043802e811f023c01740a380020072025c4ef0095007600e870c80e701cc3784083814e0062029c8451155012e01c802e8067020c00cc03300321b24100804a802302bc051400980220022007c7150e42000c3444009801e002402940c582320e4c075878e80a7001c30b40138026014a028c05100a5017e02f805280af015c029402d805a014a01dc1910075030e06c80528183168c02940bb8ad2014a05cc47d00a502de2488052816b11e402940b38916014a058c22b00a502be0ec8052815b056402940a58472014a015c02b100e0004385820101d9021602d88a480ff016c344407b83ba014a034c06900fd016e000805a80f3084400e405584220086000801c8017007438684d100161bc438080030159002e0578417003a1c342658711099a133c26880590de2021437d800b01960d541e9807900aa01ec33b80050c060b0c01080a4810b00743868429010a1c2a057c01d09c61c32039c01d00e501760018686803b085c37a80390e22138400e805c815b081c34340ab89a2080c024408b81761cb201ec08b007902a604c833a80a7014c43c800104021b3a029c6eb042e086436a86850072014a04ec067012e0272017c02f0402224c0ce40a5858e0ba41624071814a0312030c07100c1004e00984c4814b08443ea84d104021c82051c44d0145014e00e86ee803f014c00f408b84221d9c100889e80ef022c0448030801701dc00540a3812e1322029c0010dfa014c3df84d104021c7204fc3d90aa900c61f08030813b0fac018409b873600c204cc3530061025e18f803081230f2c018408f879a00c2045c319006102261d38030810f14ec0184083875600c203ac5370061019e1b3803080bf056c043405384321a5427082170eae00e400e87c680a302a4029403180021c1401882110fdd00c600080308057138410b82190eca1a8c01c801d10150016002805e8027001403a400b86aa0d22003c005059e0b5c16c80070c32002c32e84cb0111002e270800a800f001c00282cf05ae0a1c26585df0026001426580010c06000c156802b04fe0b64311861b0ba60a9c422808300fa025c2f18115071209cc13780d5019e06fc0d582430146019c05780510aca087412285050c26117406081ff0b8e05040f881f30341020e00280030bee1a2c30f401389c6134426686130106004a003c5010072001c2ef408989de177a028c0050bbe0b3c333402380de01c402840138026008a043c8350045021607c8022810724a4011405780ae008a02ac055004501fe2de802280f7238401140798cae008a03bc2ab004501c60b6802280df10dc011406b8862008a034c43500450186207802280a31044011400d8946008a005c039003a177a002c06900a219ec006800500160184307801d043218f2030c06100a3134402882010c9501a601c868280c3085c33d4023804600043844023841a1d8c0118039100a20041098060804708042688728802f008c00b406189c20074350404180821d9a02fc297051e0ad202cc001012101460008646809b000c063801d0fb21f9c01a880e8083084401e4035841200d201ec0010de900b604d856880470e4c2df803d0322008c27281ab07260474271856f0e7e18d4319830302060a9c300802d07be01ac25a8822807b008c27281ab0726132c08e803d038a133c268856f0e7e18a431a830302060894153859b005a16042e185f505520de4111819301d100f639986cf09a2037201dc7610ed222ac36a4013882e13dc0078009002201e414384230b22004a01bc4d1007d006e45d801a804b000c0628201003a000c2688720803b13bc003c001003a0824012801d000e01f427d8015006e031c01a86b10a6e0e0410886f10e1e1c14122884e800f007400380588047172c422856e800f0074012800709f600540118037842219bc3784023818e0d5c01a807f0a6e008c10886f10e0a00a4356402386ae008c358838104221bc43828245023a09bc48085d080470d5c06380a7014a15ec04c86f10e161c140118287048a04740a9826f0b9617342e8884501e6180406b82f90e0e227437d403586ae00d411d84ed042a11140564025803a0004001809e803b13bc05d880d003a000c3ea87890f7e19e400381910a361cb401d84fb002a091401b826f0e1a172c0ac8585108a009436487f901ae00a4078403b80061f5408a86c9015605642c2401d8176007201bc26f0b92172c1128827108a087c11081e903ce141c282813d08a201dc1bb808b0b3900762778085000e09a4063801d0435009627c84f7013a0aec201401d901a1cb400187d5003a201c01b810b004a0454129403780061f540ac8037022a00ec3f7803d01921e8a01ec393022a1454041860480770d0c00187d500de251c01d821508620404046403b888e227201bc0250fa900763ea872d003a1fbc012885f0053091400b402582b216143644007804a082400340258176001a00ec3430faa01bc059804d042900661088032800f13bc0038003004a0064258801d07b2047401b80290fae1bb439781c703d617342e880f30c02084438780c3010e03dc3fd8117028a11143f2835705f21e9416a829501c6101417b849480530e4c01d86d1072600ec36e86d70c8208443678087016207a441d882d0b96)) (q (ReplayFast.packedGroup 5 0x1c2688011099a003403480308023210c21380531225001e003802d0091001605e80170006001421180110032007c0b986a6803f108c491801f09621344100804d023a1a2200fc1730d0d006600b80bd0846000c271861b108a00ea008c0170006004405e40178006001405e804100aa20340458471002e024c08e8045048a023200bc0bd000a000c0208055014e02e4406808b041e007442e882d0bce17343178391070a118c00f401589b6022a001c0c90005001e26880a280070004001870f007e0004027870e800700f4011800300e200140008033005601540578007002e006400a86f1005b1334014c06f001a018200ac00300e2031c00c802e800f000c0388001003a022c05680190052005406e80b100a200b405d800700fa030402380c4806700f400280bd0046000c038800108ce00cc00b8019006900ce2588001003a084404f80db011500be02a81f90435008e031806d01090016002820300460014013c20d0085008e06c80048027033c32e400581920012008c92311510016000801301fa004c01e8011005e031c05e805b004e045400280330046013623880a1005500ce0028471000200d2002c0c7000a102c0158023810e01ec01840058002031c37880330056021c03d80050e0600ac14184d9004500ce00080570015009e008805b0066009c04180a9006308044414027806200f400080bd004e002a018c011007a000405e805b003200d422e84670056021c2668030806b23c4005402f805e004c03f402f841e004402c805a80271344008c0110a02004c0514011806a00bc033803d0002007410886a5101a00441a1804d01e223ec022c0cb002900be01780358002025400e402f80ce016c01e8011068600bc352880d0002013400e8019010e0454085808d01ba0202017c02f00690046000801d04220112002c005016a004200cc0190106030a02dc03d00e2000c03a805b00e2000c45280710006024a03ac06700db081c107804280cf083c051405788ce23c2007c4d1001d00c6006805680270844064880c801303440678008800b019c04b800500ee026c01840058122022404e8097020e01d4048806d0026034c06b800501660bea03dc08f013201dc06780d101ad004e009807b01ad016602c8043017e029205ec0bd0199037612880ca817b08443fc82010179036e26e804c81b3083405140d7801219ca06ac20d0039029604c808f0695004e05a801280eb039409b4019814a0062017c075005d034e24f802e801b003401740d189f200ba067c4f7005d032e27d802e819313bc017404d8072013205cc0550cf10226044800881230244017409b8136) (q (ReplayFast.packedGroup 3 0xe0108001800208040024001800a081c004800300e20004003400984060012003c05d0de9001600381e5000a000c1068065004a1d9a003c0a3000b010c013820f001e000e025800100f2001410080050e1e001c10386f50016186c4228003007200a400d400380061bd401c80d1016e017a003c203000b00140398007041e00e4346800300d605742008299001100160068039003a000c035815d08020a64002400d800e01cc2658003018e01ac0ae8401053213440048714800f0354268825c800700e4001400581a2004a001c005014602ac0014005841a000e0648003017a005c002802b000e000401b870e800f) (ReplayFast.packedGroup 0 0x1540008015099a000600182110001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461122 : (runProg 6 (evenMask 217) (s2461122,get4 s2461122 0) p2461122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h44 h58 h59 h64 h84 h92 h122 h125
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461122 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4159,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 (R u84 Z1422 84) 92),(R (R Z2591 u113 113) u122 122),Z3762⟩,⟨Z444,(R u37 (R u1 Z1666 1) 37),Z2790,Z3937⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1971 7) 37),Z3158,Z4025⟩,⟨Z1028,Z2329,Z3386,Z4093⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2655,Z3863⟩,⟨Z482,Z1761,Z2836,Z3955⟩,⟨Z785,Z2055,(R u125 Z3239 125),Z4041⟩,⟨Z1124,Z2361,Z3525,Z4110⟩⟩,⟨⟨(R Z164 u20 20),Z1547,(R u84 Z2686 84),Z3901⟩,⟨Z535,(R Z1844 u44 44),Z2907,Z3973⟩,⟨(R u65 Z849 65),(R Z2169 u122 122),Z3301,Z4057⟩,⟨Z1184,Z2388,Z3593,Z4127⟩⟩,⟨⟨(R u71 Z332 71),Z1597,Z2755,Z3919⟩,⟨Z631,(R u37 Z1907 37),Z3052,Z4008⟩,⟨Z907,Z2257,Z3325,Z4073⟩,⟨(R u84 Z1227 84),Z2482,Z3658,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4163,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u84 Z1429 84) 92),Z2626,Z3778⟩,⟨Z453,Z1712,Z2794,Z3943⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3183 u30 30) u58 58) u61 61),Z4029⟩,⟨Z1054,Z2339,Z3425,Z4097⟩⟩,⟨⟨(R u65 Z70 65),Z1529,Z2664,Z3873⟩,⟨Z486,Z1791,Z2843,Z3959⟩,⟨Z794,Z2117,(R u125 Z3252 125),Z4045⟩,⟨(R u7 Z1132 7),Z2367,Z3546,Z4114⟩⟩,⟨⟨(R Z269 u5 5),Z1556,Z2690,Z3905⟩,⟨Z557,Z1870,Z2911,Z3977⟩,⟨Z873,(R (R Z2217 u105 105) u123 123),Z3305,Z4061⟩,⟨Z1202,Z2409,Z3614,Z4131⟩⟩,⟨⟨(R u7 Z341 7),Z1606,Z2766,Z3923⟩,⟨(R Z676 u30 30),(R u101 Z1932 101),(R u92 Z3097 92),Z4013⟩,⟨(R u84 Z947 84),Z2261,Z3333,Z4077⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2486,Z3708,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4167,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 (R u84 Z1435 84) 92),(R (R Z2644 u113 113) u123 123),Z3827⟩,⟨Z459,Z1750,Z2798,Z3947⟩,⟨Z764,Z2028,(R u125 Z3188 125),Z4033⟩,⟨Z1076,Z2343,Z3437,Z4101⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1539,(R u84 Z2677 84),Z3877⟩,⟨Z496,Z1818,Z2859,Z3964⟩,⟨Z800,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3292,Z4049⟩,⟨(R u71 Z1163 71),Z2372,Z3564,Z4119⟩⟩,⟨⟨Z293,Z1560,(R u37 Z2710 37),Z3909⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1892 101),(R u59 (R u57 Z3003 57) 59),Z4000⟩,⟨(R Z887 u20 20),(R (R Z2222 u105 105) u123 123),Z3314,Z4065⟩,⟨Z1212,Z2418,Z3618,Z4135⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1631 u28 28) u64 64),Z2771,Z3929⟩,⟨Z693,(R u101 Z1936 101),(R u125 (R u121 Z3136 121) 125),Z4017⟩,⟨(R u92 (R u84 Z998 84) 92),Z2269,Z3341,Z4082⟩,⟨(R u92 Z1326 92),Z2554,Z3742,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 (R u84 Z1440 84) 92),Z2648,Z3857⟩,⟨Z473,Z1755,Z2806,Z3951⟩,⟨Z774,Z2051,(R Z3210 u122 122),Z4037⟩,⟨(R Z1098 u30 30),Z2354,Z3452,Z4106⟩⟩,⟨⟨Z141,Z1543,Z2681,Z3881⟩,⟨Z503,(R Z1839 u44 44),(R Z2884 u64 64),Z3968⟩,⟨Z811,(R (R Z2164 u105 105) u122 122),Z3297,Z4053⟩,⟨(R u71 Z1172 71),Z2376,Z3570,Z4123⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1581,(R u125 (R u101 Z2740 101) 125),Z3914⟩,⟨Z599,(R u101 Z1899 101),(R u59 (R u57 Z3013 57) 59),Z4004⟩,⟨(R u84 Z901 84),Z2253,Z3319,Z4069⟩,⟨(R u84 Z1221 84),Z2435,Z3651,Z4139⟩⟩,⟨⟨(R u1 Z398 1),(R u92 Z1639 92),Z2783,Z3933⟩,⟨Z703,(R u101 Z1941 101),(R u125 (R u121 Z3143 121) 125),Z4021⟩,⟨(R u92 (R u84 Z1011 84) 92),(R u37 Z2291 37),Z3373,Z4087⟩,⟨Z1341,(R Z2567 u58 58),Z3757,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 (R u84 Z1425 84) 92),(R (R Z2592 u113 113) u122 122),Z3763⟩,⟨Z446,(R u37 (R u1 Z1672 1) 37),Z2791,Z3938⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4026⟩,⟨Z1032,Z2330,Z3388,Z4094⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1472 u25 25) u30 30) u61 61),Z2658,Z3864⟩,⟨Z483,Z1763,Z2837,Z3956⟩,⟨Z787,Z2056,(R u125 Z3241 125),Z4042⟩,⟨Z1126,Z2362,Z3530,Z4111⟩⟩,⟨⟨Z185,Z1553,Z2687,Z3902⟩,⟨Z538,Z1865,Z2908,Z3974⟩,⟨(R (R Z859 u89 89) u113 113),Z2170,Z3302,Z4058⟩,⟨Z1191,Z2389,Z3610,Z4128⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1598,Z2758,Z3920⟩,⟨Z635,(R u37 Z1910 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4009⟩,⟨Z908,Z2258,Z3327,Z4074⟩,⟨Z1228,Z2483,Z3663,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1430 92),Z2627,Z3780⟩,⟨Z454,Z1726,Z2795,Z3944⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4030⟩,⟨(R Z1072 u69 69),Z2340,Z3427,Z4098⟩⟩,⟨⟨Z88,Z1531,Z2674,Z3874⟩,⟨Z487,Z1799,Z2850,Z3961⟩,⟨Z795,Z2135,(R u125 Z3253 125),Z4046⟩,⟨(R u7 Z1137 7),Z2368,Z3550,Z4115⟩⟩,⟨⟨Z287,Z1557,(R u84 Z2691 84),Z3906⟩,⟨(R Z567 u28 28),(R u37 (R Z1888 u5 5) 37),(R u59 (R u57 Z3000 57) 59),Z3978⟩,⟨Z881,(R (R Z2219 u105 105) u123 123),Z3307,Z4062⟩,⟨(R Z1203 u20 20),Z2411,Z3615,Z4132⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1627 u28 28) u30 30),Z2767,Z3925⟩,⟨(R Z678 u30 30),(R u101 Z1933 101),(R u92 Z3098 92),Z4014⟩,⟨(R u84 Z950 84),Z2263,Z3335,Z4078⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2487,Z3710,Z4148⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1436 92),(R Z2645 u123 123),Z3829⟩,⟨Z460,Z1751,Z2799,Z3948⟩,⟨Z768,Z2029,(R u125 Z3192 125),Z4034⟩,⟨Z1079,Z2345,Z3439,Z4102⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1540,Z2678,Z3878⟩,⟨Z497,Z1830,Z2875,Z3965⟩,⟨Z802,(R (R Z2142 u41 41) u58 58),Z3293,Z4050⟩,⟨(R u71 Z1167 71),Z2373,Z3566,Z4120⟩⟩,⟨⟨(R Z294 u69 69),Z1562,(R u101 Z2729 101),Z3910⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1895 101),(R u59 (R u57 Z3010 57) 59),Z4001⟩,⟨(R u84 Z891 84),Z2250,Z3315,Z4066⟩,⟨(R u84 Z1215 84),Z2420,Z3619,Z4136⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2773,Z3930⟩,⟨Z695,(R u101 Z1937 101),(R u125 (R u121 Z3137 121) 125),Z4018⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2271,Z3351,Z4083⟩,⟨(R u92 Z1328 92),(R (R Z2562 u49 49) u58 58),Z3753,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u92 Z1443 92),Z2649,Z3859⟩,⟨Z476,Z1756,Z2807,Z3952⟩,⟨Z775,Z2052,Z3211,Z4038⟩,⟨(R Z1100 u30 30),Z2356,Z3458,Z4107⟩⟩,⟨⟨Z156,Z1544,(R u84 Z2682 84),Z3895⟩,⟨Z519,(R Z1840 u44 44),(R Z2885 u64 64),Z3970⟩,⟨(R u1 Z814 1),(R (R Z2166 u105 105) u122 122),Z3298,Z4054⟩,⟨(R u71 Z1175 71),Z2379,Z3572,Z4124⟩⟩,⟨⟨(R u71 Z320 71),Z1582,(R u125 (R u101 Z2746 101) 125),Z3915⟩,⟨(R Z621 u5 5),(R u101 Z1901 101),(R u59 (R u57 Z3014 57) 59),Z4005⟩,⟨(R u84 Z903 84),Z2254,Z3321,Z4070⟩,⟨Z1223,(R (R Z2458 u44 44) u64 64),Z3653,Z4140⟩⟩,⟨⟨(R u65 Z415 65),(R u92 Z1651 92),Z2784,Z3934⟩,⟨Z704,Z1957,(R u125 (R u121 Z3144 121) 125),Z4022⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u101 Z2304 101),Z3382,Z4089⟩,⟨(R u59 Z1360 59),(R (R Z2588 u113 113) u122 122),Z3759,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4161,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1427 92),(R Z2593 u122 122),Z3764⟩,⟨Z450,(R u101 (R u65 Z1692 65) 101),Z2792,Z3941⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4027⟩,⟨Z1041,Z2332,Z3390,Z4095⟩⟩,⟨⟨(R u65 Z66 65),Z1487,Z2659,Z3866⟩,⟨Z484,Z1765,Z2839,Z3957⟩,⟨Z788,Z2057,Z3245,Z4043⟩,⟨Z1127,Z2365,Z3534,Z4112⟩⟩,⟨⟨(R u84 Z187 84),Z1554,(R u84 Z2688 84),Z3903⟩,⟨Z540,Z1868,Z2909,Z3975⟩,⟨Z864,(R u59 Z2189 59),Z3303,Z4059⟩,⟨Z1196,Z2392,Z3612,Z4129⟩⟩,⟨⟨(R u7 Z339 7),Z1600,Z2762,Z3921⟩,⟨Z652,(R u37 Z1912 37),Z3095,Z4010⟩,⟨Z910,Z2259,Z3328,Z4075⟩,⟨Z1288,Z2484,Z3665,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4165,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1431 84) 92),(R (R Z2641 u113 113) u123 123),Z3783⟩,⟨Z455,Z1728,Z2796,Z3945⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z2000 71) 101),(R u125 Z3186 125),Z4031⟩,⟨(R Z1073 u69 69),Z2341,Z3433,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1532,Z2675,Z3875⟩,⟨Z490,Z1813,Z2856,Z3962⟩,⟨Z798,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3262 u123 123),Z4047⟩,⟨(R u7 Z1139 7),Z2369,Z3551,Z4116⟩⟩,⟨⟨Z288,Z1558,(R u84 Z2692 84),Z3907⟩,⟨(R Z568 u44 44),(R u101 Z1889 101),(R u59 (R u57 Z3001 57) 59),Z3979⟩,⟨Z882,(R (R Z2220 u105 105) u123 123),Z3308,Z4063⟩,⟨(R Z1205 u20 20),Z2414,Z3616,Z4133⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2768,Z3927⟩,⟨Z683,(R u101 Z1934 101),(R (R Z3099 u122 122) u123 123),Z4015⟩,⟨(R u84 Z952 84),Z2264,Z3337,Z4079⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z2541,Z3713,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 (R u84 Z1437 84) 92),(R (R Z2646 u113 113) u123 123),Z3830⟩,⟨Z470,Z1752,Z2803,Z3949⟩,⟨Z770,Z2048,(R u125 Z3193 125),Z4035⟩,⟨Z1083,Z2346,Z3443,Z4103⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1541,Z2679,Z3879⟩,⟨Z499,Z1831,Z2878,Z3966⟩,⟨Z804,(R (R Z2143 u44 44) u58 58),Z3295,Z4051⟩,⟨(R u71 Z1169 71),Z2374,Z3568,Z4121⟩⟩,⟨⟨(R Z296 u69 69),Z1563,(R u125 (R u101 Z2734 101) 125),Z3912⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1896 101),(R u59 (R u57 Z3011 57) 59),Z4002⟩,⟨(R u84 Z894 84),Z2251,Z3316,Z4067⟩,⟨Z1217,Z2432,Z3620,Z4137⟩⟩,⟨⟨Z386,(R u92 Z1637 92),Z2780,Z3931⟩,⟨Z701,(R u101 Z1938 101),(R u125 (R u121 Z3138 121) 125),Z4019⟩,⟨(R u92 (R u84 Z1005 84) 92),(R u37 Z2278 37),Z3353,Z4085⟩,⟨Z1331,(R (R Z2563 u49 49) u58 58),Z3754,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1447,Z2652,Z3860⟩,⟨Z479,Z1758,Z2811,Z3953⟩,⟨Z777,Z2053,(R u59 Z3230 59),Z4039⟩,⟨(R Z1102 u30 30),Z2358,Z3488,Z4108⟩⟩,⟨⟨Z159,Z1545,(R u84 Z2683 84),Z3896⟩,⟨Z526,(R Z1842 u44 44),Z2894,Z3971⟩,⟨(R u1 Z817 1),(R (R Z2167 u105 105) u122 122),Z3299,Z4055⟩,⟨Z1177,Z2382,Z3589,Z4125⟩⟩,⟨⟨(R u71 Z321 71),Z1588,Z2753,Z3916⟩,⟨Z628,(R u101 (R Z1904 u69 69) 101),(R u59 (R u57 Z3015 57) 59),Z4006⟩,⟨(R u84 Z905 84),Z2255,Z3322,Z4071⟩,⟨Z1224,(R (R Z2460 u44 44) u64 64),Z3654,Z4141⟩⟩,⟨⟨Z440,Z1656,Z2786,Z3935⟩,⟨(R u7 Z707 7),Z1958,(R u125 (R u121 Z3149 121) 125),Z4023⟩,⟨(R u84 Z1019 84),(R u125 (R u101 Z2310 101) 125),Z3384,Z4091⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R Z2589 u113 113) u122 122),Z3760,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4162,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u84 Z1428 84) 92),Z2594,Z3776⟩,⟨Z452,(R u101 (R u65 Z1698 65) 101),Z2793,Z3942⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z4028⟩,⟨(R Z1046 u5 5),Z2335,Z3424,Z4096⟩⟩,⟨⟨(R u65 Z69 65),(R Z1494 u89 89),Z2661,Z3868⟩,⟨Z485,Z1773,Z2841,Z3958⟩,⟨Z791,Z2059,(R u125 Z3251 125),Z4044⟩,⟨Z1128,Z2366,Z3545,Z4113⟩⟩,⟨⟨Z247,Z1555,(R u84 Z2689 84),Z3904⟩,⟨Z546,Z1869,Z2910,Z3976⟩,⟨Z869,Z2205,Z3304,Z4060⟩,⟨Z1197,Z2408,Z3613,Z4130⟩⟩,⟨⟨(R u7 Z340 7),Z1603,Z2764,Z3922⟩,⟨Z654,(R u37 Z1913 37),(R u92 Z3096 92),Z4012⟩,⟨(R u84 Z945 84),Z2260,Z3331,Z4076⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2485,Z3670,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4166,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u84 Z1434 84) 92),(R (R Z2642 u113 113) u123 123),Z3823⟩,⟨Z456,Z1749,Z2797,Z3946⟩,⟨Z758,Z2011,(R u125 Z3187 125),Z4032⟩,⟨(R Z1075 u69 69),Z2342,Z3434,Z4100⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1534,Z2676,Z3876⟩,⟨Z493,Z1814,Z2858,Z3963⟩,⟨Z799,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3291,Z4048⟩,⟨(R u71 Z1158 71),Z2370,Z3563,Z4118⟩⟩,⟨⟨Z290,Z1559,(R u84 Z2693 84),Z3908⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1890 101),(R u59 (R u57 Z3002 57) 59),Z3999⟩,⟨Z884,(R Z2221 u123 123),Z3313,Z4064⟩,⟨(R u84 Z1209 84),Z2415,Z3617,Z4134⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2770,Z3928⟩,⟨Z690,(R u101 Z1935 101),(R u125 (R u121 Z3132 121) 125),Z4016⟩,⟨Z958,Z2266,Z3339,Z4080⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2553,Z3715,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 (R u84 Z1438 84) 92),Z2647,Z3854⟩,⟨Z472,Z1753,Z2804,Z3950⟩,⟨Z771,Z2049,Z3198,Z4036⟩,⟨Z1089,Z2348,Z3446,Z4105⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1542,(R u84 Z2680 84),Z3880⟩,⟨Z500,Z1834,(R Z2880 u64 64),Z3967⟩,⟨Z805,Z2158,Z3296,Z4052⟩,⟨(R u71 Z1171 71),Z2375,Z3569,Z4122⟩⟩,⟨⟨(R u7 Z304 7),Z1579,(R u101 Z2736 101),Z3913⟩,⟨(R u92 Z588 92),(R u101 Z1898 101),(R u59 (R u57 Z3012 57) 59),Z4003⟩,⟨Z899,Z2252,Z3317,Z4068⟩,⟨(R u84 Z1220 84),Z2434,Z3645,Z4138⟩⟩,⟨⟨(R u1 Z392 1),(R u92 Z1638 92),Z2781,Z3932⟩,⟨Z702,(R u101 Z1939 101),(R u125 (R u121 Z3142 121) 125),Z4020⟩,⟨(R u84 Z1008 84),(R u37 Z2285 37),Z3359,Z4086⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z2565 u49 49) u58 58),Z3756,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2653,Z3861⟩,⟨Z481,Z1760,Z2834,Z3954⟩,⟨Z778,Z2054,(R (R Z3235 u61 61) u64 64),Z4040⟩,⟨Z1123,Z2359,Z3489,Z4109⟩⟩,⟨⟨(R Z162 u20 20),Z1546,Z2684,Z3898⟩,⟨Z529,(R Z1843 u44 44),Z2906,Z3972⟩,⟨(R u65 Z843 65),(R (R Z2168 u105 105) u122 122),Z3300,Z4056⟩,⟨Z1182,Z2383,Z3591,Z4126⟩⟩,⟨⟨(R u71 Z331 71),Z1589,Z2754,Z3918⟩,⟨Z629,Z1905,(R u59 Z3024 59),Z4007⟩,⟨(R u84 Z906 84),Z2256,Z3323,Z4072⟩,⟨(R u84 Z1226 84),(R (R Z2461 u44 44) u64 64),Z3656,Z4142⟩⟩,⟨⟨Z443,Z1659,Z2788,Z3936⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1962 7) 37),(R u125 (R u121 Z3150 121) 125),Z4024⟩,⟨Z1023,(R u125 (R u101 Z2316 101) 125),Z3385,Z4092⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z2590 u113 113),Z3761,Z4158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461122 ok2461122)
