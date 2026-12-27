import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2440171 : Store4 := (node (node (node (node (node (lf 1204357) (lf 483379) (lf 130307497435301) (lf 1204357)) (node (lf 99516071190675) (lf 104465954111648) (lf 1067481769849749676) (lf 99516071190675)) (node (lf 4228112407) (lf 14698602707) (lf 69827176415294) (lf 4228112407)) (node (lf 127005338427555) (lf 1810525) (lf 117659824472116) (lf 127005338427555))) (node (node (lf 92919001325701) (lf 4228276247) (lf 9076843046387410583718) (lf 92919001325701)) (node (lf 7822122132367603810436) (lf 1026932878649892996) (lf 59380607877168) (lf 7822122132367603810436)) (node (lf 10805829789) (lf 990910679573102740) (lf 3277119) (lf 10805829789)) (node (lf 102816082665643) (lf 139103322218653) (lf 1736788) (lf 102816082665643))) (node (node (lf 918828892453707908) (lf 1126004372998078618) (lf 57731139051561) (lf 918828892453707908)) (node (lf 119309428007061) (lf 8560262142083443769540) (lf 16577781975) (lf 119309428007061)) (node (lf 11476967587) (lf 6510288983) (lf 92369446043676) (lf 11476967587)) (node (lf 792728653582860428) (lf 140202833862871) (lf 139652204838996) (lf 792728653582860428))) (node (node (lf 10134659219) (lf 11732696719070832476190) (lf 16040943787) (lf 10134659219)) (node (lf 837756402579759250) (lf 13758931085) (lf 2072701) (lf 837756402579759250)) (node (lf 99517413531813) (lf 119311441666201) (lf 109962437656616) (lf 99517413531813)) (node (lf 16040583343) (lf 9445746397716005126304) (lf 16040583343) (lf 16040583343)))) (node (node (node (lf 9463472261) (lf 12550824099) (lf 1044961022799544484) (lf 9463472261)) (node (lf 117110136283283) (lf 1153025970560958624) (lf 7449927727) (lf 117110136283283)) (node (lf 12819112095) (lf 1744981) (lf 9445881521099733975230) (lf 12819112095)) (node (lf 1384489) (lf 68725718556701) (lf 138550545711156) (lf 1384489))) (node (node (lf 110511187435657) (lf 4161060886) (lf 7047274597) (lf 110511187435657)) (node (lf 5838675991) (lf 15436792007) (lf 2023651) (lf 5838675991)) (node (lf 15100813471) (lf 5906292758) (lf 85772107743256) (lf 15100813471)) (node (lf 129205167038635) (lf 139103053652125) (lf 1884262) (lf 129205167038635))) (node (node (lf 1433759) (lf 33539064504349) (lf 7047028777) (lf 1433759)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 8389615675) (lf 7969822186296669536392)) (node (lf 8338730055520019054755) (lf 6510288981) (lf 109961632350236) (lf 8338730055520019054755)) (node (lf 1062944631225090188) (lf 122610245099679) (lf 139652339056726) (lf 1062944631225090188))) (node (node (lf 10403111059) (lf 17114325167) (lf 1941613) (lf 10403111059)) (node (lf 51129237069845) (lf 1712209) (lf 68727664771132) (lf 51129237069845)) (node (lf 125906229469349) (lf 123709622395033) (lf 125355600674856) (lf 125906229469349)) (node (lf 3288702993) (lf 15772459235) (lf 3288702993) (lf 3288702993)))) (node (node (node (lf 13221601413) (lf 32988906012708) (lf 7382827111) (lf 13221601413)) (node (lf 99516071190661) (lf 125908377215173) (lf 139654017663206) (lf 99516071190661)) (node (lf 12819095703) (lf 50583441154068) (lf 141304359002337) (lf 12819095703)) (node (lf 97318121808009) (lf 139103053766869) (lf 116560715481146) (lf 97318121808009))) (node (node (lf 900803498022609028) (lf 101716973658265) (lf 7047274537) (lf 900803498022609028)) (node (lf 86871620378770) (lf 468422745127460872) (lf 2056403) (lf 86871620378770)) (node (lf 10805813393) (lf 9076798002144061571222) (lf 1245208) (lf 10805813393)) (node (lf 1053937981860438178) (lf 9298167940976811278492) (lf 117661166649416) (lf 1053937981860438178))) (node (node (lf 10805715085) (lf 33538661785629) (lf 128108474212521) (lf 10805715085)) (node (lf 102815008792731) (lf 1925339) (lf 16980599003) (lf 102815008792731)) (node (lf 55528894308389) (lf 6510288969) (lf 125354795368476) (lf 55528894308389)) (node (lf 11879702695) (lf 436900847076180000) (lf 138553766936676) (lf 11879702695))) (node (node (lf 14161240211) (lf 1144019321196232862) (lf 68726792429613) (lf 14161240211)) (node (lf 86322065875085) (lf 123709085556937) (lf 1153060609606910172) (lf 86322065875085)) (node (lf 125905692565637) (lf 16846135515) (lf 98967589650476) (lf 125905692565637)) (node (lf 11879702697) (lf 15772442787) (lf 11879702697) (lf 11879702697)))) (node (node (node (lf 1122313) (lf 101167217918100) (lf 128108608413863) (lf 1122313)) (node (lf 117108525670533) (lf 117111747289221) (lf 7449976881) (lf 117108525670533)) (node (lf 1318945) (lf 990910679573217476) (lf 141304291885280) (lf 1318945)) (node (lf 8560081976655523119240) (lf 139103322218709) (lf 126456320278586) (lf 8560081976655523119240))) (node (node (lf 112711552868493) (lf 4501284810151336230938) (lf 7047258185) (lf 112711552868493)) (node (lf 396334361072549896) (lf 119311039013061) (lf 1728691) (lf 396334361072549896)) (node (lf 123705863905425) (lf 1777753) (lf 123155503644696) (lf 123705863905425)) (node (lf 59927477723173) (lf 69825498701911) (lf 117661971955796) (lf 59927477723173))) (node (node (lf 14026940553) (lf 1564735) (lf 16040960235) (lf 14026940553)) (node (lf 120409073885339) (lf 15906513101) (lf 17114816699) (lf 120409073885339)) (node (lf 125905424130211) (lf 119311441764553) (lf 94569274638376) (lf 125905424130211)) (node (lf 12819226795) (lf 141302345474257) (lf 12819226795) (lf 12819226795))) (node (node (lf 46731190542357) (lf 17248542881) (lf 139104127590605) (lf 46731190542357)) (node (lf 990879889489084564) (lf 114912656949392) (lf 140754468831452) (lf 990879889489084564)) (node (lf 6912548903) (lf 14967070875) (lf 102266661453876) (lf 6912548903)) (node (lf 11879653521) (lf 6980149284) (lf 11879653521) (lf 11879653521))))) (node (node (node (node (lf 1335429) (lf 12550840499) (lf 1062977070778040516) (lf 1335429)) (node (lf 117108257235091) (lf 140750240546992) (lf 1135037413930401964) (lf 117108257235091)) (node (lf 6375858207) (lf 14430134419) (lf 141304358756543) (lf 6375858207)) (node (lf 95668787273890) (lf 68725987057749) (lf 123157382692916) (lf 95668787273890))) (node (node (lf 110511187370117) (lf 4161159206) (lf 9076870068535266164902) (lf 110511187370117)) (node (lf 7822230218758660702340) (lf 127008023060679) (lf 1007667) (lf 7822230218758660702340)) (node (lf 123705863954589) (lf 1761367) (lf 3178833) (lf 123705863954589)) (node (lf 129204361732267) (lf 139103053717709) (lf 1753174) (lf 129204361732267))) (node (node (lf 148437157003280) (lf 1126004372998013082) (lf 860233) (lf 148437157003280)) (node (lf 6789122479188201341064) (lf 7969930299079227113608) (lf 139654554501334) (lf 6789122479188201341064)) (node (lf 12013838499) (lf 53332287348761) (lf 98966515908636) (lf 12013838499)) (node (lf 1062946280693907620) (lf 123710025162911) (lf 123159664394326) (lf 1062946280693907620))) (node (node (lf 10403094675) (lf 12819325103) (lf 15772442795) (lf 10403094675)) (node (lf 981871590655615122) (lf 15906611405) (lf 68726792364093) (lf 981871590655615122)) (node (lf 95119098552453) (lf 123709622493385) (lf 116559507521576) (lf 95119098552453)) (node (lf 8781505959783715651750) (lf 9445746397715736690848) (lf 8781505959783715651750) (lf 8781505959783715651750)))) (node (node (node (lf 10000343173) (lf 12550824083) (lf 1062975421309026468) (lf 10000343173)) (node (lf 86321931657349) (lf 140749837828256) (lf 140203773485287) (lf 86321931657349)) (node (lf 10671579287) (lf 6174736469) (lf 9445881521099197104318) (lf 10671579287)) (node (lf 468400752277372964) (lf 123709890978005) (lf 139650057355316) (lf 468400752277372964))) (node (node (lf 110512261177481) (lf 34088216215574) (lf 7047274597) (lf 110512261177481)) (node (lf 87421443301523) (lf 1646665) (lf 2023635) (lf 87421443301523)) (node (lf 88521223381137) (lf 119311441748167) (lf 92369177608216) (lf 88521223381137)) (node (lf 102816082649251) (lf 9298167940976811344076) (lf 2064508) (lf 102816082649251))) (node (node (lf 11678236816) (lf 68723570860085) (lf 128108608659657) (lf 11678236816)) (node (lf 7969822190145161576584) (lf 8560262142083443753096) (lf 8523833403) (lf 7969822190145161576584)) (node (lf 1351717) (lf 53332287332377) (lf 116558702215196) (lf 1351717)) (node (lf 1062946280693858444) (lf 140202699612319) (lf 125359358771296) (lf 1062946280693858444))) (node (node (lf 12013723795) (lf 17114325151) (lf 8389501029) (lf 12013723795)) (node (lf 88521223397525) (lf 6510223433) (lf 68726725247036) (lf 88521223397525)) (node (lf 125905424130181) (lf 1008925627905540248) (lf 126455112319016) (lf 125905424130181)) (node (lf 11215841098488869093392) (lf 15369789603) (lf 11215841098488869093392) (lf 11215841098488869093392)))) (node (node (node (lf 11074183301) (lf 32988906012692) (lf 60480119693350) (lf 11074183301)) (node (lf 117108257235077) (lf 117111478853765) (lf 131407344877742) (lf 117108257235077)) (node (lf 14966579351) (lf 119311307530437) (lf 17249067261) (lf 14966579351)) (node (lf 128104984289417) (lf 121510733455517) (lf 117660227125306) (lf 128104984289417))) (node (node (lf 86321394720901) (lf 12416524441) (lf 7047274569) (lf 86321394720901)) (node (lf 117658348609682) (lf 114912455614661) (lf 2056371) (lf 117658348609682)) (node (lf 123705863938193) (lf 9076770979996205891734) (lf 109961363914776) (lf 123705863938193)) (node (lf 1053944579064422562) (lf 9298154428528259072156) (lf 123158724870216) (lf 1053944579064422562))) (node (node (lf 11879456909) (lf 68723570810925) (lf 128108541542568) (lf 11879456909)) (node (lf 120407194837147) (lf 15705260236) (lf 16980598971) (lf 120407194837147)) (node (lf 55528894341157) (lf 6510288921) (lf 126454307012636) (lf 55528894341157)) (node (lf 12819243183) (lf 436899747296051232) (lf 139653278580836) (lf 12819243183))) (node (node (lf 7748434236364146507923) (lf 12819308721) (lf 139104127639781) (lf 7748434236364146507923)) (node (lf 121506572230805) (lf 123709085556881) (lf 140754468946156) (lf 121506572230805)) (node (lf 125906229436549) (lf 14832853147) (lf 102266124582956) (lf 125906229436549)) (node (lf 11879686313) (lf 1876069) (lf 11879686313) (lf 11879686313)))) (node (node (node (lf 22541666230281) (lf 828761849185206420) (lf 9076870068535266394310) (lf 22541666230281)) (node (lf 117110136348821) (lf 125907840311429) (lf 60480388137040) (lf 117110136348821)) (node (lf 53328528777241) (lf 990910679573217428) (lf 3162383) (lf 53328528777241)) (node (lf 8560118005452542083208) (lf 123709890928797) (lf 138550948364346) (lf 8560118005452542083208))) (node (node (lf 95118293049477) (lf 105015911211163) (lf 7047258153) (lf 95118293049477)) (node (lf 101715094462613) (lf 119310502109321) (lf 1126035161941164210) (lf 101715094462613)) (node (lf 15100813465) (lf 53332287348821) (lf 125354526933016) (lf 15100813465)) (node (lf 97318390292645) (lf 53332690001951) (lf 123159530176596) (lf 97318390292645))) (node (node (lf 11879587985) (lf 8523341883) (lf 15906726115) (lf 11879587985)) (node (lf 102815008776339) (lf 14027432077) (lf 16846250171) (lf 102815008776339)) (node (lf 99517413499043) (lf 119311441764505) (lf 98967321215016) (lf 99517413499043)) (node (lf 16040452267) (lf 9445746397716005191888) (lf 16040452267) (lf 16040452267))) (node (node (lf 46732801155093) (lf 17248493745) (lf 139104127590573) (lf 46732801155093)) (node (lf 990879889489084556) (lf 14430150867) (lf 2089087) (lf 990879889489084556)) (node (lf 6912598055) (lf 14698569883) (lf 1474612) (lf 6912598055)) (node (lf 1466419) (lf 59380608049188) (lf 1466419) (lf 1466419))))) (node (node (node (node (lf 1335443) (lf 12148170915) (lf 1062977070778040484) (lf 1335443)) (node (lf 99516339626131) (lf 140750240546976) (lf 1957999) (lf 99516339626131)) (node (lf 10805829787) (lf 14698569875) (lf 9445881521099734106334) (lf 10805829787)) (node (lf 126455515512999) (lf 53332555767837) (lf 125356405981236) (lf 126455515512999))) (node (node (lf 110512261111941) (lf 4161159190) (lf 9076870067985174806694) (lf 110512261111941)) (node (lf 7822230220957683957892) (lf 14362935495) (lf 999474) (lf 7822230220957683957892)) (node (lf 10805829785) (lf 6308954199) (lf 3285391) (lf 10805829785)) (node (lf 102815948431523) (lf 121510330736797) (lf 1835104) (lf 102815948431523))) (node (node (lf 1302673) (lf 1126002723126591642) (lf 860201) (lf 1302673)) (node (lf 7969714099905612644488) (lf 8560226109437932765320) (lf 2056315) (lf 7969714099905612644488)) (node (lf 11476983971) (lf 5973401673) (lf 102265050841116) (lf 11476983971)) (node (lf 8707655931444491223180) (lf 140202833862815) (lf 125358687682646) (lf 8707655931444491223180))) (node (node (lf 12013707411) (lf 12819325087) (lf 16846250155) (lf 12013707411)) (node (lf 981886983952621714) (lf 14832738445) (lf 68727664902236) (lf 981886983952621714)) (node (lf 125905692598437) (lf 123709622493337) (lf 117659019165736) (lf 125905692598437)) (node (lf 1450033) (lf 9445746396616225063072) (lf 1450033) (lf 1450033)))) (node (node (node (lf 11074084997) (lf 837768498751226002) (lf 1062977070777794724) (lf 11074084997)) (node (lf 99516339658901) (lf 117111747322053) (lf 140203773485231) (lf 99516339658901)) (node (lf 12819095707) (lf 50583441154068) (lf 9445881518900173848766) (lf 12819095707)) (node (lf 97318121824421) (lf 139103322218715) (lf 1523770) (lf 97318121824421))) (node (node (lf 110512261243017) (lf 12416622761) (lf 860263) (lf 110512261243017)) (node (lf 118207768879251) (lf 57180510879817) (lf 2023603) (lf 118207768879251)) (node (lf 10805813401) (lf 9076798002144061571270) (lf 98966247473176) (lf 10805813401)) (node (lf 129205167055019) (lf 8265136760400524181660) (lf 2080894) (lf 129205167055019))) (node (node (lf 5436219409) (lf 68723570860077) (lf 128108608659625) (lf 5436219409)) (node (lf 7969822190145161560200) (lf 1794253) (lf 17114833147) (lf 7969822190145161560200)) (node (lf 29140078370853) (lf 5973385289) (lf 117658213859356) (lf 29140078370853)) (node (lf 7449600047) (lf 1144037465621479582) (lf 126458870415456) (lf 7449600047))) (node (node (lf 14161207443) (lf 140200551866543) (lf 7315693613) (lf 14161207443)) (node (lf 88521223397517) (lf 6510223377) (lf 141304224768237) (lf 88521223397517)) (node (lf 99517413499013) (lf 14967087323) (lf 138549740404776) (lf 99517413499013)) (node (lf 97318524526761) (lf 15772475619) (lf 97318524526761) (lf 97318524526761)))) (node (node (node (lf 13221666949) (lf 29140413874196) (lf 6980165670) (lf 13221666949)) (node (lf 117110136316053) (lf 125907571875973) (lf 139654017663150) (lf 117110136316053)) (node (lf 14966841503) (lf 121510599237829) (lf 17249067233) (lf 14966841503)) (node (lf 6789194545579406164104) (lf 139103053766813) (lf 123157785346106) (lf 6789194545579406164104))) (node (node (lf 95117487743109) (lf 101716906541208) (lf 7047274537) (lf 95117487743109)) (node (lf 1253401) (lf 114912455614601) (lf 1859795) (lf 1253401)) (node (lf 15100813469) (lf 9076798002144061472918) (lf 116558433779736) (lf 15100813469)) (node (lf 1417261) (lf 9298167940976408625308) (lf 125357748158536) (lf 1417261))) (node (node (lf 14026940557) (lf 68723570810909) (lf 128108541313192) (lf 14026940557)) (node (lf 102814874558611) (lf 14027432133) (lf 17114816747) (lf 102814874558611)) (node (lf 95119098552483) (lf 5973286937) (lf 138548935098396) (lf 95119098552483)) (node (lf 16040468655) (lf 123710025212113) (lf 138553901154406) (lf 16040468655))) (node (node (lf 1220629) (lf 17248542905) (lf 130307900350637) (lf 1220629)) (node (lf 121506572230797) (lf 123709085524113) (lf 140754468946140) (lf 121506572230797)) (node (lf 8412490009117514285188) (lf 14967070931) (lf 1409068) (lf 8412490009117514285188)) (node (lf 97318390276241) (lf 7248609381) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 40134926082057) (lf 99517749035156) (lf 9076870068535266394278) (lf 40134926082057)) (node (lf 117110136283269) (lf 125908377182341) (lf 60480388137008) (lf 117110136283269)) (node (lf 53328528744465) (lf 972894631594852500) (lf 3260687) (lf 53328528744465)) (node (lf 8560118009301034123400) (lf 139103322218701) (lf 139650460008506) (lf 8560118009301034123400))) (node (node (lf 112711552966797) (lf 855786745484361882) (lf 7047258185) (lf 112711552966797)) (node (lf 101715094462601) (lf 128107668971721) (lf 17114783975) (lf 101715094462601)) (node (lf 15100813457) (lf 5973401685) (lf 138548666662936) (lf 15100813457)) (node (lf 97318390292621) (lf 123710025195735) (lf 125358553464916) (lf 97318390292621))) (node (node (lf 14027071633) (lf 8523341871) (lf 16846266603) (lf 14027071633)) (node (lf 120409073901723) (lf 14832738501) (lf 16846119099) (lf 120409073901723)) (node (lf 125905692565667) (lf 123709622509769) (lf 102265856147496) (lf 125905692565667)) (node (lf 12819226791) (lf 8302034753247350751392) (lf 12819226791) (lf 12819226791))) (node (node (lf 46732801187861) (lf 17248493729) (lf 130307497500845) (lf 46732801187861)) (node (lf 990878240020267148) (lf 14698586323) (lf 69827176546398) (lf 990878240020267148)) (node (lf 127004935774371) (lf 16846119067) (lf 109963242962996) (lf 127004935774371)) (node (lf 434227) (lf 130307766132933) (lf 434227) (lf 434227))))) (node (node (node (node (lf 10872832132) (lf 12148170899) (lf 8707908163813707907236) (lf 10872832132)) (node (lf 117108525670547) (lf 140750240481440) (lf 8523735143) (lf 117108525670547)) (node (lf 10805829783) (lf 981902380739747986) (lf 9445881521099734106302) (lf 10805829783)) (node (lf 126455515504802) (lf 68725987057693) (lf 126455917625396) (lf 126455515504802))) (node (node (lf 92919001391241) (lf 3355754518) (lf 1908841) (lf 92919001391241)) (node (lf 1237015) (lf 15436677319) (lf 2056439) (lf 1237015)) (node (lf 123705863954585) (lf 51682952798230) (lf 3187075) (lf 123705863954585)) (node (lf 129204227498147) (lf 139103053717661) (lf 1867876) (lf 129204227498147))) (node (node (lf 1433745) (lf 33539064504365) (lf 7047028777) (lf 1433745)) (node (lf 7969822190145161576596) (lf 8560262138234951729288) (lf 8523849851) (lf 7969822190145161576596)) (node (lf 12013854883) (lf 5973401625) (lf 1277980) (lf 12013854883)) (node (lf 1062946280693907596) (lf 140202699612375) (lf 138552827412566) (lf 1062946280693907596))) (node (node (lf 14161191059) (lf 17114325179) (lf 9224444023324234498218) (lf 14161191059)) (node (lf 1286173) (lf 15906480269) (lf 68727664902204) (lf 1286173)) (node (lf 99517145063557) (lf 119311307448473) (lf 123156577386536) (lf 99517145063557)) (node (lf 3288703017) (lf 15504023779) (lf 3288703017) (lf 3288703017)))) (node (node (node (lf 10000375941) (lf 1482805) (lf 1892455) (lf 10000375941)) (node (lf 117108525703317) (lf 125907840344261) (lf 140203773452463) (lf 117108525703317)) (node (lf 14966579355) (lf 5906276372) (lf 9408965512754617893054) (lf 14966579355)) (node (lf 97318121824393) (lf 123709890977949) (lf 109963645616186) (lf 97318121824393))) (node (node (lf 756688309946753156) (lf 12416622745) (lf 7047274569) (lf 756688309946753156)) (node (lf 118208171548823) (lf 57180510822408) (lf 2056419) (lf 118208171548823)) (node (lf 123705863938201) (lf 8191327264458147414166) (lf 102264782405656) (lf 123705863938201)) (node (lf 129205167022243) (lf 9298167940976811344028) (lf 116561655005256) (lf 129205167022243))) (node (node (lf 9731940489) (lf 68723570860061) (lf 128108608430249) (lf 9731940489)) (node (lf 1269787) (lf 1925325) (lf 16980599019) (lf 1269787)) (node (lf 55528357437477) (lf 5973385241) (lf 123155772080156) (lf 55528357437477)) (node (lf 11879702699) (lf 1843297) (lf 126459138850916) (lf 11879702699))) (node (node (lf 12013756563) (lf 140200551866527) (lf 8389500973) (lf 12013756563)) (node (lf 121506840682651) (lf 1513262256791027728) (lf 141304224653533) (lf 121506840682651)) (node (lf 125906229502117) (lf 14832853203) (lf 139649252048936) (lf 125906229502117)) (node (lf 11879702701) (lf 15504007331) (lf 11879702701) (lf 11879702701)))) (node (node (node (lf 13221798021) (lf 101167217918116) (lf 60480119693350) (lf 13221798021)) (node (lf 99516339626117) (lf 125908377247941) (lf 139654017630382) (lf 99516339626117)) (node (lf 8191210140627843104918) (lf 121510330671253) (lf 17249050849) (lf 8191210140627843104918)) (node (lf 8560118009301034123428) (lf 123709890928845) (lf 125356808634426) (lf 8560118009301034123428))) (node (node (lf 95118293082253) (lf 1531963) (lf 860261) (lf 95118293082253)) (node (lf 396334361072549908) (lf 128107668906183) (lf 1859763) (lf 396334361072549908)) (node (lf 10805780625) (lf 9076798001593970114710) (lf 117657945423896) (lf 10805780625)) (node (lf 33538393350181) (lf 1826911) (lf 138551887888456) (lf 33538393350181))) (node (node (lf 10805715081) (lf 68723570745373) (lf 128108407095464) (lf 10805715081)) (node (lf 120407060603027) (lf 14832771277) (lf 17114816731) (lf 120407060603027)) (node (lf 99517145063587) (lf 123709622509781) (lf 139648446742556) (lf 99517145063587)) (node (lf 11745452199) (lf 141302345490653) (lf 11745452199) (lf 11745452199))) (node (node (lf 29139004497941) (lf 17248542897) (lf 139104127639725) (lf 29139004497941)) (node (lf 720662262378037388) (lf 123159329734856) (lf 139105000063196) (lf 720662262378037388)) (node (lf 1368103) (lf 16846151899) (lf 138550008840236) (lf 1368103)) (node (lf 11879686289) (lf 59380608049188) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 84122371432581) (lf 101167217803412) (lf 8781695141208057757862) (lf 84122371432581)) (node (lf 6641530511650192507012) (lf 954875284611965060) (lf 60480119504944) (lf 6641530511650192507012)) (node (lf 88521357631641) (lf 990909030104334484) (lf 3178801) (lf 88521357631641)) (node (lf 8560118009301034107016) (lf 123709890863261) (lf 1638472) (lf 8560118009301034107016))) (node (node (lf 918828891648401540) (lf 1126004372998078634) (lf 7047258153) (lf 918828891648401540)) (node (lf 101715094446217) (lf 128107132035209) (lf 17114783959) (lf 101715094446217)) (node (lf 11208532131) (lf 48934106603545) (lf 139648178307096) (lf 11208532131)) (node (lf 130303739125901) (lf 140202833862875) (lf 138552693194836) (lf 130303739125901))) (node (node (lf 7674638256168252833928) (lf 8523341855) (lf 15906726059) (lf 7674638256168252833928)) (node (lf 120409073868947) (lf 15906480325) (lf 9372081034554964132026) (lf 120409073868947)) (node (lf 125906229436579) (lf 123709622509721) (lf 1376296) (lf 125906229436579)) (node (lf 16040452263) (lf 9445746397716005191840) (lf 16040452263) (lf 16040452263))) (node (node (lf 86321931657363) (lf 17248428193) (lf 139104127393965) (lf 86321931657363)) (node (lf 990879889489035404) (lf 14295916691) (lf 69827176546366) (lf 990879889489035404)) (node (lf 127005338443943) (lf 9224371956933029675162) (lf 116560312827956) (lf 127005338443943)) (node (lf 3959857203) (lf 130307766132901) (lf 3959857203) (lf 3959857203))))))
set_option maxRecDepth 524288 in
private def p2440171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1384184859501761ca427083090cf218ce1c085cd8dde163205dc59509c20c241d7872903ee00a401b805f050e0a0416b851907560dbc1b9836d01ee030405d86330e7e1d2a2cac2590b9a0e0432286ef0b2917362708309075e1ca402381f7005200dc02f82d707560dcc07b807f0116001c32380750e960d2439f856703fa19240a581510382172c35481450d561732323c23302aa198c33a864703811d46098802b0e9f08d4140474d89c20c243a283810dde1d2c077873d8a5e090e03d830c81df0ebc39e80ef0242012c0d0823d848612cc11e474b87021d2603a830c8e8f11a4272474586920d3c29c4679875e1cf403f80f30116001c33086788e7b0ebc1b8873d05c60eaa3a1c6ef0aba16643a0c1fd0d511cfe1a4833d0b85165639785948e7b0ebc1b883ab05ca03dc33b81c686e30dcc1b880f7007619821b8c37106e6090239dc6450a891ce612c87050c8a16721d9c05f05ca00dc1d9473784ce0a1a39ac6050a891c961ae87248e67136c1694731807603d433082448e5f0d24185472d815a0cc2395c3e70811101e0b283e7080d1ca6096813b075d1c9e1b7836d06591836242860c8e4b145425f83c107c60b5c17a85dd0e391c8e0fe85f48e4318142a0471f829a1a8a31fc1f90c7d1c7633285088e370e041da46558caa124a38cc0750bcd1c5e19c83e3078a012a286c02700bd142e28684a70a15178616785e0876b094c38a43af876a0b341d7471588de13aa389c4c709d11c4605383b706611c3e23081b08e1b05540d281c08e1706940a44709829605540b18649000e01d406a80f88e0f1a0c1094705898e1402381c037025603fa0cec02d03391c0603e830c8dff132437ec38709d11bee116821e8df3080c10e46f783fa089a37ac4ab06311bce17d835906351bc61c8837e8ddf092c32746ed863a12e410e46eb805a04b406686630dd3022c03f80068dcf00b416346a383fa1a8a372c1510c9117be12585ee8dc702a411246e184ca034411e46df8262191236ec1f70a3f07bc02541eb83d6147c02146db815202da36cc24904251b5e04a82188dab026c10c4527863e01d41094523821e039228dc0430a46149c28d46d3870a0c32368c2d905ae13e2352c1e70d491b3e0b4864c8d9b05bc10e46cb85c2102a364c4cd0b591ac603486b08d8f04b407f46c5895e114420246c385d60ab2360c44d08091afe03d830e8d7b01f410946bb84b20794140468b85ce03fa333c667099e12c434546b9848e084a35bc03d03951ad6258828d06b20c62359c1d7028a06ca358c10b01c91abe14a84088d5b091c0ff85f48d230f9c22686908d570f9c26082a308961082354c17904451a9e22681968d4b05e40c5469387221a4a351c25304211a86031869f86e6038a292c22f0a43080c10b451d8a3a1494290469d88d6139a34dc17102ba001a34cc29706311a4e17e831e8c830f9c148844b0811153e0b5829d0811109e2a786930c82153426082a30672109c21b84450aa215041f3842102fa05fc34c854b069e14a401682c9058e0bd414a804b000e0f0c181832c8d330bec301829106320f5416046418d26109c1a3833d0a52152c21b84450aa215041f382910c8205ac20446978296084234ac2fd06311a4e21685528d230564202468f87d2100a346c09306391a2e2f2828d06310bb617684a08d13131c273468788b212540f081db047d19d60f986748d0b096c112412f86d204ba341c4a309d119de0d086768d030a44201467f890e126a33ec2a3066d19ee1f584048cf3069411e466b8cc219ac120867781a2012a33ac155032919ce1c183108ce30694122466f811e0e9c17d831a825f04bc062466d8c4a1602322c2630c89197e0828241048a0426084865e83db07b4025466b80fe001c10481ab047d19a604282188ccf133c26882d28c831144320466584d209ac0254663833a04fc0cf466184160824003465f83b2012a32ec3e70805196e0ad821c8cb3056c10b465785be0b742784655897a1422329c2a309820cca328c4c708e2139a320c367052219040ac800701060bfc18e464f899213a2326c22d042d192e14884088c9307f410a4647828a113c0c3464584ca012a321c1d30212012a320c2910c6a102231fc1f1009518f60ab82168c77099c1204639840a085a31bc2fd063518d625a83eb0c4e0c72319c4bf066118c604082188c5f11b41fdc43707f518b60f98161045a0652315c47b09e518a61a483108c4f020c0034625867a0c3a311c3690276032a310c10f01c5187e12d8500862712d418984088c3b0e9c27a461b840e022410c40cf819e08e230cc4d30975185e1f3844d0839185608580690161184e243849c8c23057c307c173000d18361db84fc8c170bec1984609874e13da303c46909e518161cf838f05a516c61a385b08c070bec196460188d2139a2ffc08305fe0c6a2fec38909d1006600c80b88bf7026c10e45f9870213922fbc38707a117d60a682108be7094c0a982108be305140c345ef83fe084a2f6c1cb038e05040d945eb845a0a0a2f4c305097505d6000800502e9179e0fe82128bcb0e442f1c3a305a5178616883b28a3f146c293851e8bbf08ec0e345dd89aa135c1694489826a0a1a0b3c15702ce001a209c0a906860ca20bdc17b0912104a2edc34106a614da2ecc2910631175e21b842d0b9d) (ReplayFast.packedGroup 6 0x19cc17281c705c20c7a339c2e305be0c7a323c4dd0c8e0902335c4d9047d18ee26c863a815707bc0fb866280e7082c17f80ab01b601ca331c6450096034411e465b8412091232cc4b10639195606680c306b602ca211c4b9063d08960fe8224883f107c25484228c8f037c003464383520b4a314c4d10c510cf619e830c8c670cfc1b94407889a101a314c2fd0de1188e21583f68c0b081432d45f184021a122f6c2050cb117860eb85f08bbf076c38740f381e61a822e6c4c10546106a1b9c0a9064d033e06783728b330a8c373437383fa0dcc2a343af8152089a11dc44d0e55033e11d80cf075d16560bf81e2875f16342f7807b0a6108ee067800d0612083c11d8281046a083c184800d019e08ec1078709075d08ee11d86448aa7121c27f40cf819e0a1c2a9851503fa16b42abc4c70949154e2d2855187061cba197c38309c9033e0068259065e07fc264824b019e17ba197c32f0b19033e03a80cf01f115360bb852983fa088a213c3cf0a310cbe197864487670e0c314405b80b6190a0c7c18f01850ebe21383b3075d08ee01b823b01fe03ec00980d5014512260fe82550425114e0fa804a876700f41d943af875e03fc07d81c101b2035422f80a305a6002c16c805e884f070c35b81cb034a06a401d800705a6198406a84dd04810f660538177044d0f0e0d2823e876700ec0df8661047a08fc06c8732875f03ec33b81c086e3136c11f433588fa11d4169432f806e1c0c11d80750296192211dc0fb04760702172c2e305ca071a16bc25509d10b2612a8706857f00b4066427789b606a411f4265898e1392130c1ff0496090e03d8212828f095407bc07d0bcd003638d800d0ae9007e0a384ba801b007c006838101ee14cc1a7824281ef0d34077401f803e00341c080ef069a03dc377858e81ef0d340fe84e106121ca407b83730a9103de07b81ef03ee098207bc34d0c0a136c0d4873101ee0704234847502960fec2da42618096191413040f78c0a06a426d8731038d03be1c0830a803f007c07740f580f619ca077c71b0ae9007e1c086ef003e163205ec3eb0815007e00684e106120ebc1c0801f017a17340fb81ef01ea012c0908646817b03d427083090e5207dc0f783af017a198a00fc00d01ea007c2708309075e1d2c10780bd01de04c401b828106e203dc11a83ab01aa1c3417186b702c6001a00fc00d003e03d61a683490b65007e2708309075e1d2c39480bd0cf20dc401b83ab01ee0b5c06a83b3003e0b8c00381a5038d02f613282630b2a012a05dc4c10c2d003638d80bb001a15d41c080bd059207f41a783730a5102f605e863303ee07bc025864501a208f40d48604817b04d41c0820f017a08d414582810a2a03d409a83810c8a00dc13b834f0a7e131c30281a9056b1d1c0e3427787021d2c07b85df08d2139418684c700f614fa05ec3810612138405e80f581ea0d3c377852e81eb1bbc39e40bd871e04d405e86450c0a06a426d823d047e03d43308163038102f617a802b076500360068574806b122c283400d89c20c243948381006a1784377800d07b20cf42448598801b00340fb80350bda138418485e10e5207cc0f78277017a145426c871707aa195428540bd83fa0cf42298373009615341b483cf07861504213854d015e02f213bc035066902f6197812e806b18cc00681f303de07dc073803509c20c243948662806b0da427083090e52096413b82730c8a012c332811502220f8c31182b5057e07f41c086ef0e6a1d0c2ce822307da131c27f8177090a107a006c035001a02f2244c7250b250f6638086ef0a8902f627083090e520a0414382330a2a0f641eb8335067a138418485e103fa114c26381fd06d20f3c1c084e909ca095423584270e42153405e855088a7155c1b9c2550d790cd61c082c98e02151a05ec32f025e029c05e8227059205e42258552865f0a8c2a981790053121c20b400d8c6613841848729071e00d424483d900520a04119800c825f0cbc2558334801b181400684db011619aa006c3690c0a06a426d823d047e03d406880d50cc20704006869b002e04bc16182cb01660a8c229402980520eca01ac4e10612083c01a83730bdb138418485e10cca19142ccc3810dde1cd42ce851f84aa1c4a1b9c373041e138418480350a3e0cf41b4838103fa096437785930cca167426384e508d6165c2cc87430d5605dc111459984661144375451f841e138401a864486e7083c2708309006a0e0437787010e760e04377820f09c20c2401a825906d21ca43a586650c8a1ce42ce83b703fa088c11284c709fe05dc05384e5090a121c09780c708d6166413a859708960f9c1f182b5083d00d61b4872905ea00a402f83b3006e00d41b683e304ea188c0668061014902ee38d80bb0aea138418483af0b9a0dcc33a81210a3e17b233ac5cd06e60e043a286ef09c20c241d785ed03de1634323c04b01a208f40de874901ed17b62e6874d06e7138418483af0e8a083c09881f7006e1d443a580f700be0dcc16b83aa8b9b1d141c085950c8a17322cac4e106120ebc023813103ee00dc3a580f706e60eac16782e30bbe17b205dc71b017615d228ec44b080502ee27083090e52165405d864703de1472331c261009514761c086ef09c20c241d7804b0b1a0986068823d034a06f437480f68087098428e80428c8f)) (q (ReplayFast.packedGroup 6 0x3ae075867483eb1c340f6c1f503d903ae04780eb0a310fde0e381c108d2052c1fb4519834a08f4068820908621b743a744539026204436f8453000619c40d28447041210c42e881c1029619ac28c839b01fe01d42ea86490b0a1f042c445d1834a02aa229c8130dbe205408685d108a61c322e8c813034a17440a58703815607022e8c2090862204c36f8815021a000c33881a5088e17440d2881308d202ac0e345d18dba17422eac6490b0d174621488170cd619141458235011e1c0c1c088190ba2188c2ea481989ca131c1fb85d2902f134c30e444782ba0cd40e44439888e10e42b44815834a000c33880fb0cb60e941694813806e1912408c0030ce2134c1d3847f09ed10c60ad85fa885310a421d84310b9d10a62b484290ad5111e21d84470b69203e14683a506311af609f814503021af4331480d89e60b8c27a480b81f203f4028803e9013080c10c467181b2137433086708d771aec24e4807849a139a335c2670cd52016131823c90070ee41924801853a108a3ffc15f043906b613181ad047d196e26d865a8ffb137406c824086e3117c1b84033826200cc07f472d86061cb23fdc15b02da001a385c20907de055438540b185f6180c3cc811305ba000405847b58cb21ed2395c1770e551fe606c85b08fef1b241c884f08feb08cc01380c2817308bc10c401b803602e23f9c3830e251836260860c8fbf12d43ef4679841219e237fc24f0dfd085e12682168db307fc36c464789ba191a28ec3e70a39197e022865e80e7020c03947b589b61ed23f8c4a902151fbe0d482448fdb0a4418e447788ee13ca1a1c0a90686146a217c2eb085e0ab23f5c045004e02cc06547c385aa0be2323c0df0416001400082d10c8e1f0c12247e9895210123f3c5f90bb11a3e14884510d1d1f9604c87e3810e001a3c2c44d0f091f8623984f28fbf0c6418d801500c2001a3eec00300161e7400a819f081207441f381868fb70fbc0be841c8fb3005414f47d788da054c31147d18a9e0a743e883e90fab0e941c982d285bb0c7418d82dd05410f4e08d838707a51f4e0b1819e8fa3153c04c8577896a0c7a2b8c5710b12091c2bb4571849609342b847cf88de1a223e6c46b0939183615185cd0c1a0cb23e5c16b033d1f2626385528c7b081431e47b789a61eda3e3c28103c61512384c25b0e111f1618d8089000d1f0e0ec81b08f8311ac3114499898e1da424c84e48f7f11ac13245c38afe160c2c2834b88d60cba19fc7bf067e16ec1a185b8867f0d2c19f85c28f7f14d429c833b0a6d0ade20e82b708491c4604783670641106620c82a68b670e243b144418b66159c2e584410e211ef603e80770a69114e0e984528dfb131c37e47bb82d61ee60ac80068f6f080c12047b589ba0b4a365c2e70d951ece0af86388c63081c11786308f6307f4108433d80fa0cf23d7c2930dd911c623883fb82a60fea3d6c17703291eae1c387a984aa1e9e03b87068f4b131c34e4107897a041a3d1c4a309cd1e860fd82108d07095434182108f3f054421f83f8820f123c13485068193033408380c88a8b04c4090804a842f094c12b85790a8a08b40b482168ae707f42b9411d83fa1b8a05cc11d01710ca605483288a9b1534210479d8016004c0cd467f85d610bc33f45f7823617da3cdc429082100a621480288823121c208479986660cb4089879780c202c23cac2fb06311e4e1c8831a8f230a4c346478f81520d0c193478d83f20a2a3c5c179075d1e260448787813a001a3c2c3e708411e0e05383b7025d1e0625c831a8eff05a437d477d86ce0c723bcc1d70ef10f0e10483c28ef7082c06a82408ef305140d8477782c21482388c15107f10f4605b871107a11dd618d801505411dce03580b28cb3196416e86b68db301dc36c4771815208a23b7c29108121db625a831c8ed712342834769877213f23b3c1df03051d9623784e68c1f086410f8207040a183a2a4c74b0a911d8e19f830c8d53080412d86a8860b0c1410384ba8b6716cc15185c28bfb132412785fc829f053c2c64217842e087c10382050e95053e39f814e8ec3081c375475f803a0aba3aec3550b5d0ac600e82b08eb70e0c1854759869e0c2a39fc4c90e7d1d4612d822289c711ac1fa431189c60c423a4c3e708961012374c075061d053e0a7855e8cfb130433e451b823602da0a7c14f0b550bbe28d82ee8ae701dc109414f8e921d4427a84cf09a20b4c27c86e908d211e42b98597029e11141fb47518e861d423abc1ff04851d562b8847f88fe1d4e23b82d28ea31b2427a47498e9216323a6c0850e97025c00345178a2e16923a4c73d0e87132c39fc20109491cf628985ac8e770d3c18747398a26162a39ac47b09ed1cc628b85828e5f07fc252472b890a1072394c00301451c9603180a28a3b0a3c28e4721899e11cc27b471b88f211cc1694717829e0fda387c45909251b4e1a580790da501b603684ba8e13132c2a946f182de085a08ac10d022a0dfa375c205000d19a610386688dd313d427c84cf09a211fc16946e783ce1282085c409080a0b7c14f4069821601a405946bd806e070235bc4b106351a860cc80bf032d1a160f98233050119e60d2837105a509de105827705a516c626e837e868b0d142d88532868b0d141aa853686630d4c1a88532825f04bc19884c1054d19de1f484ba8ceb) (ReplayFast.packedGroup 6 0x1a4c169485b866a02f242cc20502ae17ea388c3a5051a1c4242bc14b0f612156016844f03351b061f386c08f8f11443e3452386f2148a199c303015a0cca429c387109521461458283026e19123b5c4d50ed51ee63c984510a9e1ee2427c589049e150a426c4b109a2133c33982d28b77096c2dd418b829a062a195c32b05490d0e03b83429047136c411484b88de212612b84ea908f136411f88290a0d211626082fb0976081440e48438672210618d832105fe0a4c00345e58bca13d23fec0a3007a00dc01d8645000e19843fe8276907f19141b848058a8a068440245778aee102a0d7c1af047d20f603180650fdd20ee16682d1090120e62438416906f022437c48358c221902419c433082920c620985a2905f186c2ac480f88ea203a32ec59f085e16a22d9c0790b65195e32b84790cb91a2e34584f6905b2034279882b88b20b4a414c46103b6124a310c3790c4120962ac87c0902f136c41247ef89b61fba3c7c2e1102d0ee61dc878e904f0a3416947cd896a0fbc40e46198f9a1862412c45f048918662e086188cef136c33b482389ba17423f1c7e30635208604c80fe8b77132c2dd85f0903f186c3c3481d8b061f123f1c5830fc51e4e14884510c961e4c3b7481b802e001a40cc4b109b613742e8831885bb00b401082dc8feb1d0c2c646438c86169a183c1610df101c603883068dcb0874372810a8b33113c2cc45cf899a173a3eec16b0fb9053e0c4814e8b870b8c2e1459986c216623c8c3670f211eee09b87f48e8b0f3c3a24035897a00d221cc2ab0871075e17087ba828b075c0a2474b82da1be22aac555010a1d2a3e0c74d0df11cce39987c08ab3059c3fd85588e5704fc39584fe8cf7057c33d474b8e96155240bc011053d204e1d488128e9b15042ac80a30e992056101823e902711e427b481189a613d2407c3e908091afe2d086bf0a611d161a987450a6902463d98007012205cc10f47f985b2001a1fbc29107ee1902376c2910dda0fde1fb831c8fab052c37c4793812618d2040c2070102086a32dc3e90cb51e0e17e87928eeb1dd43ca4643886e0fe22ddc7830a0103ae07584b909620bf417f8007047e16ec32145578aae16aa086c23f021a09123e6c3ef041218623e3c2950819043608680e28bd3082c2f447c1841603543f782d2882f05e421a84168f770044150475d82f210d420a43ff87fe13ca3a9c2dd002e0c723a8c02d0e9f0a4422882c682030404193430786f60c1a386c8030b4503be07784f68e17134c279470385fa1fe237ec69d0b891b9600a84088dc311d4205468d853a1a3201ac4d500691b7e14e86cb82e2102a35ec137024a012a337c35b0cdd19e606380cd015e009c02545c38a82170c2ac4675869e1d72338c5c70496164a331c5bf0496164232dc4730815193622184370b6914fe18485e50a7d188e17d8359101d184e12582108ba30a5c16945cf8a2618722e5c3eb097516f614b847d081916ee1d285bc8a9716ec1d0854a8b870e543a940b185f602c419945c18416001a232c465029115ae17d856a8b7b026414c83208b0f1eec35345838632005418d437786ee12ea2b5c3590bb115a600886cb053d00be02b802e8acf0a44190453f8b7e1f542aa453984a2179a28cc1f3019d126623782648923080c378444784061932220c0750bdd10ee11786d6805305e4014443180fa1b92214c4d309ed0fde0af817307070bfc00342e584061b5216cc091043d05160a28182856b0e1c12b8712845305bc37c41f582f208a20f1c2550df904fe100875081eb19240db85e6817f08b431e40b783c2125a051c0b7014502ae2b786130ad5028e07a82cf000619c40d28675088e0824055866b0e1a071c0e082e508d2052c0ad84910146191409880ff00ea07d405f86490b0902fe37286230b0d028e0d28675015607040ad813f01ea071c16c82e501d6000c00287c703c6198c2a2805f01fe02fc05141f58ad2188c2b540f58cea0694001867105a6196c06881f50862111c07a8569015602dc0e0856b02961f0207ac675034a03d40ad870281eb19d40d280030ce20b4c32d80d103ea03d40018671034a19d422380b7085103d600186710cea069433c8259088e02ac05b83f70b0a1d042e740b7816e069433a80ab0382056c0a586490af502de10481a50cea000c33884470862175405580f5016e01d407f8381056903d633584c70ba615bc21d83f6816f000c33881a50156175433a81c102b6111c07581c708d21af410486e10cd610c408c8135025a15141e6826303c60f0c24284b1094e131407a83230706160c2dd8539088201ec19b832d014e0ce405b4383838e11a419fc32f0b4103d619f85c30a320e0c07a832f0b790e0e197856281eb03d429f85370a6a10ec1c184990f9903d607a85c10ed216e228cc5cb0ace16ec29c807b0dc9114e0618225814e0892218c0030ce2069433a80ab038e11fc2d540eb902216ac10484310af6114c2ea86750a3208240d280030ce2111c07583ef0dbe05240a585d1038e11a4222866b0c8a04c440c864900ea0e0407f46df8cea069409f870281d7069422983c3096208f400186710cf2175405580ea8ceb000c338803d102619e22eac17d0e1514660d280ab000619c40d284470ad210dc1fb4453834a02ac001867108a619e401e81a5047a03440fa83c30962))) (q (q (ReplayFast.packedGroup 6 0x234617a804a85f30be41ed48cf87de05f444946f7814e1bda1e7c4d3079d0afe1b482be8173080c05c454183fa155a172c55d0a820b942b148cd83e21af220fc3e7089a153c20f80069197027414e400f81f2003c07d488b845e08b4295480382d6222a193c3e70809088611083268ea315fc296855b0afa1d442c243418682200a464c20b10fa036c02548c78cc221f2462c46b086e0fd2118c4510c95074600080050112207418f83630541061e0e88186810308c404048c3873213c2460c3b705d20f6a45fc46f093904ce099804a8ff311bc3fc48bd914a13d23f0c8a50fc1024611780909177191411f465f914a13ca1cec17d000d06ee1ce84f0820b08b41018283050a18fc32f810509b608f4290863d037504a613381288e2f10dc38b4129845a0a0c14281290c7d1c5e23687168e9305bc3a4456987ce1d242b4840a91730f0419641098396070c02881088e4f130415187268ffb136428487fd047d22de094813d009522d625f83c10a1122ce4348283027a1912458c3470b710f3e1e784f4915f050440d48ad86f20f32422c2fd07161762414c4c105f620a23e6c7cd108922ae2be88a988861b0a453c4430ac1226e28b889a914b1b2426987f49147145c27c437d81ce027a1bbc2f505850dd61ba837686f70dec1be84ba87c70bd409e83e2914309ac1e2850a810305a4040436d86da0dd418c489f89ae0bf41c583df103a0c6c02e837f000a081404d810501c2012c0d5866a8eeb0bec3ba488586c6221244ec44b07ce1a02414c2a3105101761ef805d07b5226e1ce84f891330f0428248978b4a21b61cc84f48f270da409d83e48e070b34436466786ce1e4a199c3610665143609b850c8b4b0d8c333454b87261c0a1e7c3990a950ec61e783b0875b0f3c1d643ab879e0eaa1b5c3cf06d50bde1e782f6879b0f3c1e643e387c616921eec3dd0b490f861f085a487bf0f7c2d243db87b616921f2c3e50b4904e609c85a4827b04f42d2412382461692093c1270b4904a609485a4877b0ef42d2438f871e16921c6c38d0b490e2e1c585a4827704ec2d2435786ae16921afc35f0b490d761ae85a486d30da42d242f385e6169217ac2f50b490f561ea85a4878b0f142d243bf877e16921e0c3c10b490f5e1eb85a4872f0e5c2d2439f873e16921cec39d0b490bc617885a487370e6c2d24133826616921d0c3a10b490d961b285a487330e642d245118a22169228ac5150b4904d609a85a486c70d8c2d2489588e61a0228ec4790a39224e26082a3084122460b285a8856311241aa82b081d7028c07587e28e57096c395463585220d9c31a488f800a000c04f474b813a1d2a2f5c83d0d36203a11cc1f30bd503a6074823882af08140ab822d0435201e2648806911b12142124639845a18e242ac17d10a9222e22886ae87ef0d9c1fb460d889e18323c9c2910f261d440ac816b0552001c17d8083063922261f58006833b08cc0ce476f85221dbc189831e910f0f9c25d4885906a02241fb433385460cca441c3590ca522061168219043e081c0b3457384a215ca317c435031705e40c5415382a618ba3dcc3670f711b1e04786c683ff07fc124821090ff1304151879890fb1914120418b83ce062a0dcc1b9036e127243dc09510c914360fc850c90f300140d280a3021921de17d84c1097521d62118033107d21ce1c384ea883f05f420f482986b20cb228dc0770a35103e03b8488816f103c05b46c1881e20a22d4c6c10b51211642285a8908f103c423485590aa16a241ac8350b511c3e207870e8cbb103c32e46578cae16a230cc6190b5102ee05d85a88e571cac2d447cd8f9a16a23edc7db0b510fde1fb85a8847708ec2d446178c2e16a201ac0350b5116662cc85a88157103c05545878b0e16a233ec67d0b5117562ea85a88c1b18342d442b7856e16a23c2c7850b51041e08385a88a9b15342d445cd8b9a16a228ec51d0b511d263a485a88b2b16542d44407880e16a2348c6910b51190632085a88d4f1a9c2d446ab8d5616a2329c6530b5106060c085a882ff05fc2d4417d82fa16a2151c2a30b51123e24785a88917122c2d443ef87de16a225ec4bd0b51130626085a8889b11342d4444f889e16a2225c44b0b51178620785e0830b103c0c24493881e124a0c3c40f030d109621285a8883f107c2d4441d883a16a2210c4210b51106e20d85a88baf103c2eb43ed87da16a21f3c3e70b510aa620782a8854f103c1534455881e1152261c40f098521c6101863a90df0a1c14281f30469217e12480f690a3134427a47fd8a1612f441442db85b60be2370c16f07d21b823e7c2550421018e03185228ecb08cc428828503f2191234fc4c90ec9144e3fe86dd01a2217a24bc2530f9d02de168810d096e119c05b8497047a012434f44cd899a144a3a8c3670ea121b606c880a8e030e141a4870090d700b4119819e8a27144c27a46b983fe1ae2434c28b050a07dc322461383fe184a433c23310a11f2e01087ca900b151440281a101da071a432c2fb06b60c6a431c46f0dcd187e265861e88c319ac13384610a151d9612687648f0f080c335461b8f66186c3088787043d21861c4830d80f20c32048c63101211fee10186ce8f7f0e243df47f984ae1a220e7c6310bda1fec3fc41bb8376073c0d848218076208242fc80501f50a76390829d10bb) (ReplayFast.packedGroup 6 0x12fc1e085110c060acc1ed402986aa15f41a7857f068e16041a980290b1614543b884d509ae0b4c1cb86b4805316241a7857f068e160417d83550afa0ce401480330b0a17641c08712806700a43d2858880530d3c2bf83470b020bec1aa857d06a60ce405a80290af2213c1cd81350e12130444182a3065a0ef4358887f01f100a627d8589069e15fc1a3858105f60d542be8353067200a42c28291108a176418e839b072e150c169825709b615d42f58335035220f405b844a80531624263834f0afe0d1c2c082fb06aa15f41a98339016a00a412b8543073604d4019888310fe185407c4033826a0e6c24384fd0aa60edc12c854b07ba0bc416984db035e00cc3bd8006805316241a38581069e15fc1aa857d086e0ce42ba802902ce121c0c4858908d6131c27e8553020623920b3c46b098e0bec44185d504ca0e043ef40298b1211ac1a38581069e15fc1aa857d098e0bec19c80b50ab609941c0802909820a8c19683b70a02096417d888310fe185435b87810481054e36585748267136413385068247131c272849b09fa0e04460410f8fca150a07ac3e30e3902ee19d830a81570d5c301403f824604ca000c0010b3e16841d388bd0b4200fc44b405383d20bb2023c15911b500fe2d085cf007e02ec1d38575008e2294148856b021e18240b380750132021c23481fd042619240a5814d036e190421680ab11b6001a023c5750b4200fc2e7804700a603d40b381530b8903d61d383590de619bc0f580750bae121c07285850bce06e432440e588da0fd2029c3a70b1617242e987d706b21bcc17d866f10fd011e2e7857506460d040b381530ba500fe2d083a70aea026c02386f30b9e00fc02983410b8a1c5c2b240d7868214da05dc5a10c46225c2e7828d0aea02ec072818300ea026c0cc80d709a6204c07a41998d72160439c848711a5035e2bc859d0b26121c3b480d7098a204a0c1c5cf059e0b341d3831f084612c4345881304fa1b5407ac1670fae174c1a085c481cb15d405d88970b9e0a343888623059e0b341d3851d01ea0c8418f8423096a12ac25882ff0d161824090827905ce03f40728687047e1de415b40f580ea026c07a81678b020d0439c40f58b9e1ae406b84d30c1211a41fd853b0ba60ee42e240d782a6165a05dc3a71179000600085a080130d042c040018002173c1e7857506a20024452860908d2011c2c582eb0886128433f849b03ce0f9c242855b089a1f441a08581017621dc0bb8661027e15e2023c8a50c120e9c39088130136232c087880b0ba2100406b86eb0bf50026023800880a715bc38b85d2808f0e9c2bd803f8cd2059a000c3cf01ea00044528608806305fc0ca400985d60ab2000c2ab0b9e0e9c00480010e420a74405810f0ba21c0c018866f0d8e00fc0fe80690f76011c2c983410b39011e2ba82470aea17d42b283410add00c61d382ab0012000414e880b0e42043c2e880d7000e1e0c19c80d30e0610041fe8575006203fc01f804700a6013c10785cf04e20a0411a8199085e05f2018c3a705561874004810f053a10041fe813104fa09fc018819f03fa0bac0c1852f056215720c1c2470bea157a087c3a70e422172004c3a705be0b9c33983210d8e207a000c2ab0c3a20ec2e783a70902000418f832109560bec17f832b06d61b1c09680f90012001c01f8045009e03940d782750ca9002609680f908b6116441d8469000621d400480e50d62030c024823303061094219857505d61b9c2ae87090add000622c845f0556187427685cf074e075c15080ff01fa1b1c00081210a8a09e413f810f01ca06b425684b90f021854175833906d60cdc1538595055b10e4156461d874e13e4426861c81eb0f3c2ba88a50c1211a422182eb00ea03d425046d189961caa0b3c09b063e108c17f81670bf50f3e0738517026a184c1e784b1099e134416983a709f21b4433982e707c2021c29180fa903f0bec1b5403389b60e6c09a809901f203fc01980d10022012c21181ac835f136c10481ae8c4f024c31346fb845a18f440f8189045a20bc37d4559831208b437d8219040e15623b2c867119a1d92475c11b07a123a6131824091cf10b420848e584ba01320cec17f03391dc61ae83c1116a0f8c33242218ee2088411341eb85f621fc3c181ea8daf08bc1b386d709721d84468c293013a0c7244fc3bf113d22b645b83df07ca0f1446841eb898207aa44bc517112d1f7e3ef860c8a070f9428183dc90b30bec1ab831a908b0d8c422410f821e22b2334c09b10b208b437d8669103523661ab88d891c70fac10484ba91c30e5c1c582d291bf11a4233404d893a013424d43d988a200b43e183d90335221e308821c90db0edc1ee4653914a221a0f5c2fb06b2194a026c04d03d5184e28b886c8aef132427384690c2617bc377814b00ea0e042bb48dd86ae1e52467c44f119d236e1f58230915f0e6c1b188ae8ca70a8c32988db0c0522be18d86b706420bfc457823e91b7044c1e648d9826a0e6c3ca877505aa0f9234ac3910d290b2e1658359055111961f884650975235e1ab87cc91ab0fb42334139804e04e406547d380421f4a469c4cb0ed11f0e016836901951eb601387ac818b16fc049800680b30c843e1804500b203142ff8865016522e61ab82fb097e22e23b7c4510edd049e09c812700951a2e16983a90d15)) (q (ReplayFast.packedGroup 6 0xe041cc86ef0b8d041e05a83450d0a0d4c28a83470672041c1348129115a0e642e34107868e1a141a98515020e0e2c1cb839905a604cc2e341078d0a02d41a280f306a6145419c88ad0092041c148828d02ea135c1df82fd0c6e0dfc0e8809b01c105d608380b5068a1a140ba8826820f0d1c26685c706720d4c28a80b5068a22b43428319096205040834175868e13342e383530a2a1a14099c141006904a61a380f30b26132405a83450d0a0d4c19c866504d20bd41f88547049e050434e88850b8903ce1a98515068e0ce405a826709b222d43428345025200a4099866b01e606bc0d588e1115904ce28a84d904ce22d425684b90412082c28480f5000e0a4c2c1831d072e0f5400582d305860aa401a40f3912e171c28a863b0cd604cc255817508e212042e288a101e617620bac1a1116e154a099c5150266076c24085ce82530d1413385150672080c43881290f0e0adc3c4821d0dda210c44f88af072e0b4c23081a902ea188215bc78704ce14540d781ab115a227c15b4141841e0d1c1aa8353065a001410288e70b5a145427184c50992172413388710f0e1ff431081410bf50cb6107834706aa0d4c19c80b511ce16b428a84e3098a13242e48267040621c409487fd108e22d419683c509560d142b28717103a1714079c0f30fd917262c982950b1d138e05a8029069e0d4c19c85a109c612fc45c82a7052a03d426a882711ba0e5c2ee44e3885a0d1c1a980b50d16164c34f85c909c617122e4c339068a17242818635000d1a2e05a834506a614541a3833904ce080c0948565065a211c237871709561f9c2e242958a2a1dc20a9c29502a51a1e03a80770c1221621e7c3bd079d1a161a788b08cff01e403b857e8ce7091c3ab4127824e0d7c33c466f842205342b145f384a61a22192c3250b4507b62f985b482c707b40b181c08cd3026c2a343ff914a0ffa32ac69f0ab9191e17d83590fd918d6148884505e518b61c4884a8c570d042b2412d825a151a088c02706561faa034c069048a08f4088877283a707cc14540eb87020e1c190808f811e151a00bc39b014603ac3f18383013200ec2a58321007e005c0e941eb914a07aa311c2910f72020c17f877c8c3b094407b45d38982174a30ac2510002151a304c39b0a8d181645283a703d5180e1a788608bdb01d43ea45eb826a151a2efc233045e156a2ebc24f0c9d0cb628a82030f0e099c3fe81a1078a22dc19645cb86a21b0a267c0bd034a082441188bb03ee070a1abc2530e0d037e10285ca806722e41ab8033054d036e17e84ce8073082c11f82410342037c06d804b04ee07b401c81ca8bab0bec441416583e605922e7c26709b2145445b85090b9e1cda2e9c8cf0666001a2e7c3c50905109e27d842685e705741794503840e022428843f1873600fc28141a787e2069c2334423845e087a0ecc42303b20c7a2e4c09d02da1eba2dec16d02b60e0a267c4b10b2a162c1c141d988fa08740b6838283a707640e981c088ef133c23b410d834a04322d2c335080915d60ad881a85c312c418c881d05a6137c16f82e1034a0722171c2df05c60c62173c2e70ae905960b28574837306e42ba400f801e15d20dac7d30ae900060da8000860f0c1c2ba4571836a15c22cec8b30ae9073e0e785748b2f1b7c2ba4109821215d22cac74b0ae9162e43c857483db07b42ba4239847215d22c2c8910ae9101e20385748adf17542ba447788ee15d22a9c86f0ae9152e41085748a8b21a42ba4175836a05d22a1c80f0ae914ee3f78574892312442ba45198e6615d2289c5bd0ae9028e0518574845308a42ba45118d9a15d223fc47f0ae90cd619a857487870f0c2ba4501836a191a27fc69b0ae913f63bb857489db1bc42ba427784ee15d2269c6850ae9120e36e8574819f033c2ba4481836a177a23ec6050ae911ee3168574806f00dc2ba41a3834615d20dfc1bf0ae906f60de857483df07bc2ba4041836a01020d4c1a90ae9069e0d3857488eb06d4241446d88ea15d201dc03b0ae906960d2857483e707cc2ba41b1836a06c20e4c1c90ae907160e28574838f071c2ba403d807a15d201cc0390ae910e623e85748387070c2ba41cb839615d2217c47b0ae9058e0b1857482ab05542ba415b82b615d20b6c16d0ae905c60b8857482c305842ba41f783ee15d220ac4bf11310fee1168808879f0d7c1ef41e183c2124a1dcc5190ae9059e0b3857486d708cc02481250cf10cee1ad833a834306842ba433b85f617fc2c18006838307042ba404580d202cc022887c81d703ac2ba4029805214b219bc17908290cb62ba86dd050d0cae0658061019903ae1cd80ea864712d43c8863485e7216c2ba42ed8b8e16dc2b585be85cf08bc0e742b7872e0b4a159c2050ffd04fe09f84ff02ee2232158c2f307c90ab6234846f081605be0b78574854305cc22586ae853b0d8c2ec427f8bda15d213ec6e10ae907ae39a857483af0e6427b416588a2059443541b9801a0cbc2898469100a033a0dbc0650419003e26e8135071e036407d800f006e231a04fc065013d06663a4857482bb05742ba40f58a2a135c1df80f483070fbc0034167914a18aa081c1650ae904061dd8100816f0d5c44d889707321dd2014c35300521cc41a983470b020d3c2bf83550afa00a41cc856b0b0a10dc2d284f108d20fd2019c3990f2a) (ReplayFast.packedGroup 6 0x4b41454393872613e21ebc03701f50f361db80a70cf906f607d81bd04790f2e0478864878f02641c143c588d211bc0818404878300d431b43bf811e182419041d1834a074406c8244877b0bec2ea882910fe044c1aac78306a90ec608983548117035429d4071897601c412040238046022c06643ad87da0b6c196842502660a921d4c02b05ea00dc02f41e1865a078418e43a780aa03fa073c0e707590e9607383b08143039c05040a581ce0292020c0e70081038e07380e281c3039c07040fb81f6151a07ec0fd0a8d0e861d08546873f0e7c2a3438f871e151a08fc11f0a8d04860908546806f00dc2a3403b8076151a045c08b0a8d026604c8546812f025c2a341318262151a095c12b0a8d0e6e1d3854680ff01fc2a34087810e151a042c0850a8d02360468546807b00f42a34395874a151a1c9c3a90a8d036606c854681e303c42a340d381a6151a068c0d10a8d03b6076854681ab03542a3427189f609c21bfc4fb09850d5627d83cc868f13ec24a43338a1e16b2196c5050b590c7628485ac8637141c2d642f98a1616b2171c3c50b590b8628a85ac85b7122c2d642cb879616b2136c26d0b5909be13785ac84d709ac2d6426984d216b2162c3c70b590ade24785ac84cf099c2d642a1897a16b214ac4d70b590a4e26a85ac851b12fc2d6426389b216b2127c3590c15005e452801684430574267420982ba16920f6c4b9110d075e26e85e8827f136c09f410782c2041a0e8c2090b1504261f382a080b7016c08441b987d222520d7c3830f89028e1f480a282b70e340ad40db8406036a0d6c4c1066506ae0b587c680030d54000405580aa0b6a059c34701520882036c0b30ee601b20d1c3230c4500fe01f854683030efc2d6417588d21e8a0adc51710a1050629a87ab0afd04fe0d488d4826b13243974133878216b2086c4c703c60432097c4450d4904360dc8546820f07cc0e0410585fa0d941c5831a81ff03fc2a3404f809e030a07cc0f90a8d03d60d688c8816f0b2c16240b187d6057c32540a388da165a04fc14508cd026e1ca854680bb15d42de831c806b0e4c2a3403388f607cc35981c0802f1c6c461400f895612d4265813e800300d42d683530cea003c1cd854700ba0e2c1698381000216dc05a834501ea00042db83530cea003c1cd8547070202d43d481410051003e33a80b5068a003c01480010b6e0d4c00b814111ad003e00085b7016a01741a2867506a6003c34385e6801f095412582530a8e163c09a800f0146152c28c800680030d4c33a80b5068a0ce402e83990eea000445282fb0b062164019800700c204bc1de871b03ad00ce452839910b202d41f5888f013e00cc2d68839017e1582000c675069e0004302405d867219d405a834505f60d4c09185b5072e0b3c16680350b5a01742db80b10052207442c809b016e194433a80b506720d4c1a280350b5a01742db80b100520e5c17d881d040a0b3c166815b05c218e446b858b0ac21aa42c740b78a8e081400285b704ae093c0ad858f05c20432058c2fb02460e5c05882550496094c2a3858f026a00f405187e501fd02c626381a280bb0ce433a80b5068a0bec1a9812305c602da00bc0350b5a129c33a82fb06aa0ce405a8017054e1e64058831d104616ec2c74017894e19d417d8353067202d400b805d0f3202ac05886b7063a0ef445285d107020e6c0838546802f02d4253867505f60d541a983390a2e16dc00b8547020a1e6405583d70d6d005e19c839b0d6e01d404d802903fa17bc2c78017103207b2082c35506a6017428b85b7006a16b433a82fb067202d408285b5024604cc1c0838b01ea0b4a099c33906a619d417d8355016a00d402e8517020a16d42d688190b1e0ce42dd4123872e1a62082c5b70b5a131419c846b0d3a099412a8257049e0e04014858f0d6e1e2426d84dd02b60b8202ec4c10cea0bec1aa8353067201741cb82e306320a5c16a88d90a8e041405b85b6820b0d4c33a839706720f9445b83550b6a196416782cd006a16b405a84e109be0414099864d090a11ac091410584c601d42448029020a115a099c8b70672196426284af083a06043c4869d04aa00a202ec67506aa0ce405a81330d6e1dd403a8819114a163c2db805d0a8e026c2f7802880bb04cc1a9833902ea0b4c1de805d05f105d60738133054e19d41a98339016a0fb40ba809e83471a742da409f91ae0bec42c8583013e21da0bac0b506aa19d415384c105f60ce425984db08ba1dd42c781750db200a20bac5830f8a057c33d841908c903d61f687130bae03d426d858e82670a9c1a9867507160b4c1cd854707320e04083c0350b5a0d542db83ed0cea02d408383550b6e136c2eb858e820f1c4c07ac255049e00a42c7820310ed00d61a983390a2a00d41e080f50cea22e4153810711c2145402e83df0cca22dc247850a820f1354245841481eb0d4c01a83c1097e14541a78339052a03d426a810705a60e5c2d041298dde1642083c3db01e70bc4169403586a60d1c05a8685068a00d444b85c6806b02d40838029068e03cc2c983450d0a0d4c264824b006a211437e403586720d1c1a985150d0a02d41a28107005204a4456826901e6164c01a882708820c8201ac4d50ed6123401a84a9095617642e284710856068c46f83f4825302d40838029068e03cc2c9868506a6)))) (q (q (q (ReplayFast.packedGroup 6 0x10f415783f9003a052c223855e801f08cc06580e505f60d6c00785bb0062163404980830ade001a0aac1a502aa070a007c07d0196060c007858c83a701f4065846109ba0ec20d0c0b90b42032c2d381a1073610dc1fa846908521fd20d0c1a10b5504d609a858c8343032c26385a70532157c0d0842b03a60fd214cc0cb0b4e02e42d0843f094a1fd40fe83f90af6052c33486f88343032c05c85a101ca12943fa81fd0ade15ec087830682db05b4003410f8cd2043a066c1210262120c322804b034203340e34193872a054601a82d28173054405c80b5019601f41a48299061203942d587f50d7e1b4c2bd819304fe1d320c9c3fb1012064c412827501aa1eda0a8c0cb00fa0d240a886430fea17b4187415182a215ea05cc0b900fa0d241c2830a817301f41a4830f01960b1c29880750af602e43fa42c78196054407286430296157c3fa8531025a0cda14cc07d0196131c1a585a681a30344241402586ba0a8c2608799096a0c0c0128015000d0a2e12c86450e0a0bd4436407d80fa0a2c2d0427f845a13f20e9c46b0b4d05b60b68097043901f603e85a7098a074a03ec0cb00fa16ac3fa85170929074e2d388c500fa03940e9856d0a2e064a0e9c07d0bd6039413f823303a616aa13fc27f0a620a643ac8531069e01f414580e507021afc2f58589114606fc3aa427f8996039403e827f07420b1a13fc27f00fb0a2c03e85a0858f056c23f88a280fb01f4298813980f21cea03ec07d01ca0b9a03ec07d0af610c42d3407d85ca04e407282c701ca01f409d85e70c920cf4124814b0b1a0cdc2b685650a2e0e3423f870a866f08cc0f984d304b219143d68528827303941c482c700fa189409c42c78276156c2c4823303a504e61c4838101ca217c2c681390aca0cdc2e3413982760d7c163823309a6096409c8644858f15b428b838d058d0cde0f9851710cd0b9606587bf0b4d06be0d7809d1081017604a822f0c62017410f42c788fe13e20e9c51703a50a2e265828a85331fd4065428b819616ac28b839910221fd20c9c4770326134423f839305a508f602581a104790a16263833e84830d3c1944025889e0d7415188cf0c1a0b1c1818025000d0326119859906c2174c00a80c883b7076c1a342398b9a116c44981df068d08ae2158336801f0a8c00741d981da0b92007c25b0c3e17c400783cc82c319a41ca829903b104de01a837901f1041e1468295058a0c72076c22d0abd0336076823c8197169c46280cc80b708ac0fb82410905015e1448259082a009c0ca81370195014620a8284806705840f9822d04720a2c133841500b6014402b810708be00ca13fc56d01ca1564116827f0aa9033606685aa879f1b4c2d040cd8b4e10dc06642dd85420fb416d841c850f07cc1ed41518b4e054432140cd8e7a1b24066426f89ea09b604d82d2819b181c1fa403186b61d4c16e836b019a18fc01886bc819300b422780c9019903962d3843701c90916133826305420f3c2208485117e0794143812104dd067613183ce8193032431f819c84831054090828484570a0c1458131082907c604b8006826f029c0f84111826e04420fcc12d04661cf414281f907b506c613180d509760904122826d08c606c20f8c177045504ae105808a823f023c09582d281a7047c06980f88257036409580fd007619820c9c4f30b8613d209fc2db027d04ae0c9812b03e1110615b844088cb0b8426f846509b503fe1eb872501fd10de21b85a6844b04f420a4139844a04e2212c28d084914160f984da89c70b8414481e509c513ee0f9859c89c718fc17182f9090a22fa031c03707ae018c07f44df85c2098c18e84ad09150446119811089b717ac14344d98d5a166a26bc8070af1135616984cf85420a4c16d831a837b0b8409d822f0379133617a8792899723142d344c588d610fc1fa40e385c2098c101831d09760904171818105fe038a255c2631029120617082670406120445b82870956122a1bac2e104ce154a0f8c1f106ea012a0e2c6b30389108e0468422875b0a8414983ac898717e407f419383e20dd40c980fe897f17ac1708267050906f6145828504d6120a043c0870132001a068c0d1037912f618e828709570b8c241445b88b611642e641bf81b20f5c07d8645037e08f224ac3a11021058e00181b302c50f3e133831a871b0e3409d83ce891f105418e448d874213d2245c26305f208fc18e86c1054112061018374807b0e5401e80fe88f710b424388be88e3099c11f426f8262012a09ec13d0f1907e60fc841483e3098c13781f086eb098c136837483e303441204193806e012a0c8c2e10276009c20a82890c7e07c40c9819105c60be438784930fd2119e149831c88cb0b8c31f442582660c72196c2a105b60a4c04f8424864f0f9c150832708ea0b6c149841b065a0a921bac1a1047d07463b7823107d214fa0c3c0030f3a061c3e5419d833a1af20d6c7b501fe03e43c081d100760354003418385f61e441d88829035a1304330818306e911861ac87cd08bb1c9c1d8445781aa03e218bc3170fb10cb6099828d065902ae099828d01550d3633a834d0a651106150831a8833105c44542bb88120aec085441584d609a402543ef852a0a4c16943bd86b20ef200fc3ef003d0ec62ea83b110510fc616880d90a0221f4122813103621ca407c43db8466) (ReplayFast.packedGroup 6 0x74035813b00de04d208fc18107160f7a037c2e104c6099c25e406b80d601bc26f811f0496095409f85cb0b1d04fe00e808f025a00f409f8337033d04fe00e813f033d047e09a806f003a0f9c13182670786069408f82a508e6170443b41a580d60a8400e83e704c6099c1e1811f08e606941c1814b0f4212ea08fc46905ea0cdc2758381070e047a0d2c2a107ce11cc1fb81a4833f0b4c01a811e82e30f9c2108767083501be00e836708061004284815d02e20bf4003808308c501ae150801d07ce08cc214833f020607cc279819f032e0bf414a802702fe05f425d841500961af4003806f00d60b2c08b40c7836e0a841f3857b0b56031c39f858c836f00742ab81fb03fa10ec2bd41b18496113204cc59f00020ed200ec01d0b56050c00e85ab013200742d585070682168c1de88a90b3d050e452873d089e1792058c40302860424058838308b6081c1fa4143880211440e1835d05fa1a4c22d8013028619840db41a18e7a059a0b0c59b041606c204cc8a50c2500762988099003a0fb400e81a1013214c427084010b3e00041da81610abd00760d082a1013214c400e814b02de040c287857a803b0f9c200859f0002110c39f858d055e00742af84290ade13cc19f83f783ae001a0d0c0990a6206841fb83ed82960fb4351857a87db10c40b4859f00020fb21fbc4e10802167c00085570fea07f42bd84c507db157c1dac4490ebd06862638531034205bc2bd81fd0949068627084010b3e0004221855703fa0abc2bd801d0df6157a04cc53107ce1cfc209858d0b46130417d83ed04c6068425d84610af6082c3d580070132132c1c08395006a0b4c1da80a287db104c2d182fb09821cfc2c684e107ce155c0fd81fd07da12ec2bd84dd07ee144c15a8669063e0e5416945138b1a05bc17988370b2a001a288c2e100b5143e107823503fa0b843e7805a8a171ec40a6865482c30b84200842902c1142608183e7066a0a641d8829305b6027c16e45078672176c19882fb10fe1252281c28f066e0b4a27fc14b0d4513f623485f288bb11741d0429788520f9c206830708b20a5c23a44f986ca023c30483fd00b113ce18383f3076104de17e80d9026e16c2276c4dd08c1137e22288a6819b03342a2418787ce075c368858e801f061c00741918322003a1e2c3c5001d1346444800e85770aec00741d183a2003a091c123001d005e00b800e8147028c007415382a6003a265c801001d02c6058800e8443088400744c58ff6003a159c2b3001d068e0d1800e87ff0ffc00744958c8e003a248c635001d037e06f800e82e305c400741038206003a0b2c165001d0c8e191800e88ff1444007447989fe003a217c42f001d05be0b7800e82cf059c0074407880e003a23bc585001d11ce2cb800e88db144c007446b8922003a104c209001d05760ae800e84fb09f400742ad855a003a176c2ed001d0a7614e800e83d707ac007446589da003a231c7ed001d0426084800e88c3238c00741ed83da003a023c047001d0f661ec800e88b7194c0074451913a003a227c7e1001d11362bb800e8897211400742318462003a20fc41f001d111e2b4800e887f1dbc00741998332003a018c0310ea106e60dc800e887b200c00744398f96003a21bc667001d10c6442800e885714740074429889a003a20ec617001d10362d4800e87cf0f9c007440b8d22003a204c657001d10163c2800e8807112c00744018c82003a1fec567001d0fee355800e87f31a9c00742f385e6003a11dc23b001d06ae0d5800e87ef208c0074335866a003a1fac835001d02f605e800e87e7150c00743ed8cee003a1f5c6e5001d0fa6308800e87bb1bb400743db8e9e003a085c10b001d0f3632d800e86270c4c00743bf8d1a003a1d8c5d1001d0e862b5800e845308a400743998b0e003a1c9c68f001d0e363f8800e870b1ecc00743798fba003a10bc217001d0d7e340800e86bb1c6c007434b8d9e003a19fc54f001d0cf6362800e866f11b4007432788e6003a183c409001d0c0e1fe800e82b30564007416b82d6003a0b9c173001d057e0af800e85370a6c00742f58872003a172c479001d0a5e14b800e858f100400742998806003a148c405001d0a3e205800e84ff1034007422b87d6003a0ecc3e9001d05a60b4800e83a70a3c00741c38522003a0d6c451001d069600783e708160cb42e84105801e0254082836503060a8404083e70c120efc43d85d1054a0b6c19683fd0835060e007809507ed055e04a822f01b7183c00740918122003a040c00f012a0f9c226854f0102055c00340c7801e080c11480db09761e2441184dd05e502b6007835b0466023c096836b018e19e431f80ad02fe161a02cc13b06ca023c30480f90bfe06b4291805907b9058600783e70305054600786690a22140c1598007014620040b081508343003c1f3820304c621da071c26701c5060e2048297064d039630d800e8197156c2bc80b984ce119203ec00f0cd21dfa02ec1d90ab500c61f9800f8172168403e80cb0b4e03941a085a3006214c41ad805d0af61e7c2af879b006214c405c85a1019601f41a0800f0b4500c6065807d0682168c05c85a10b4e06841a987f5006215ec28d80a7086e1e6c2ea80938d86167a018c0cb00fa169c1a085a30172168407280310b3e074c115827f0abd00c603e83530b4e)) (q (ReplayFast.packedGroup 6 0x9404d857b092e16aa04dc09b00810096008802500d200fc05785ab0172011410b846f09ae07f407080b1848614c2022c2e103e614141d48414804b00442f580af004a01142bd40af8bd608cc1b4802d0656008c003815910a9011621480450b56125c1dc4045803a0f9c2c8853504b604742dc84c105461532012c011015e0094066857a804b004405780b10b5611bc2f9801108de17ac01281ab0cc208cc1b4802d01921f0c1958045000e056419e4025898e09941c081ab0816001c06a80f900ea009433640b1803a16fc24b857e815f11dc04dc33500f70e3c0354071854200741f3826304ce11c4038814507f5019637b80c280230044150801d07ce019404d88a50e7a168427a844f101a09b4073830506de037c003807b0da614c2046c22f0c6202341c2821f02e6001a001c16f003a0f9c23482ad088e072c001800704f609cc14d84d480cb004404d81a1003a15ec0fe806500ce01b612881fd0e0219ba032c01d00ca019c38080da80cb068400e806704a201943de821280cb019c119806480cf1cf4057406580d21af4150801d07ce10f4064802d00da030c052806500ce116a036c73d114a01b41358113063902be452880d114a113c13740ad83a609fa04dc0e101270d243ad85aa80d30a8415b80ac80230044048806880f708bc0b982d880d302c4008801d0e8a1c3400e804b01c21d140778469085e01a426f859f05d612840f3855e809710a400ac22d069602fc440820706f2001a008c0b101ea0044070834907ce0054025840304721c32025c34909be024a00ac32705ca0d2400a870d0e020d2445483e70852130436880c904660b4c2c78187013602bc31f8094802b002406488aa802302c407a842f064e0b9400e80e1114a0d04082800901ae0b4c380807b0136192435c814b029a164c2b280d9009608ec3308015002203f2082c0f500d2007407083490d7e22aa07ac0b101c20d24077c8a501dd036e2d78351115102c62d580b108d2007414240b18b56131c05880e1065e11bc00e819902de0ecc22380750396072411480db08fa07bc0d9800301da0b3c1d5814e81c300742d040cd89fa16aa058c0b1019903761a08670819b03343fa4081803a10a408181f30466101c04081970f1e0b3c0e240cd8b5600742bd810d0b41031e21380cc8083007408181f30082101a058c01d0af616ac12987f30b4102be26e8301022a049405783c901ba045a04ac42908720e741cc408182ca007421481f30466101c21c829e80e70e04006812880d703640df81310242191411e406987ce100c11c404f83fa053410a404b87e203644744003803a0f9c14782d1059a1e3c14f81cb0392000c0f781b280831e3c0e5401f8e0216fa00ec06b003a01a439e801f06ca04ec00bc11f002d007e03580690e7a0a8400e80730082007c0c18095087608bc10282a5043e0ffc0b8401f80d6013c03482a100e6010439e88a506120f9c025861503fa02c4152808105ca0c9c16982fd0722149c1818421003e05c2058c06b003a070c1b38403085606e434a82d2809701a4039804100d61cf4150804f114a0f9c058857d0ab6137c15282eb03ce128423484f10fee0cb42f1404180d61cf4150804f114a00741f381a308520cfc0fc82a508121084020841b05ee077c28682db082a012c16982cb063901ce03580690e7a00741ad807301020b9419382d307220b1408385ff079618a413580e08103197c035407380d201ac1f388a5003a0d6c39e82a1027e20b40ce406980d62294309806b009e0074184807300d218ac04880c7001101a600e835b08ba01cc0358069009e229400e830907ce0d6c17d887703f6024404086150bea16ec2ae40818b7615e2039c06900d6013c18480f50c2a0444172832700e60d042d140738852007404088a507ce0d6c260887700e60b4c106878302b20412088c0f510ae1032039c01d01060d6c260807281eb10a400e808100120d6c26080f5064e0d741c887830d2a0cec16381058fb605f41a381d50d4103d6260801d06b610a41f3840d08160a6440d862700e71cb41b5835480d301ac452861300d201cc315801d06120244004804f018f1854391407380d622943098069009e00741f381a308520cfc3b282a500e60b9419384ef05ee031c020850d0c8a0b4c1f38429067e013c03588a50a02198420f81db047d031e047812d10ba04dc1d8407387ce10a419f88a5003a102c27b829907220c5400383b10222082c07a4069803a0d6c17d83bf018d013e03581a10fea07ac1d18391085e22940b383e708e600741108383018e001c041807304ee0b4c241864504ea09e40d481c700d2013a063c3e709821862056c17f083901ae0db80ad020a031c035813d02ae13642b641a5875a100c16e415784a6142a09ec01d00a304ec1708233027a0142082c0ad036e0f9c00e82a106ca04fc13182e10276099c267831d08820b8c169804b072e0ac2063c0ad00d606dc150801d07ce15ec2d5810508de201c071858c815b16ac03581b70542055c063825303fa02b42fa8654815b214c214801d03460f9c05682a5083613fc14b415780d606dc1508267018e055c0c6c71f0abd055e4298429003a08cc0d183e7025a02b414082a5080a106c0c68296818f00740ab857a80d716ac06381b700d504fe17e81d709da0efc003406b8542) (ReplayFast.packedGroup 6 0x14a01cc009007200ec022825308de139c25180b0808b094c022856303860d8c304871906410116129846f0d12139c27580b9094613241c082130b2201d402d403b8bd6011401f83b90075011602e80450ac501760e183630c12124419083c70631011600185eb085a10440224039800600242ad8039055610b423784d7017201363e4848708f6126c12e825f03d20bba01cc0030ab617ac02281f302061f24243842d04b2097412d825f0af2013423481ab067a055401c800680130024048805c80d718bc2b6405f91ce000a02ec0090b561544001805d0b7e162421b856d086a062c02ac12d00a9017602e805f03121c7c029405f80be068c2d0405f88de158c2ad81c306ce094c07584ea80bb000c0b2812d00aa1d742b1405583860d9c047832308c600f41e082ff08f2140a027c75d0abd010e03484b7045605b2004c093001100560d68014801300242d0401b820606b417a80ac80130024001807d00361d742b6401b80fa070c334804f063e0e0424a83dd0672083c0a8804300360934327401b80060174297859302f2105c1a0801a809f0bfc0f6404382a219a403e820f046e080c02e821d029604bc001403582ea084a004c0030012070c15580430a7a16242b681fd02f20ebc2e382ed092a00d403a8087009e0bca021c00900aa010c1d08495070201d41ab80528087014c418871f0a55006e05480b3003607d41dd81cd0085015600482350386014c0d8805502ba0bcc05e803500d6163202ac1c3036201bc043852f00be01541338395006a064c13b80a3000d01be0438003038606c424a805f00aa0e5401a82d301460a4c003838300de12b4045855d03fa01c2037c00300de12ec0fd820b0aba01c63c5859280df0764169405f892a070c02a83810e26099406e8469018d015618f84b505fa0e0c23980a305ea0b4a029c0030eba156a004c003008e06b402a8053095212b4253835f0462052c0048589010e125402d837f0a7e117c238859b0ae21ec202dc0470386017a029c055008e002429e8589010e0d4c24a81d103fa1c340a5816b000e0e0c108824702c10026004852d03fa0154129821300ea1a8c237814b09d60e0421f400980aa06b4004825308de070c27384eb09460e0410982110a4e01d40a5831307f900260018047038600a4087849500121604237842d0d3e014c02d84e50702017e21f831f02d60e0a02dc003085a128c371817b0202010a02ac047035a040c23683f305a600d4043843e8097081c042821880831c04008403b801a053c29582610ab900460a085be8007004400180258a2e00860ad8021089e0b4a010c8a505ca06ea00ec32b0149001628b88a50919000e2d5802100220094001801d037a1684316808c800701040108011004a00742d080030712212c00e85a107121204002834d0bfa0c342974005803a04240258005014211f2001c2e100be137c001869f048a1632001c2e105420f9c240807f0006081423e803b071e0e7c18b82f2807717ac170806307c2015407d837b05e60b54169400380d20b8402d84810bd6000c01d809b029d00ee034855d000e132404b803b098501a6103808508fd017e084805f08de201c3b080710b19017e20185eb05c20a841f3804b040a08241bd829503020e3c1eb848e8097066417a840307ce05bc1f981090542001c1698295060900962d58021004a1fe407082e707120074263826508d213a40cc834d0bfa0c4403a8079045214ba012c041004200442f580e1004a100c2af804b09320e0403484990702053c00e82030a4a08741a686e880971fd400e804b069a05bc37486f8804b17ac012846f0abe1114132838110c60ba402f806982be05cc003808508ae053a02fc3e705220c1c16f8475029e0f9c14885eb003a080c290883f06e2205c1f5821d051609cc07881090576017a012c3e702de0fcc148830708d20b7c2af8265070200940a7404b82de108a020c04b004315ec01085ab003a051c2d0402180f60104010806900dd026e1c7839f05a501fe1f382db05260cdc03f40958bd60b8403183de80f7010401085890ab60044170806f08de111440382450af101be00885eb05c20a84037805b046a025403d806307be0f8406083a680c717ac17082e300c6120c20a84da812b0f9c1c7839f066a0fbc16982db00ff027c0d2407b86d20b8426683df0f2610540c082f109a901a60c685aa808315042bd403f801a033c0fb864501a1009603d82d2804300440108069007e0a84012818905c202e40208233050e01fc0fe80810b36091c1098075024e0a9420281770446089c12c80a7031e0a0a040c69f0b1901060088021017200940c4801d008201fc0fe80810b7e14c4339859a810302e4061407f8b121a7c0654041802202e41708069007e00742a9804104d6105417a8337006e058c169838f01fd00860128429003a00441f385eb013602bc119807f010202542cd825b048e1ae43d8807502961b4422980210719025624b8081846610a400e83e703e6040c0da810a80ff16242bc869f046617ac04081f30206134c19a83f903ba09c41c780d300fe0252057c09b004a10a400880af017e14c42cd825b07ce04742e384c10da102fe0fe85eb003a131c05f80c3842e02c42d040bf803a0ee402086630c0102be00e83e70afe14b42bc82410da213042c0409b8022))) (q (q (ReplayFast.packedGroup 6 0x242cf401386a21972008c00300120cc432e400d800607cc0818233025a134c20a8027006e06542f081c0800f0b4c051812b000d0026004800d0049003e30e81fd0cdd00360068091001a0024007805f0342019c008806d00a50046004805f00ce068439e87650af60944380802d046606b42c885e700ea07fc0a5886b033618fc0bb812500c9003e001800d0012070c21b8367001e017c0d0801100ea14e40294011800600240d081c306ce003c34a843706420e8c02982d304a2215c1e6400f811e0e6c190400d8012009400488a500be1cf427a8381001a1d1418585a0801b050c004c0090b55002e170859b04c6099c21285c70a7a0dd408c86da8013002c048800b0022002400685a1028e014a006c003001a04ec1b48009035a08cc0074011800610dc027400f805a0afc007801c8017002c00880130b4200241c4800d1096175c24086030a5d004e008800b0012000c24387f9002617f409c8419002b11ac29740138006121c20b87430ac613142c84011801a004c005800900220e2417081470bae14b42bc85b304ce098c21285808027004c00580090e26095429680290afe19fc1874013801600241c480118a6a15fc33f84888017000c00680090386112c1b180190552002c0098011072e00541c081c307ba027404484d1055a13aa00ac25704fa0b4a008c2e100220d8c22581c3053a1bd41fe81af096a12e425882ff07d2027405e801501e60b0c01783e4802b000c22f845902920c6c13481848027000c41c800d06c6002c00881c300120f7404e808909a2001c248869f10961fe42ae83810dea038a008c22d0029002e0018019055200341b1844b03860024008801b00160e041cb801304aa1c7c383868300ea052c3b6850280270b4c1f785d7109615e405182670cc206a411f400b801a0b841b1844b0386002414e86f507fa12d425882ff06fa002c009837705860a3c20a82f110560c6a00dc0450023000c00c82a9001a112c004801b003e0e041cb801104aa008c3d3852a804700341cb82e106c6112c0e181ad07b60b0401583d5082a0be416984590725007e1b181c3053a0ff425a82ff00ea0df421e80130ab60a3c12a8034803700342258009098e006c1c0839705ae004200dc4c706c6070c14e83fd096a0bfc1be843d0026156c14782550c01006600683630896070c00482fb0742048c1c0801900360b4c24c827c803701141d083810a3e004200cc36305f6048c22582e102660a341f182d3082a119a008c2d30ab607641c981ad078a212419b400d8b560024006801100820e1c38a82e6802300e4008800d0012006c01180090032003200dc003055202d4155830903860c8c018825503fa21cc2348697051d0046006801101221624004801f06c2002418481c30646125403a8083018a006c14685e7049209442cd813f05e5006e00184370075004600680090022024400d4041845e095c0e7401b8012006c01c80238ab61c042b1401b801200661c3884b02c9004636b8003092a01d421b83870592014a006c5ab001a00440048387003214d405d853680330f3c0044011802200e407680e4802b05a4023801b096e1e2410d4011801a004429e85c70b120d0c00440118012004402987ab0a610046004800d0032004401180150a59008e1c387ab0cfe1d8c2c04019835a002400685db03860e1c00c852d03fa095410884eb029611a413f40198006070c08d87ab07a6160417480a9003202da006c5ab001a0024011853100061d1402085f7076e010c146826704c612ac36083328087010410182b508ca00e407640418dfe1632011c00d0012000c1ac82fb11a2125404484d10036008c3ae852a80471254044807506b20bec46881c3070e046c1a983d1051a0ad4132816f08d202f4003401b82d208c200ac7bd07650036004800d008215ea006c009001a0d6424a82fb002a0a3403a8489070e14b401488ea802b000c0f188390ab5003600a849506b20e840e18009070e06b40068379051a0df4030824f06da0e94425801a802b00241c38235001a212c001828d035a12541d080090206006c11883f3074a12bc162824f03c21e5c13a804909260cca006c49500ea0d6417d8009002a078c0064015898e06b40e18009070e040c3a3827e801b0e1c2968029056a046c14683d080130054046800d0b12010c004806b000500260068589001200541b485eb046600b4011832b03fa001c0ac83d8808700540b280390ad900ee41c856c801b002400a800d00731d74001400d801a00e404080b90abd00e600685eb0006121c237842d092e1f242ef86ba801b000c1b485eb02ca01542ad8563007e00342ae87090129005600480390b56000c00a843500b600ec23781e70d3e127424284870b4214c42c6834f05c2080c0ce826709160a341db832480770054021806902de0114240803b073e0e3c0018417090a0b4c19b829302a6069c00340459072000a00ac0150ada011402d82ab08de00542958563100e1574101804d05c2099c24583b7026618cc2b2404d800611bc216804c80b70d8c304866907f901160b78069002a010c02e87c10a56158c2ae834f09921d0c01d838109d21394234831102a6001c03a82b280770b842f58063012a0f8415e82b9060d00e62d580090072011438f803b007101160018189046a20e4288403b8312) (ReplayFast.packedGroup 4 0x140048561098a163a006c0910009001e00480070ac1002e002804b070a0fa40f8821e800f0014004822d110218f40258548800b004c005805f0012001c00b801d02760b84004801b03420014128800d001d006e00185b7003615b200ec0030afa006c2ad40178026017c028800a801b0d9400b40078006004c005805f001200740068455031a000c006813b000e0964133826b03fa120c06787410ac6157427c824b099217bc07486ee800f003409d82e103fa001c12a80f70b4208441b2811f02960fcc23682d2800f000c216813b05c2002426d805903ca120c17182f9090a105c24f800705d201cc1f0400d801a007c1338080803f000c119842d003d00360018233032204ec170800d03e6095414482590bce01d4229401d803a014a00dc179003500761708233003a08940018233001215f4219801f8276138a00ec23305c200340f9810309f615e4100823302760b8402b85fd06ca15fa00dc8330005002e298801d001615cc2bd400b803a004c00d85310012017c00081a10b1201dc36c800a803b004c00d80050b55006e2bd801b081e14c200dc57b00be04d400980b9046a12fa000c003054e0d14055800080330264298400180020d3429a4013800600240098018800f04b41338263078600fc2b1808f007a001c168819e8033)) (q (ReplayFast.packedGroup 2 0xa9c00382e10002002c34f816f006614ac22a832907e615940558133051a078425784b307d5002e004800700020014005888b0a5614bc0b48520801716341708005040613141338263091610941db83730ac9001e0028009066203b400382eb001e1bfc005400f800a03b400583d310a60052003c0070dfe) (ReplayFast.packedGroup 0 0x3402f801105c200842d5805f0012006400180050012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440171 : (runProg 6 (evenMask 217) (s2440171,get4 s2440171 0) p2440171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h27 h28 h32 h33 h56 h58 h60 h64 h94 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u96 := (R u33 (R Z4065 u32 32) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440171 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u27 Z1248 27) 57),Z2586,(R u65 Z21 65)⟩,⟨Z469,(R u96 (R Z1653 u94 94) 96),(R Z2802 u120 120),Z469⟩,⟨(R u7 Z722 7),(R u121 Z2102 121),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 Z722 7)⟩,⟨Z956,Z2329,Z4026,Z956⟩⟩,⟨⟨Z181,(R u27 Z1353 27),Z2644,Z181⟩,⟨Z488,(R Z1761 u97 97),(R (R (R u56 Z2885 56) u64 64) u184 184),Z488⟩,⟨(R u96 Z787 96),(R Z2169 u122 122),Z3610,(R u96 Z787 96)⟩,⟨Z1051,Z2371,(R u33 Z4085 33),Z1051⟩⟩,⟨⟨(R Z298 u69 69),(R Z1496 u94 94),Z2663,(R Z298 u69 69)⟩,⟨Z588,Z1865,(R u121 Z3039 121),Z588⟩,⟨(R u65 Z843 65),(R u60 Z2229 60),Z3960,(R u65 Z843 65)⟩,⟨(R Z1123 u94 94),Z2414,Z4139,(R Z1123 u94 94)⟩⟩,⟨⟨(R u65 Z415 65),(R Z1577 u32 32),(R u101 Z2742 101),(R u65 Z415 65)⟩,⟨(R Z646 u69 69),(R u101 Z1938 101),Z3158,(R Z646 u69 69)⟩,⟨Z901,Z2258,Z3987,Z901⟩,⟨(R u71 Z1175 71),Z2485,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1279 121),(R Z2591 u122 122),(R u65 Z62 65)⟩,⟨Z476,(R u96 Z1657 96),(R u56 Z2813 56),Z476⟩,⟨(R u71 Z739 71),Z2117,Z3260,(R u71 Z739 71)⟩,⟨Z970,Z2348,Z4032,Z970⟩⟩,⟨⟨Z185,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u56 Z2648 56),Z185⟩,⟨(R u27 Z503 27),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2936 121),(R u27 Z503 27)⟩,⟨(R u96 Z794 96),(R (R (R (R Z2194 u35 35) u41 41) u59 59) u171 171),Z3939,(R u96 Z794 96)⟩,⟨Z1058,Z2375,(R u33 Z4093 33),Z1058⟩⟩,⟨⟨(R u71 Z330 71),Z1506,(R u60 Z2667 60),(R u71 Z330 71)⟩,⟨Z596,Z1869,(R u57 Z3112 57),Z596⟩,⟨Z859,(R u60 Z2235 60),Z3968,Z859⟩,⟨(R Z1127 u94 94),Z2421,Z4146,(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u96 Z1588 96),Z2753,(R u65 Z424 65)⟩,⟨Z659,Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190),Z659⟩,⟨Z905,Z2267,Z3993,Z905⟩,⟨(R u56 Z1198 56),(R u121 Z2519 121),(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),(R u65 Z68 65)⟩,⟨Z480,Z1752,(R (R Z2853 u103 103) u120 120),Z480⟩,⟨(R u71 Z748 71),(R (R (R Z2143 u34 34) u58 58) u170 170),Z3293,(R u71 Z748 71)⟩,⟨Z1008,Z2361,Z4056,Z1008⟩⟩,⟨⟨(R Z189 u67 67),Z1434,(R u56 Z2654 56),(R Z189 u67 67)⟩,⟨(R (R Z540 u67 67) u91 91),(R (R Z1843 u35 35) u164 164),(R u121 Z2940 121),(R (R Z540 u67 67) u91 91)⟩,⟨(R u96 Z798 96),Z2219,(R u33 Z3946 33),(R u96 Z798 96)⟩,⟨(R Z1072 u69 69),Z2379,Z4106,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z362 71),Z1517,Z2689,(R u71 Z362 71)⟩,⟨Z628,(R u101 Z1901 101),(R u121 Z3137 121),Z628⟩,⟨Z879,(R u60 Z2240 60),Z3974,Z879⟩,⟨(R u71 Z1161 71),(R (R Z2458 u64 64) u176 176),Z4156,(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z431 65),(R Z1605 u91 91),Z2771,(R u65 Z431 65)⟩,⟨Z683,Z2048,(R Z3205 u122 122),Z683⟩,⟨Z909,(R u101 Z2310 101),Z3999,Z909⟩,⟨(R u96 Z1213 96),(R u121 Z2532 121),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1337 u94 94) u122 122),Z2630,Z141⟩,⟨Z484,Z1756,(R u56 Z2863 56),Z484⟩,⟨Z758,(R Z2164 u122 122),(R (R Z3311 u120 120) u124 124),Z758⟩,⟨Z1019,Z2367,Z4060,Z1019⟩⟩,⟨⟨Z289,(R Z1470 u157 157),(R u56 Z2659 56),Z289⟩,⟨(R (R Z571 u28 28) u140 140),Z1855,(R u121 Z2944 121),(R (R Z571 u28 28) u140 140)⟩,⟨Z802,Z2223,Z3953,Z802⟩,⟨Z1094,Z2388,Z4132,Z1094⟩⟩,⟨⟨(R u71 Z367 71),Z1553,(R u101 Z2729 101),(R u71 Z367 71)⟩,⟨Z635,(R u101 Z1934 101),(R u121 Z3144 121),Z635⟩,⟨Z894,Z2251,Z3980,Z894⟩,⟨(R u71 Z1169 71),Z2475,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z453,(R u96 Z1642 96),Z2796,Z453⟩,⟨(R Z701 u94 94),(R (R Z2060 u103 103) u120 120),(R (R Z3210 u94 94) u122 122),(R Z701 u94 94)⟩,⟨(R u27 Z926 27),(R u101 Z2317 101),Z4018,(R u27 Z926 27)⟩,⟨(R u96 Z1225 96),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1268 121),(R Z2588 u122 122),(R u65 Z22 65)⟩,⟨Z470,(R u96 (R Z1654 u94 94) 96),(R Z2803 u120 120),Z470⟩,⟨(R u7 Z725 7),(R u121 Z2106 121),Z3247,(R u7 Z725 7)⟩,⟨(R (R Z964 u67 67) u91 91),Z2341,Z4027,(R (R Z964 u67 67) u91 91)⟩⟩,⟨⟨Z182,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2645,Z182⟩,⟨Z490,Z1799,(R u57 Z2925 57),Z490⟩,⟨Z788,Z2170,Z3689,Z788⟩,⟨Z1053,Z2372,(R u33 Z4087 33),Z1053⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1497 u94 94),(R u60 (R u56 Z2664 56) 60),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z593,Z1866,(R (R Z3050 u91 91) u124 124),Z593⟩,⟨(R u65 Z845 65),Z2230,Z3962,(R u65 Z845 65)⟩,⟨(R Z1124 u94 94),Z2415,Z4140,(R Z1124 u94 94)⟩⟩,⟨⟨(R u65 Z418 65),(R u96 Z1581 96),(R u101 Z2745 101),(R u65 Z418 65)⟩,⟨(R Z647 u69 69),(R u101 Z1939 101),Z3178,(R Z647 u69 69)⟩,⟨Z902,Z2260,Z3990,Z902⟩,⟨Z1177,Z2486,Z1177,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1280 121),(R Z2592 u122 122),(R u65 Z63 65)⟩,⟨Z477,(R u96 (R Z1658 u94 94) 96),Z2843,Z477⟩,⟨(R u71 Z742 71),(R (R (R (R Z2138 u34 34) u41 41) u58 58) u170 170),Z3261,(R u71 Z742 71)⟩,⟨(R (R Z992 u28 28) u148 148),Z2356,Z4033,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z186,(R (R (R u27 Z1367 27) u59 59) u155 155),(R u60 Z2649 60),Z186⟩,⟨Z520,Z1818,(R u121 Z2937 121),Z520⟩,⟨Z795,Z2198,Z3940,Z795⟩,⟨Z1060,Z2376,(R u33 Z4099 33),Z1060⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1507,Z2676,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z597,Z1870,(R u57 Z3118 57),Z597⟩,⟨Z864,Z2236,Z3971,Z864⟩,⟨(R Z1128 u94 94),Z2424,Z4147,(R Z1128 u94 94)⟩⟩,⟨⟨(R u65 Z427 65),(R u96 Z1589 96),(R u56 Z2764 56),(R u65 Z427 65)⟩,⟨Z679,(R u56 Z2028 56),(R (R (R Z3184 u58 58) u64 64) u190 190),Z679⟩,⟨Z906,(R Z2274 u124 124),Z3994,Z906⟩,⟨(R Z1203 u32 32),(R u121 Z2523 121),(R Z1203 u32 32),(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2616 u49 49) u59 59) u179 179),(R u65 Z69 65)⟩,⟨Z481,Z1753,(R (R Z2855 u103 103) u120 120),Z481⟩,⟨(R u71 Z749 71),Z2145,(R u96 Z3294 96),(R u71 Z749 71)⟩,⟨Z1015,Z2362,Z4057,Z1015⟩⟩,⟨⟨Z284,(R u96 Z1437 96),(R u60 Z2655 60),Z284⟩,⟨(R (R Z545 u67 67) u91 91),Z1845,(R u121 Z2941 121),(R (R Z545 u67 67) u91 91)⟩,⟨Z799,Z2220,Z3948,Z799⟩,⟨(R Z1075 u69 69),Z2380,Z4107,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z363 71),Z1518,(R (R Z2695 u120 120) u124 124),(R u71 Z363 71)⟩,⟨Z629,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3138 121),Z629⟩,⟨Z882,(R u60 Z2242 60),Z3975,Z882⟩,⟨(R u71 Z1163 71),(R (R Z2461 u64 64) u176 176),Z4157,(R u71 Z1163 71)⟩⟩,⟨⟨Z436,(R u96 Z1637 96),Z2784,Z436⟩,⟨Z685,Z2052,(R (R Z3206 u94 94) u122 122),Z685⟩,⟨Z910,(R u101 Z2311 101),Z4001,Z910⟩,⟨(R u96 Z1219 96),Z2541,(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨Z158,(R Z1338 u122 122),Z2641,Z158⟩,⟨Z485,Z1757,(R (R (R u56 Z2880 56) u64 64) u184 184),Z485⟩,⟨Z771,(R Z2166 u122 122),Z3382,Z771⟩,⟨Z1020,Z2368,Z4063,Z1020⟩⟩,⟨⟨Z290,Z1487,(R u56 Z2660 56),Z290⟩,⟨Z575,Z1859,(R (R u121 Z2945 121) u122 122),Z575⟩,⟨(R u96 Z803 96),Z2224,Z3954,(R u96 Z803 96)⟩,⟨Z1103,Z2389,Z4133,Z1103⟩⟩,⟨⟨(R u71 Z368 71),(R u27 Z1566 27),(R u101 Z2732 101),(R u71 Z368 71)⟩,⟨Z637,(R u101 Z1935 101),(R u121 Z3149 121),Z637⟩,⟨Z895,Z2253,Z3981,Z895⟩,⟨(R u71 Z1171 71),Z2482,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨Z456,(R u96 Z1650 96),Z2797,Z456⟩,⟨(R Z702 u94 94),(R u121 Z2093 121),Z3211,(R Z702 u94 94)⟩,⟨(R u27 Z935 27),(R u101 Z2320 101),(R u33 Z4020 33),(R u27 Z935 27)⟩,⟨Z1235,(R (R (R Z2567 u34 34) u58 58) u178 178),Z1235,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z1270 121),(R Z2589 u122 122),(R u65 Z31 65)⟩,⟨Z472,(R u96 (R Z1655 u94 94) 96),Z2806,Z472⟩,⟨(R u71 Z733 71),(R u121 Z2109 121),Z3258,(R u71 Z733 71)⟩,⟨(R (R Z968 u67 67) u91 91),Z2342,Z4028,(R (R Z968 u67 67) u91 91)⟩⟩,⟨⟨Z183,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2646,Z183⟩,⟨Z491,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z491⟩,⟨(R u96 Z790 96),(R (R (R (R Z2191 u35 35) u41 41) u59 59) u171 171),Z3823,(R u96 Z790 96)⟩,⟨Z1054,Z2373,(R u33 Z4089 33),Z1054⟩⟩,⟨⟨(R u71 Z320 71),(R Z1498 u94 94),(R u60 (R u56 Z2665 56) 60),(R u71 Z320 71)⟩,⟨Z594,Z1867,Z3105,Z594⟩,⟨(R u65 Z849 65),(R u60 Z2231 60),Z3964,(R u65 Z849 65)⟩,⟨Z1125,Z2418,Z4141,Z1125⟩⟩,⟨⟨(R u65 Z421 65),(R u96 Z1582 96),(R u101 Z2746 101),(R u65 Z421 65)⟩,⟨(R Z651 u69 69),(R u101 Z1940 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z651 u69 69)⟩,⟨Z903,Z2262,Z3991,Z903⟩,⟨Z1182,Z2487,Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1282 u91 91),(R Z2593 u122 122),(R u65 Z64 65)⟩,⟨Z478,Z1749,Z2847,Z478⟩,⟨(R u71 Z745 71),(R (R (R Z2140 u41 41) u58 58) u170 170),Z3262,(R u71 Z745 71)⟩,⟨Z997,Z2358,(R u33 Z4051 33),Z997⟩⟩,⟨⟨Z187,(R u96 Z1431 96),(R u60 (R u56 Z2652 56) 60),Z187⟩,⟨Z523,(R (R (R Z1839 u34 34) u35 35) u164 164),(R u121 Z2938 121),Z523⟩,⟨(R u96 Z796 96),Z2217,Z3942,(R u96 Z796 96)⟩,⟨Z1064,Z2377,(R u33 Z4101 33),Z1064⟩⟩,⟨⟨(R u7 Z344 7),Z1509,Z2677,(R u7 Z344 7)⟩,⟨Z598,(R u101 Z1891 101),(R u121 Z3132 121),Z598⟩,⟨Z875,(R u60 Z2237 60),Z3972,Z875⟩,⟨(R u7 Z1149 7),(R Z2432 u103 103),Z4148,(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z428 65),Z1594,(R u56 Z2766 56),(R u65 Z428 65)⟩,⟨Z680,(R u56 Z2031 56),Z3186,Z680⟩,⟨Z907,(R u101 Z2304 101),Z3997,Z907⟩,⟨Z1209,(R u121 Z2525 121),Z1209,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R u65 Z70 65)⟩,⟨Z482,Z1754,(R (R Z2856 u103 103) u120 120),Z482⟩,⟨(R u71 Z751 71),Z2154,(R u96 Z3300 96),(R u71 Z751 71)⟩,⟨Z1017,Z2365,Z4058,Z1017⟩⟩,⟨⟨Z285,(R (R Z1444 u91 91) u124 124),(R u60 Z2656 60),Z285⟩,⟨Z546,Z1851,(R u121 Z2942 121),Z546⟩,⟨(R u96 Z800 96),Z2221,Z3951,(R u96 Z800 96)⟩,⟨Z1076,Z2381,Z4108,Z1076⟩⟩,⟨⟨(R u71 Z364 71),Z1519,(R (R Z2698 u120 120) u124 124),(R u71 Z364 71)⟩,⟨Z631,(R u101 Z1932 101),(R u121 Z3142 121),Z631⟩,⟨Z891,(R u60 Z2243 60),Z3978,Z891⟩,⟨(R u71 Z1165 71),Z2463,Z4160,(R u71 Z1165 71)⟩⟩,⟨⟨Z440,(R u96 Z1639 96),Z2786,Z440⟩,⟨Z687,Z2055,(R (R Z3207 u94 94) u122 122),Z687⟩,⟨Z913,(R u101 Z2313 101),(R u33 Z4003 33),Z913⟩,⟨Z1220,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z1220,Z1220⟩⟩⟩,⟨⟨⟨Z161,(R (R Z1339 u94 94) u122 122),Z2642,Z161⟩,⟨Z486,Z1758,(R (R (R u56 Z2881 56) u64 64) u184 184),Z486⟩,⟨Z776,(R Z2167 u122 122),Z3386,Z776⟩,⟨Z1021,Z2369,Z4064,Z1021⟩⟩,⟨⟨Z293,(R Z1494 u94 94),(R u60 Z2661 60),Z293⟩,⟨Z580,Z1861,(R u121 Z3036 121),Z580⟩,⟨(R u96 Z804 96),(R u60 Z2226 60),Z3958,(R u96 Z804 96)⟩,⟨Z1105,Z2409,Z4134,Z1105⟩⟩,⟨⟨(R u71 Z369 71),(R u27 Z1571 27),(R u101 Z2734 101),(R u71 Z369 71)⟩,⟨Z641,(R u101 Z1936 101),(R u121 Z3150 121),Z641⟩,⟨Z897,Z2254,Z3983,Z897⟩,⟨(R u71 Z1172 71),Z2483,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z459,(R u96 Z1651 96),Z2798,Z459⟩,⟨(R Z703 u94 94),(R u121 Z2096 121),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z703 u94 94)⟩,⟨Z947,(R u101 Z2322 101),Z4022,Z947⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2579,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u121 Z1271 121),Z2590,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z473,(R u96 (R Z1656 u94 94) 96),(R u56 Z2811 56),Z473⟩,⟨(R u71 Z736 71),(R Z2112 u97 97),Z3259,(R u71 Z736 71)⟩,⟨(R (R Z969 u67 67) u91 91),Z2345,Z4029,(R (R Z969 u67 67) u91 91)⟩⟩,⟨⟨Z184,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2647,Z184⟩,⟨Z493,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2935 121),Z493⟩,⟨Z791,(R (R (R Z2193 u41 41) u59 59) u171 171),Z3866,Z791⟩,⟨Z1056,Z2374,(R u33 Z4091 33),Z1056⟩⟩,⟨⟨(R u71 Z321 71),Z1505,(R u56 Z2666 56),(R u71 Z321 71)⟩,⟨Z595,Z1868,(R u57 Z3106 57),Z595⟩,⟨(R u65 Z851 65),(R u60 Z2233 60),(R u33 Z3966 33),(R u65 Z851 65)⟩,⟨(R Z1126 u94 94),Z2420,Z4145,(R Z1126 u94 94)⟩⟩,⟨⟨(R u65 Z422 65),(R u96 Z1583 96),Z2748,(R u65 Z422 65)⟩,⟨Z652,(R u101 Z1941 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z652⟩,⟨Z904,Z2264,Z3992,Z904⟩,⟨(R u56 Z1195 56),(R u121 Z2516 121),(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1288,Z2594,(R u65 Z66 65)⟩,⟨Z479,Z1750,Z2850,Z479⟩,⟨(R u71 Z746 71),(R (R (R (R Z2141 u34 34) u41 41) u58 58) u170 170),Z3263,(R u71 Z746 71)⟩,⟨Z1002,Z2359,Z4053,Z1002⟩⟩,⟨⟨(R Z188 u67 67),(R u96 Z1432 96),(R u56 Z2653 56),(R Z188 u67 67)⟩,⟨Z526,(R (R (R Z1842 u34 34) u35 35) u164 164),(R u121 Z2939 121),Z526⟩,⟨Z797,Z2218,Z3944,Z797⟩,⟨Z1067,Z2378,Z4105,Z1067⟩⟩,⟨⟨(R u71 Z361 71),Z1510,Z2683,(R u71 Z361 71)⟩,⟨Z599,(R u101 Z1892 101),(R u121 Z3136 121),Z599⟩,⟨Z877,(R u60 Z2239 60),Z3973,Z877⟩,⟨(R u71 Z1158 71),Z2435,Z4153,(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z430 65),Z1595,(R u56 Z2768 56),(R u65 Z430 65)⟩,⟨Z682,(R (R Z2033 u38 38) u39 39),Z3198,Z682⟩,⟨Z908,(R u101 Z2307 101),Z3998,Z908⟩,⟨(R u96 Z1210 96),(R u121 Z2529 121),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1336 u94 94) u122 122),(R (R (R Z2619 u35 35) u59 59) u179 179),(R u65 Z71 65)⟩,⟨Z483,Z1755,(R (R Z2857 u103 103) u120 120),Z483⟩,⟨Z754,Z2161,(R u96 Z3306 96),Z754⟩,⟨Z1018,Z2366,Z4059,Z1018⟩⟩,⟨⟨Z287,Z1447,(R u60 (R u56 Z2658 56) 60),Z287⟩,⟨(R (R Z569 u28 28) u140 140),Z1852,(R u121 Z2943 121),(R (R Z569 u28 28) u140 140)⟩,⟨(R u96 Z801 96),Z2222,Z3952,(R u96 Z801 96)⟩,⟨Z1087,Z2382,Z4112,Z1087⟩⟩,⟨⟨(R u71 Z365 71),Z1520,(R (R Z2699 u120 120) u124 124),(R u71 Z365 71)⟩,⟨Z632,(R u101 Z1933 101),(R u121 Z3143 121),Z632⟩,⟨Z892,Z2250,Z3979,Z892⟩,⟨(R u71 Z1167 71),Z2464,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z452,(R u96 Z1641 96),Z2788,Z452⟩,⟨(R Z699 u94 94),(R (R Z2058 u103 103) u120 120),(R (R Z3209 u94 94) u122 122),(R Z699 u94 94)⟩,⟨Z917,(R u101 Z2316 101),Z4015,Z917⟩,⟨(R u96 Z1222 96),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z178,(R (R Z1340 u94 94) u122 122),Z2643,Z178⟩,⟨Z487,(R Z1760 u97 97),(R (R (R u56 Z2884 56) u64 64) u184 184),Z487⟩,⟨Z785,(R Z2168 u122 122),Z3545,Z785⟩,⟨Z1022,Z2370,(R u33 Z4079 33),Z1022⟩⟩,⟨⟨(R Z296 u69 69),(R Z1495 u94 94),(R u60 Z2662 60),(R Z296 u69 69)⟩,⟨Z586,Z1863,(R u121 Z3037 121),Z586⟩,⟨(R u65 Z840 65),Z2227,Z3959,(R u65 Z840 65)⟩,⟨Z1112,Z2411,Z4138,Z1112⟩⟩,⟨⟨Z386,(R u27 Z1572 27),(R u101 Z2736 101),Z386⟩,⟨Z644,(R u101 Z1937 101),Z3155,Z644⟩,⟨Z899,Z2256,(R u33 Z3985 33),Z899⟩,⟨(R u71 Z1174 71),Z2484,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z467,(R u96 Z1652 96),Z2799,Z467⟩,⟨(R Z704 u94 94),(R u121 Z2100 121),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z704 u94 94)⟩,⟨Z950,Z2325,Z4025,Z950⟩,⟨(R u57 Z1242 57),Z2580,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440171 ok2440171)
