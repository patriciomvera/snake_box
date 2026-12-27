import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2412065 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126456722931776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 14295916691) (lf 16980599003)) (node (lf 927837191354318982) (lf 7084346957107568115856) (lf 139103322218653) (lf 3522869)) (node (lf 119307817394327) (lf 855786745484361882) (lf 9076870068535266394278) (lf 12080701492)) (node (lf 106113677861009) (lf 125908377247941) (lf 1071986469257216176) (lf 116559507521576))) (node (node (node (lf 10000343173) (lf 2064579) (lf 10000343173) (lf 10000343173)) (lf 129204361732267) (lf 9003002018649834291348) (lf 140204578824383)) (node (lf 10403094675) (lf 12550824083) (lf 140202699612375) (lf 3375433)) (node (lf 120409073885339) (lf 69823350956087) (lf 128108608659625) (lf 2064391)) (node (lf 55528357437477) (lf 12101532530700077006856) (lf 2007219) (lf 125355869110316))) (node (node (node (lf 1368199) (lf 15034081376) (lf 1368199) (lf 1368199)) (lf 1062946280693907620) (lf 123709622509781) (lf 3285391)) (node (lf 117108525703317) (lf 1499191) (lf 1013430876934635680) (lf 3490135)) (node (lf 990878240020267148) (lf 140200551866543) (lf 139104127639781) (lf 123155503644696)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 16443416757) (lf 16912908340))) (node (node (node (lf 95118293049477) (lf 125358687682646) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 16846119067) (lf 3408153)) (node (lf 100615985504407) (lf 101717107974297) (lf 13134550210374361710628) (lf 3482023)) (node (lf 35736342749209) (lf 11806492703664571285536) (lf 16040943847) (lf 14228357204)) (node (lf 127005875314855) (lf 1712335) (lf 16577781975) (lf 13893058618)))) (node (node (node (node (lf 1597573) (lf 1597519) (lf 1597573) (lf 1597573)) (lf 101716705222821) (lf 8043744303020015894674) (lf 17114816699)) (node (lf 3288473609) (lf 3557187603) (lf 139103053652125) (lf 3506487)) (node (lf 7969714099905612644488) (lf 1126002723126591642) (lf 9076870067985174806694) (lf 1597575)) (node (lf 8265006124671624741008) (lf 1026932878448541828) (lf 974947) (lf 126455112319016))) (node (node (node (lf 11074117765) (lf 14227767368) (lf 11074117765) (lf 11074117765)) (lf 102816082649251) (lf 12618104419007622332438) (lf 1148555360443678942)) (node (lf 1220629) (lf 1387141674136125460) (lf 1843297) (lf 3539273)) (node (lf 981886983952629915) (lf 106115691405495) (lf 16040960235) (lf 92369177608216)) (node (lf 99517145063587) (lf 876611) (lf 2023603) (lf 100067638165556))) (node (node (node (lf 79790579942186610048679940) (lf 15436734566) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228259887) (lf 123159866687700) (lf 3482023)) (node (lf 99516339626117) (lf 11437512784544503578646) (lf 15504023779) (lf 3318163)) (node (lf 4228112407) (lf 7084410014100092207262) (lf 15906676941) (lf 139648178307096)) (node (lf 8412526040113757855906) (lf 14832771277) (lf 974951) (lf 13087719478))) (node (node (node (lf 647199) (lf 125359358771296) (lf 647199) (lf 647199)) (lf 106114751783081) (lf 1567305453124927564) (lf 3244315)) (node (lf 118209782145171) (lf 106115288703145) (lf 9003074085041039229092) (lf 3187075)) (node (lf 88521357631641) (lf 869299194036617376) (lf 16040911023) (lf 15436316774)) (node (lf 6715398561535624495238) (lf 1712209) (lf 8590901352) (lf 125356808634426)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 1531270608053633044) (lf 139105000128748)) (node (lf 10805715081) (lf 12282405043) (lf 69825364418591) (lf 3440955)) (node (lf 7969822190145161560200) (lf 35738221977645) (lf 57731273498665) (lf 14228185172)) (node (lf 15235063971) (lf 963883583311200390) (lf 811091) (lf 100067101294636))) (node (node (node (lf 13221798021) (lf 15435874376) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430763) (lf 118211661586583) (lf 1148553160883421374)) (node (lf 86321931657363) (lf 101716973625493) (lf 123710025212121) (lf 3375445)) (node (lf 121506572230805) (lf 106115691372719) (lf 16040943787) (lf 105563317338136)) (node (lf 125906229436579) (lf 1679555) (lf 1859763) (lf 12080185396))) (node (node (node (lf 92919001325701) (lf 17047347326) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 6241869851) (lf 3211529)) (node (lf 7822230218758660702340) (lf 7010591510958326464662) (lf 15504007331) (lf 3391845)) (node (lf 14966595743) (lf 1581121) (lf 15906480301) (lf 12215091254)) (node (lf 8412526040113757855876) (lf 13758931085) (lf 8523800663) (lf 117659958689846))) (node (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 11879686313) (lf 139103053766869) (lf 3408169)) (node (lf 7896026205551489900678) (lf 833265998702641304) (lf 1892455) (lf 3383707)) (node (lf 123705863954585) (lf 680003) (lf 16040960209) (lf 98967321215016)) (node (lf 22542605918217) (lf 14027432081) (lf 8590901352) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 15302418532) (lf 2483101701) (lf 2483101701)) (lf 1400875) (lf 8117540287063797563540) (lf 139104597410012)) (node (lf 14027071633) (lf 12550856883) (lf 123710025195679) (lf 3440961)) (node (lf 102815008792731) (lf 35738356244511) (lf 7047258153) (lf 15033491552)) (node (lf 8338730055520019054755) (lf 57729259970569) (lf 2023669) (lf 13892943916))) (node (node (node (lf 319495) (lf 14228774996) (lf 319495) (lf 319495)) (lf 97318390292645) (lf 9076798002144061571222) (lf 8657838145)) (node (lf 117108525670547) (lf 1098979476296319124) (lf 1013431976714764496) (lf 3539285)) (node (lf 720662262378037388) (lf 140200686117023) (lf 1941613) (lf 10201194520)) (node (lf 99517145063557) (lf 1925327) (lf 16980549845) (lf 117659824472116))) (node (node (node (lf 86321394720901) (lf 126458065109076) (lf 86321394720901) (lf 86321394720901)) (lf 16040452267) (lf 14967070931) (lf 3211535)) (node (lf 30238650343447) (lf 9076653869361651826838) (lf 57731139264581) (lf 3359079)) (node (lf 12819095703) (lf 70922862567457) (lf 139104127393965) (lf 1597596)) (node (lf 100616656707747) (lf 663631) (lf 7986667575) (lf 16912924726))) (node (node (node (lf 1433735) (lf 139653412798566) (lf 1433735) (lf 1433735)) (lf 106114751733905) (lf 139103322218709) (lf 3391797)) (node (lf 1261025489527685140) (lf 94902964506261946789871642) (lf 108203214782563847118798886) (lf 1278087)) (node (lf 123705863938201) (lf 1859779) (lf 15906709713) (lf 13087604776)) (node (lf 10920940892388331929636) (lf 6107603027) (lf 8255266875) (lf 116561118134336))))) (node (node (node (node (node (lf 1106053) (lf 16913006656) (lf 1106053) (lf 1106053)) (lf 128104447402149) (lf 14698602707) (lf 16980598971)) (node (lf 1187857) (lf 1466419) (lf 139103053717709) (lf 3359031)) (node (lf 88520954912905) (lf 1126004372998078634) (lf 8781695141208057757862) (lf 12214919222)) (node (lf 123705863905425) (lf 125908377182341) (lf 130857723101360) (lf 117659019165736))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 11074084997) (lf 11074084997)) (lf 102815948431523) (lf 1761367) (lf 140204578693311)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 140202699579551) (lf 3408201)) (node (lf 120409073868947) (lf 34638576148527) (lf 15638257833) (lf 2064519)) (node (lf 55528894308389) (lf 647245) (lf 2056439) (lf 126455380754476))) (node (node (node (lf 1630343) (lf 15301640271) (lf 1630343) (lf 1630343)) (lf 1062946280693907596) (lf 119311441764505) (lf 3326211)) (node (lf 99516071190661) (lf 34638307581975) (lf 1859683) (lf 3539287)) (node (lf 990879889489035404) (lf 140200551866527) (lf 130307900350637) (lf 125354526933016)) (node (lf 125905692565637) (lf 6241755205) (lf 1135041811574325428) (lf 139650057355316))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 9224371956933029675162) (lf 3424537)) (node (lf 118208171548823) (lf 106115288719529) (lf 128108474179749) (lf 3359091)) (node (lf 35736342700049) (lf 106115624272048) (lf 17114718443) (lf 14362574934)) (node (lf 127005338427555) (lf 1695943) (lf 16577781943) (lf 116560715481146)))) (node (node (node (node (lf 1204359) (lf 1695939) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 1744981) (lf 16846250171)) (node (lf 5435957257) (lf 3959873587) (lf 9298167940976811344076) (lf 3522871)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 1908841) (lf 1105992)) (node (lf 2886000675) (lf 1630279) (lf 974931) (lf 16912810024))) (node (node (node (lf 13221601413) (lf 14362001480) (lf 13221601413) (lf 13221601413)) (lf 129205167022243) (lf 119311441748167) (lf 1148555360443678910)) (node (lf 29138736029715) (lf 1387137825643986964) (lf 53332690051105) (lf 3195211)) (node (lf 981886983952621714) (lf 106115691405487) (lf 15906726115) (lf 98966247473176)) (node (lf 125905424130211) (lf 876635) (lf 2056419) (lf 102266661453876))) (node (node (node (lf 79791760605864921497911300) (lf 2064463) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154468903) (lf 119311374647448) (lf 3514795)) (node (lf 117108525670533) (lf 11437512784544503480342) (lf 15772459235) (lf 3490145)) (node (lf 6375858207) (lf 9371810785588751483038) (lf 15906676909) (lf 11275567144)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 974935) (lf 12214403126))) (node (node (node (lf 647215) (lf 126458870415456) (lf 647215) (lf 647215)) (lf 11879702697) (lf 123709890978005) (lf 3277083)) (node (lf 118209782210711) (lf 101716973658265) (lf 8707908163813707907236) (lf 3219847)) (node (lf 106113677910173) (lf 106115221553312) (lf 17114718383) (lf 2064540)) (node (lf 8486285992611741450374) (lf 12396644407632502292496) (lf 8590901352) (lf 126456320278586)))) (node (node (node (node (lf 1597603) (lf 15033172035) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 1531274456545656852) (lf 139105000128732)) (node (lf 11879456905) (lf 12550840499) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 1269787) (lf 1564735) (lf 7047274569) (lf 14362001415)) (node (lf 11476983971) (lf 1035941177349128326) (lf 811059) (lf 102266124582956))) (node (node (node (lf 7231862348606289805445) (lf 2064456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064422562) (lf 122609976533143) (lf 9408965512754617893054)) (node (lf 99516071190675) (lf 134702591025301) (lf 123710025212113) (lf 3391829)) (node (lf 121506572230797) (lf 106115691372703) (lf 15772442795) (lf 10201096216)) (node (lf 99517413531813) (lf 1794253) (lf 1728691) (lf 12080242740))) (node (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 14967087323) (lf 3326217)) (node (lf 7822230220957683957892) (lf 9076653869361651925158) (lf 15772442787) (lf 3457381)) (node (lf 10671579287) (lf 70922862583869) (lf 139104127590605) (lf 12483526714)) (node (lf 1368103) (lf 15906611405) (lf 8523800631) (lf 123157516910646))) (node (node (node (lf 1433745) (lf 16913301604) (lf 1433745) (lf 1433745)) (lf 106114751766673) (lf 121510733455517) (lf 3457321)) (node (lf 1253401) (lf 864792845495894168) (lf 57731273482311) (lf 3441023)) (node (lf 123708011454623) (lf 1614019) (lf 16040960177) (lf 100066832859176)) (node (lf 57727112241161) (lf 15101206673) (lf 1048680) (lf 12885491776)))) (node (node (node (node (lf 4630585349) (lf 15435874371) (lf 4630585349) (lf 4630585349)) (lf 32438747504683) (lf 9003002018649834406036) (lf 2089087)) (node (lf 14027202705) (lf 12282388643) (lf 140202833862871) (lf 3506497)) (node (lf 120407194837147) (lf 69823350956091) (lf 57731139051561) (lf 15301640199)) (node (lf 1351717) (lf 12101532530700077023300) (lf 2056437) (lf 116559775957036))) (node (node (node (lf 581639) (lf 14362001487) (lf 581639) (lf 581639)) (lf 130303739125925) (lf 9076770979996205891734) (lf 3195139)) (node (lf 117110136283283) (lf 9002839869819446395028) (lf 1013431976714764448) (lf 3359063)) (node (lf 8117288054694580748428) (lf 105015911309487) (lf 15906726117) (lf 13892780056)) (node (lf 125906229469349) (lf 1794243) (lf 16980549813) (lf 123157382692916))) (node (node (node (lf 95117487743109) (lf 16913170516) (lf 95117487743109) (lf 95117487743109)) (lf 12819226791) (lf 16846151899) (lf 3260687)) (node (lf 47832447000599) (lf 9076653868811560468630) (lf 57731139018789) (lf 3457383)) (node (lf 14966579351) (lf 11806492703664705601584) (lf 9298226494919463764140) (lf 1278024)) (node (lf 127004935774371) (lf 647239) (lf 17114783975) (lf 139650191573046))) (node (node (node (lf 1433759) (lf 17047715966) (lf 1433759) (lf 1433759)) (lf 12953460905) (lf 123709890928797) (lf 3424565)) (node (lf 1261021641035644936) (lf 94905178124558541550665770) (lf 108203214755541699262988326) (lf 11274616839)) (node (lf 106113677893777) (lf 1613893) (lf 15906513073) (lf 11274879016)) (node (lf 10920940888539839889416) (lf 5704933395) (lf 8255135803) (lf 117660629778496))))) (node (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 14430134419) (lf 17114816747)) (node (lf 1140957193) (lf 3691421747) (lf 121510330736797) (lf 3408183)) (node (lf 119309428007061) (lf 1126004372998078618) (lf 9076843046387410583718) (lf 12483354682)) (node (lf 123708011454617) (lf 1026937276964839618) (lf 130857454665904) (lf 123156577386536))) (node (node (node (lf 13221568645) (lf 647240) (lf 13221568645) (lf 13221568645)) (lf 129204227498147) (lf 12618104422856248672326) (lf 140204310388927)) (node (lf 14161240211) (lf 1482805) (lf 8265145767599913156766) (lf 3457353)) (node (lf 837756402579759250) (lf 34638576148511) (lf 15638241449) (lf 17046757502)) (node (lf 55528894341157) (lf 745551) (lf 2023651) (lf 16912842796))) (node (node (node (lf 1122313) (lf 15302516836) (lf 1122313) (lf 1122313)) (lf 1062944631225090188) (lf 123709622509721) (lf 3350935)) (node (lf 117108257235077) (lf 11437260579116744491030) (lf 6913040483) (lf 3277149)) (node (lf 4228128799) (lf 140200551833775) (lf 139104127639725) (lf 126454038577176)) (node (lf 125906229436549) (lf 7315628109) (lf 2023543) (lf 102266795671606))) (node (node (node (lf 918828891648401540) (lf 16913186902) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783085) (lf 1810525) (lf 3490073)) (node (lf 118209782161559) (lf 106115288719513) (lf 130307497435301) (lf 3539315)) (node (lf 53330676293657) (lf 106115624272032) (lf 16040943791) (lf 15033663584)) (node (lf 127005875298467) (lf 1827023) (lf 16577650871) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 14227767363) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 1531274456545771588) (lf 16846119099)) (node (lf 10805715085) (lf 3691405347) (lf 8265136760400524181660) (lf 3359035)) (node (lf 7969822186296669536392) (lf 35738222026797) (lf 7047274597) (lf 1105999)) (node (lf 11208532131) (lf 56630687899719) (lf 974899) (lf 139649252048936))) (node (node (node (lf 11074183301) (lf 15033172040) (lf 11074183301) (lf 11074183301)) (lf 837765199746654370) (lf 122610110881991) (lf 1148555360443547838)) (node (lf 29138736029701) (lf 1387141674136010772) (lf 70925010313297) (lf 3260747)) (node (lf 88521223397525) (lf 106115691405471) (lf 15906726059) (lf 100065759117336)) (node (lf 99517413499043) (lf 12175328519692063703106) (lf 2056403) (lf 105565196386356))) (node (node (node (lf 84122371432581) (lf 2064591) (lf 84122371432581) (lf 84122371432581)) (lf 11879702699) (lf 1794139) (lf 3547567)) (node (lf 117110136348821) (lf 105015642841255) (lf 15369789603) (lf 3514795)) (node (lf 10805829783) (lf 9371810785588483047582) (lf 16980484301) (lf 11544002604)) (node (lf 8412526037914533249156) (lf 14832738501) (lf 974903) (lf 13893025846))) (node (node (node (lf 9961593105864873607174) (lf 16913268832) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460911) (lf 139103322218715) (lf 3178785)) (node (lf 6715326495144419672198) (lf 106115288604825) (lf 9003056068993060733092) (lf 3416479)) (node (lf 123705863954589) (lf 565315) (lf 140203773485287) (lf 17046929534)) (node (lf 8486322024707295297670) (lf 15101206733) (lf 1048694) (lf 16912957498)))) (node (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 119311307415701) (lf 139105000063196)) (node (lf 14026940553) (lf 12148170915) (lf 123710025195735) (lf 3375425)) (node (lf 1270064574955216914) (lf 35738356244535) (lf 7047274537) (lf 14362402902)) (node (lf 12013854883) (lf 40136939708425) (lf 679987) (lf 13087637548))) (node (node (node (lf 73735) (lf 17046683720) (lf 73735) (lf 73735)) (lf 1417261) (lf 9076798002144061571270) (lf 8658083937)) (node (lf 117108257235091) (lf 828761849185206420) (lf 123709890961617) (lf 3473749)) (node (lf 121506840682645) (lf 140200686117047) (lf 16846250155) (lf 13087473688)) (node (lf 95119098552453) (lf 1925325) (lf 9224480056518695862450) (lf 13893009460))) (node (node (node (lf 684626317392527492) (lf 123159530176596) (lf 684626317392527492) (lf 684626317392527492)) (lf 11745452199) (lf 16846135515) (lf 3178765)) (node (lf 1237015) (lf 9076653869361651925142) (lf 8634112179769926238370) (lf 3506533)) (node (lf 12819095707) (lf 70922862583857) (lf 139104127590573) (lf 12886179904)) (node (lf 56628540153895) (lf 15906480269) (lf 7986798679) (lf 125356540198966))) (node (node (node (lf 1695889) (lf 139653278580836) (lf 1695889) (lf 1695889)) (lf 12953460909) (lf 139103053766813) (lf 3457325)) (node (lf 13745439023113) (lf 864792845361676440) (lf 61029942616103) (lf 10201653272)) (node (lf 88521223381137) (lf 1630403) (lf 16040927441) (lf 102265856147496)) (node (lf 57727112224777) (lf 1008921229322190992) (lf 2056315) (lf 12885549120)))) (node (node (node (node (lf 2483200005) (lf 15436636262) (lf 2483200005) (lf 2483200005)) (lf 58827831877675) (lf 9002984002601856041108) (lf 115457101795695841518534718)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 123710025162911) (lf 3342661)) (node (lf 102814874558611) (lf 35738356211759) (lf 7047028777) (lf 15301927012)) (node (lf 29140078338083) (lf 12101532526851584983048) (lf 2007267) (lf 117659287601196))) (node (node (node (lf 1122439) (lf 14362992726) (lf 1122439) (lf 1122439)) (lf 130303739076749) (lf 9076798002144061472918) (lf 3227907)) (node (lf 86321931657349) (lf 1098977826827436180) (lf 1013431976714698912) (lf 3408215)) (node (lf 990879889489084564) (lf 105015911309471) (lf 16980484331) (lf 116558433779736)) (node (lf 125905424130181) (lf 1925315) (lf 16443547861) (lf 125356405981236))) (node (node (node (lf 95118293082253) (lf 139652204838996) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 14967070875) (lf 3326223)) (node (lf 100615582834835) (lf 106115288719541) (lf 13134568226422340206660) (lf 3285391)) (node (lf 14966841503) (lf 11806492703664705601568) (lf 1957999) (lf 1278031)) (node (lf 100617059377319) (lf 778319) (lf 17114783959) (lf 13087752250))) (node (node (lf 1695903) (lf 11879653521) (lf 139103322218701) (lf 3473717)) (node (lf 1261025489527685128) (lf 94905178124558541550665754) (lf 108203214782563297027211302) (lf 11275395112)) (node (lf 123705863938193) (lf 55531042054213) (lf 130857723298000) (lf 11274936360)) (node (lf 97318121824421) (lf 14430150867) (lf 17114833147) (lf 123158187999296))))) (node (node (node (node (node (lf 1335429) (lf 1597512) (lf 1335429) (lf 1335429)) (lf 128105521160359) (lf 14698569875) (lf 17114816731)) (node (lf 2214731785) (lf 3959857203) (lf 139103053717661) (lf 3424567)) (node (lf 6789122479188201341064) (lf 1126004372998013082) (lf 9076870068535266164902) (lf 12886007872)) (node (lf 123708011454609) (lf 954875284410613892) (lf 129757943038128) (lf 125355600674856))) (node (node (node (lf 10000375941) (lf 1695816) (lf 10000375941) (lf 10000375941)) (lf 129205167038635) (lf 12618104422856248672278) (lf 140203773386943)) (node (lf 7748434236364146507923) (lf 1387141674136125476) (lf 9371954918371161129118) (lf 3490121)) (node (lf 981871590655615122) (lf 69823216705591) (lf 128108541542568) (lf 10470227992)) (node (lf 95119098552483) (lf 876623) (lf 2023635) (lf 139649520484396))) (node (node (node (lf 40134926082057) (lf 15435874383) (lf 40134926082057) (lf 40134926082057)) (lf 1062946280693858444) (lf 123709622493337) (lf 3449251)) (node (lf 117110136316053) (lf 11437512784544503578662) (lf 6913024035) (lf 3293535)) (node (lf 4228112411) (lf 140200551833759) (lf 16980484325) (lf 16912678936)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 1040503) (lf 105565330604086))) (node (node (node (lf 647185) (lf 139652339056726) (lf 647185) (lf 647185)) (lf 11879702701) (lf 53332555767885) (lf 3522841)) (node (lf 100615985488019) (lf 101717107875993) (lf 9003074085041039229124) (lf 3449251)) (node (lf 10625756967207516225552) (lf 106115624206496) (lf 17114718439) (lf 15302099044)) (node (lf 127005875364007) (lf 1958095) (lf 8658018409) (lf 123157785346106)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 1531274456545771540) (lf 1139548161054703836)) (node (lf 14026940557) (lf 3691405331) (lf 1826911) (lf 3391803)) (node (lf 7969822190145161576584) (lf 33539064504365) (lf 57731273498697) (lf 1695879)) (node (lf 11476967587) (lf 98530627489893313900199942) (lf 1007699) (lf 98967589650476))) (node (node (node (lf 13221666949) (lf 15301640264) (lf 13221666949) (lf 13221666949)) (lf 1053937981860438178) (lf 119311441649815) (lf 1148555359906676926)) (node (lf 46732801155093) (lf 101716973740181) (lf 12987084341976450596896) (lf 3342673)) (node (lf 121506840682651) (lf 140200686117051) (lf 16040943843) (lf 102264782405656)) (node (lf 125905692565667) (lf 1695949) (lf 2056371) (lf 13087703092))) (node (node (node (lf 92918464454789) (lf 17046683727) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 6376104027) (lf 3178761)) (node (lf 117110136283269) (lf 105015642742935) (lf 15772475619) (lf 3375461)) (node (lf 12819112095) (lf 9371806279240076607646) (lf 16980484269) (lf 12080873524)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 8523800679) (lf 116560447045686))) (node (node (node (lf 1187975) (lf 139653010145376) (lf 1187975) (lf 1187975)) (lf 97318390276241) (lf 123709890977949) (lf 3309863)) (node (lf 7895918115861830975622) (lf 864792845495992472) (lf 9003074083391570215076) (lf 3359103)) (node (lf 106113677910169) (lf 581699) (lf 140203773452463) (lf 94569274638376)) (node (lf 1384489) (lf 123709085556881) (lf 966760) (lf 139650460008506)))) (node (node (node (node (lf 872488965) (lf 15301640259) (lf 872488965) (lf 872488965)) (lf 8560118009301034107016) (lf 9003002018649834406084) (lf 1139548161054703836)) (node (lf 11879587985) (lf 12148170899) (lf 140202833862875) (lf 3408193)) (node (lf 87421711769747) (lf 35738356244527) (lf 7047258185) (lf 15033171975)) (node (lf 15235113123) (lf 57729259986953) (lf 13651140118577370775602) (lf 11543314476))) (node (node (node (lf 188423) (lf 14227767375) (lf 188423) (lf 188423)) (lf 90673421238059478307602444) (lf 8191327264458147414166) (lf 8658083905)) (node (lf 99516339626131) (lf 1098979476296319140) (lf 123709622460577) (lf 3490133)) (node (lf 121506572181645) (lf 140200686117039) (lf 9224444023324234498218) (lf 10201137176)) (node (lf 125905692598437) (lf 1794255) (lf 16980549861) (lf 116560312827956))) (node (node (node (lf 1207006482650996740) (lf 125358553464916) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12819226795) (lf 14832853147) (lf 3162383)) (node (lf 30238247673875) (lf 9076626847213796245654) (lf 1876069) (lf 3539301)) (node (lf 14966579355) (lf 70922862583841) (lf 130307497500845) (lf 1278019)) (node (lf 88859811084653856798556166) (lf 8707854109071898083468) (lf 7986798647) (lf 126456051843126))) (node (node (node (lf 1302663) (lf 16913317990) (lf 1302663) (lf 1302663)) (lf 11879686289) (lf 123709890928845) (lf 3375413)) (node (lf 18143619768329) (lf 1531963) (lf 108203214782563847118798918) (lf 1277959)) (node (lf 106113677893785) (lf 1728707) (lf 16040730801) (lf 105564391079976)) (node (lf 57727649128457) (lf 5839167571) (lf 8523833403) (lf 13893107776)))) (node (node (node (node (lf 4630814725) (lf 2064451) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 9003002017000365523092) (lf 140204578824415)) (node (lf 10134659219) (lf 12550824099) (lf 140202833862815) (lf 3342663)) (node (lf 120407060603027) (lf 35738356211743) (lf 15638257893) (lf 15436144742)) (node (lf 29140078370853) (lf 12101532530700077023240) (lf 2007251) (lf 123156845821996))) (node (node (node (lf 1237127) (lf 15033172047) (lf 1237127) (lf 1237127)) (lf 792728653582860428) (lf 9076798001593970114710) (lf 3252619)) (node (lf 99516339658901) (lf 1098979476296204436) (lf 1013431976446263456) (lf 3473751)) (node (lf 990879889489084556) (lf 140200551866551) (lf 15906726061) (lf 117657945423896)) (node (lf 99517413499013) (lf 1925339) (lf 16443547829) (lf 126455917625396))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 14698569883) (lf 3375385)) (node (lf 118207768879251) (lf 101717107974313) (lf 13134568226422340206628) (lf 3342703)) (node (lf 1318945) (lf 11806492703664705503264) (lf 13503516619794991923246) (lf 1695900)) (node (lf 127005338443943) (lf 909391) (lf 17114783927) (lf 12482838586))) (node (node (lf 1695919) (lf 12953460881) (lf 123709890863261) (lf 3506485)) (node (lf 1261025489527668744) (lf 94905178115550791936065562) (lf 9076870068535266394310) (lf 11543830572)) (node (lf 123708011454621) (lf 97926681079912863791333380) (lf 130857723297968) (lf 13892911144)) (node (lf 101716168335525) (lf 14698586323) (lf 16980599019) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f623a84890781 0x1dea1dec3bd0029 0x143428c883103c2 0x5f40b6808090ff) (w 0x181430383c09103 0x221628585ee9107 0x1bb433c48878afe 0x222e28685ea9113)) (q (w 0x190e00086450c85 0x1612446c5c50bd5 0x19ea447c3f304fa 0x17142f646478c8e) (w 0x224644285848cf7 0x18a4449c5c50bdd 0x225e23c860e912b 0x226603880730691))) (q (q (w 0xfd22f8c6390be1 0xf1c13e838708f2 0x183c2bf857d037a 0x1dec2a384e909ce) (w 0x142c2868515105e 0x176c4188833112a 0x201c31485990b4a 0x11f41e04895904e)) (q (w 0x1bb4359489b88da 0x183c43e875a8d67 0x209c44a85630a8e 0x20c4286882f100e) (w 0xaa244ec8950ace 0x100c21f489f850a 0x172444e85ee9143 0x227644a85671062)))) (q (q (q (w 0x19f4451c6e10da5 0x18f631f863c914b 0x1bac32c463f8002 0x229e000806d0c76) (w 0x1a0a454c6e70d31 0xb1c34a88ab8de2 0x1b6637886d88d2b 0xd8a203c4070b69)) (q (w 0x17242f748ad85d2 0x20c4458c50d115f 0x16dc41788950ace 0x17242f54895913a) (w 0x22ce1f984bc913b 0x91c121818f0465 0x192e32586b6916b 0x13a235bc8951065))) (q (q (w 0x70427448958a96 0x11bc25e48b78a96 0x5cc0c380809173 0x22f60bd80809177) (w 0xa9a45fc19303d9 0x191432e48c1833e 0x174123464580da 0x230e06682bc8cbb)) (q (w 0x193a462c1190609 0x1b402586570dd2 0x1b8e37185968c9f 0x202463c5151061) (w 0x100420d48c98306 0x192c33f48cb816a 0x19e43768660919b 0x10d2467c0fb0cf3))))) (q (q (q (q (w 0x193434048d187fa 0x11fc23783c08d03 0x23560aa846291a7 0x3b2343c6e70d0d) (w 0x1402373c1530146 0x1bba46bc4c90a42 0x193434546ef8de2 0xa5c05d82b88d17)) (q (w 0x236e1fe843a91b3 0x1a6c365c6cd0d95 0xc8434a835a8d37 0x1a5623c841a8643) (w 0x184a46ec5fd0c21 0x56407748df890e 0x1aaa470c2d305ae 0x1b41d686590dd6))) (q (q (w 0x1a0c378865e8cb3 0x55c093468381f2 0x9ec2a3857e8d57 0x239613d858491c7) (w 0x239e2dd85c110b5 0x23a63ee87050029 0x202475c401014d 0x52476c7111072)) (q (w 0x14342f8480f901e 0x23c6444869691df 0x23ce2db85550c21 0x23d614b80b30571) (w 0x10e247bc5bb0571 0xfdc20848f98bba 0x23f62a7861091f7 0x1b4247fc1a9056d)))) (q (q (q (w 0x9a404046d18dda 0x19d637086749203 0x240e13481dd0429 0x202482c33105a1) (w 0x24261288907829e 0xcc4485c5a905b1 0x24360ee8905920a 0x1ad636986e10d69)) (q (w 0x1382369c32d0101 0x2446155890f914a 0x244e19a85df0c55 0x2456262850d09c1) (w 0x245e0ec829b05ad 0x183a48cc5a30609 0x159c315491b8b6e 0x247e2fe860e923b))) (q (q (w 0x24861e783cd0c1d 0x139a491c54709d1 0x17342f549258992 0x24a64788360924f) (w 0x1e92495c2570101 0x2334208492d8622 0x24c60ee8080925f 0x24ce19b83390101)) (q (w 0x1e4e188830b0f25 0x237a49ac5cb0bd9 0x18041e049378b72 0xb5249dc5ff1273) (w 0x53c495493d867e 0x1b4a495c3050612 0x18e42f646d38656 0x180c304887a927f)))))) (q (q (q (q (q (w 0x16e41fe841a9283 0xc224a1c0c1090e 0x177431649458446 0x151c3ff49478936) (w 0xd041a180809293 0x1f1418787909297 0x253e2e685ec929b 0xc0a4a8c30d0fd9)) (q (w 0x179416a49538676 0x87e10f895292ab 0x254e08c833d0609 0x18624abc21f0102) (w 0x17ca30ac6150b36 0x229415346198a3a 0x21d24adc4e112b3 0x17cc2f685170b8e))) (q (q (w 0x257e2fb82fa92bb 0x22e1ce808b0735 0x24e24b0c3f7084d 0x1854309853d0a9a) (w 0x4960aa81249273 0xa9a4b1c4c509bd 0x2024b2c2870616 0x202129c09704a6)) (q (w 0x1daa4b3c27f04da 0x126c2b386290bfa 0x1da42e3876d0b8a 0x17bc2e587630b92) (w 0x24762fe891c92d3 0x1d543b5896b866a 0x25a43b285f30c72 0x17343b687690ea2)))) (q (q (q (w 0x17bc2e285c70b92 0x1da44b5875092d3 0x171c2e485cd0eda 0x145c3ad496b8b8a) (w 0x259c2bf85470ece 0x142c3af86f90672 0x1d2c471876692db 0x176c3b485150a1a)) (q (w 0x238e285896d0c56 0x159c3b485130eb5 0x18d42f648e391c6 0x238c4b7c76d12db) (w 0x25ba471c96b12d2 0x238e4b588e30bfa 0x25ae27f85ab0c55 0x25be2b381e10a01))) (q (q (w 0x171c2e6876d0ea2 0x1daa4b8c4c90b8a 0x25c42f648e391c6 0x144c3a587670ed2) (w 0x25a4285851d0a2e 0x25ce062841c92e3 0x1d5431c89710eb5 0x132c27348e391c6)) (q (w 0x9ac04049718a76 0x25de0cd82a692eb 0x25e62b084cf09fd 0x15f24bdc5c70bd9) (w 0x183a4bec5630a7a 0x17f44bfc5b70a8e 0x161c2a3876a9303 0x14743a5850b04f6))))) (q (q (q (q (w 0x25a43ad85170ece 0x261607184389307 0x261e2e386370bd9 0x220c4c4c49b0c51) (w 0x15f427f85490722 0x261c3b685670bb6 0x1d6437c89830eaa 0x238c3b2850b0ebe)) (q (w 0x1da428b87670992 0x260e4b4875b0a26 0x13fc314849b0721 0x220e2b385db1106) (w 0x226c1e086010c1d 0x16dc2a3857f0ac2 0x261c3aa827b0ed6 0x220c3b6851d0e96))) (q (q (w 0x1d9c264898307da 0x1d6c28987690a2e 0x25a428588e30eca 0x220e37c87590ebe) (w 0x16f40de838309d9 0x54404b808091c7 0x260e14982b692d3 0x60413c82ed06d1)) (q (w 0x28422b81269317 0x72400381d0931b 0x74637886ba8393 0x24ea35dc0af0559) (w 0x24ee49c8611079a 0xc8614283110641 0x75628881d503f1 0x7e615a85a1057d)))) (q (q (q (w 0x22f215ac521041d 0xafe1b1836b0672 0xb5a45ec5cd0bdd 0x5c4464498f81ca) (w 0xf3c01283869193 0x6f410984e909da 0xa1c460499191c6 0x264e11382449183)) (q (w 0x198a460c30f1181 0x226c30746639152 0x226e2db85ab0996 0x8ca332c6cd0cc9) (w 0x91a119c2550326 0x190435648a980c6 0xc341ad43ad875a 0x19061c084ee86b7))) (q (q (w 0x161a356c1d905a5 0x24fc437499584f6 0x266628985ee932f 0x17f43b6499b8b92) (w 0x21f42cd8938933b 0x24e6487896490fb 0x13a24cfc0af0821 0x21f44ce49a18a42)) (q (w 0x17f441185ff10a2 0x21e62e4887890fb 0x23ea209c37d0825 0x59407c499d86fa) (w 0x12ae25580f89347 0x13724d2c0e50875 0x1b4433849a7898a 0x26ae2e687da9353))))))) (q (q (q (q (q (q (w 0x10424d6c0e905ad 0x16242c584e10d6a 0x147c27449af8bde 0x7060e082bc9363) (w 0xb4a4d9c5cb0bdd 0x93411849b583c2 0x26e628685ee936f 0x19ca4ddc5591151)) (q (w 0x257441a46498c92 0x257628b88348ce7 0xb22326c64d0ccd 0x2382333c0db0bb2) (w 0x68c43a48e183b2 0x26fe2ca840e937b 0xb5a4d3c37d134d 0x163c20749c183a6))) (q (q (w 0x27162d182d29387 0x106620c859f0841 0x241a210c0af01fd 0x241e16b82d504b6) (w 0x271e143830b0551 0x272607f86790551 0x14440ea89a909bd 0xa4c15e41d5898a)) (q (w 0x272e05789c89353 0x103a4e6c2e903f1 0x274615489cf919a 0x244010810300a9) (w 0x10f420184a68207 0xb8c48649d38876 0x27562a6860e921b 0x13fa4ebc5a30b32)))) (q (q (q (w 0x50a4ecc5db0ace 0x14024edc05d02ea 0x16642ce81df0ad2 0x277e111819893bb) (w 0x27860d38223047d 0x278e2db81bd09d1 0x2024f2c531045d 0x13244ec47058e0a)) (q (w 0x27a62b3862893cf 0x27ae2c6858b13a1 0xd8a4f6c99b1059 0xdaa4f7c27b05c6) (w 0x14542f749f184f2 0x27d61df848a93e7 0x1612214c3f70851 0xdaa4fbc3e707c2))) (q (q (w 0x168c31749f985da 0xd1c040462f8c62 0x9e44804631868a 0x17bc28e87f29203) (w 0x1bf428e870a93f7 0x231e463877a93fb 0x231c28e899b0f11 0x27fe2e687d6918f)) (q (w 0x17ba500c5ad0c51 0xcc40404a038a3a 0x171c43c4a058666 0x281e06e810690f3) (w 0xb5416980e11261 0x282628985e89263 0x13ae0db84c909d5 0x17ba505c0df0871))))) (q (q (q (q (w 0x283e2e68a0d8a32 0x28462b1853f0b05 0x1f763ee88d30ea5 0x1f42469c32f06cd) (w 0xc12509c5cb0b9a 0x122a50ac45508ae 0x9d41b34a1787a6 0x26ae2e389aa9433)) (q (w 0x16bc1804a1b8bda 0x159c4b54301860e 0x196e36e865a860f 0x10de21b85a70879) (w 0x10f60398071069d 0x19b632b86e90cd9 0x1b236ec5170ef5 0x2794315466d8cda))) (q (q (w 0xc0418285a9053e 0xcbc13689670232 0xcbc317496b8c12 0x6560ca85b4943b) (w 0x17ba4b5c96b11a5 0x273c1554a1f8a2e 0x2bc2f6858d0b16 0x1ca40d18742939f)) (q (w 0x182c11383029443 0x1c12512c2991447 0x10416847058fc2 0x1c140408299007e) (w 0x28a60728436944f 0x41a515c56b0b05 0xfc001803d01a6 0x16bc16940d38016)))) (q (q (q (w 0x1c942ef82da945b 0xaa2517c03f0082 0x114c31649bf937e 0x16bc316445588aa) (w 0x179407582d49463 0x28d628585f29467 0x454000863d0cd1 0x28de30583028c7b)) (q (w 0x20251cc2230605 0x1b8a133c27704ce 0x3a416a46e38de2 0x28f62a882429477) (w 0x66251fc5ab0a01 0x25c4844a41899a 0x1a36378868c9213 0x1bc617e82a70cee))) (q (q (w 0x2521c04f0419 0x182431940018c76 0x196c036463b8bbe 0xfdc06d84268cb7) (w 0x291e24d84ba948b 0x1b9a524c33506d1 0x4c44c646e7807e 0x40e01e8102931b)) (q (w 0xe4a12cc25913c9 0xdd41c8439386ea 0x12961f284a48723 0xe2226ac37909a9) (w 0xdcc1c2438986e6 0x10261bb8408870b 0x7b2253c3e5094d 0x1040f441ed8082)))))) (q (q (q (q (q (w 0x7ae02081ea83d3 0x3c245fc255117d 0xfc07640f1807e 0x3be01f80ee81db) (w 0x1521fac3e107e9 0xdcc1c34055807a 0x23662e088d8870f 0x94a4b4c3e512d1)) (q (w 0xcfc31d425387ce 0x277629189dc8c77 0xfaa45bc5bf116d 0xec1c743eb87b2) (w 0x12601a8048871f 0x124a025c0350095 0xf7c2af449387ba 0xdfe1b6837e87bf))) (q (q (w 0x21fa01cc03903ad 0xb8c48141d78a2e 0x87e14c821e8abf 0x264a43fc50d12c5) (w 0x1f843ee49038a8a 0x13ae29084ea8fbb 0x23ba469c27511a5 0xde444d48ef8b92)) (q (w 0x193e01a864e9137 0x255a49dc3731275 0x174c19049578532 0x258e00489908643) (w 0x25aa498c2e71261 0x195c03648d391a6 0x165e372859680db 0x1b6a32bc6e10d49)))) (q (q (q (w 0x1b3435346a58dc2 0x1b0636686c08d4f 0x1b2347c6ed0d1d 0x1bac000406d8dd2) (w 0x1b1e36486c68003 0x52329c6930ca5 0xdcc00a437986f2 0xec61d8801486e7)) (q (w 0x521bbc3770029 0xeec00a437586ea 0x1a4e40480148777 0x52364c80b0029) (w 0x1e5400a46cd900e 0x1b863bc80148db7 0x52372c8230029 0x1d6400a46e99032))) (q (q (w 0x1bb640e80148dd7 0x523acc8110029 0x1fc400a47798f5e 0x1ebe3e480148f2b) (w 0x5239ac7350029 0x205400a47c99042 0x4600883c0802b 0xf02004c0090781)) (q (w 0x1c241e040138026 0xf6c1b7838e8783 0xe3e38786c886df 0xe421c9c3e30725) (w 0x10445f439187c6 0xdd602183748d93 0xf02349c70d0d25 0x1c2c36643c18e1e))))) (q (q (q (q (w 0x1b6e37f86da8d9b 0x1b92370c6fd0dc1 0x1c7437446e58e4a 0x1bae37c86ea8dd3) (w 0x1d62376c71f0dd9 0x1c4440746f98e2a 0x1c2638087788dff 0x1eba386c7070f29)) (q (w 0x1bd439a470f8e06 0x1c7e39187c88e23 0x291200ac7190029 0x240e647358bb2) (w 0x8fc29f854b0026 0xdcc20f47598486 0x1e5600886fe8ef3 0x20e411182270012))) (q (q (w 0x1f2609183ba8f5f 0x140e28185a50a0d 0xb22283c285058d 0x16cc20f45a5850a) (w 0xa7c18447f18b42 0x20408c8300900f 0x16f427748098da6 0x203e2d489189017)) (q (w 0x99613282731011 0xc0a408c04f0139 0x205614c833f0c12 0xc0608c833d0601) (w 0x1f2630687c90609 0x171c43c81e50dc9 0xa8414f83ba9033 0x16f426585b4903b)))) (q (q (q (w 0x208e30684629043 0x169415488890d09 0x288c00848bf850a 0x28dc00949198542) (w 0xfcc2c3496b8446 0x264e1f984c09323 0x204c41f8717114d 0x8fe02e823e9027)) (q (w 0x229e43485190f09 0xe1a163c5d3058d 0xf3e27684e9079e 0x174e3a6830d0ea5) (w 0x1baa3cac0130f29 0x23a24f2c0130022 0x1564511c0130022 0x184c30a85ff0c02))) (q (q (w 0x4c0088710948b 0xd6e131835a9497 0x1b6e00880130db5 0x50c09f80b70255) (w 0x18042ac8008949b 0x293e30986150bfe 0x100c202801306ed 0x294621b84390086)) (q (w 0x294e14b80b70571 0x1c7a522ca4f1489 0x2bc1544a4f852a 0x29163f08a4494ab) (w 0x4c00880090e19 0x44004870894af 0x443744a598026 0x1b6e00486da94b7)))))))) (q (q (q (q (q (q (q (w 0x185252ec7990a9a 0x245114a5f8a9e 0x29860c885b49447 0x192c39a84ab081d) (w 0x19dc33f81d10cca 0x1382255c0db07ee 0x74432f4a6386fa 0x24008870e8cbf)) (q (w 0x3ba532c7cd0026 0x1ed452c4a67813e 0x15343008a6494b3 0x29ae36886a294d3) (w 0x29b6262851109bd 0x24a2537c8f106b9 0x3ea494c9c70616 0x161a538c037006a))) (q (q (w 0x244f24a7387da 0x295e3fb8a5693cb 0x192c1558595133d 0x138436b86d50d02) (w 0x1e5600487948b2b 0x1b82199c33312cd 0x1dfc00480130022 0x59e336816694eb)) (q (w 0x103a336c0af138d 0x246a227c3f9089e 0xdb420845558aaa 0x113c249491b86e2) (w 0xeb43628468889f 0x103c1e18410875b 0xf641ee84ae8787 0xddc1bc85b48927)))) (q (q (q (w 0x7e414882f2938f 0x14642f94a77857a 0xa4416e82b894f3 0xc6e18d835a94f7) (w 0x292a1adc3c30759 0xeb639d85ff0c02 0x292e14882dd056d 0x295253ec5cd0f51)) (q (w 0x151c3d04a7f850e 0x146428e882e9503 0x1ef2542c5f31507 0x16ec3094a878a8e) (w 0x4c0048a5a9513 0x270252dc8450a9a 0x12f24e0c1fb01aa 0x153452b4a8b87da))) (q (q (w 0x296e2a38a5a951b 0xeb2547c54d0c29 0x18042ff873b0012 0x20e43ca43ad8a9a) (w 0x17cc28e88288e77 0x24008871e8f2b 0xb22548c84d0026 0x16fc43942c9864a)) (q (w 0xdac1998364864b 0x1474419433385ba 0x184a54ac5f31527 0x1c6c32c4a9790fa) (w 0x1c3a38dc843102e 0x7942804817852e 0x27a254cc5e309a2 0x1d5c32c4a9b8936))))) (q (q (q (q (w 0x181431446598dee 0x36416446f78ac6 0x1a741bf42c98516 0x32405b86fe86ff) (w 0x9ce139865c8d3b 0xaf23abc5c71069 0x3243874a9d816e 0x1b043444a9f8ea2)) (q (w 0x2a8e26688b69543 0x13da12ec25d03d1 0x126c46844f78aba 0xa6c14e8372954b) (w 0x2aa61158198954f 0x2aae14882e105ad 0x16521c4c02f0711 0x24bc15545958346))) (q (q (w 0x16542c98591125f 0x6cc4c145938346 0x25d613e89748b2b 0x1cd24c1c193045d) (w 0xc1239ac6671542 0x28e2550c2a1023a 0x28e6550871f053e 0x6600c801b125d)) (q (w 0x1acc155801f133d 0x6407f86611112 0x9544c14019815a 0xd744788a7e803f) (w 0x24be0b289ca81ff 0x2732491c5251245 0x21f44bf49838376 0x29fe26485049397)))) (q (q (q (w 0x2ab60d781c30779 0x139a27bc4f70c51 0x151c308893b0b56 0xa5416f88e0955f) (w 0x109c32f80f891c3 0x2ace37186769563 0x7322c9c0af0b25 0x1ad420641cd8416)) (q (w 0x22fa55ac4dd0d6b 0x1acc35e4ab7815e 0x2aee2ff86109573 0x13ea4f8c17b13e1) (w 0x1a94270839d03e2 0x1af435f86d10cae 0xe1a0f8c50f098a 0x68c53644e18062))) (q (q (w 0x1074012810c89f7 0x133c2da4657818a 0x1afe1fe84168d4b 0x15a536c3f70849) (w 0x139a02bc06d0caa 0x574519406d89c2 0x10dc21d89d30b66 0x12be34d84ae89c3)) (q (w 0xb6a2d2c6830b49 0x195614d85e303ca 0x84a341ca3105a9 0x164a34dc021005a) (w 0x544341459386fa 0x123c27b4683829a 0x274e359840c89ef 0x28c626e8a6b0735)))))) (q (q (q (q (q (w 0x175c06d838d0851 0x29ae0cd84ec8baf 0xa1405788cf14a9 0xa141534abd81b6) (w 0x3dc53782a8957f 0x14542f540f581ea 0x57431540f78b92 0x29be2b385db0c52)) (q (w 0x94a4f3c51f13cd 0x177c1b283630d06 0x12245114253866a 0x2b060bb89f88d07) (w 0x1fa4561c5b7155d 0x1f7c28587e10a2e 0xf441c347df8fda 0x13a4123802b0b7a))) (q (q (w 0x13242a581b709d6 0x2b160b5808089d7 0x22a2491c5b71245 0x11d43414ac784e2) (w 0x133c28046838fc2 0x5ec5624ac98ac2 0x21f454d87e6958b 0x17cc4c386390fde)) (q (w 0x12244ea4acb8bc2 0x13242db84e693ab 0x2b2c3f24acd8a3e 0x17242e587ed0fd6) (w 0x176c48e4acb8bde 0x225e2dc8896923b 0x2a41bd890f0559 0x432487c41b082e)))) (q (q (q (w 0x17b2567c111029a 0x1a5c44482a90b1a 0x15bc19b862a8d2f 0x2b4e232861495a3) (w 0x176c5684ad58a72 0x179422188da95a3 0x38416c48db81ca 0x9e41348a050102)) (q (w 0x164426e42d985da 0x170446144dd8822 0xf0415189c69187 0x2b5e00980110012) (w 0x10fc21a844501d9 0xdd437c849b0bba 0xf04008801306ee 0xfc2ee88a0886b))) (q (q (w 0x22861dd86f906ea 0xf9c2ee8a01087d 0xd3a500c3e307ca 0x66256cc07d00fe) (w 0xb420ccc25704b6 0x1d7c4f242d19216 0x242e14983048ebf 0x6f40d583750a09)) (q (w 0xa744d649e58992 0x83c0498212935b 0x3fe18580fe8127 0x21a42c9c51b0b25) (w 0x2b7614d837495b7 0x860858021021d 0x2b7e24b86070c59 0x3ba34ac4410d29))))) (q (q (q (q (w 0x16ac277415382a6 0x16dc2a3893b0c22 0xf9c1f2862889df 0x2b862b5862a9277) (w 0x95c1174ae3866e 0x105c05d837295cb 0x180c4854ae78836 0x1ba405b87669217)) (q (w 0x23fe14a88fe95d3 0x2bae0d481b90dc9 0x85a371c4d90dc5 0x28c0a941bd837a) (w 0x2bb60f082d682a7 0x85a356c29b0d59 0x2bbe137804f036a 0x2bc610780230429))) (q (q (w 0x2bce0ee834505a5 0x2bd601f804105ad 0x3ba57bc46f08c5 0x10242da40ef853a) (w 0x1d9c0648ae895f3 0xb5c0ac82d295d3 0x2bf608e814095f7 0x2bfe20280e9087d)) (q (w 0x2c0626881db0a01 0xd8c1b282691589 0x2c1624486149607 0xa640ee833b05a5) (w 0x24c02a82128677 0x281451980808427 0x1cc02a855e960f 0xe4602183909613)))) (q (q (q (w 0x9a45848023041d 0x29fa134c55f03ba 0x27c4502455f8a42 0x6d452149f19606) (w 0x7842f1855e9487 0xc24195822e94ff 0xefc30187c90657 0x48c150800f000a)) (q (w 0x1f2457283089607 0xa840078005077e 0x4bc09341238246 0x8ec182809d07ae) (w 0x1401880230472 0x151430a402380b6 0x4c00886e480b7 0x11dc009409d90a2))) (q (q (w 0x198c07c412788d6 0x8ee11383088473 0xefe06181b90575 0x14e423286b5134d) (w 0x168c2cc86110c26 0x4bc49543d786fa 0x198e0bc876c825f 0x165e333868b0b2d)) (q (w 0x27642880090139 0x4f4030811d0dc9 0x10c1c946b58286 0x1f263f08a228727) (w 0x2a0236dc7990db5 0x33434e4a238a9e 0x2a062a38acc8d3b 0x26b2566c5e515fd))))))) (q (q (q (q (q (q (w 0x20644d549ad8bca 0x29762a78a5c9033 0x2aa254ec2971539 0x13244d84aa9853e) (w 0x26962f289a49363 0x2bca4c4c5dd1311 0x16e434a4ae58bbe 0x269e28789a68d2b)) (q (w 0x2c0a521c26f1485 0x18340914af38016 0x2bfe2e5893e8247 0x2b1a183c5db060d) (w 0xb8c1344ac78aa2 0x279629089e484d3 0x25aa483caf5120d 0x1d7432c496b853e))) (q (q (w 0x1d7600788e08cb3 0x27c2275c51f09d5 0x170457348e185c6 0x2b9e2ec85ee93e3) (w 0x2c0e1f183e70a05 0x2c2602080430a05 0x1a52554c4d31551 0x2c091469587fa)) (q (w 0x1d76006875c8247 0x41a275c27109d5 0x2c361768b0b80a6 0x153c26f81a50f4d) (w 0x11c43074b0f8a72 0x208a588c87d0b72 0x158429b4b138242 0x2a4258ac2270a7e)))) (q (q (q (w 0x277a29fc5510a7e 0x277e14f84d1034e 0x2c5e0d681bf0e3d 0x2c6624d84450975) (w 0x2a4258dc2e505a9 0x7a258ec5490a76 0x16ac268891315a2 0x2b462ed850309fe)) (q (w 0x2992505c4051415 0x2c1423a8243044e 0x153c13a8a5f00c2 0x2c8629e8610963f) (w 0x2024182822f0b42 0x259c13f832d0232 0x202629e8a64865b 0x18444ea8b2388ea))) (q (q (w 0x2c9e2dd8a89164b 0x184c2d0832b0609 0x14f453284750242 0xca195c6030a9a) (w 0x2f456081c9070a 0x1644e7872d009a 0xd9c3ed86d30c6a 0x1f3c38187cd11a6)) (q (w 0x1ea43c887d5034a 0x4be0bd812e80b3 0x4bc02c826d0659 0x16dc23284810fa6) (w 0x185458285a10b72 0x2c7c593832b0c22 0x1c38187cd0c06 0x28640aa812a80b3))))) (q (q (q (q (w 0x8840168ac50272 0x9d40308243048e 0x17fc59387a9129a 0x1854582847514ca) (w 0x16400287030f9a 0x88623a8a88825f 0x253453287a90c02 0x4bc2a7854d0a7a)) (q (w 0xcb63ec812f80b2 0xc121c2c52d146d 0x1f6251bc60d0242 0xb41238b1f8a9e) (w 0x15fa594c275026e 0x299417885310416 0x1f6423a848906d6 0x63c38780b1016e))) (q (q (w 0x4d409b8243048e 0x4de58f8b2904ea 0x1f6458fc3d31645 0xbb400780d09647) (w 0x18442db81c9039e 0x12241b58a650bfe 0x2c8c3ec848708ea 0x72609b8135005a)) (q (w 0x158c3eb88791371 0x18442ce85370ac2 0x2c7c53287d50bfe 0x1f3423a848909de) (w 0x2ca629d84e89647 0x201a591cb230fb1 0x72459148078c16 0x146443c85ee8393)))) (q (q (q (w 0x14dc3ea85610ac6 0x17fc308859d0b6e 0x11d42448b1f14ca 0x72413d87730fb2) (w 0x2c8e2ff8a648393 0x2cae23a8489164e 0x7260e48b2d8fb2 0x8c44db825706cd)) (q (w 0x2cbe31a8a1a936f 0x1f642408b318fa6 0x2c8c3084b338fb6 0x2c8e23a8489163e) (w 0x221a59ac50b0afd 0x18ac0ae896713d6 0x18443e785990c52 0x14d429887d9090e))) (q (q (w 0x234c4a689b70a5a 0x72459687a91666 0x1f340548135026e 0x91a09bc4650e06) (w 0x1a44116864712ee 0x44c09582f9001e 0x160c143808f0272 0xcbc49989670f8a)) (q (w 0x2b1410c831302ba 0x2b8c31485370c56 0x72638187cd0ac6 0x166c0e48b2f0fb5) (w 0x2cac3d4859d0b32 0x11d458f848914ca 0x2c8c24087d3026e 0x273c39641378fb2)))))) (q (q (q (q (q (w 0x1f344698a1a8393 0x29e43b942198e06 0x8644a682751582 0x16dc3ea84650392) (w 0x1ea409b84870f9e 0x8663ec8b231656 0x9cc29883f50b05 0x1dcc3c8827b0482)) (q (w 0x9060cd81a3034a 0xafc13981cd0afd 0x2534112893312ce 0x234c29b862b02ba) (w 0x1f6c2b18ae30c52 0x1c0c3e682190c6a 0x166c2cc859d0fa6 0x1f541208137025e))) (q (q (w 0x2cac3d48b230b6e 0x122458f847514ca 0x1f6a097c7d90902 0x2b140e48ae30c6a) (w 0x1f54120812f02ee 0x1ea42cc859b0b6e 0x2c8c3e987cf14ca 0x11d42448b1f1656)) (q (w 0x1f343ec8481090e 0x1f2a097c4650e06 0x205a09bc7730c32 0x14f430a41c9852a) (w 0x46c53287d9039b 0x1bc210cc12f027a 0x1f543d481a5050e 0x1f643e684ef164e)))) (q (q (q (w 0x4ac19685f708c2 0x24cc36987db0f8a 0x8644b383670626 0x1f3403280050052) (w 0x44c0a187910e06 0xaf210cc12f027a 0x17242f642258362 0x1f62123c7d70483)) (q (w 0x50c139c3d5160a 0x19210cc219025e 0x55409f802704e6 0x864097896706ca) (w 0x9ce1b587cd0e06 0xcac4b3829f1189 0x1f3430a860306ce 0x1b4c3ec812f0e06))) (q (q (w 0xbc215fc7030f9a 0xbc217cc0b1016e 0xbe43878a9f017a 0x9ce13d821904e6) (w 0x2994032811b027d 0x1f6430a81cd0a9a 0xd9c4b38273000e 0x9ce09787030f9a)) (q (w 0x44c09f802700c9 0xaac33b868d05fa 0x1ea44a68287034a 0x1f545328601164e) (w 0x18540e685470a9a 0x24cc3ed85f70fb2 0xafc3e282730626 0x1c0c3e682190152))))) (q (q (q (q (w 0x17aa10cc791025e 0x1f4c28c82738c6a 0x2b0404784c10ee6 0x484068813f020a) (w 0x171c21e805915e6 0x9fc1b583670c36 0x151c3ea8b270432 0x299430086130b72)) (q (w 0x4bc0e686150a9a 0x145c1be84dc80b3 0x19f432588a30f96 0x234c4a682ad0cfe) (w 0x6943e780590fb6 0x2c9c30987a90b72 0x15343ea8a650c02 0x18540e685390a8e))) (q (q (w 0x1e4409787030f9a 0x8ac40340598152 0x16602c87d881a3 0xd9c53281210879) (w 0x9fc30d87d9039a 0x1640a1805f027a 0x21fa156c219025e 0xbe63eb82bf9146)) (q (w 0x18a415385670cfa 0x16640d2894d050e 0x184c3ea845d0f52 0x272c29c8a65164e) (w 0x4bc30a81cd10fa 0x1f643e287db0f22 0x17c15687db11a6 0x86402c8143027a)))) (q (q (q (w 0x16609787030f9a 0x16410cca5f0fb1 0x14f43ec4059825e 0x29942a687d8855b) (w 0xd8a156c121055a 0x1c0c3e6816b12ce 0xe4c21f416b80b2 0xcb630a87d88657)) (q (w 0x15fa156c12f055a 0x2b8a197c5850796 0x5fc59843d58c12 0x203c1ea843d8fb6) (w 0x1f3402c8ac5055a 0xe0c3f842ad8e06 0x7345348b2687ab 0xbe226ec12f0c2a))) (q (q (w 0xa9c309867d13ba 0x1f5453281a50c02 0x1f640e685470a9a 0xa1c178832d0a72) (w 0x1f6217cc7c50f52 0x5ac17c832d89ba 0x1c0c3e68ac5055a 0x5ae097805902ee)) (q (w 0x5ac4a6832d0f51 0x1e420b5c2ad046a 0x4be097816b0432 0x1c0c09789330879) (w 0x1663e6805902f6 0x7e415b8295153d 0x5ae2408a96825f 0x251210cc0af081d))))))))) (q (q (q (q (q (q (q (q (w 0xab6090860d103a 0xb1a17cc3b513e9 0xf4c30942c7864e 0x155c009432d8c22) (w 0x90c2a8875887a7 0x15642a28012881f 0x180c2438617087b 0x13760068007055a)) (q (w 0x201c0cc81550101 0x8fc031801309a6 0xab414f81a713c2 0x8fe111800d000e) (w 0x66412f823d0a6d 0x182c0aa8957069a 0x1b4c4a584d3100e 0xa7c031805d0026))) (q (q (w 0x88c0068007055a 0x8f62a183d28333 0xd360d785570c81 0xab4133823f081d) (w 0x5540cc800d000e 0xa7c11183030612 0x6bc11e8244847f 0xf4e2dc84dc847b)) (q (w 0x25aa207c1db13bd 0x1c15680630332 0x18dc4934199801a 0x1f64401851909a7) (w 0x8fa26ec8731282 0x66412281ad0c06 0xc0426e44ef8446 0x13bc3c58267047e)))) (q (q (q (w 0x90c0d681a704ca 0x88c0cc823d048a 0x6660068007055a 0xab40cc843d0a7d) (w 0x1ee20ccc00d000e 0x126c1c841a78ba2 0x8f633c80f88447 0x8fe3c0851910ad)) (q (w 0x916165858d0589 0x99643881a30f7d 0x1dc2156c2671479 0x23fa162c7bd0a32) (w 0x12f2165c2e90b76 0x4a180c17f0902 0x259221ec48908ea 0x68c27d84dd914a))) (q (q (w 0x149413d89f689df 0x3de07b877e89f7 0x2c0a29ac5c91115 0x14d4424853f8a46) (w 0xf9c44685088a6b 0x21222e8c50b07c6 0x17462e880f781ee 0x14d42e88b0301ed)) (q (w 0x21442e785ee81ef 0x14441f283e7143a 0x75431d87cc8a6b 0xf941f3863710a2) (w 0x68429a87f704c6 0x142428588928343 0xf9c0d088491606 0xc043af41a187c6))))) (q (q (q (q (w 0x21440eac6351082 0xf941d783e7143a 0xc061db83b907c2 0x11e441c83f707ad) (w 0x26242cc883d0c26 0x18e442888411276 0xf9c18087f70c6e 0xc06413850b0c06)) (q (w 0x166430984810ebd 0x18e442888411276 0xc0447287f70c6e 0x6843bf853f1092) (w 0x7c301819701ee 0x297452d8231045e 0xebc1f3884d0a9e 0xedc03f83b907c2))) (q (q (w 0x205442840f78a72 0x2afc2f587cd0c6e 0xc4426f86d70d02 0x263430941a1834a) (w 0xc062dd807d057a 0xae4104820b13ed 0xc040dc838f0142 0x1ed414985bb0612)) (q (w 0x13142e4850d0342 0x17aa0d0c7f70c06 0x82e28682098c6e 0xf9c31d88510b9e) (w 0xc4455f87cd07ca 0x143426f86d70d02 0x22721ebc4c5034a 0x1fdc50e885103aa)))) (q (q (q (w 0xebc1f3850d07ae 0xedc1dc83e107ca 0xc040d481a083ab 0x7543da82930612) (w 0x263415c41a18c06 0xc240d08a8905d2 0x7543da82930b76 0x68629c807d0c06)) (q (w 0x236432584131071 0x2a426f838f0daa 0xadc15c819b0372 0x137a0eac2cb05d2) (w 0x694187830192b2 0x104e26283d7850e 0x16a4148893b15b1 0x104c3da88ad03aa))) (q (q (w 0x1f84262861308ca 0x27c1c741d5904e 0x2b640dc82d7013f 0xba445682b70572) (w 0xf5c3da438f8596 0x16bc2d185fd071e 0xe3e3f084c503aa 0xe3c2dd84130f69)) (q (w 0x239413d850b0fc2 0x212429c83e107ce 0x137426f438f8a7e 0xf5e26281a50a1a) (w 0xd2431784d310a1 0x1f41f283e70582 0x104e28687f700fe 0xada269c5df1275)))))) (q (q (q (q (q (w 0x82c42844dd85be 0x27a105c5c50bbe 0x23fc15b82d7005a 0x16ec16f82910572) (w 0x14d62fe893a813f 0xafe15382bf0cf9 0x82c04f83d70f69 0x1fdc29f88490a72)) (q (w 0x1f3204fc7e1071e 0x6841c7809f0826 0x3dc1db83b914b6 0x1e64426853f1092) (w 0x16ec2d482b6813f 0x13fc0f6420b83fa 0xf9c2d88291052a 0x82c15b83e300fe))) (q (q (w 0x7b62dd89f703fa 0x104c3e68291056d 0x148c10188490342 0x7b60f685bb06a2) (w 0x27dc3e682610641 0x222c424852303c2 0x7f60e985c70c6e 0x176c1a481a11091)) (q (w 0x21f429a862f09a6 0x1f41f283e710a2 0x8144fb407d80fe 0x7f43da420b840e) (w 0x135c2ad807d03da 0x82c3cc83b9075e 0x296c58e407d86a2 0xedc1dc807d108a)))) (q (q (q (w 0x75203ec09f01ee 0x7562dd82b70b5e 0x694143830f057d 0x6843f081d50f6a) (w 0x142c29182031092 0x13ec2c288450ab6 0x82c03e87f704f6 0xee41f083af07ce)) (q (w 0x27c3cc80f70a72 0x21240f087cc80fb 0x1f603e877e813f 0x17bc2e485cd013d) (w 0xf9c1f085850a16 0x27e03e877f04e2 0x27c29f88b11091 0x1f42a588450efe))) (q (q (w 0x27e2a3884c80fb 0x1614426854f0501 0x1fc03a83e107ce 0x17ba03ac07d03de) (w 0x2b44428807f8b8e 0x14640f783e307ce 0x22bc42440f7908a 0x1d4422851901ee)) (q (w 0x142203ac07d013e 0x134c50085ab059e 0x21243e6883d0c5e 0x17242e685cb10a2) (w 0xf941f385c50b8e 0x1f628585ef07c6 0x170453d407580ea 0xa2c163409f819a))))) (q (q (q (q (w 0x686285827281ef 0xae20eac4810c29 0x15f20f6c29105c2 0x1f403a83e107ce) (w 0x1f606e82d680eb 0x7e20fec19303d1 0x16fc0e042038186 0x82e1c684248383)) (q (w 0x190a130c0db156d 0x80a140c0ab015a 0xdf44cf42038372 0xaac1bd8a6a857f) (w 0x288c30b42c7933e 0x11c4241875e8643 0x11cc548438f890e 0xebe42d876b090a))) (q (q (w 0x1f643e784870ea1 0x288c2a587a4876f 0x106c0178aa68773 0x21c42c9883087af) (w 0xf8e46682aa87c3 0x20ac429859310c1 0xf9e2c9883287cb 0x199432489c101f5)) (q (w 0x1714155867f0cfa 0x233452a44138b1a 0x1a0435982c6884b 0x2c4a163c6a90d46) (w 0x21ca269c46f0806 0x163416343e787ce 0x2442163c0af0b16 0x2c5227dc0a906f6)))) (q (q (q (w 0x106a29ac4cf0c16 0x16242c6841709f6 0x116e22d85b489f7 0x2bc1f1858b0431) (w 0x258c10943e38b1a 0xe22109c4c913ca 0xe2620b841b1242 0x105e20b802f0835)) (q (w 0x84a29fc8cd057d 0x2bc4d142138a42 0xad64f282b48ab7 0x4400483c1138d) (w 0x200a2e7c075142a 0x176443245d1925a 0x115c09546418fb2 0x2202095c1390286))) (q (q (w 0x1d4040445780ea 0x190e03a86d28103 0x24aa324c07512ad 0x1d445d467980ea) (w 0x1aa603a88c88d23 0x259a369c0751135 0x1d448346f180ea 0x99e03a82668eb3)) (q (w 0x24c23bfc075144d 0x1d4499479980ea 0x1f3603a894a8f6b 0x2422318c0750c61) (w 0x1d450247e180ea 0x4e03a80128fe3 0x24623fbc07514a1 0x1d4008480780ea))))))) (q (q (q (q (q (q (w 0x2603a80088023 0x25d2199c0750665 0x1d4561481780ea 0x20e603a8ac4904f) (w 0x2aba270c07509c1 0x1d4470483d80ea 0x211603a8b069083 0x10d2424c07515ad)) (q (w 0x1d416c443580ea 0x66603a819885b3 0xf4a093c075024d 0x1d448043d380ea) (w 0xab603a82ac909b 0x225203ac0750879 0xd7221ec1b70992 0x16141f48165095e))) (q (q (w 0x21463028a90895f 0x21fe0a482490c9d 0x7a2440c5670a01 0x12043b64887831a) (w 0xafc434488b90de 0x163442a842510aa 0x164c42e44258b16 0xf8a446c78d10ea)) (q (w 0x1e3442e87a7033e 0x10416843e38b8e 0x164c42d4895807e 0x94c489489b90e6) (w 0x2236446883484a7 0x226e3c5889b1065 0x20244ecadb10a9 0x18ac25188a58ad6)))) (q (q (q (w 0x10ea456c6310c5a 0x21d221dc03f0086 0x186441a48bb94f2 0x23264378639118b) (w 0x26f2466c5c7100a 0x2a9c2da84130992 0x1afc20b80a910fa 0x17142dc84790d2a)) (q (w 0xff443c89ab0e4a 0x171c2e588670882 0x20d4023851d10f6 0x20f2209c5c7119a) (w 0x21e434ac5b70a3e 0x1e34209888d10f6 0x3cc15282f50b8e 0x20f653c88608827))) (q (q (w 0x1da2446c6390be5 0xe444f348d3890e 0x23861c18a8091b3 0x2a32472c6391509) (w 0x121c3aa49018a7a 0x18a42508901123e 0x171447287fb0ace 0x1a542e585b90bfa)) (q (w 0x237c3b246958826 0x16e420985fd0d2a 0x241e31c86188d2b 0x1724418880110d6) (w 0x238437046958d2a 0x13242da829b053a 0x17243c485b90b8a 0x1e0c1fe85cd0ee6))))) (q (q (q (q (w 0x145c2f948e18b96 0x18e447087871213 0x1a543bb87850ef6 0x16d234ac4130bfa) (w 0x1fb44a088e18532 0x1b32488c30b0fb2 0x18e454a49198026 0x238630488e0924f)) (q (w 0x20b2495c9271005 0x24ac43649318c32 0x29e4439492b8d2a 0x24ee53c88709267) (w 0x1dea4a2c8e510d9 0x1e2a4a5c7871212 0x191234ac6951256 0x3d41b082490292))) (q (q (w 0x135c19040f58b1a 0x1ebc40a43218b6e 0x1e6c3f1848908ea 0x17ca3b0c7cf0ec2) (w 0x1ae4326842103ea 0x11943b089cf0432 0x162c188830b0642 0x17f40b286390b9a)) (q (w 0x1a5c0fb836083eb 0x18e4057892f0be6 0x7d43ca81f782ca 0x24720fac6390b1a) (w 0x1f543f48321867e 0xc2c20985cd14f2 0x1d862e4893a8d73 0x1ae40fb823f0be5)))) (q (q (q (w 0x104c2c681f50ec2 0x7d649386390d2a 0x122423a8a2514e9 0x1dbc3ba8555067e) (w 0x17f4188830b0e96 0x3d41cc837e83ef 0x192c044855b133e 0x19fc23383610cca)) (q (w 0x27ac49785f30d2e 0x18e426b81f714aa 0x17343b986fb0efa 0x162c0b28019015e) (w 0x193a07ac78b0b1a 0x17cc12480890a2e 0x3fc4948319125e 0x1e1c19087750616))) (q (q (w 0x2bc00c878b01ea 0x1df43c087890ee6 0x163431c816503ea 0x172434a84130b16) (w 0x252430840f58b9a 0x2a0207fc5b709ae 0x19fc325899f06f6 0x164c3f941f594aa)) (q (w 0x200c2fe80ff0ffe 0x104c07a87f90eee 0x28942e740f58d2a 0x66414c833f0912) (w 0x1d943cf87e70aaa 0x16dc2fe83110616 0x162c2c685c503ea 0x17343e985c910d6)))))) (q (q (q (q (q (w 0x3fc44e882c81ff 0x1ff443688550f0a 0x3d6209869501ea 0x15f41c583e9073d) (w 0x3fe2b3851f13ce 0x7de1c889e710c5 0x9262fe84790c25 0x92418cc56710b1)) (q (w 0x126c2fe85b70c52 0x18bc167850086ff 0x132428f856711f2 0x1f6443b83fd0882) (w 0x7dc24d837f10b6 0x9262dc824886ff 0xc6624d86290632 0xf9423c85b90c25))) (q (q (w 0x17142fe83190b96 0xebc27d43198b92 0x68c4c4859b0c0a 0xff422085670a3a) (w 0x21dc432883310e6 0x17141bf831910b6 0x172c2e480f50826 0x7dc1f243198b9a)) (q (w 0xe7e2a3861086ff 0x3fa1f2c5fd0b6e 0x181c07fc2c7163a 0x147402389890b36) (w 0x20cc28f84c90ace 0x102c1bf83e510ee 0xf82163c5c90b96 0x226c2fe86290ace)))) (q (q (q (w 0x17141bf849b058e 0x102c2e585c90826 0x27a2163c0f50632 0xa6449e43198bfa) (w 0x171418c878a86ff 0x1e0c24d85c90f12 0xb1c07a84130b96 0xb1e2b3898881eb)) (q (w 0x171c2dc88df0ed9 0x21ea1f0c5c710f6 0xf8443e83e98b8e 0x1bb21f0c5c710ba) (w 0x104e00880130012 0x3d43a883351239 0x237c2e685c90ed2 0x159c48944678b72))) (q (q (w 0x119c3ec88770c9f 0xf842e685c901ea 0x44009837288cf 0x1a561c183810782) (w 0x119c42c864f0f9d 0xf842e685c901ea 0x35446788c088cf 0x1c7c1a686550f4a)) (q (w 0x2a406580b9008e 0xebc19a841f1066 0x1a543ec87ed1522 0x195600481c6869b) (w 0x16ac2e6834d01e9 0x18242fe85ad0b36 0xf8423386050c0e 0x119c2fe85c910ee))))) (q (q (q (q (w 0x23043d2434d87c2 0x20e43388a191112 0x14240e981e703f6 0x159c023862f085a) (w 0x68c28c883309f6 0x1fb41d78873066a 0x17143ec88650e46 0x16ac2e685cb01ea)) (q (w 0x18242fe85ad0b36 0xd341f084670c0a 0x119c2fe85c910ee 0x17f442d888307c2) (w 0xf8a0fdc3e108ce 0x16dc30988f308ca 0x7ec2e3887d0816 0x2c3c5698218869b))) (q (q (w 0x19fc33e864b1146 0x21d40d185190556 0x16242c6887b069a 0x7ec05785c70b16) (w 0xf8632787d8869b 0x17241f1c3e510ed 0x150423a8a5a88cf 0x135c2db88dd0c26)) (q (w 0x173407a846707c2 0x147c07f43e1869a 0x21dc419851d008e 0x16ac2cd85fd0c0e) (w 0xd340fd85c907c2 0x86456a84de808f 0x19fc33e864b1146 0x21c413285e70556)))) (q (q (q (w 0x16242c688770ec2 0x2bc2e482a50b16 0x1734327805881ff 0x7ec1a6804701fe) (w 0x17f41f340ff81ea 0x7ec1a6804701fe 0x240098014808f 0x11c44140ff8022)) (q (w 0x16d41eb86be808f 0x7ee23c83fd0882 0x1be210cc4810c25 0x99600480110026) (w 0x16e41fe844109f5 0x100c231434d88f2 0xf862e481f687af 0x24008837511a1))) (q (q (w 0x49e23b8441024e 0x17243c4891d0f15 0x3d42e68773066a 0x11e02385c70f1a) (w 0x16d207ac29d15b9 0x2a9c4f283e7880a 0x151c540892313c6 0x132443d887d0b6e)) (q (w 0x78439285c50a42 0x219c02388791356 0x18e433985c70b96 0x119e2e3886f100a) (w 0x2bc402a809106d5 0x3cc291827b042a 0x11c23382e303c2 0xb6a02ac8791356)))))))) (q (q (q (q (q (q (q (w 0x1284589446782a6 0x13ee34a84ec89bf 0xc12338c1dd0101 0x1f9419f829908ce) (w 0xeba233c5fd0616 0x157a339c40b071e 0xb6a35cc1e101ea 0x299237dc33f0532)) (q (w 0x185c2ac854509be 0xedc3c885fd0b72 0x102c3ec87c50ea2 0x289426a43b787fa) (w 0xf4c19f88e10aaa 0x1fac2fe85b9090e 0xf4e43b87690f46 0x16d226ac48301fd))) (q (q (w 0x78423344df81ea 0x1714509886310ca 0x18ea233c5cb0b92 0x184c3f686fb0866) (w 0x140c339859d0b56 0x148c2b38ac90a02 0xff41db83d303c2 0x1714188830b08ce)) (q (w 0x140a1e9c5cd0b92 0x284c0f084338722 0x8422a2c5230ace 0x2542a78009039e) (w 0x12842c2857f065e 0x256456862904fa 0x73e41986391211 0x132404a886d10e6)))) (q (q (q (w 0x2a6456485010b56 0x2c2415285c503c2 0x1542a285230ace 0x205c257427d808e) (w 0x18a45378313091e 0x1f6431c85fd123a 0x159c584827d0fa6 0xf4c2e685c50a46)) (q (w 0x9f6079804700aa 0x21c21e9c5c911a5 0x20c41e989cb1212 0x9f443b886b0c72) (w 0x16d213ec5c90b8e 0x148426488e30d72 0x25654c809487a7 0x148c2b38ac91612))) (q (q (w 0x7842fe85b907a6 0x1fec3e3880307fa 0xa942e2827d1002 0x172c2e48055008e) (w 0x159c219427d8b9a 0x151402344338a46 0x185e3028820895f 0x18ee29084c91101)) (q (w 0x2bc407a476183c2 0x1dd62d881e10a0a 0xb4c3c4c5af0c9d 0x1e560f0833505c6) (w 0x1714023805504fa 0x16e446f87508f37 0x1543cd87d90bfa 0x24243e5479b8b9a))))) (q (q (q (q (w 0x172c43147af8faa 0xcd44f747e38b92 0x1e6c2e485cd0fae 0x9f602a804704fa) (w 0x119e2e584670ff5 0x1e6e23a848914c9 0x2523f4c91d00a9 0x2562b383e51592)) (q (w 0x119c15285c50a46 0x15402381e101e6 0x1c3418588e89073 0x20e40058003001a) (w 0x20e63f48055067e 0xdf410b819b135d 0x4fc3ea81030a2e 0x89c3cd855515fa))) (q (q (w 0x1c3c150811d0612 0x1f2c02e826f15de 0x1f1420787cd146a 0xc2c05787510f22) (w 0x1c0c3e786390622 0x1fa441c82ef0f8e 0x15402380f3054a 0x842081c5cd04fa)) (q (w 0x9bc0da804f146a 0x24b43f686491472 0x11c40186390616 0xbbe2e687d90ed6) (w 0x1556401830b0fd9 0x78439182ef067e 0x15402381030fb2 0x244440141038b9a)))) (q (q (q (w 0x16ac2cd85ad0bfa 0x9bc4dd800885df 0x20e63248121036a 0x2a8451783050dda) (w 0x66419f8299144a 0xc2c3b487a30fd6 0x20043eb88770622 0x171c2e282ef0206)) (q (w 0x17342e48055008e 0xe64044887e8207 0xd8400c849306ba 0x594497855b0be6) (w 0x199402381ef0c72 0x267c32386990d96 0x163452a867f0c96 0x1f1c3e780898b16))) (q (q (w 0xd8608185cd04fa 0x1bc2f9850b0129 0x1fe442988ed0c72 0x172c13e82a50b8a) (w 0xd1c2fe804703c2 0x1541b087e9068a 0xafc54087fe812b 0x1fcc2c5899f06f6)) (q (w 0x2954044867f0c96 0x256081858d012a 0x254401808910b5 0x200204ac10304fa) (w 0x40c04a88590112 0x52044c5c904fa 0xc145128a2f1072 0xcfc14c8aa1081e)))))) (q (q (q (q (q (w 0x1d94436879f0fce 0x1ff417783110616 0x132421240958fa6 0x148c2b38501105a) (w 0x21ac3e981e1012a 0x11c2e385c50112 0x17342e4827d00aa 0x16602c87508113)) (q (w 0x11c02a80890f2a 0x1bb2081c5cd0b8a 0x94a13ec00b0006 0x9f443b82538bfa) (w 0x1f5c19a82e30d5a 0x17242e680890206 0x15602385c500aa 0x204448183ef0139))) (q (q (w 0x48408e86e5036a 0x5f4137805d027e 0x1fbc4a0840f0c92 0xc2c3b6888b0f4e) (w 0x12a439288050622 0x40e18587528113 0x2a6c23341b58eaa 0x3cc2e2808905de)) (q (w 0xb0402a80470b8e 0xd8619f89468113 0x21ec17784670aaa 0x3cc2e282c10112) (w 0x22602a80470b8e 0x167c2ac8b1314c9 0x15b4240816b03aa 0x18a43a887910f8a)))) (q (q (q (w 0x1f1c24d83110616 0x17142fe85cd08ce 0x26ac02a804701e6 0x1f62207c5c70112) (w 0x226044840f0b9a 0x200418583610fd5 0x171416082ef0b92 0x22443c87e300aa)) (q (w 0x17244ff43618b8e 0xe22044c08906c2 0x16e422083fd07a6 0x15402385c508f2) (w 0xd862e385cb10ce 0x20d415f89cb10e9 0x27ac33f84650c96 0xd8442e80af14aa))) (q (q (w 0x171c044858b0b1a 0x12ba1b0c5c710fa 0x17141b085fd1536 0xe261f4836180aa) (w 0x140a1e9ca3f1311 0x49a1f4c5230ace 0x172c432412788d6 0xf4e29183d2881f)) (q (w 0x17140238055081e 0xe2402381e10ace 0x159c1e9436186c2 0x173412487d88713) (w 0xf4e1b089ab00aa 0x7d2212c5fd0c51 0x1f3c044858b0b1a 0x1f641b083d30b9a))))) (q (q (q (q (w 0x1f2a0fac3610b9a 0x192c0fa87d5057e 0x17343e78a550cfe 0x162c2c6836107a6) (w 0xf9443c41f58112 0xe4c468436183ea 0xd8443b43d38882 0xf4a1b0c1f50b92)) (q (w 0x21e43f1849b0b8a 0x20c21e9c1f500aa 0x295433f864b057e 0xd8443883d310b2) (w 0x163404481f50b92 0x28b431640898b16 0x7d60f0833505c6 0xb44169849f01dd))) (q (q (w 0x78419a82e303ea 0x1a4413c8a4881df 0x1db213ccae5108a 0x2244d587251082) (w 0x284a15fc5c7008e 0xc62077c5c501de 0x126c0fa87d90936 0x11c07985c501de)) (q (w 0x22402a82bf0b9a 0x16bc13e827881df 0xcd4171862d0d5a 0x3bc3f187d70936) (w 0x2242e485cd057e 0x11e2e2804700aa 0x1a5202ac51b14c5 0x7ec35f85ff0c02)))) (q (q (q (w 0x152044c5b708f2 0xb410640558b12 0x8408687e101df 0x14844b141f580a2) (w 0x1a6c3f0810683f7 0x78416882d70eea 0x103213cc05105ce 0x256a13ec58b06fa)) (q (w 0xdf415fc5890b1a 0x18c43cc43198346 0x18c4519436195ea 0x79428243d38102) (w 0x119e303869487cb 0x15f4249c09b0afd 0x147c2a388ad095f 0x10da28dc5fd0ace))) (q (q (w 0x394222849b0726 0xb5431184388ab7 0x2a42311c5af0b5a 0x2421a464788de) (w 0x4400986e8886b 0x14c04046918012 0x38e085811101c6 0xfd234cc1df0101)) (q (w 0x15f42bf89210136 0x18a204dc51f1502 0x9f234dc6070942 0x5bc04046cb88ca) (w 0x2a408341818302 0x192c1d08411008a 0x202a022c58b0d4e 0x2a821d0c3830386))))))) (q (q (q (q (q (q (w 0x128c04044118c12 0xb660f082d88d4f 0xb423bac38312e5 0xb5a3cac2e703c2) (w 0x1ff627087e981ea 0x1b923f4c7e90abd 0x20e64d682d70536 0xc43728aa707cd)) (q (w 0x2a042db887d1362 0xf9e26487250a8e 0x201431c85c71189 0x9e43f448418b8e) (w 0xe1a3f4c2e703c2 0x21f41f38921000e 0x1c940448a810b6e 0x21bc003c87b0992))) (q (q (w 0x147c3f4878d1082 0x26ac07287250b8a 0x11c3a485cb10ce 0x18e445d40898b8e) (w 0x1ff23f4c5c7100a 0xb9c0f0852304f2 0x171443787e90f1a 0x219c4d580e50e4a)) (q (w 0x171c02387490b96 0x1e9c0cc86b48fd3 0x2b2c054876d1116 0xafc49c89af0622) (w 0xd3442e875706fa 0x20142e588670b12 0x68c28c87e90952 0x21ec2e3808910ea)))) (q (q (q (w 0x9e441c40898b8e 0x1c9417381e10a46 0x10ac282434d81ca 0xf9c14d81e50b6a) (w 0xf9e264851f0b6e 0x1e3404484451191 0x26ac2e28805069a 0x172c43380470e92)) (q (w 0x2c43b640898b8e 0x138407a82d71032 0x26ac07285c505ca 0x11c3a485cb10ce) (w 0x206416b442b8b8e 0x171446d80b501ea 0x172c43389ab01ca 0x171400344e18b8e))) (q (q (w 0xb94010810b0856 0x172c433808901ca 0x26ac2e380470e92 0x228c02a8834800f) (w 0x21d40d182ab0cfa 0x2174054858d000e 0x394010810b09c2 0x22417285cb10ce)) (q (w 0x171c02387491356 0x1e5402987f0800f 0x1c9408780070f1a 0xb942e5886701ca) (w 0x171c02387490112 0x21f41f340079356 0x26ac2e2800710f6 0xaae2e385cb10ce))))) (q (q (q (q (w 0x11413e84ad0be5 0xdf402a86d50c96 0x147415588750346 0x26ac04482e501ca) (w 0x21bc41a844310ba 0x172c4338007088a 0x1e2e380470e92 0x14c58680ef0dc9)) (q (w 0x26b416b87f10536 0x1e340f082d90f2a 0x171404482e5000e 0x219c4d580e50e4a) (w 0x171c02387490b96 0x1c33188cc800f 0x1162e380470e92 0xb940c081e71209))) (q (q (w 0x219c0728007008a 0x11c3a487250b96 0x1e32003c5c71356 0x1d244338007069a) (w 0x171c02385c51356 0x186439b40078b96 0x11602387410c72 0x140431782cf0c45)) (q (w 0x126c2b3851f1312 0x1c2e284c9008a 0x7bc15282f50e62 0x173439685cb0e7e) (w 0x1143984089808e 0xc843974045808e 0x1a044b280ef8e8e 0x17343968731000e)))) (q (q (q (w 0x15439b41e7808e 0x7bc51081e70dae 0x22602380890e86 0x22439e82490e8d) (w 0x1160038047008a 0x22600385cb07c1 0x26a0f3c5bd0ee9 0x16dc2b382498a8e)) (q (w 0xee430842ab8bfa 0x42216cc4d70b6e 0x192405e804d02ea 0x1c8c19f8a390213) (w 0xd362aa876b0ba2 0x1a1dcc9fd0a35 0x21b449382ab8556 0x159c04d43e18556))) (q (q (w 0x135c2fe85b71292 0xf8440183e1000e 0x172c446885e8137 0x26c2e588610a32) (w 0x250c53c885687c3 0x40e190810287cf 0x114003863907ce 0x21544a1876487cf)) (q (w 0xf9c1db87ce8857 0x1734188830b0856 0xf8404d8045000e 0x31426784de876f) (w 0x1284241841d01fe 0xafc21c890f06f6 0x68c1fe88db0b72 0x2394453886910aa)))))) (q (q (q (q (w 0x7bc2c485c501ca 0x220a1bdc0070bfa 0xedc1bd87cf1286 0xf8404d80450b9a) (w 0x306060888286f7 0xdee04d837b1289 0x28bc20881090029 0x1f9c19f82990332)) (q (w 0xc2c08188e50f3e 0x1c2fe85c70622 0xdf4416410381ca 0x229c43481a3057e) (w 0x7bc081810991ca 0xede28c888c8207 0x173408187d50fa6 0xdec1f0809b008a))) (q (q (w 0x424177834c8207 0x17342e385c501ca 0x26c02281ef000e 0x1f64081837b07c2) (w 0x1d52081c5cd0206 0x4262e587fb1286 0x18542b3869b1201 0x1b54325827d08ca)) (q (w 0x4243fc87f300aa 0x1fec02280070b8a 0x40c3ff81a30b96 0x26e08188030136) (w 0x75456f855904c9 0x1f94240805b067e 0x171450987630f3a 0x167c522405b8b96)))) (q (q (q (w 0xcfc47c87930fba 0x251c24d830b01ca 0x1aa425d41038bfa 0x40c38187510f36) (w 0x126c314856d0ade 0x1714188830b00b6 0x40e00385fd0b9a 0x218428c81a30601)) (q (w 0x163444b85390112 0x1c2fe85cb0b12 0x426022809b0206 0x68c15f837d1055) (w 0x214c04488610a32 0x26c08185cb0212 0x243fb4103808a 0x10c3548b1908fa))) (q (q (w 0x126c47c84370806 0x11b423e8a648213 0xfc07286a91632 0x18a42b6856f0212) (w 0x17142fe81030936 0x26c02280070b9a 0x226044883c8207 0x42647c85ad058d)) (q (w 0x103c13ec49b01ca 0x181c0094301800e 0xc043ec434d8c0a 0x173402281030136) (w 0x1fec13e87c68207 0x172c022809b0206 0x22c0070b9a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(3,139653479850037),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(12,25692699171557228517990405),(15,128654404575399),(16,7969822190145161576581),(17,22838394147670992534588661047346903572227323732101),(28,10847144907794660253730),(34,8523368645134427529257),(35,7986389017),(36,9740061028098951421956),(37,9740205152083120300036),(42,107598788725701835930017828),(43,193141617416327572405648146436),(44,12953501750),(45,77078356066361478809600044),(54,604186074354943536047022768293),(58,1139539363417579677),(62,74355727132375418844422291),(63,1040488),(64,95668115996806),(68,69823361865734561544445993),(69,12101532526851584983057),(73,8560118005452542083217),(74,347128892706018892511544518447924966244405),(78,1144042962843959422),(79,959372835784401053),(96,14295441557),(104,129205166956698),(105,64079857652130375701569671),(113,4381532844222661455497714086346886),(118,819742003801809042),(119,9408879909721308872728),(120,963870386419859607),(122,109413689352324),(123,1396185707433091110),(127,1053965472738410592),(132,77077544409626640146686102),(145,120409074008211),(146,860289793879400594),(147,74357571995958167096451285),(149,56220954281838906400981132),(151,73751264218066153762865206),(155,100066833465398),(169,117658147291287),(179,237708063957665923211175526406),(181,1139544861244104830),(192,869290396399902854),(202,75566940623001156505100451),(204,102815948365981),(208,128101628428385),(211,963869284827586612),(218,864793393506000949),(222,70126146975193350909526149),(224,1031423832416952468),(228,819754649997312054),(230,16980467932),(231,138545243889729),(232,3383639),(234,139104060448925),(235,100616521982053),(243,8449581680390569140357),(244,819750800968704162),(245,1035923583082487970),(246,1098978926540300436),(248,849262534061933683024857694249),(250,4381473423100591276289134458617989),(251,1148543813422989398),(252,101167217803412),(253,604184563086975019426784788613),(254,819750801170038951),(257,828761848581136517),(260,69826908061761),(261,103367511472574634396368969),(265,4990076947061397710151019712938130),(268,1139548161054613661),(271,1126002723462176941),(272,1139548159376531613),(273,140202833862855),(274,9003042531802678059156),(281,128655344099495),(284,1445673074249875476),(285,9224430485583491866778),(286,1391629878721429524),(287,1026937274548166740),(288,1048679),(290,1396149973036613654),(291,126456052056118),(292,76473782561671316542103776),(297,9408978994412817670278),(300,131403183644834),(302,1076460377775333538),(304,292180146544152111757304176665),(306,1053962173935091798),(307,97318390186118),(308,8560158545546373832856),(313,69826908061793),(316,4990047236498757693006849277739141),(320,123615100264523036400721926),(341,9335092958720070443061),(342,7563944286425543966854),(346,609136323243927384943985213586),(351,35969380511203499320975396),(354,1026919682362122292),(355,1148555359436939479),(356,11437512782895235981337),(357,1139516820744904867),(360,855785096552431766),(364,139105000005676),(375,631425289207387602846147330101),(380,1135036313747824852),(387,1148545463832068286),(396,294661165147855634778391224361),(397,96718788507646094385455145),(400,1148557008704069815),(402,138554908254308),(405,9076834034239615418518),(406,139105000128717),(407,130857454641328),(409,869295345544462470),(413,9076640358562769789097),(422,140204578537635),(429,56494339993989510064372575700752285716),(432,631423775762676315617599103120),(439,179226167279687),(441,887298196832829572),(442,109412279795844),(443,950348591616016516),(444,1022406185653944452),(447,9408947465916891193494),(450,1067482317055287474),(451,116561924366468),(452,77078097838972098397413542),(455,139103926198485),(456,1753287),(457,1884359),(463,139105000128741),(464,8707894651364685750405),(470,1139548710340067352),(471,138554170384468),(472,923326993851793540),(475,55531847295017),(476,5172640920948515694029920542195817),(477,986377388634980484),(478,1058434982672908420),(479,73751264213560905203654789),(480,128657491853447),(481,1531270608053706772),(487,73753035317191154599231620),(489,631414406587574302241830600838),(490,8449599694786998206597),(491,9224371956933029716122),(495,1648378493627318318),(497,140203169456230),(498,74357498236005667501957283),(500,1148544911861424294),(501,1513262256791060496),(506,123159329734800),(515,75566940623001157109170323),(516,981902380739747986),(519,16913186935),(520,1148522371134759059),(521,1053968771273293926),(523,9003002018649834406021),(524,990910679573102740),(528,10330559516384881221640),(530,1148557009711120606),(532,12618104419007823659030),(537,1148544912935166118),(538,631420150498008126055739801686),(541,1108004270019068039),(542,9003056070092773499049),(551,866660789736636187310775582740),(554,1148553159742546110),(555,1013405584475791494),(557,74357940935343790536409266),(563,9408970009756571443397),(585,1071986469257224337),(594,1008928926708973726),(595,1144037465621479582),(597,93393098625440303915671572),(599,130857723297937),(617,8302034752697527656605),(618,76473192175779618567659616),(622,9002835366219819065508),(629,127008962355369),(631,32644797613773472336879657),(635,59488125444868289422899942028556886086),(637,604185469892033728732838142116),(641,1071984270166769830),(643,11437512784544503603238),(666,129208119943341),(671,93393246190384046278090777),(674,1148544912935166071),(682,1135012671696379957),(685,9408875429215654568089),(687,9076838541686392299686),(713,3726625148993387438105),(714,9002853382267797348521),(715,2474746155116667824822939088732185),(722,292172589650934328110566522900),(743,41543364945226588825261010984830910626),(744,1135012670756855861),(745,837764099160416317),(747,103366957998189880329822233),(760,64878166155329),(778,16980476124),(779,77078097856988695796269234),(780,8590532649),(791,140203706269886),(792,1148522920622030982),(797,9408947490109166788774),(798,222849155601905810708910620676),(799,14647012050793696116740),(800,138552827887735),(801,869299743993495686),(802,15089787958356128956422),(803,9298212979172309565597),(804,75564763632451740893315206),(805,3514709),(806,3547417),(807,1148555359436677303),(809,3350793),(810,579421832369809290518511001762),(811,604180029024783596613562187909),(812,47152018080079915230937104),(813,14794640053176776130566),(814,8707655931444088512657),(815,2810137),(818,3514649),(819,11437373172956055093273),(822,11363577191111498047513),(824,6752269531134546804870),(825,15705284821),(826,3481901),(828,75564763609927145485369478),(829,2023552),(833,9335106465118356217914),(835,3449143),(837,3547447),(838,3383611),(839,3416379),(840,1053967671761666148),(841,89070240825423),(842,1053968221517553861),(843,1445725853157072916),(844,8523156962210663760006),(845,1148553160883396823),(846,815240603533221972),(850,75566940623006105717063858),(851,9408843898517953052806),(853,1004422574141300882),(854,9076653869361651851427),(857,3416405),(859,140204511576136),(860,74357461333486680052932740),(861,11363577188362316185625),(863,9003002018649968648388),(864,3514711),(867,3318111),(868,126456052408487),(869,12544781331067864522825),(870,89070240825416),(872,3416421),(873,1139540463466602721),(876,3383655),(877,1053962173263740972),(878,92366023991336),(880,756693807639068712),(881,1022575349041126888143673925682),(882,1144003375592931454),(883,100065961246871),(884,1026909785281298532),(885,89070912028804),(886,1035916984536039526),(887,3383679),(888,106114751643782),(891,140204243247326),(892,963859390498111574),(893,9408947465916823945366),(895,954852191243370580),(898,837765198806908986),(900,810737003167514676),(902,864780198695960640),(903,819744202422255670),(904,729666712316706840),(909,564532698138107373520033136656),(911,138549337931908),(922,28412966877252667945926681),(925,1053962173800874068),(940,74355727132375418508853392),(942,74356833937021490886369432),(943,128657491853468),(944,9408947490109166903465),(956,4949452701291341407418559786696836),(959,57430765657768410838335546),(964,1148544911525994675),(969,837764093053476917),(970,8523251546599669833878),(972,609123930057148854766536884358),(973,9335106465118087782454),(983,125356540428342),(986,1148524020670529670),(996,1053962173263855674),(998,1148522920890466438),(1007,12483108922),(1008,105015240040582),(1009,15436791927),(1016,869299743725060230),(1027,8043699254927503499411),(1028,9335119974269179052086),(1029,8707894651364685938852),(1031,135802438246554),(1032,62870636635070970534658181),(1033,554626153516774707917492453380),(1034,140200283398314),(1035,97318121750662),(1038,986391134744920196),(1040,75566940582470409327886514),(1041,8191345281055680061594),(1043,16980443365),(1058,532372554352735999789439778950),(1060,5071211541165355067697820354396340),(1062,869292046204256390),(1064,1148556460290687180),(1084,17047535735),(1086,16980598910),(1088,9408947490659057287334),(1089,156),(1090,1908854),(1091,819750800968704165),(1092,3416373),(1093,1144053408405110880),(1095,1071984269763879057),(1096,130855843790966),(1097,2023528),(1098,104465954168967),(1100,864796144299327633),(1103,1387141674270367764),(1104,77077212341178725563400278),(1106,1148549307223376006),(1108,8707786537483153735837),(1109,3383607),(1110,77078245480473182778556550),(1111,852071),(1112,843877),(1113,1013431976714305681),(1114,71335257271255916770336908),(1115,1044961022799421613),(1116,8302034752697057673373),(1117,1144039658268639273),(1118,852023),(1119,35665599345142918407176212),(1121,959366238378950813),(1122,139646567694377),(1123,15436415081),(1124,1144037459110666281),(1125,9003002018649833939091),(1130,75566055071195379099230367),(1131,9076870067985375895718),(1132,140203236565206),(1133,968391031162069145),(1136,77078097897519442973647031),(1137,8560320698775009304709),(1138,125350835658793),(1139,16443154516),(1141,7859114700806403817619),(1143,56631627620417),(1144,2629941),(1146,1098979476296114323),(1147,1139511872942653588),(1148,9408839395470833500310),(1149,1531271707766587412),(1150,139105000128685),(1151,1098979476296245411),(1152,1139541012483932224),(1155,53331213426729),(1156,8590762057),(1157,1139515171880214682),(1158,869295345141883030),(1161,1148555359906439351),(1162,1603338098971279396),(1163,9076626847213192241302),(1164,8634058123374821933128),(1165,186922681524244),(1166,140204712976574),(1167,1148557009576886492),(1170,9003074085041173471428),(1171,138544975192105),(1176,123153893031977),(1177,138553766969385),(1178,1048663),(1179,139104999874717),(1183,7919640641),(1184,16845856894),(1187,1148555359034204350),(1189,125355600904232),(1191,1048631),(1192,1135009365041324077),(1193,9224214310602354712733),(1194,7932955736791659724950),(1198,139646433304677),(1199,94905362591999278646181930),(1200,12618104422856248696854),(1201,604184865318429923084078465157),(1202,1387144423317872676),(1204,1004400035360940166),(1206,8523792481),(1207,77078097843478997297979561),(1208,1099007517265797316),(1212,1108014716520554694),(1213,1048703),(1214,1148557008972873936),(1215,139105000005852),(1216,140204712960220),(1217,1031430429688012948),(1218,74357129233564152391524505),(1219,1040449),(1220,1148555359906701527),(1221,869299193029795985),(1223,74356870835014338048475289),(1224,1062977070509195409),(1225,1013430876934242449),(1226,1062977069368484009),(1227,1144037459111100481),(1228,7919689801),(1229,843849),(1230,12544240881519320178708),(1231,12544168821175362166809),(1232,73753182900152593737392292),(1234,7969961829224420925593),(1235,13134568225872584286281),(1236,1098981125563646100),(1237,17047142519),(1238,968375087236694163),(1240,1099008066954502308),(1241,852055),(1242,74357461157846844609806505),(1244,7919689829),(1247,102770058275970783923052564),(1249,1531291499445788692),(1250,9261121310098747441318),(1251,619044377583409274917980520580),(1252,18135842874288826065518600),(1253,139103590645886),(1254,869294245227561108),(1255,4722780860768164544537),(1256,27808430166957159992410132),(1257,1878051627853299780),(1258,1139548161054449821),(1259,139104798605517),(1260,1148545463832297670),(1261,8117346601489669456017),(1262,134705677983913),(1266,74357461333478982599090322),(1267,140203236565190),(1270,15033229408),(1272,544758907139085341769740632196),(1273,7919689769),(1276,869291496448458905),(1277,105561035636777),(1281,7919444009),(1283,55617339931263982684496008),(1284,70376663867465),(1285,9076798002144061104275),(1286,7919673385),(1287,6778445865),(1288,1148547111555825837),(1289,14362787959),(1290,995415926924337330),(1291,9298226489421435977940),(1295,7919673417),(1298,1058450378587562157),(1300,8191327264457341984921),(1301,1148547661311639727),(1303,855784546460819582),(1304,267426484283635819374929559620),(1305,7932955736791659724959),(1306,1908864),(1307,986392784549593245),(1308,76171550863545237931008132),(1309,74356870862036485904154771),(1312,8449410519962276364451),(1313,6789181034780523896965),(1315,9408852908468806017184),(1317,1098984424232886436),(1318,544759510605740353169678114956),(1319,1135006623913361540),(1321,1098979476296147091),(1322,11363577188362316300313),(1323,1053962173263904832),(1324,1053962173263806516),(1325,1139541013557887076),(1326,1139541013557887020),(1327,16980345005),(1328,75566940622992358264578211),(1330,1053962173263822902),(1331,963857191877664917),(1334,12618104422856248696902),(1335,140204511649951),(1336,153933305774087),(1337,1062977070509433008),(1338,1053962173263708200),(1339,73751559361460586662789268),(1341,1098984424232886420),(1342,100067638698036),(1343,1040457421293019305),(1344,139103724937412),(1345,15301681193),(1346,15301869609),(1347,1139541009933041716),(1348,139104999932085),(1349,1013431976714674336),(1351,16980345037),(1352,138554170360012),(1353,16912293929),(1354,16912482345),(1355,139104597278846),(1356,1071984270166646947),(1358,1098977825887854739),(1359,6715430083433273114678),(1360,1126004372997906579),(1361,1044961019779457187),(1362,77078097811945552831226054),(1363,887309743919513732),(1364,1058448727910678691),(1365,9076622342513851834518),(1366,8671001134076987064454),(1368,292182262238213470250569220116),(1369,11400637341584805478450),(1370,267426484283635825972804730948),(1371,292179541232683067103909191702),(1372,2810197),(1373,139104597410027),(1374,26297272793356932942602248),(1379,923333042709495965),(1380,1108014716520554662),(1381,102261561237562),(1382,999917328065290387),(1383,7969822189595405746312),(1391,1148553160010981566),(1392,1148555360443285679),(1393,1148555360443310255),(1394,9408668240540568248489),(1395,6980034615),(1396,1026920231715643492),(1397,9371761233896812986494),(1398,74357461130824696754151574),(1402,1107986675685277831),(1403,75566165760667020611002522),(1404,5071211541165059919798140304507026),(1405,9076626847213796245663),(1406,8117409651884117090444),(1407,6510272577),(1408,9076870068535265927331),(1410,139104060285085),(1412,130857454854279),(1413,55616823422429918951276689),(1416,1139540462795399294),(1417,8191345281055680061597),(1419,1135006623510864018),(1421,74356059205296692592320662),(1422,138554371776730),(1424,139105000128747),(1426,76473782561661967404343350),(1428,9003069581441411858596),(1434,130857722839145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2412065,get4 s2412065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2412065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fec42f86390111 0x16c43240898b96 0x16e2e583110616 0x218204dc51d0631) (w 0x20ac02d809b03ee 0x1cfc044844710a6 0x172c2e480470ff6 0x1cb202dc045000e)) (q (w 0x1734003804701de 0xbbc16c40898616 0x17142e385cd000e 0x1f9a077ca850622) (w 0x3bc31c87d30642 0x3be18580070b9a 0xf241e680230065 0x18405e800913b6))) (q (q (w 0x192408c8121009a 0x205451283051472 0x1f64391833f0532 0x3bc2aa85d10ed6) (w 0x171c2e282ef0112 0x2a12019c0070b9a 0x26c416404d8556 0x1d04434844310aa)) (q (w 0x18e40264061808e 0x16c02282ab00c2 0x24c449380338066 0x18631c886c809b) (w 0x1b2a019c033009a 0x15436a86150c96 0x10b44f387ff0346 0x159c34d86291202)))) (q (q (q (w 0x1fe400385c50bfa 0x11c39887f30886 0x200c019805b008a 0x17f416340338066) (w 0x16c01984450e8e 0xce0038047008a 0x94a022c05f0285 0x13619a82e5112a)) (q (w 0x16202ac64f0e59 0xbc276404d809a 0x2262db824880b7 0x11c2fe804d00a9) (w 0x13601980070b9a 0x13404dc0470e8d 0x40e026840e81df 0x40c07287891635))) (q (q (w 0xcc00385c5066a 0x173402687d901de 0x1cdc48487428067 0x78400385c50c76) (w 0x13602380330e52 0x1c2e585450f05 0xee42f940ef8066 0xcc4a580070b8a)) (q (w 0x7ec35c410381de 0x68e2d085b103c2 0x110c46d865706e9 0x142c44041f781ca) (w 0x290c0d2879e83f7 0xc1be8631057e 0x2154416801510d2 0x17342e385c5012a))))) (q (q (q (q (w 0x17ca04ac1e1000e 0x7ee16b85b103f6 0x39408182e703c2 0x13400385c501de) (w 0x15431c8730809b 0x18e442f40558e82 0x18e43c240ef8ff6 0x148c13c41038eee)) (q (w 0x25431c870d0006 0x16cc14d81a303ee 0x1e5416b89ad0b42 0x39408182e703c2) (w 0xcc2e585c501de 0x15432780958bce 0x17f42e68047009a 0x20242bf404d800e))) (q (q (w 0x29bc40b832f0d36 0x1c0c2fe85670a46 0x262c353862c80ab 0x284c02a87728207) (w 0x1c2e685c5009a 0x10cc003404d8066 0x172c019878303c2 0xe74045804880ab)) (q (w 0x134019878a8093 0x26e026809a8347 0x26c07282e703f5 0x78402a80070b8a) (w 0x1e543c5409b8346 0x1d1c04a80e5066a 0x1c02380550136 0x1f6204ac04d0066)))) (q (q (q (w 0x1362e68095009a 0x39424d84450211 0x172c02387290f06 0x2560268033000e) (w 0x25402a81e10711 0x1562e28007009a 0x16b412d89850101 0xb1c1c4888f0c5e)) (q (w 0x111424d85670a46 0x1cb43b98703012b 0xcc02680551426 0x173402385c5000e) (w 0x1c1f18878800f 0x145c41840338b92 0x21c440086390be6 0xce00385c90066))) (q (q (w 0x16bc1688ae303d5 0xcd458d82e50536 0x39401985c510f2 0x1f5c02387450fc6) (w 0x1362e480070b9a 0x16bc026890d0205 0xcd41728b1b112a 0x39443c85c50066)) (q (w 0x17343eb80470e8a 0xce00387e30b92 0x1f8c2e6855b0fad 0x21ac43c80470e8a) (w 0x1e00385c90066 0xce00381a70f85 0xc6a023c4d107c9 0x1360cf896511e2)))))) (q (q (q (q (q (w 0x151c1c380311361 0x15543e040559502 0x1eac186878e8137 0x14f452e41038f26) (w 0x2a041e680548213 0xec214871280ab 0x145c2f44037806e 0x67e05e87088077)) (q (w 0x30e05980c30e19 0x4e20d1c2670485 0xc0a0d3c12b02aa 0x29620c9c2db0326) (w 0x1acc4df41eb8a9a 0xdf40f841f79112 0x14f423a80fe83e3 0x7ee3088613065a))) (q (q (w 0x2592124c48901fd 0x19c416842539566 0x5d4083425b912a 0xddc3bc427d80a6) (w 0x41c0b480808557 0xafe02880bd04fa 0x2692106c8170419 0x271a07ac5b301ea)) (q (w 0x2443ac42d9831a 0x394048c10d0216 0x117c20442ef8bca 0x94e14382528603) (w 0x245210bc50b042d 0x24366431986fa 0x13fc0c6825c8637 0x11c426a425d8a0a)))) (q (q (q (w 0xdee0df82bc8643 0xa8408e823b0021 0xe7629e873a8477 0x10321dcc2a1080d) (w 0x14f407f43cd8d62 0x1d44529812e87c3 0x6e4387412f8b76 0x1d440978a530352)) (q (w 0x80c386412f8b76 0x220a101c8ff11ea 0xbac10143e3817e 0xa5c05982ba8407) (w 0xf9e31c894e87cb 0x1cca203c53d0139 0xdc41b6880d133e 0x12e328804a86db))) (q (q (w 0x11a21b8ca150919 0xdc2206c3c308a2 0x4521b8c613065a 0x25fa1fcc3f907f6) (w 0x9dc32e405580aa 0x180c30943fb8c92 0x122423a8a56881f 0x10ce32986ae8857)) (q (w 0x15a21bc24d0b01 0xb7c15c4017802e 0x14cc00f40578522 0x2dc06486e088a3) (w 0x11a63a5876f0332 0x270a106cafb0419 0x8e41af435b86b6 0x2dc064871e8473))))) (q (q (q (q (w 0x1014074843886bf 0x7042d888b6895b 0xb40d6871e8383 0x6b615b82b914a6) (w 0x1d440cc8a9d153d 0xaf423482df0f22 0x1f7c56544698526 0xe1e015838689ab)) (q (w 0x137e3ec82df0f15 0x82a270c5e31369 0x6a438f420b87ee 0x67e058819e8a37) (w 0x14942a386d309cd 0x11f430745458b6e 0x39c08b80a68aab 0x2a7454f89a88ab7))) (q (q (w 0x182c008458d8ea2 0x11bc23f823b8476 0x19e4306823a8bcf 0x4f2311c06300ba) (w 0xe231dc11d0bce 0xd7c3b540398316 0x2bf4031823a8317 0x6fc158870f0bce)) (q (w 0x1d443c881990b1a 0x4f40be8678837f 0xac4306812108de 0xa4c0cc858d037e) (w 0x103a0dfc7910e06 0x11b43af423b8902 0x44004891886bf 0x19462a986da8b1b)))) (q (q (q (w 0x2c4a329c28514a9 0x17944c7465788de 0xd6e2c7835a8cbb 0x722144c2890551) (w 0x9540fe41c98522 0x163e2a38b1c83fb 0xdfa023c5e3008d 0x177c37d437f8bbe)) (q (w 0x19c62ee869a8cc7 0x26a190c4790641 0x1794256409b86a2 0x2fe05f819e895b) (w 0x23820cfc0070a0d 0x147c21e45078bbe 0x19e62fe8612887b 0x254a1dfc2eb077d))) (q (q (w 0x175410546818532 0x156e14e855a8417 0x25ea34dc007156d 0x176413046a78c6a) (w 0xe262ee838884c3 0xafa1b0c2e706c1 0x1c2f642bf8006 0x1abe00385ee8d53)) (q (w 0x1692358c007117d 0xc13c45a5800e 0x2562ee809484f3 0x7d235ac5df1159) (w 0x175450441f58006 0x64e14d81928d73 0x17ba00bc085002d 0x1c12940858a22))))))) (q (q (q (q (q (q (w 0x83657a820c84a7 0x8a288c5d90b2d 0xf2c30a402380e2 0x17f449b43cb8792) (w 0xd862ef83608b2f 0x5a13cc5e304f1 0x17240424017806a 0x2160df8750806b)) (q (w 0x1d3a011c3b30045 0x16ec3de41b5836a 0x16c1e741bf8b6e 0x271a2ecc2bd00b7) (w 0xc02365c0090026 0xb7c4aa4301814a 0x3a401689c68dab 0xadc15c88ff112a))) (q (q (w 0xb616f86d50bca 0x1b5e16f85e315d9 0x146a370c2df09c1 0x171c104451b8372) (w 0x144c286882e8413 0x1c4e4cd88328df7 0x1cb606780bb0e21 0x752397c54d1011)) (q (w 0xc41b947338a9e 0x26c427380470063 0x2ca239ec4c90a3e 0x15442c347418996) (w 0x1d2630686948e8b 0x139a3a5c60d0b69 0x1b9c23147578a92 0xa841ba46e7887e)))) (q (q (q (w 0x14b629683088543 0x14fe1fb853f0cd9 0x75451b81cd03d5 0x1d323b9c74f0902) (w 0x18542a78a5d146e 0x145c3574775839a 0xd7e29e835e8ef3 0x18523c2c1b3158d)) (q (w 0x145c3e543ad875a 0x1e4628b88328f13 0x1e4e300846d12fd 0x29cc036c06d09d1) (w 0xe1e1e883868f3b 0x7021e8c9510f49 0x7061e88aa30316 0x18ea3e5c7330205))) (q (q (w 0x2c05b8afd0c46 0x182c29646238526 0xcb411d835e8a5b 0x16ec30186110c26) (w 0x1da4163876286bf 0x7a301c76d0eca 0x65c2da47cf8a62 0x18ac181840904b2)) (q (w 0x10263048a371542 0x32457485bf138d 0x32415989c68fbb 0x10c402387a28fbf) (w 0x17cc283850b0a2a 0x11e16f876f0566 0x1f7416981d70be5 0xa4c54f8a2f0fbe))))) (q (q (q (q (w 0xace064837a83af 0x115c040847f0089 0x116114822b0026 0x1aaa115c2f30571) (w 0x17c09d437b88ba 0x18ac24f88a48277 0x29b441d44318c5a 0x16b419546ab87b6)) (q (w 0x22ca3b7c49b0b46 0x115a3eec45708fe 0x11fc31784bd0ad6 0xfc3b747e987da) (w 0x126c31787e90ace 0x1fde13385828edf 0x1fda3feca350af9 0xbca3fbc49f0c3e))) (q (q (w 0x112c4c947858f0a 0x251c21884571003 0x8f2406c62b0ad6 0x2066057865301b6) (w 0x5160a281491561 0x13f427c839706dd 0x131c00c88128293 0xb0c06b81490b22)) (q (w 0x2bc00389c901f2 0x199433b86d9050a 0x191434f86530cfe 0x82a00cc717107e) (w 0x51206bc99d1572 0x197c53841458296 0x1aaa01bc423006e 0x8c00a414987ba)))) (q (q (q (w 0xab42a88aa11152 0xfc438c819904ee 0x9dc3a2402380be 0x18243f6414b87e2) (w 0x11b413242ad8bfa 0xcb430886790a7a 0x251c43287b90b76 0x158c07f42c3855a)) (q (w 0x18b4315832d0942 0xdbe2ee886d0b76 0x158c2e780750919 0x1e6c24643dd8942) (w 0x19e419684a10ac6 0x1ea42dd862d0c56 0xdba246c5dd0fb2 0x18e43dd436f8c72))) (q (q (w 0x12344a7836f86de 0xb0c15683130816 0x14f4132448d8626 0x19e41968611142a) (w 0x1ee43f285bb0526 0xf72263c2ad10ca 0x18b43158613065a 0x123426343dd8b76)) (q (w 0x13c10b448d8626 0x1c7c40b85f30a36 0x1ab4519877f01d2 0x1e2c26f833b0daa) (w 0x28bc2ef82c1152a 0xf7418989870532 0x177c15683130816 0x9043df404f8532)))))) (q (q (q (q (q (w 0xdbc02787c1123a 0x1f22027c313055a 0x18ac2508563065a 0x1fb43d585bb0c5a) (w 0xc4c263804f055a 0xc4c161848d0bbe 0x85e0c4812a809f 0x2194189894710d9)) (q (w 0x1b8412088768587 0x2a543c5433b8522 0xcee3ec83130676 0x13c18a82c30c72) (w 0x13b443942c38f82 0xf763b7876a86df 0x12363b5847f10d9 0x18219dc3150675))) (q (q (w 0x2a44189833b07ba 0x219416186070c0a 0x91a161c04f0f82 0x251c3e9891d0c72) (w 0x1b2a123c98710fa 0x11542b1833b8022 0xf764ea86790c56 0x220c14885bb0bba)) (q (w 0xa444c38a2f10fa 0x91e1898315048e 0x24743df86390481 0x261c43e89470f76) (w 0xb0c02782470626 0x91e2dd83dc8483 0xf762a6847d123d 0x177c43e82470ec5)))) (q (q (q (w 0x1f441488987145e 0xc4c16182410f72 0x28e2027c04f062a 0x1dac20482418566) (w 0xab421183130816 0xb0e18a87ed0526 0x2aa4009848f0fd1 0xaf4054818b1562)) (q (w 0x131e1498a370e46 0x63c28d818b0455 0x131c1ab89348457 0x104418186c90456) (w 0xfdc189835101e6 0xa4c15680db0b96 0xb0c2ed83150fda 0x21b2161c76b0fb2))) (q (q (w 0xb0e16184c795fe 0x18ac2b389b910ed 0xab418984f98b96 0x21cc2cc87d9062a) (w 0x2002161c2c30b7e 0x2b7c2b18a9108fe 0x102c218817d0c56 0x131c2ef87230846)) (q (w 0x1dac161831301e6 0x1e2c28c88728587 0x15f440b84fd8b1e 0x127c2f7850b065e) (w 0x1c8c1f687e90c3e 0x18143038a910b96 0x1dac1618313098e 0xb5450684de8587))))) (q (q (q (q (w 0x13c16187c0898f 0x173e2dd816a8587 0x2a2430885290f35 0xf0419d461f8b76) (w 0x117419685310677 0x16ec149890b0606 0x158c1ee8a648a63 0x191618a875287bb)) (q (w 0x197e19688090c21 0x25f234fc47d13ad 0x247c25989b30a16 0xf743178a650a7a) (w 0x173c1af86448d57 0x261c2e78751130e 0x21f430f875086bf 0x2bfc3f3461f930e))) (q (q (w 0x18ac298861f062a 0x261c43e83130c5a 0x187e57f87d28a63 0x1d425282590c5d) (w 0x242c18183850232 0x2a2423a85bb0c22 0x1d429e868280eb 0x16ec54486110a9e)) (q (w 0xdc62dd837080eb 0x261c43e840b0ea6 0x16a430f831500ea 0x108c189835f0a62) (w 0xcea03ac98710fa 0x21f4123435f8a52 0xc4c4c38a2f0bbe 0x184203ac0750522)))) (q (q (q (w 0x184c22a832d06be 0x1d444142478c56 0x8ec2d0877280eb 0x2bfc3dd435f8e9e) (w 0xc543d5831306be 0x115602782c300ea 0x14c62a68489123d 0x102c24087011019)) (q (w 0x3cc3a7887d0bbe 0x11543d489870626 0x115602782c300ea 0x172c22a893f0f75) (w 0x13e02782c300ea 0x1f6203ac2930481 0x1e442f94241929e 0x14640e088728587))) (q (q (w 0x114428341c18a16 0x1d40a9830105b6 0xa442ef8303060a 0xc140a984c680eb) (w 0xd4c49a44518fb2 0xf5e25083d688ab 0x2042123c5df048d 0x2192137c3ef04de)) (q (w 0x8f21f7c313128e 0x2bc354865306ae 0xd4e1a985ec847b 0x17b211ec007047a) (w 0x1c1f784c780c2 0x1f64027823d01b6 0x141e4a3806087df 0x20322d4c6a9009d)))))))) (q (q (q (q (q (q (q (w 0x2b7c2b18a9108fe 0x3cc2d480610c56 0x177c39183130816 0x21ca1f7c76b07de) (w 0x21dc2c3850d0a92 0xb6c17a81e1040a 0x17bc06a850b05aa 0x18433283ed01f2)) (q (w 0x1aa43ec867f06ae 0xab454883150cda 0x16bc2d186070c0a 0xc4c1a880f307de) (w 0x13c0578007054a 0x204041801887df 0x128c2ae856b10d6 0x1774316862b123a))) (q (q (w 0xfbc43e89470e32 0xc7c18e8313130e 0x1c3e98353009e 0xfbc43e8947009e) (w 0x161a00cc313130e 0xb6c17a8207040a 0x1434434431d85aa 0x119418fc5ef1396)) (q (w 0x7de003866103ee 0x35418e85a10659 0x15341f881f701f2 0x12842b1886b01fe) (w 0x18b4315891d0d6a 0x2bc152835101e6 0x251c38c85dd009e 0xc4c4c383ef10fa)))) (q (q (q (w 0x28dc01180fe83ef 0x1a043248a250532 0xc2c3b2879f0fce 0x1c6400c81f70622) (w 0xfbc43e8947009e 0x1aa200cc313130e 0x6402780238c72 0x218c4cd882a8033)) (q (w 0x641f78313123a 0x7de1ab85a88033 0x81c17a40198032 0x1f52103c2d505b6) (w 0x2b7c1ee85b71372 0x1c4c3887d0c56 0xc4c48e87d7009e 0x143435743dd87de))) (q (q (w 0x1aac3c987d50b53 0x1f5c1ee85990d3e 0x13c18987d3123a 0x1f3c40a43dd87de) (w 0x2644218461f8a9e 0x19141e580fe8c8b 0x18ac2b1861f063a 0x8142ef8299040e)) (q (w 0xf2e1bf82f50cc6 0x28bc1e5845d0609 0xf2e2ef862d0532 0x2400885a90dd9) (w 0x8144c8854d14b6 0x81c21882f503b2 0xa9451782d505b6 0xc6a102c91d0bbe))))) (q (q (q (q (w 0x29b447d854d072a 0x11940e8864b0c1e 0x27244e886770cfe 0x168414d829d14aa) (w 0xfdc05780070506 0x744105882c8507 0x1f9c435866d0cee 0x18ac2b18283040a)) (q (w 0x2ac406a83cb123a 0x1c2ef862d091e 0xa9443e80af07ee 0x8160798351130e) (w 0x125c229831f10d5 0x177c316891d040a 0x816003898710fa 0x2064354863907ba))) (q (q (w 0x641f7804f0626 0x7dc027800706a6 0x158c29880fe8033 0x7de1c2809c809f) (w 0x1fbc43d823b0ed9 0x261c00c87db062a 0xcb40fb86108477 0xa4c48583710242)) (q (w 0x1f0c003899683ef 0xc543f7823b03ee 0x102c189887b10fa 0x7de4c380190fb6) (w 0x261c11dc95d0bdd 0x16dc4d588750032 0x644c3887b03ee 0x8ee11d887483ef)))) (q (q (q (w 0x6443d82838a8e 0x173c3b64315930e 0x644c3887b0637 0x21ec43e8610863f) (w 0x22ea1a9c9870032 0xb43c643718a8e 0xa44433835306e2 0xc4c43d887d03ee)) (q (w 0x6418f886f0c72 0x222c307402d930e 0x261c00c887b10fa 0xc56003831483ef) (w 0x261c01687c303ee 0xb43e180230032 0x21ea016c019130e 0x1db44c3801903aa))) (q (q (w 0x261c4378019130e 0x8c18a81f78032 0x261c43d85bb0f86 0x101a016c02d0032) (w 0x2a24196861108ea 0x2dc57582b6862b 0xc7e148805705be 0x2bfc437846d080d)) (q (w 0xb43088613065a 0x261c00c887b10fa 0xb406d823c86a7 0x261c43d85bb0f86) (w 0x156400f423d8032 0xe140a9809d05b6 0x7e51b83050606 0x136c39982370f4d)))))) (q (q (q (q (q (w 0x267c1e185ef002e 0x19d41ab83550842 0x19f435486650c96 0x1fbc18b866d0cfe) (w 0xc4c079876d003e 0x16642d0887d109e 0xcc0a285b710ea 0x2bc01683f70846)) (q (w 0x8f4011886f0fb6 0xd4c29c85bb0f86 0x7dc4c3801910f6 0xd4c2dd87c30046) (w 0x11544c3801910f6 0x141c4324017805a 0x7e3ec894f0033 0x1f74016c5630869))) (q (q (w 0x27622b88b308de 0xcec0a2c47f1515 0x18a20fbc6290ac6 0x1f342ee849b013a) (w 0x184391876b10ca 0x1f641a08343129e 0x7e15687ed003e 0x214211bc40315ed)) (q (w 0x17744a38adf0ede 0x51411b8a90847b 0x158c1a4845702aa 0x1774391862904be) (w 0x224211bc23d0936 0x2a440a283ed0fc2 0x8dc30386050c42 0x253c030849b047a)))) (q (q (q (w 0x1dac3ec88650b9a 0x7c17b83510e46 0xab622584ba803f 0x4b411488010101) (w 0x8ac15e818b0262 0xc141818aa10232 0x466149876b0e46 0x142c44784fd0af9)) (q (w 0xfcc24b86270bde 0x8a422584be8453 0xd043e6845707e6 0x1c8c20589410232) (w 0x46621186410ed6 0xc1c43b85d71065 0x13cc4ec88768457 0xc5e285838b0986))) (q (q (w 0x11bc43b85db03ed 0x19443981430a1a 0xbcc0d981b90376 0xd4e0a282bd0572) (w 0xac014850d06dd 0x276438f81a710ee 0xd4c2d88295052e 0x20ca015c8990a16)) (q (w 0x57c07e81a7872e 0x17ec1ad80a90056 0xc5c28885f50bf2 0x17bc1c5850b0456) (w 0x1acc33286c10852 0x199c24786850d12 0x4643f6828b0e6a 0x36c4a780610c72))))) (q (q (q (q (w 0x207c3b587d90c82 0x7c21183f71096 0x5c4c3835101e6 0xae30281f6803f) (w 0x4661f685510fed 0x17e23f805f1499 0x8ae57a82df0df9 0x8aa02fc3b300bd)) (q (w 0x6cc26e422b8522 0x2a844e343178522 0x294c28d82b686a7 0x2a421aac4df0f16) (w 0x1f74459846f0056 0x8f41a2863108ae 0xae39185df0936 0xae01580611529))) (q (q (w 0x7de0fb846f1165 0x21942e58a930bdd 0xb041aa82910056 0x7e00f876b0522) (w 0x18ec208834108ad 0x66415986f9016e 0x7da015c2930e2a 0x18b42b587cd08ae)) (q (w 0x7de30482930c52 0x8f608e85e70c45 0x251c4c483430059 0x126c211860909a6) (w 0xd5e34b835c805b 0x17b44a780070f51 0xdbe2b1833a86bb 0xe241b8c71310ed)))) (q (q (q (w 0xe56549878a8717 0x67c0e985ef0716 0x98433b88651156 0x1c00b87d90ca6) (w 0x1d84439419f8f82 0x177c4cd851710ee 0x17bc1ca85ef1066 0x1f040cf80070717)) (q (w 0x5940308356833f 0x1f04057819f10da 0x220a00fc017003e 0x67e4c3801f0b9e) (w 0x296a0a7c14f0691 0x253c32f43958a7a 0xcb430883e10c72 0xe5e23a898710fa))) (q (q (w 0x7c4c3887d1512 0x11d429e833a8787 0x21f45448611065a 0xa442ef801f130e) (w 0x67e441819f0786 0x15ac2b884570979 0x176c4dc87be8787 0x125c1e184250b8a)) (q (w 0x2a1c298853d14b2 0x1d3c240891f0e02 0x1b9a1eec19f003e 0x1ea21f7c4030942) (w 0x67c1ee87bb07ce 0x29640f08ac8880f 0x159c0448671058a 0x17243dc850b0f7e))))))) (q (q (q (q (q (q (w 0x18e449f8aff0be6 0x14c4208c5df0f76 0x1d3c4c3801f10fa 0x67e203819f07ba) (w 0xd5e057801706ad 0xf7614282870f89 0x15ac316811b0691 0x19c420184a108c6)) (q (w 0x247c298853d1092 0x1f4a201c5dd081e 0x24fc2f680ef04c2 0x21f400b83510806) (w 0xe5c00382a5130e 0x261c00f888302d6 0x98442f40ef833e 0x3445083c0872f))) (q (q (w 0x14c41e1800b0006 0x1094240891f0a52 0xf0e2ef84230936 0x240088a1f0d99) (w 0x14f41ca84038026 0x15c422584b8880f 0x14c42038497084a 0x247c2ef840b01e6)) (q (w 0x17ec1ad44078902 0xf0c203435b8bf2 0x7c077819f000e 0xfe420689d08787) (w 0x86c32d866b0d8a 0xa1c1ad82fb05fa 0xf0e1e1888287f3 0x1f9c0b2863906ad)))) (q (q (q (w 0x3fc08983d686af 0xd6c298853d05fa 0x1c00b893f107e 0x247c4c3887d015e) (w 0xdb433b868d050e 0xd5c336867f0c96 0xf0c0cf801f081e 0x21a2089c0f30816)) (q (w 0x272c1fb88fb0dc6 0x24fc2f7835b10be 0x192c1b681130292 0xa1c33b867f03a2) (w 0x3cc20783570cda 0x1c4c3801f0816 0x44e1e1819f015e 0x1ad4027849312f9))) (q (q (w 0x1c6407f83e10a16 0x11d4244893f0bde 0x18ac1a384a487af 0x24fc07f804f0dee) (w 0x44c244847507ae 0x1c4c3801f10fa 0xf0c07785df033e 0x15342aa401f9106)) (q (w 0x177c3188430809f 0x1f4c1cb87ba81df 0x20404e88828227 0x10fc01f8159033f) (w 0x15ac24d84230726 0x253a1cbc989128e 0xf5e3e983c380c2 0xe5a203c3e70fb1))))) (q (q (q (q (w 0x167c2cd8599058e 0x16ec20383d7003e 0x11bc3484397803e 0x115c35a81451166) (w 0x15ac24d87670e3a 0x191c25e41459312 0xfcc3b5817d0fba 0x262407786f70ad6)) (q (w 0xb0a1ebc7230936 0x166c2cc83d700c2 0x16ec2df8873072e 0x166419542c3803e) (w 0x1204459432b8b3e 0x1f043a78457072f 0x1f642db87d487af 0xdc42db8144880f))) (q (q (w 0xb1c2cc86f7080e 0x67a0a2c49b0b36 0x57c1cb419f8ad6 0x19fc33280f90c06) (w 0xcfc2d487eb0cda 0x51426b85c3033e 0x2041eb80af0d62 0x15ac0ac80d5007e)) (q (w 0xb1c4c4862d0656 0x261c20584a90936 0x7c2cd8599002e 0x1ff207cc2c30846) (w 0x15341f887bf0ace 0x1ea420885c90d6a 0x1f0431c83e70bda 0x7c2cd87010f76)))) (q (q (q (w 0x2b820a2c0f90586 0x20b20acc0810f9a 0x21a40cfc5ef0a2e 0x1c49f886d0b6e) (w 0x3e600f80f9028a 0x51643082610fa9 0xb0e3dc85bb10c9 0x41cc81f30095)) (q (w 0x23ec48d85ef0036 0x1a2c35980fb048a 0x58c147828d0c9a 0x2ac439a86c30d7a) (w 0x36c1fb8017084e 0xc943e04001806e 0xa2c3f6401b837e 0x123c114873502b2))) (q (q (w 0x21dc2b38a6f0c52 0x1c8c3ec84f91372 0x1cd2025ca13002e 0xd7c24787ab0516) (w 0xb1207dc0170c5a 0x1f340acc50b111e 0x1cd414587ab0bde 0x1efc2b38425091e)) (q (w 0x1c043d480fb1372 0x166400b804b0b76 0x135c1618a130b36 0x3e400f804b8036) (w 0x58e2dd84c681f7 0x284c49f80170226 0x6fe28b882a8227 0x16dc0a281f38bde)))))) (q (q (q (q (q (w 0x3ec509801710ca 0x51600f80f90226 0x98420387890bdd 0x44c00b80fb028a) (w 0x3ee07c8a13003e 0x44e07c82c3003d 0x26e20a2c01b003d 0x9160a281130b96)) (q (w 0x98643b85bb0f7d 0x16ec391822901dd 0x159c314862b0b96 0x17ba114c5990b36) (w 0x8a438080ef02b2 0x166c2b384d70b96 0x3ec00f824504c2 0x1eea0a2c1450226))) (q (q (w 0x24fc00f814502c6 0x2182089c1130b96 0x7c43285b703e6 0x516089800701f2) (w 0x44c003838b01f5 0x299c23e813a82b3 0xc74348876702a6 0x8141ca856302be)) (q (w 0xd440798adf0c56 0xa9407c85990b42 0x5140898007127e 0x1c7407783f300e2) (w 0x7c2cd80fb0b6e 0x16dc4cd882e8277 0x163a0acc01f02b2 0xfcc314857d092e)))) (q (q (q (w 0x21dc077851f0ace 0x166c2cc87230b86 0xe54442857c82bf 0x159c1f98629092e) (w 0x4ec38e88710c62 0x102c0ac815f0b6e 0x3ec00f859b0b32 0x4ee0898007054a)) (q (w 0x4ec43485b710d9 0x44c003893f003e 0x56608985a90277 0x25843f580d50795) (w 0x1a340e8864b07f2 0x69435d86770cfe 0x5843b487330f46 0x123c041881b108e))) (q (q (w 0x18b4218891d040a 0x261c1a880f3145e 0x166c2cc85a1002e 0x51401b893f01f6) (w 0x135c2e18007015e 0x44c152840b0276 0x1b32041c159003e 0x2c001800d0a7e)) (q (w 0x57e2cd80ef0e0a 0x1d4c240817d1001 0x135c2e180f901e6 0xcfc0af82a50816) (w 0x4ec0418347068a 0x7c07d8113028a 0x136c1ad82528107 0xdb447d85ef09b2))))) (q (q (q (q (w 0x19fc0e8864b0292 0x3cc041866d0cee 0x24fc05780f90816 0x5141fb8113000e) (w 0x14fc41640838276 0x21ac48e833f06ae 0x135c2e1808302b2 0x3ec00f840b0276)) (q (w 0x44c003893f054a 0x23143c6401f828a 0x3e618d886e8107 0x7c43d89ab127e) (w 0xc7c3b640fb930e 0x3ee4c3801f01f6 0x20a07cc63901f1 0x3e44c3801f01f6))) (q (q (w 0x20e4c3801f10f6 0x120443e82830c1d 0x1c49f886f10f6 0x7c4c380830f86) (w 0x20e00f89870eda 0x3e600f898710f5 0x1f0c00385b70475 0x7c04180f90b76)) (q (w 0xd0c078401f930e 0x20e08e8aa1014e 0xd0424d87dd0059 0x128c319402d8f9a) (w 0x3e606d85a481e3 0x3ee24d872303ed 0x1c8c22b89930f99 0x12e2089c4090682)))) (q (q (q (w 0x123c10886290aea 0x1f7c000803d0082 0x9c40428a130152 0x165401589a9047a) (w 0x8d40cc83170366 0x3ec149840b0226 0x21618085b48057 0x205a089c52b0a5a)) (q (w 0x12cc08985830e46 0xcec37b8563093e 0xaa089c47f08de 0x3cc07d81130896) (w 0xab2015c2930816 0x3ee2ee880f025a 0x3ec1a084570559 0x424780fb8bba))) (q (q (w 0x171420580f30152 0x44e2ee88650e46 0x50409e808d0f99 0xaf428d811d1542) (w 0x1f6414987230226 0x34400941138bbe 0x146a068c1310316 0x11bc06882bd0106)) (q (w 0x17742ef811308fe 0xa4c079802b0b4e 0x251c19f802c8057 0x65c57c40838e46) (w 0xc22068c303146e 0xadc0c78191010a 0x20c068833f05e6 0x3cc06480b7138e))))))))) (q (q (q (q (q (q (q (q (w 0x1c8c149840b06a2 0x18cc24d80748107 0x1a0451b804504b2 0xae4179833f102a) (w 0x20c391829306a2 0x3ea022c40b01e6 0x123c0c783090262 0xadc05480010316)) (q (w 0x219417987d90572 0x1142e285dd0bbe 0x102c1a880f30e46 0x8f438f40018526) (w 0xac00081990566 0xb7c12040018526 0xae030818b11fe 0x1160a0808d0279))) (q (q (w 0x1f3402282f9045d 0x47455083090682 0xac15e81a90a36 0xae39182930816) (w 0x11c11c826306a9 0xbcc160819301aa 0x3440c78197056e 0x102c1a880f30606)) (q (w 0x62c0548293002e 0xf0c3ec4045816e 0x184022833f008f 0x116015886d02ca) (w 0x25c11783850b01 0x9640c480730132 0x8bc1e4843680eb 0x50c17c848b142e)))) (q (q (q (w 0xa42f9850b00ea 0x28dc0c789c704b2 0xcfc40a86811542 0x11453b82b905e6) (w 0x102c1a880f30056 0x19ec39180610526 0x253c234402b80c2 0x1840f781b30b2a)) (q (w 0x253c3814045846a 0x271c01f80410cc6 0xacc0cc8061016e 0xd4a03ac02b0526) (w 0xae4179833f145e 0xd44079804500ea 0xac1598199130e 0x4030867b0526))) (q (q (w 0xb428340018f82 0x1f644a780010096 0x1664316402b8e46 0xb0c2e58450808b) (w 0xcfc022849b10e6 0x1684079802b0582 0xae00085bf0b32 0x75c0fc4045808e)) (q (w 0x261c16f851b0d5a 0x11e19f8aa10582 0x18402389330f15 0xac02285990b7e) (w 0x125c32b40018002 0x600087c08057 0x17b41ac80f90031 0x660578007002e))))) (q (q (q (q (w 0x116000801f0fb2 0x223c07c86270139 0x17b42f783590a16 0x1141a083430f9a) (w 0x2bc00380170fb2 0x11600f80010e46 0x115c004805d04dd 0x28943248a371472)) (q (w 0x11414c833f043e 0x439183510ba2 0x400384c7003e 0x400c801e808b) (w 0xb407c88648033 0x1f6400c86a906b2 0x7c39180af002e 0x141c54a40198002))) (q (q (w 0xcfc1bf830502a6 0xbd43c580190532 0xa941a880f3008a 0x400384c70002) (w 0x10a40d385ee8003 0x1a2433286c101fa 0x8dc43280db0cce 0x173400b824106b2)) (q (w 0xd443f687d90516 0x1f641e18001003e 0xf4c51a8092802f 0x7e40c581d90eba) (w 0x3cc0d982df15ca 0x6639182910bbe 0x643c581c10be5 0x7c04d801707a2)))) (q (q (q (w 0x125c45c40198002 0xfcc02f8a111522 0x3bc038817d04ee 0x5c391801900c2) (w 0x7c000809b07a2 0x3cc3c240019106 0x5e3b581ad06a2 0x50409c847f0311)) (q (w 0x95c11982db0146 0x2c5c158807300f6 0x18c45488b50486 0x18408c87e88033) (w 0x641338347152a 0x18242d183510aa2 0x181c3028a910e46 0x16bc1608355035a))) (q (q (w 0x2a443b580170b36 0x181c302809b07a2 0x42d7859b0c12 0x19e2000c01f01e6) (w 0x261c43e894f164a 0x7ea00bc0010b76 0x16ec0b580170c72 0x5e4c3800110fa)) (q (w 0x14f400cc31114b1 0x14c423a86110212 0x64084402d8cf2 0x75401581cd0a9a) (w 0x5c1ae40198902 0x1e7c18887ba8057 0x66016859f0032 0x14da022c87d0059)))))) (q (q (q (q (q (w 0x11d407f82270ac6 0x1ccc2a78a5f0912 0x18e400c80450b3a 0x21f400f80170056) (w 0x6200bc9870002 0xc443d040458a9e 0x1140ea40478036 0x5e00b8882808b)) (q (w 0x12e3a683110e9d 0x16ec14c833f048d 0x44c3887d002e 0x116254804480bb) (w 0x16dc02388ef0f7d 0xc4400c802d123a 0x158c36d402d846a 0x28dc3ba862b0912))) (q (q (w 0x273c0cd83fa808f 0x297c232848914b2 0xb40848047144a 0x443e8a2f0bbe) (w 0xcfc51b805d130e 0xb600f80170532 0x6452f85630491 0x11401686390c56)) (q (w 0x177c4c3800110fa 0xa6419f8a3700ba 0x52a00cc01f002e 0x20440380a3040e) (w 0x18b422e815706f6 0xa6419f83050bbe 0x3cc00c804b043e 0x7c19f8a2f06a2)))) (q (q (q (w 0x443e80170532 0x1a0a00bc05d130e 0x11d429e8109061a 0x5c43e86790c22) (w 0x261c000801f0b76 0x1f9c18587ba8033 0x1f2c015802d8c72 0x6400b8001003e)) (q (w 0x11600b84d48057 0x5741338b350be5 0x29642b186f70c56 0x153c52f848908ea) (w 0x21f4022830b0e02 0x40c01585df130e 0x7c00080170032 0x400f87cb005a))) (q (q (w 0x23f200cc019002e 0x261c000887d0b76 0x7c00b80190ba6 0xd4400b8019036a) (w 0x173c43d4001803e 0x265c00bc001130e 0x6600089871356 0xc7c3c680171191)) (q (w 0x443d85bb0032 0x44c3876d130e 0x21ec399886e802f 0x24fc18887a70eda) (w 0x400f87c3000e 0x2a92000c017130e 0x6ac10740178882 0x7e0f083e88033))))) (q (q (q (q (w 0x291a015c6950ead 0xa7451d402d8882 0xfcc34c8388808b 0xb425c814d0726) (w 0x10ec00b86f7024e 0x126c1fe88f90bba 0xb74169402d8882 0x181c23140478522)) (q (w 0x17630286a48097 0x17e319848506dd 0x4ac04b80990b01 0x14ac2978533102a) (w 0x181402e85b50a4e 0x11cc2ef80090052 0x15c14888c3090a 0x298202ec5c1019a))) (q (q (w 0x1c402e4061869a 0x85a02ec3fd000a 0x205402e863101e2 0xff42da852f0a66) (w 0x7b423d85df013e 0xc00280cd0b82 0x181414888c30052 0x17624284730012)) (q (w 0x18a202fc47300bd 0x1294242833b0ac6 0x17042ef847308f6 0x181433940638522) (w 0xb6c01482d880eb 0x55c0ad813911d6 0x1dc1a3805f02a2 0x177c2e0807500c6)))) (q (q (q (w 0xa614888c3019a 0xcec410805d0e3d 0x184239848700ea 0x1214461802907fa) (w 0x1762e082910bbe 0x4cc29585330345 0x208447585b50396 0x156c00880e90c0a)) (q (w 0x18402e80050016 0x230c02b802907fa 0x177c14880cd0b82 0x1ba2014c48508e6) (w 0x2c2202ec6ed0a1a 0x119c2da405f8ace 0x19e2030c41f0c2e 0x172014c0290b82))) (q (q (w 0x148c4b7406393b2 0x150c00840758bbe 0x1c4fd40838aae 0x2363bc87f2810b) (w 0x1eb404dc0071419 0x28e04687fe813b 0x1092042c0850eed 0x182c3a440b7892e)) (q (w 0x1d5429e842a81a3 0x36e216839081ab 0x3be00385cb0f71 0xa22078c4c91341) (w 0x152400440ab8156 0x2cc50340f98a76 0x104c23a87688167 0x21dc1528261065a))))))) (q (q (q (q (q (q (w 0x98443b86110a7a 0x12243b440fb854a 0x3ec30085ff0826 0x153420940fb90ee) (w 0x2a2430a86010bfe 0x104a07dc0fb10ee 0x16a07ec6010bfe 0x16e0fc82b70b62)) (q (w 0xbfa081c6c7089d 0x110c20d4113850e 0x3f4308411987fa 0x21dc2a385b7160a) (w 0x6207ec8710ed2 0x1440de401983b2 0x1efc3bc8830824f 0x22f207dc0fd01f6))) (q (q (w 0x9fc32140fd8a2e 0x280a095c36506d6 0x18d42f9412d800e 0x151c369879c8263) (w 0x261c38641338b6e 0x3400580030273 0xc00586ea8277 0x4ec3924141801a)) (q (w 0x4ee01f80410cc6 0xb8c37e85151125 0x4ec2f180fb112a 0x1bc03c87050e06) (w 0xca409c413b80ee 0xc005813b0273 0x1c143318725001a 0x10403b806f00f2)))) (q (q (q (w 0xb6a09dc703007e 0x2c00182990272 0x1043318725001a 0x1bc382813b007e) (w 0x4e6381807900ee 0xc0e482dd15e9 0x1aa4380413b8e06 0x1c2a0a4c13b028b)) (q (w 0x25fc0a5c71d143e 0x2a3c1e0415388f2 0x11e40a986010bfe 0x4ec38080070e46) (w 0x1c3431b8a9682a7 0xc005847902a6 0x54e39185b9001a 0x18d437285970dd5))) (q (q (w 0xc0058153002a 0x1baa0a9c723001a 0x1c744bf81578902 0x34001800b0b26) (w 0xc37f87010e16 0x52a0acc00d0016 0xb8c13d82150a4a 0x10401e81590dfa)) (q (w 0x18dc383813b0b8e 0xf6381872302a6 0xb5c06985a10431 0xf437a82e5030a) (w 0xfc31b87070276 0x54c39187030082 0x168402783c0807b 0xcd42b18a2f15be))))) (q (q (q (q (w 0xc00586e51226 0x158c1e040d3801a 0x12f20accadf0c56 0x183c092857102f2) (w 0x11b424b80b70096 0x2c2d98b210782 0x3ea025c04f02b2 0x159c38e853909de)) (q (w 0x11b405b87930c1e 0x14f40ab860e816f 0xd8437e80b70782 0xbdc037804f0096) (w 0x437a86e50272 0x1c8c01e80d30e1a 0xc0a986ff0e06 0x12e380800d0016))) (q (q (w 0xd8438e809b0df9 0x1c0402585a10b6e 0x437a86e500de 0x1c8c01e80d30e1a) (w 0xc0a986ff0e06 0x1bd4555800d0016 0xf4069870d0002 0x1c8c3818041007e)) (q (w 0x2c00181530dfe 0x11f4547403d801a 0xf430085ff0782 0x18d443e403d8e46) (w 0x2c01e80150e46 0x52025c00d0006 0x2c001803d0c6a 0x27cc07d404f801a)))) (q (q (q (w 0x225417186fd0c9e 0x1c02786e5066a 0x2c381813b0e02 0x12e025800d0006) (w 0x5402586390e19 0x34001800b007a 0xbd401486ea807b 0x2c37287230e06)) (q (w 0x1c52014c00d0006 0x1c0c02188db15fe 0x2c38681ef0052 0x512014c00d0006) (w 0xf438180290456 0x1bd455581448053 0xa4025c6ff0002 0xf43818041007e))) (q (q (w 0x34001800b0e1a 0x172c01e85ec8053 0x1b9402180170e2a 0x1c6400680030016) (w 0x10401f804b0052 0x2c386803d0e06 0x51200bc00d0006 0x5c16b80298522)) (q (w 0xf43818041007e 0xd2c01482da802f 0x10401f80170c36 0xbdc381807900ee) (w 0xf40a4803d0272 0x11d429e83c0802f 0x16643088613065a 0x1c8c0a080170b46)))))) (q (q (q (q (q (w 0x1baa014c94f002f 0x9ec1b3403d8d3a 0x1062ee83ee807f 0x52a021c5151179) (w 0x185400b85cd0a8e 0x22f400b404b8e46 0x12c2408722802f 0x209c02f805c8097)) (q (w 0x1c8c31a86e50a16 0xc005804b002a 0x5600b8029001a 0x1baa00bc5bb0c21) (w 0xc005800d002a 0x2e28f80fa8007 0x3ea006c4f10725 0x133c07d40158992))) (q (q (w 0x12e2b380fa8053 0x3ea027c4ff01f5 0x140407d405d8a0a 0x1be28180fa80bf) (w 0x3ea03bc50901f5 0x13c429340798bc6 0x2de29080fa8137 0x3ea069c52301f5)) (q (w 0x176c07d41258bc2 0x4ee0f080fa8273 0x3ea0a0c4d101f5 0x15b407d41458ac2) (w 0x52e2b780fa8293 0x3ea0a9c56901f5 0x76c07d415783ca 0x56e0ef80fa82b3)))) (q (q (q (w 0x3ea0afc1e301f5 0x13c4463416193b2 0x5964ee80fa82c7 0x3ea0b5ca9901f5) (w 0x29bc07d418993ce 0x64e48e80fa8323 0x3ea0cbc9b101f5 0xc1c07d41999592)) (q (w 0x69627580fa8347 0x3ea0d3c9e501f5 0x14d407d41ad8abe 0x6d610980fa8367) (w 0x3ea0dec2b501f5 0x25407d41c184f2 0x75646c80fa812b 0x3ea0ebc92501f5))) (q (q (w 0x13c443c41db8f2a 0x78621e80fa83bf 0x3ea044c08901f5 0x13c43f141e391ae) (w 0x7ce12e80fa83cb 0x3ea02ac05501f5 0x138407d41f794fe 0x81636b80fa83f7)) (q (w 0x3ea103cb0101f5 0x25e407d420f8e7a 0x7e00f80fa8423 0x3ea03ac07501f5) (w 0xcdc31740f181e2 0x4ec02e40fb8ad6 0x18a02ec0d300f2 0x1b94190850b1302))))) (q (q (q (q (w 0x1aa431b86390bde 0xdd438680010dfe 0x1c240038379077a 0xef41c740638006) (w 0xaac00180010dfe 0xc00086ff0b72 0x401e80628427 0xf638f821306a2)) (q (w 0x1c3c0e485df138d 0x173438485bb0006 0x1f1a031c5fd000e 0x93c0f4405980b2) (w 0x20600180808393 0x25a2109c0030c85 0xc37842178006 0x87e00182668433))) (q (q (w 0x1ed2113c0030f31 0xc3e642298006 0x8be00186308457 0xec2119c0030fe1) (w 0xc1bb42378006 0x8ee00183ba8473 0xdca11ec00306f1 0xc40e42418006)) (q (w 0x91600183328487 0x2ab2123c003102d 0xc55342498006 0x95e001884484a7) (w 0x213212ec00313e1 0xc04a42618006 0x38e00180e2812b 0x83a0c0c0030301)))) (q (q (q (w 0xc018420f8006 0xe001812a8063 0x4ae1fe81250b69 0x53404bc0970101) (w 0x2a0a6c365049e 0x67a131c82713da 0x9fc119419f800e 0x99e172836506d6)) (q (w 0x21b4131819f10d1 0xd8c1988180833f 0x84c182418184ce 0x226025808884c7) (w 0x8ac128822f0691 0x18a42bf84af02ba 0x143409c826f8c56 0x15fa13bc5ef0a16))) (q (q (w 0x34c13d853d028a 0xa0e069806e84f3 0x222144c04b0c51 0x18041f040898bfa) (w 0x16ec54786130c2a 0xa36436819f0f76 0x862147c00b104d 0x2aea0c0c18102de)) (q (w 0x122423a80ff07c2 0x1eec2dd828d0eca 0x20207fc86d033e 0x144c357419f95c6) (w 0x7e1c8801e851b 0x1f2149c24f110d 0x2664412407d853a 0x441b42ab800e)))))))) (q (q (q (q (q (q (q (w 0x210c044884a855b 0x12a415586af0a2e 0x226003896d109e 0x1e4c13c86950265) (w 0x212c421827b0a8a 0x17bc4c385170fea 0x3fc155800701a6 0x4ce096877d0112)) (q (w 0x12c0d182230c5d 0xb415687388347 0x644040402d812a 0x58403785ab02b6) (w 0x8a43fa802d0722 0x213c025888f0346 0x1df415580d30266 0xb604480ff025a))) (q (q (w 0x4c00880090d25 0x2560bf80fe8113 0x3fa099c47901fd 0x12c407f417f888e) (w 0x88e24080fe8347 0x3fa0bec17d01fd 0x11ec07f417982f2 0xac623e80fe855b)) (q (w 0x3fa159c47701fd 0x126c07f42b587da 0xb0624b80fe856f 0x3fa161c49901fd) (w 0x127407f42c5893e 0xb4e25980fe858f 0x3fa16bc3f301fd 0x12d407f42d9896e)))) (q (q (q (w 0xbce22280fe85b7 0x3fa17ac44101fd 0x11ac07f4185830a 0xbe623680fe85ef) (w 0x3fa17fc46f01fd 0x5cc07f4301892a 0x5c60b880fe82e7 0x3fa0b6c16d01fd)) (q (w 0x60c07f4187830e 0xc0e26080fe8307 0x3fa182c4b901fd 0x12f407f43078976) (w 0xc2625484a681ff 0x1122185c4a907e9 0x17544cc430d8952 0x60617281808623))) (q (q (w 0x1612015c3b30055 0xb96040821902a6 0xc141818151030e 0xc5e099861282a3) (w 0x22218dc2b70c51 0xc76309832d05f2 0x180404482b1151d 0x1a4147871a863f)) (q (w 0x19c03583a3074a 0x171c50f4321874e 0x222190c321104a 0x154044c4710a7a) (w 0x17f419686110c26 0x1ecc2dd8321109e 0x274a192c825005a 0xe6c51886a30b22))))) (q (q (q (q (w 0xc94421851706fa 0x14e42328089106e 0xf6419686110c26 0xb43d985bb07b6) (w 0xc8442785fd104a 0x1434413871a805b 0x1ac03480670a16 0xb41d383a50746)) (q (w 0x22601685c90bd2 0x21f41cf80351085 0x1ecc2dd80890c6a 0xd63be802d0556) (w 0x1962044c6390111 0x19c0dc89cd0192 0xe941d1806b00d2 0x2243fa8035074e))) (q (q (w 0x32601682ab0f66 0x3243498a530cb1 0xe8c035806900ce 0xb2c2dd83a7074a) (w 0xd404487f505d2 0xd601682ab0f66 0x1ecc2dd8b210639 0xb601a802d0556)) (q (w 0xc7a033c2b10c29 0xb601a802d0bfe 0xd618380990609 0x8a2016c02d1095) (w 0x6ec1f2406985ae 0x117c23085b480d7 0x26622c845a8113 0x1852064c18104cd)))) (q (q (q (w 0x4c32a41818a8e 0xaae4c38a5684cf 0x209c285807f10f9 0x4ec4d6839080ff) (w 0x3c0e3431d83ee 0xad41814005800a 0xc7e31a86a8801f 0xc8c043802d02cd)) (q (w 0x12ac3338819157a 0xaa433b88ab0592 0xa22016c007050e 0x9fc1b340878272) (w 0xbfc4414167830e 0x14540ef85ee84ff 0xa26156888283bf 0xaa62de874109f5))) (q (q (w 0xb92066c0cd1105 0xc22164c18702e6 0x63c01842e588ba 0x182c29b81b3000a) (w 0x5143a089710a76 0xbe439d4005802a 0x1fc2db8054831f 0xbe415882aa80ab)) (q (w 0x189c12385848367 0xbfc07f4321858a 0x1cc1854323812a 0xca603f839e864b) (w 0xca2195c99b1051 0x14f42bf43298b7e 0xb5c040873b0aca 0x258c1e74331856a)))))) (q (q (q (q (q (w 0x540dd85bf016e 0xcee353885c8667 0x184c196853d031d 0x15341ce418f8c22) (w 0xd264c3885c8687 0xd2e0b981870101 0x1cea1a9c8b110ad 0x17fc300834300ce)) (q (w 0xac439d4067831e 0x114c1a1418f85f2 0x17f433c80870c22 0x239c42d83530676) (w 0xc8412383308677 0x64c04381910582 0x19a0c9c0d30bfa 0x19e473885b0676))) (q (q (w 0x216a190c2c1010d 0x15f2033c0670652 0x25a194c4e7078e 0xccc0888acf049e) (w 0x9401782eb024e 0x5405b81bb09da 0x5f404040258b7e 0x75411f86ae805f)) (q (w 0x17f40c98629056e 0x19c3db81390096 0x1c49f885b0692 0x19e19580670f6e) (w 0x25e2dc81330c1d 0x44643a888b1395 0x21ec08887791069 0xbac03541118c72)))) (q (q (q (w 0x156c040406b8b7e 0x5f606e80b104fa 0xc520c9c5bb1495 0x17aa11fc87d0b76) (w 0x1de443a41118222 0x1f0c41a8547049f 0x16dc1274315847e 0x8fc3e183150c22)) (q (w 0x17a11fc87d106a 0x54274424f802a 0x4f4013813e862b 0x77e30d81de804f) (w 0xc1a195ca1f1065 0x49412743318896 0x74c285855d09ea 0x8ac12f814e83a7))) (q (q (w 0x53e314862d045e 0x16e418b422b8b32 0xc5e2008238849f 0x5c60c181710101) (w 0x31642d80c50e3d 0x8c219dc0b10eb5 0xb442cc833d0e82 0x91c13880e115f6)) (q (w 0x6ac5208019049a 0x66173829b03b2 0x20d406489870fe5 0x64366829d06c2) (w 0x60a0ecc05300a2 0xd8419d8107127e 0xa7406e8987106a 0x76406487f30b92))))) (q (q (q (q (w 0x143441782e70a16 0xafc3ad41d98a26 0x49c123826b01c2 0x20bc00c81d90d9a) (w 0xb9c28585130a1a 0x642e485f08033 0x8c600c88ae83b3 0x219a088c5c90221)) (q (w 0x6fc06487fb0412 0x7dc00c85ea837f 0x18dc0df88610722 0x3243fd88670b8e) (w 0xefa00cc231003e 0xdfc094401f8b76 0x2b340aa845d05ca 0x394202817d014e))) (q (q (w 0x4a617382ef05e6 0x4a4386801f1005 0x1b5406181dd001a 0x32414882051556) (w 0xb9c2f280e5122e 0xb9c15f87548187 0x8520bec0c901ca 0xd1412888050342)) (q (w 0x1cc03d81dd04b6 0x14408682f302fa 0x1eb400380e505ce 0x4a2061c0c90186) (w 0x1140ee813b001a 0x30c386829d135a 0x179407289170192 0x2c43aa404585ce)))) (q (q (q (w 0x2c600c80450192 0x2c438680bd0ea9 0x39448b80c9008a 0x11600c82e70bca) (w 0x64072823103b5 0x60c16687588163 0x394173802103ea 0x6417980b10bca)) (q (w 0x14c0c1810e8043 0x5740068a28817b 0x77409d80bd0102 0xbcc01080f50cba) (w 0x2c400c80e505ce 0x840ec80448043 0xb9c32e80bd8276 0x1daa061c0190b66))) (q (q (w 0x1d3a00fc291003e 0x8431c801f0d52 0x4443e1401f808a 0x16c42858077130e) (w 0x97c32e8aab042a 0xb9c0ee834504a2 0x179402880b1008a 0x7a086c01901ca)) (q (w 0x394173810d057e 0x1aa405f401f8032 0x18e4375822f04fa 0x245c00f823b0612) (w 0x574010804505ce 0x3942f280c3087e 0x1f0a00fc0b10032 0x2f44d64021930e))))))) (q (w 0x7e00c801f05ce 0x26b41ba80d30381 0x245c00f800d0276 0xb9c00c80e50bca) (w 0x33 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,106115422945440),(2,604185772123488610947104571494),(3,974901),(4,128657491853445),(5,15638241382),(6,1630311),(7,990910679035936864),(8,128657491853459),(9,128657491853475),(10,15369789542),(11,139105000063157),(12,100616656592982),(13,16442490932),(16,139650056855604),(17,6510092341),(18,567041827809198087583638265958),(19,990879889489084549),(20,15772442726),(21,73753109117679898526916813),(22,14457078617451731602601359737585041414),(23,783714856452989024),(24,108312969625746),(25,139652339499127),(26,999920078052008032),(27,4353823461293957480455),(28,10847144907794861588519),(29,70376663851081),(30,729663412841750553),(31,106115624149152),(32,631424986016823653483358371992),(33,6912663593),(35,9076667383459068944550),(36,6653284013773255429744325292130308),(37,17114718310),(38,38690311993429270745948201),(39,9076870068534930620518),(42,139103590580326),(43,1098978926540431508),(44,12214337590),(45,73753035317183456138928292),(46,1017922379719188582),(47,9076870068534930358374),(48,42374132442590650273090883088098410644),(49,9408978977367836885111),(51,14227767361),(52,1148532816898154592),(53,1031423831812808851),(54,73753182904656193365115084),(55,1071984267951915110),(58,1148542162075721830),(59,9076870065234516426854),(60,16577388646),(62,9076626847212990832787),(63,16980599013),(64,11678236816),(65,1067479020399337619),(66,105564391079989),(67,140204511576166),(68,9076897086833690034331),(69,12101532526851584983057),(70,105559894786101),(72,609131788111892360949530804372),(73,8560118005452542083217),(74,106113677893728),(75,1139548160517644384),(76,9076897086833958805682),(77,128108406833255),(78,864790091280154665),(79,959372835784401053),(81,125357210992693),(85,1387141674135920659),(89,55617340025843423485517960),(91,128108473950310),(96,14295441557),(98,9297888680411887976532),(100,12953510041),(102,14295670933),(104,1130529414847176891),(105,15637749862),(106,1139541012685258816),(107,31133566520765790011596820),(109,14967054535),(113,534855083523274103454310801556),(118,819742003801809042),(119,14362771575),(120,9003074083387744747622),(122,7969961814379738636420),(123,1396185707433091110),(124,130307497607301),(125,140202632290479),(126,6778593335),(127,999920077515260000),(129,1002834194058028017549679247380),(132,139104127500332),(137,94905178115550792137392154),(140,9003002018100078125204),(145,120409074008211),(146,16577650790),(147,70126146975193350909665413),(149,75566866754954021261688934),(150,4899381289),(151,9334881263696175505462),(152,8523677793),(153,139103053717600),(155,100066833465398),(156,17114783846),(157,100616656707686),(160,15235047526),(162,16040943718),(164,140203773485158),(165,140203772993638),(166,7121298997548036710551),(167,77078245480477031673372816),(168,70125815077932806009831520),(169,16040452198),(171,100616522457190),(172,92919941062758),(173,96218610196582),(175,96218475946086),(176,1148545463496523878),(177,11275149415),(178,134701919838310),(179,106115623952480),(181,1071984266945257574),(182,88521357631584),(184,95668317397088),(185,106113677910112),(188,88521223381088),(191,119311307055200),(192,16980418780),(193,88520954880096),(194,106113677860960),(195,106113677795424),(196,140203102093414),(197,138550613131413),(199,9335106465120100548692),(200,140204511060070),(201,1139516820879220900),(202,75566940623001156505100451),(203,1099008066819752038),(204,1108014716520022118),(207,9408965512751597469840),(209,122610379333728),(210,125905692598374),(211,74357387276285060783947878),(214,9076829517442761146470),(217,9335106465118758625376),(218,4990076946455274525821426648367206),(222,609135717120774578350027063398),(228,819752450236145826),(230,16980467932),(231,138545243889729),(232,3383639),(233,1031442519617773607),(234,140203102224486),(235,9003074085041038983270),(239,8523669545),(240,1099004214770999398),(241,9076870066881837711462),(242,14362271847),(243,8449581680390569140357),(244,819750800968704162),(245,9335119983066211582004),(246,1098978926540300436),(248,849262534061933689622128803881),(249,609136625364764877852272533606),(251,1031433178601300070),(252,101167217803412),(253,7010591510958326489190),(254,100067035119783),(257,9002875898615861289024),(259,9076870068531105128550),(261,12618036868861838139465),(262,609122116668419432823647404168),(263,73753182891128349166551142),(264,1108014716520284262),(265,106115691405456),(267,122607426191521),(268,12953460894),(271,11879686302),(272,1139548159376531613),(273,139103053258848),(274,9003042531802678059156),(275,74355948493304303560368272),(276,140200686117008),(277,77078245475973432046002320),(279,140200551833744),(281,106115691372688),(283,112710814679172),(284,116009349562500),(285,120407396073604),(286,124805442584708),(287,139654956556414),(288,108312768168068),(289,120409074065540),(290,106115154485408),(292,1058471818124632210),(295,139104999874656),(297,108314177724548),(299,64986884076261718724296848),(300,131403183644834),(302,66498890031626628634001540),(304,106114751733918),(305,9224241334399142150288),(306,1053962173935091798),(307,70730204146705235658997925),(308,8560158545546373832856),(311,77078245480485830719766720),(313,69826908061793),(315,77078245444455931235450981),(316,1139539911294394470),(319,14832853088),(320,123615100264523036400721926),(321,1071965574308085862),(324,14832803936),(326,6912811061),(327,16980418662),(329,819752450236145829),(336,896319142197739652),(340,8560320698775345209508),(341,1053962173263904895),(342,121510330343520),(344,139103053652064),(345,121510330736736),(346,14027432032),(347,140202699579488),(352,140202699612256),(353,122610244640864),(354,140202699120736),(355,122609976205408),(356,8560226105037402456160),(357,1139516820744904867),(361,122610379268192),(363,14026940512),(364,119311038685280),(365,121510599204960),(377,119311441272928),(378,119311441764448),(379,121510733455456),(380,139103053766752),(383,121510732996704),(384,122610245099616),(385,990910679237263456),(386,999920078052524128),(387,999920078052130912),(389,114912656490593),(390,119311374647393),(392,6912925769),(394,9003074085041038721126),(395,117112149655684),(396,13134545706773861965860),(397,9408965512754617835616),(398,8449437548707067355238),(399,8523620405),(400,1148555358630625376),(401,8191340771407597641824),(402,114912656744545),(404,73753256709648536181686477),(405,16912400485),(406,139105000128717),(407,130857454641328),(408,67103500519891230627397728),(409,69218825421186621683056742),(421,106114550341728),(422,140204578537635),(442,109412279795844),(451,14228693133),(456,1753287),(458,139104127500388),(464,8707894651364685750405),(470,1139548709199216664),(471,138554170384468),(475,55531847295017),(476,75566940623001157109244051),(479,9002826357370692771973),(486,1855533629716447300),(490,8449599694786998206597),(494,102266795630643),(495,1648378493627318318),(497,12147957909),(499,6510092343),(501,1513262256791060496),(513,1053962173263298661),(523,9003002018649834406021),(524,990910679573102740),(537,2760969),(582,138553297838176),(585,1071986469257224337),(598,999917878961954963),(635,59488125444868289422899942028556886086),(710,128657491853384),(711,15906676954),(724,6913040437),(748,604184865318429938478046658724),(778,16980476124),(779,77078097856988695796269234),(780,8590532649),(791,140203706269886),(798,222849155601905810708910620676),(799,14647012050793696116740),(805,3514709),(808,76473302901284455144849452),(809,11363577188362450542617),(819,11437373172956055093273),(828,140204713083100),(835,3449143),(838,3383611),(839,3416379),(840,1053967671761666148),(842,1053968221517553861),(845,25691961333322227715874838),(851,1040481),(852,1048629),(855,852021),(859,140204511576136),(860,70375657103433),(863,9003002018649968648388),(872,3416421),(876,3383655),(877,1053962173263740972),(878,92366023991336),(884,1026909785281298532),(887,3383679),(893,15301681255),(904,729666712316706840),(905,2064487),(911,138549337931908),(918,7859128216003466666008),(919,1139541012483850294),(928,1099007517265797284),(933,74357940935341590908985522),(940,74355727132375418508853392),(943,128657491853468),(956,6778593333),(968,16912293989),(983,125356540428342),(1029,8707894651364685938852),(1041,8191345281055680061594),(1060,5071211541165355067697820354396340),(1086,16980598910),(1089,156),(1090,1908854),(1091,819750800968704165),(1092,3416373),(1103,1387141674270367764),(1109,3383607),(1111,852071),(1112,843877),(1118,852023),(1125,9003002018649833939091),(1130,75566055071195379099230367),(1133,968391031162069145),(1137,8560320698775009304709),(1138,125350835658793),(1139,16443154516),(1141,7859114700806403817619),(1147,1139511872942653588),(1151,1098979476296245411),(1155,53331213426729),(1167,1148557009576886492),(1179,139104999874717),(1183,7919640641),(1184,16845856894),(1191,1048631),(1199,94905362591999278646181930),(1215,139105000005852),(1217,1031430429688012948),(1219,1040449),(1221,869299193029795985),(1226,1062977069368484009),(1229,843849),(1235,13134568225872584286281),(1241,852055),(1250,9261121310098747441318),(1254,869294245227561108),(1259,139104798605517),(1276,869291496448458905),(1281,7919444009),(1285,9076798002144061104275),(1286,7919673385),(1287,6778445865),(1295,7919673417),(1301,1148547661311639727),(1319,1135006623913361540),(1323,1053962173263904832),(1325,1139541013557887076),(1327,16980345005),(1338,1053962173263708200),(1341,1098984424232886420),(1342,100067638698036),(1345,15301681193),(1348,139104999932085),(1352,138554170360012),(1354,16912482345),(1370,267426484283635825972804730948),(1395,6980034615),(1396,1026920231715643492),(1413,55616823422429918951276689),(1416,1139540462795399294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2412065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7e17082910121 0x3fa022c5cb1405 0x3fa048c2c105f2 0xd2c1b440b18586) (w 0x11d42a08650817b 0x2fe03f86110c26 0x30e05c80cb046d 0x3fa086c2f50d7d)) (q (w 0x3ee07d810f8696 0xd8a088c1730431 0xd8a094c2d5029a 0x29ea088c3650222) (w 0x16fc02d414d8b76 0x133414f85b480b7 0x2fe2db80be82bb 0x5ce1fe82f50835))) (q (q (w 0x185454486010211 0x17fc084861082fb 0x5f423a84890db6 0x4263d2874d0b76) (w 0x1e3c05f87790f41 0x1e943cb874d0212 0xbec0a3863c817f 0xeac10e85f90226)) (q (w 0x124c1854109850e 0xbe0b6802e8227 0x12c2bf821904dd 0x1220a3c1910272) (w 0x1db2024c3eb0866 0x95402f417d847e 0x18aa0c8c259045a 0x14f40f541a184a2)))) (q (q (q (w 0x706117862c837f 0x82a0ecc275017d 0xe340e886d909ee 0x4ec0da41d18baa) (w 0xc9c4af41b5863a 0x144c3d841db8516 0x2a44111875e83bb 0x7d6158848c83d7)) (q (w 0x6dc05f41eb83d6 0x1cfc0008852836f 0x8260a0823c840b 0xdd210ac0010e85) (w 0x87600980090022 0x1ba0d7c1af017d 0x6640a281250722 0x3fc16182188333))) (q (q (w 0x7aa116c2c90b0e 0x120c48f422f85fe 0x9dc3de42318b72 0xb0407781d5037e) (w 0xd44043804b056e 0x1f0445781d58bfa 0x17cc31b86390f86 0x1dc400a8074846f)) (q (w 0x1ec428b851d0f7a 0x1d62e485cd0f52 0x7743e0893f03a9 0x8611b802100ea) (w 0x1d605280a1083d 0x2fa050c54b017d 0xadc04340a594be 0x11e094804683ab))))) (q (q (q (q (w 0x2c094c5490651 0x8de111872683bb 0x1b3a11fc5990cf1 0x1b2123c9a703a2) (w 0xeb4544424d8a4a 0x1c50f873684a3 0x94439581810e86 0x13141234237846e)) (q (w 0xc5c14e85b4848f 0x9564c3873084a3 0x220a112c2950449 0xc444174259812a) (w 0x88e111888284b7 0x10720bec17d10f5 0x105c120425f8482 0x110c1fe86bf1196))) (q (q (w 0x1ec0b780e284d7 0xbcc183407b85da 0x9be2ee831a82df 0x2fa0e1c1c3017d) (w 0x8d403242718a9e 0x71e11a81c680cb 0x2fa0e5c2350395 0x92405f421f843e)) (q (w 0x48e11a81228493 0x2fa0f0c1e1017d 0x69405f40838106 0x99e11a8266834b) (w 0x64205fc3a1017d 0x8543ff4191846a 0xdf40e883cc842b 0x1c4211ac3f7098a)))) (q (q (q (w 0x440048275807a 0x85610a885684ef 0x16dc2a982b1123d 0x9de009827684fb) (w 0x1a8404580490735 0x8d40e88247078a 0x143c1be84c5071a 0x1cdc00088288093)) (q (w 0x1d1c000885a8117 0x2c44118827683a3 0x61c00142318c36 0x2bc01640038426) (w 0x5960068164805b 0x61e0a9815b03c5 0xc0c07f83010895 0x91e1928580846b))) (q (q (w 0x1cb2059c2e10165 0x31c05d80cf007a 0x2ee0508196807b 0x892001c0030221) (w 0x5e444140cf8b7e 0x5e6144841a8223 0x8960be89870119 0x220a143c32102f9)) (q (w 0x261c0be42218442 0xa6e0038a7c8517 0x3c4eb81a1042d 0x85e2a682b10b06) (w 0xa7e17c82b104c9 0xafe2fe899b010d 0x17ba0e6c2230399 0x145c2dd80ef81de)))))) (q (q (q (q (q (w 0x25fc2a68861123e 0x9bc0e6829f04ca 0x20ac15f82c10bfa 0x1fe2137c5fd04de) (w 0x22c3f9429f80ce 0xbe41588a568117 0x3fc11f814e857f 0x8fe2fe81cd057e)) (q (w 0x411b811101fd 0xbe40f5423f847e 0x8fe0e6823f0593 0x17f411f824f053d) (w 0xbe0178882847f 0x7342a682770122 0xa7a166c23f00e6 0x8c60e682cd0462))) (q (q (w 0x5fc0c1818f01fd 0x63e11f81cd0462 0x60c07f809103d5 0x7340c78001046e) (w 0xbc07f4183847e 0x8fc0398183057e 0x93c198402f839a 0xbc2fe82db05b2)) (q (w 0xad40e682770082 0x21c017800d05b6 0x1043fd40ff8bfa 0x3fc52b87f30622) (w 0x21c00682b5039a 0x362fe802f05b6 0x247a020c5df0381 0x18b431785990ae2)))) (q (q (q (w 0xc4413740ff8bfa 0x60e2fe80870c4a 0x554231831104c9 0x15ac48f80810b3e) (w 0x3fc0c186290ae2 0x10400682f30d6e 0xbc15a82d705b6 0x360e685fd010e)) (q (w 0x1b44024801d0631 0xe3410586bd03e2 0x1ec200ec59901ae 0x16ec247801d0b52) (w 0x79407981a3123e 0x25c14f800d056e 0x68c4bf825b0bfa 0x1ee200ec5fd001a))) (q (q (w 0xadc00e882b051a 0x340d1891f0b76 0x51c28580ee803b 0x68c48f85bb003a) (w 0x112c00682b70bfa 0x17f400682b7012e 0x9942e58402803b 0xb0400e854d14b6)) (q (w 0x360e6800d056e 0x8f41ba888502c1 0x2400882650b96 0x21c0ea82c10026) (w 0x762a681cd0bfa 0x3fc4178183029d 0xbe41828307006a 0x7342fe86910582))))) (q (q (q (q (w 0x22c42a68547001a 0x8ac48f401d803a 0xbe4017c307006a 0x7400685fd0582) (w 0x342fe802e8083 0x1040f5402f803a 0x6842c14049839a 0x18c2f740878ad6)) (q (w 0x10400480130022 0x1a442c68517039a 0x17f40e6804912fe 0xc4410240418082) (w 0x1243bc87ac8093 0x1e02024c2150116 0x122031c7770002 0x16ec15b804b02e2))) (q (q (w 0x247c0178217010e 0x9f415a89d7001e 0x7404b80410562 0x28aa006c5fd001a) (w 0xadc225400f84da 0x2440f580fb0606 0x25c0e6800f0696 0x67a00ec00d0bfa)) (q (w 0x247c07f8599058a 0xb5c11482c9005f 0x342fe81cd003a 0x8a42fe802e803b) (w 0x26a017c00d05ae 0x161c02586271316 0xb1410c80810b06 0x742fe897f01f6)))) (q (q (q (w 0x2440f5800d001e 0x3400e8185039a 0x3c164802e801f 0x145c2c6400f839a) (w 0xbe2a68a5b003b 0x3407d806901fd 0xbc357400d8446 0x2a2400682c1037e)) (q (w 0x17f40e6800f0446 0x64c35781be801b 0x9c42a3805d0396 0x4c0088375047a) (w 0x1cba007c54d0012 0x3e457800f117a 0x3e00781eb0c29 0xed426585b70499))) (q (q (w 0x6144fc40418a7a 0x3e0e6800e8093 0x20bc15a80410b19 0x144c28683950b0e) (w 0x10613d800f0a16 0x15415a801d0d21 0x9ec007850b0b0e 0x9e4017804104f2)) (q (w 0x185200ec00f0082 0x4cc0078279005e 0x4cc0c086fb003a 0x1e1a00ec00f003a) (w 0x604541877b0a2e 0x146436e402f8266 0x17600e800f0083 0x3c02e8a830f0d))))))) (q (q (q (q (q (q (w 0x740178055003a 0x3c00e8163001e 0x764c387fe801f 0x892017c0170f59) (w 0x744c3802f001a 0x340be853d0bfe 0x5f40d98614805f 0xbc155854d001a)) (q (w 0x3e007800d02fa 0x744c382250f59 0x88c0c0402f82fa 0x145c573400f801e) (w 0x1760b6888280ab 0x1a600786010441 0x1a40068181005d 0x1eb2017c00f05f2))) (q (q (w 0x24dc4414069811a 0x192043c00f0c02 0x220c013c13f004e 0xc0c18382d708ba) (w 0xbc0c280a50766 0x2c2032c00f05f2 0x18541b582190af6 0x22e017800f05f2)) (q (w 0x17ba046c2c311a9 0x15c402780918df6 0x4f422e83230af2 0x22c2ce8599020a) (w 0xe4444186150c26 0x61403282f30066 0xbc5448181001a 0xce007860105f2)))) (q (q (q (w 0x3b41788165087d 0x47c1198331069e 0xd9c22e81210236 0x8d416b857b004e) (w 0x2a2405283b3001a 0x22c30a8033010e 0x184c2cf8599012a 0x3c17c8601005e)) (q (w 0x3e0a9857e801b 0x5ba006c00d1105 0x74440140278602 0x9dc061829e8067) (w 0x32c44140658002 0x22e0bb8882810f 0x20ca04ac4731105 0xa643a54097801a))) (q (q (w 0x29611788828137 0x220a058c4751105 0x7f429b409f813e 0xa4c12388868187) (w 0x168c04680bc8197 0x29a046c1f305e2 0x94c10780e70112 0x10541c8808d00f2)) (q (w 0xb0c183817f05ea 0x8b416b85770102 0xd2c34a83ff05ee 0xc5400a8153028a) (w 0x2362de81d70706 0x26405384150959 0x29e07483fd0112 0x106a05ec1431105))))) (q (q (q (q (w 0x35e1ff817f05ee 0x2732073c1130af9 0x241c41740e98372 0x2712076c873001a) (w 0x9ec02440ef8b5e 0x3ee15b817c8093 0x5f207fc0230019 0x7541c8404b8096)) (q (w 0x8c01041058312 0x132c0a2805e8227 0xed4015411b8016 0xa44023402b8b7a) (w 0x44c006404785ba 0x18e401788728267 0x1c195414386a2 0x3ac1638438828f))) (q (q (w 0x50c35440eb8bca 0x8c0178146829f 0x220a017c351029e 0x121c44140b98172) (w 0x3fc1468832829f 0x54c082828a82a7 0x182082c02f0046 0x185c303834d00ca)) (q (w 0x168c354863702fa 0x4142d585af0b5a 0x16f407983510702 0x19c01182ad005e) (w 0x622030c8830002 0x3fc419828b051a 0x16f4030810d0722 0xbc0118883055a)))) (q (q (q (w 0xe42011c00100ce 0xbe00c81f70846 0xe2030c00d1005 0x32413440398496) (w 0x19e18b825c80cb 0x13207fc60d0771 0xbac199404d8c6e 0x43600a81dc820b)) (q (w 0x6d2002c00b0009 0x16fc2ec4153805e 0xb6000802c82ab 0x422053c29d014d) (w 0x177c0be41098752 0x58e2ee817c82c3 0x5f20b2c60502f9 0x4e40be416d8c0e))) (q (q (w 0x5be19f817c8273 0x5f20b8c56b02f9 0x52c0be4177866a 0x60e250817c8297) (w 0x5f20c4c34702f9 0xcdc0be418f868a 0x68619c817c833f 0x5f20d1c34102f9)) (q (w 0x18bc0be41498292 0x6d6315817c8367 0x5f20dfc62d02f9 0x18cc0be41c18c52) (w 0x72e30d834e82fb 0x220a08ec11d1105 0x45c441411f823e 0x4860908882822f)))))) (q (q (q (q (q (w 0x220a0bac1751105 0x4d4441417b82f6 0x5a60b48882826b 0x220a09ec13d1105) (w 0xc44025413f827e 0xd402e8080839b 0x63c0404035860e 0x1762cc85a1044e)) (q (w 0x63e06082890831 0x5be0d1816f03d1 0x5e208cc0c10231 0x26520bcc17f0182) (w 0x1a9c00641a381a6 0x5060a0819483a3 0x160a007c26d001d 0x1620cac54d07e2))) (q (q (w 0x14f4073850b117a 0x67c040819506a2 0x6d40d081770432 0x74409c887d0096) (w 0x34c0f44059801a 0x4c104804f00ee 0x1de004821d0022 0x2040ca817700b2)) (q (w 0x6d40d08219033e 0x744025813910fa 0x142c14d85ee80b3 0x184c1c8859d009e) (w 0x70402c84530306 0x4e443e81b502ee 0x1da02cc1d10096 0x2a2400b84530a7a)))) (q (q (q (w 0x864040819500b2 0x7040d0819f02ee 0x4e443e804b036a 0x874027401783a2) (w 0x4e42d5816d02ca 0x1c40e5816680b3 0x5dc0df407180e6 0x9dc52b407782c2)) (q (w 0x6840cf808082cf 0x67e12c836a832b 0x97a0d0c9871005 0x2400980110472) (w 0xbdc0bf80c70b82 0xba413d819e8013 0x3ec0b181c08027 0x16242c58ab482c7))) (q (q (w 0x216c28b837d0bde 0x1ffa0cfc83310e6 0xa240cf41bf81da 0x9fc2c7853908ca) (w 0x72e2bf819f801a 0x58c0b6816503d5 0x20cc28b89b310ca 0x171c19541d5801a)) (q (w 0x2920eac00d03aa 0x1c4c052c1d5028a 0x1e4443941d5801a 0x77647f803c83af) (w 0x20ca0dac04b0369 0xe420f2c78b025a 0x820b1c04f02c6 0x16bc30940218046))))) (q (q (q (q (w 0x173401d41e98b42 0xa443ec88731066 0xf4079827507aa 0xa541a88001053e) (w 0xee0f48021052e 0x1f64419805510c9 0xa7c31c814305ea 0x18e400683510002)) (q (w 0x16cc2d084170522 0xa5c13a803d07aa 0xa7c0798021052a 0xee01d83510002) (w 0xd440008289053d 0x17b42e687ae807b 0x202c04a80f880ab 0x9d40e285b10706))) (q (q (w 0xa7c01d8295052e 0x8407983510002 0xf431c805481e7 0x84148803b01e6) (w 0x17340eb85ee8043 0xf614b8a4e8077 0x15608081750eb1 0x12c0ca80590369)) (q (w 0x94412440f38272 0x3e626581af017e 0x4061f180cd0429 0x7e2076c0ed0f0d) (w 0xa5414b86e90372 0x404010874305d6 0x6fc3c3419586a2 0xae20cac351032a)))) (q (q (q (w 0x6541a881010b32 0x253a0dac0ed05d6 0x15405941bf8286 0x37403e801f0402) (w 0xaec1df81a90dd2 0x2c2c02e407d85d6 0xb5400f818900aa 0x6a4374401f85d6)) (q (w 0xb3c10640558372 0x7ec35c882e8167 0x17402980550166 0x1f400f80e101ba) (w 0x50c0df87d50032 0x3b4175801d036a 0x761a88101032a 0x261c43e814f0c25))) (q (q (w 0x7410a85c110e6 0x584023401d86a2 0xb5c079401f82ee 0x11e0258585065e) (w 0x5a029c39103e5 0x1ffc00f87d50086 0x3ba02ac873003a 0x5ec0c686130466)) (q (w 0x64c1228ae9026a 0xa9400d814d05ba 0x6e439801d0ffe 0x10e16580430f0d) (w 0x743ff801715d2 0x17600d87d510e6 0x743ff8043002d 0x6e00d87d510e6)))))))) (q (q (q (q (q (q (q (w 0x1ffc00b81df00a9 0x1ba2021c873003a 0xba407488f7052e 0x17400d80430f0e) (w 0x6e00e87ff10e6 0x1ef40038091002d 0x6c099401d8036 0x6e439801d0ffe)) (q (w 0x7613d80d3008d 0x1e2a021c9b310c9 0x3ec0214047801a 0x176006830700ab) (w 0x174179804510c9 0x1464419899b014a 0x11c088801b001a 0x11e11b8746808b))) (q (q (w 0x239c06681730085 0xa7c144800d0f82 0x18402380230002 0x10e022801b0a32) (w 0x1e0c2e580410bdd 0xa2406685c102e6 0x1ca401180630ee2 0x6c02280430eee)) (q (w 0x2615980088083 0x20ca021c13b0505 0x10a022c7d901fa 0x20cc4cd81cd0722) (w 0x6c020804510ca 0x108c00c80448087 0x11c020801b0086 0x18414f80010033)))) (q (q (q (w 0x77402b4001801a 0x1f043ec82df0b82 0x10400c80230076 0x6006800100c2) (w 0x1c05780370059 0xb612c83668033 0x15201bca0f0fb1 0xee3c5801b0a32)) (q (w 0x43a01bc0370f15 0x2a440ea8171056a 0x1dc0d9816d02ca 0x6c01d803702ee) (w 0x22c400e40378002 0x3400080370036 0x1e2c40188e50003 0x2a2406a8610806f))) (q (q (w 0x27401dc5bb10fa 0x2020c0370036 0xedc00040438226 0x1eb2020c01b0082) (w 0x2c453a403b8076 0x1844309832d0a7a 0x1ddc43e81130b76 0xde02080370002)) (q (w 0x1060ba81690101 0x400d81cf1005 0x7b44a7812e808b 0x10c2dd83e305d6) (w 0x11401b80010c72 0x15600d80690003 0x402a85bb0405 0x59a000c045006e))))) (q (q (q (q (w 0xcb430880b10a7a 0x10c2dd887d1512 0x28c000c001008a 0x602280010076) (w 0x6a01bc2950481 0x5c000403b9162 0x51c00d40438076 0x10c3e040458086)) (q (w 0x3f43ec4043808a 0x6c4198043003e 0x601d8001002e 0x4e4014814900bd) (w 0x25422e813c8053 0xb6189802c8077 0x2021c50d04e5 0x340a340458d4e))) (q (q (w 0x5a02ac01b008a 0x1f043d6800d0086 0x42e3801b130e 0x4c030404380aa) (w 0x1140218001130e 0x4c506878a8027 0x171c00d8045001a 0x21c38f40018002)) (q (w 0x3344c140138172 0x60c154401b8002 0x70403988870722 0x3cc02c805f009e) (w 0x2c01581390096 0x15fa021c001002a 0x2c05081d9011a 0x12c02740458002)))) (q (q (q (w 0x15e31a8a9480ab 0xf600083d50079 0x1c404084e5001d 0x47408b80750016) (w 0xf415e81c50e3e 0x15c1448259027a 0x1e2c06680cf0b7a 0x6c02180010036)) (q (w 0x400587408037 0x6e00d87c0807b 0x164027812b0721 0x16f4005804b0056) (w 0x15e0008139002a 0x6c40180210342 0x37c0ad81bc8037 0x1ec08580e304c2))) (q (q (w 0x110c17680c10116 0x6b2010c001024a 0x169c18b839102b2 0x238c2de81790042) (w 0x860008015016e 0x10a02ac39100a9 0x32c02f401d803a 0x28402580bb0056)) (q (w 0x4e400a85bd0016 0xdc15d405d8002 0xbac0dd806b09da 0x542de80b711c6) (w 0x72a01bc001018e 0x240cc81450392 0xaa40e281b100ce 0x5fc01b80150016)))))) (q (q (q (q (q (w 0x406385bd01ae 0x147402181310013 0x1f0401b878b1066 0x20cc48380088087) (w 0x10c40180370f16 0x2600d87c10e8e 0x403c82e302a5 0x16f41ff809a8037)) (q (w 0x22400840378002 0x84405a80dd11d6 0xe4405f820f04a6 0x2c01580a109ce) (w 0x403c80150b7a 0x10e2de80008023 0x2030c5b70001 0x6ec00040638b7e))) (q (q (w 0x1a62a3800080cf 0x2039c0a10001 0xe0c000407589ce 0x1ee271800080ef) (w 0x203ec4e50001 0x71400040878362 0x22e0d580008113 0x2046c4ed0001)) (q (w 0x604000409191c6 0x26e0d38000812b 0x204ec58f0001 0x79c00040a18d2a) (w 0x2960aa80008147 0x2036c06d0001 0x34400040838106 0x2ce0cb80008163)))) (q (q (q (w 0x205bc1a50001 0x16c000400b8016 0x5600a800080b7 0x205cc0f10001) (w 0x78c00040c183ee 0x32e18e8000818f 0x2066c1270001 0x1400040cf820a)) (q (w 0x1ae0358000800b 0x2068c2a90001 0x1fc00040d58252 0x96012800080ff) (w 0x206ec1d30001 0x78400040df82ba 0x38e0a9800081c3 0x2074c1af0001))) (q (q (w 0x2fc00040ed821a 0x3be0db8000817f 0x2078c1c30001 0x2ec00040f3830e) (w 0xbe01780008177 0x207dc11b0001 0x3e4000402b8056 0x6147800081f3)) (q (w 0x27e004809f0f81 0x38e03c82df01c5 0x20cc07186190f15 0x15c40186370086) (w 0x243e08291013e 0x38435380448013 0x1160048043054a 0x4fa02bc60d01bd))))) (q (q (q (q (w 0xc7c004409f8242 0xc04079803481bf 0x199a01ac12505ea 0xec411402d805a) (w 0x187201dc3ff0242 0x86c08a83df0922 0xc9c0ed82fd0212 0x19a401d87ed0bee)) (q (w 0x674140863f0dbe 0x2ac15380a9015a 0x222434786f3113e 0x219401686850d0e) (w 0x4b43c5827b006a 0x241428721000e 0x102c1d7844d0e8e 0x20cc06f8259007a))) (q (q (w 0x5400580d10086 0x10540a840078fb2 0x27c01d8263011e 0x1fb405882430242) (w 0x37c12c8007061e 0xf4004840b075e 0x54046807701a2 0x1e022800b0086)) (q (w 0x4c016817310c9 0x19dc13d808b1156 0x10c09682a70f16 0x25c0cd87d9050a) (w 0x2a42009c7470512 0x22c0cc871f0246 0xc17881ff0122 0x1a9c009830f0fda)))) (q (q (q (w 0x2c00a802b054a 0xe0048045000e 0xe44040815f00dd 0xb5c2b880c50586) (w 0x5444658027060e 0x2cc068819f01ae 0x54021840b0016 0x14a003c18502fe)) (q (w 0x63c08c85a700f6 0x10c01081790512 0x37c003817f002a 0x8c40140038006) (w 0x1e004800304aa 0x682009c0430175 0x30c01440038006 0x1d405081650292))) (q (q (w 0x10c0f983750106 0x3a40778139002a 0x60c0e0402181e2 0x8402c8286804f) (w 0x54005802b0096 0x74400340138026 0x2740c18390800f 0x16407381c1009e)) (q (w 0x54025800b01da 0x1c02180218272 0x240118803003a 0x1e00080070e8e) (w 0x1e0038001103d 0xc400ec0a70141 0x39c03a80e9028a 0x54005802b0176))))))) (q (q (q (q (q (w 0x342014c0790086 0xe42002c00504ce 0x10c00a8075003a 0x4b43c5401d80f2) (w 0x10c01188030036 0x1d1c00480071066 0x1c0a78094800f 0xe40f8002800f)) (q (w 0xa2011c0070192 0xc003801100e6 0x9ac16985868053 0x3ac0748439043e) (w 0x1cc05d80e507fa 0x1e4021800b0022 0xc014800702fe 0xa601780068023))) (q (q (w 0x8740e3815701f5 0x28c07a809901a2 0x236c07283fd0872 0xa403c80070086) (w 0xb600580150056 0x54005802b0009 0x1fb401b80058086 0xa4042878b009a)) (q (w 0x8c0088009054a 0xe00a800300f2 0x172008c2a10255 0x8e001804301c2) (w 0x3fc02b80a30475 0x4a014c04307fe 0xe42009c0030046 0x10c04882070022)))) (q (q (q (w 0x5f2008c015009e 0x15c014816f01b6 0x17c008800507fe 0x54025800b009e) (w 0x250409c80070086 0x14da002c009054a 0x60c068884900fa 0xa8c05a8a0b083a)) (q (w 0xff409581410322 0x17c02c83910886 0x12c005802b009e 0x4e40038043002a) (w 0xc00482a5000a 0x56c06340058026 0x3e400e83748023 0x5ac0278059017e))) (q (q (w 0x2c01580730176 0x4e402180150096 0xb2009c0050006 0x13c1c880070886) (w 0x4e400a804b0016 0x140098009054a 0x2e2001c0010006 0x272002c06300ce)) (q (w 0xcbc2bf8059004e 0x34c09c804b04f6 0x4e40a58010800f 0x4e400a80548013) (w 0x1e353800701a6 0x1c008c1e50f81 0x18c0104007802e 0x200a003c0070d4e))))) (q (q (q (q (w 0x4009c0070226 0x760018032802f 0x41c2b9842f009d 0xc3400a83e30082) (w 0x9040128051019a 0xbac067806b02b2 0x19c04680050006 0x7403180d3002a)) (q (w 0x1c35381390012 0xf9c4014005802e 0x200c31c8137000e 0x160008005000e) (w 0x68c0cf82350139 0xc01f821305ae 0x14024800504b2 0x19bc081861c800f))) (q (q (w 0xbec2f7803901ba 0x1a34377864b01ee 0x19fc43280d91156 0x194c00c869b0cee) (w 0xc9c2fb80b7061e 0x11c3ec87ed015e 0x143e083dd10b6 0x1c0f780030536)) (q (w 0x1e0d080050092 0x4e400a804b02c5 0x12c06a80588013 0x26004859b002a) (w 0x4400280d3000e 0x260058008800f 0x4f40fa819f00d9 0x4612c8003002a)))) (q (q (q (w 0x16c1c382af0179 0x2cc046819f014a 0x9640318003002a 0x3c04040038016) (w 0x47c08b8071013a 0x62c38f8011023a 0x2c00180870112 0x1c00281a100c6)) (q (w 0x1400680050012 0x32c04d80928007 0xb8c1c885a104ae 0x34c060801b00ca) (w 0x1e2a002c0790276 0xc41980051406 0x164c388030b8e 0x1e00280130011))) (q (q (w 0x1c002801f0039 0xf8c0f640058006 0x1c0318003000a 0x1a430840018002) (w 0x2001c07f00c2 0x30e26 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h60 h62 h94 h100 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2412065 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1229,Z2371,Z3570⟩,⟨Z579,(R Z1494 u94 94),Z2642,Z3904⟩,⟨Z801,Z1755,(R u120 Z2908 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4100 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1053,Z2169,Z3252⟩,⟨(R u65 Z418 65),(R u121 Z1280 121),Z2420,Z3652⟩,⟨Z635,Z1560,Z2677,(R Z3935 u62 62)⟩,⟨Z877,(R Z1844 u44 44),(R u121 Z2934 121),Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4119,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1124 u94 94),Z2250,Z3324⟩,⟨Z479,Z1341,(R Z2487 u128 128),Z3722⟩,⟨(R Z703 u94 94),Z1594,Z2784,Z3953⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),(R u121 Z2982 121),(R Z4032 u62 62)⟩⟩,⟨⟨⟨Z290,Z4141,Z290,Z290⟩,Z1182,(R u101 Z2322 101),Z3433⟩,⟨Z525,Z1423,(R Z2565 u58 58),Z3830⟩,⟨Z764,(R Z1632 u28 28),(R u120 Z2833 120),(R Z3971 u14 14)⟩,⟨Z952,(R u101 (R u71 Z1988 71) 101),(R u121 Z3039 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1007,Z2112,(R u121 Z3144 121)⟩,⟨(R u7 Z340 7),(R u57 Z1245 57),Z2375,Z3578⟩,⟨Z594,(R Z1498 u94 94),Z2646,Z3914⟩,⟨Z809,(R Z1761 u100 100),(R u57 Z2920 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4105 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1060,(R Z2194 u44 44),(R Z3258 u128 128)⟩,⟨Z440,(R (R Z1311 u28 28) u58 58),Z2435,Z3660⟩,⟨(R Z649 u69 69),Z1580,(R u101 Z2729 101),Z3940⟩,⟨Z892,(R u37 Z1883 37),(R u121 Z2938 121),Z4017⟩⟩,⟨⟨⟨Z162,Z4123,Z162,Z162⟩,(R u7 Z1137 7),(R (R Z2270 u100 100) u124 124),Z3335⟩,⟨Z483,(R Z1364 u28 28),(R u121 Z2516 121),Z3756⟩,⟨(R u7 Z722 7),Z1600,(R u120 Z2791 120),Z3959⟩,⟨Z912,(R u101 Z1933 101),(R u60 (R u57 Z3001 57) 60),Z4037⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4147,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1213,(R (R Z2353 u14 14) u62 62),Z3445⟩,⟨Z535,Z1431,Z2589,Z3866⟩,⟨Z785,(R Z1657 u128 128),(R u120 Z2839 120),(R Z3975 u14 14)⟩,⟨Z964,Z2011,(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u188 188),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R (R Z2141 u44 44) u58 58),(R (R Z3206 u94 94) u128 128)⟩,⟨(R u71 Z365 71),(R u121 Z1265 121),Z2401,Z3593⟩,⟨Z598,Z1511,Z2651,Z3922⟩,⟨(R u65 Z847 65),(R Z1813 u100 100),(R u57 Z2926 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4109 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1073 u69 69),Z2211,(R Z3262 u128 128)⟩,⟨Z467,Z1328,Z2462,Z3707⟩,⟨Z685,Z1584,(R u101 Z2742 101),Z3945⟩,⟨Z899,(R u101 Z1890 101),(R u121 Z2943 121),(R Z4022 u100 100)⟩⟩,⟨⟨⟨Z181,Z4131,Z181,Z181⟩,(R u71 Z1163 71),(R u37 Z2285 37),Z3352⟩,⟨Z490,Z1388,(R u121 Z2529 121),Z3776⟩,⟨(R u71 Z740 71),Z1606,(R u120 Z2795 120),(R Z3963 u14 14)⟩,⟨Z916,(R u101 Z1938 101),(R u57 Z3011 57),Z4042⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 Z1221 120),Z2361,Z3509⟩,⟨Z544,(R Z1444 u124 124),Z2594,Z3881⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),(R u120 Z2888 120),Z3981⟩,⟨Z973,(R u120 Z2053 120),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u188 188),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,Z2165,(R (R Z3210 u94 94) u128 128)⟩,⟨(R u71 Z369 71),(R u121 Z1274 121),Z2412,Z3616⟩,⟨Z628,Z1556,(R u60 Z2662 60),Z3926⟩,⟨Z859,Z1834,(R u121 Z2930 121),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4115,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1103,Z2219,(R u60 Z3283 60)⟩,⟨Z473,(R Z1337 u94 94),(R Z2482 u128 128),Z3715⟩,⟨(R Z699 u94 94),Z1589,Z2753,Z3949⟩,⟨Z904,(R u101 Z1896 101),(R u121 Z2978 121),Z4026⟩⟩,⟨⟨⟨Z284,Z4135,Z284,Z284⟩,(R u71 Z1171 71),(R u101 Z2313 101),Z3384⟩,⟨Z499,Z1392,Z2544,Z3784⟩,⟨(R u71 Z748 71),Z1622,Z2799,(R Z3967 u14 14)⟩,⟨Z945,(R u37 (R u7 Z1962 7) 37),(R u57 Z3015 57),(R Z4048 u62 62)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4161,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1225,Z2367,Z3564⟩,⟨(R (R Z569 u28 28) u44 44),Z1468,Z2616,(R Z3898 u14 14)⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),(R u120 Z2897 120),Z3986⟩,⟨(R Z992 u28 28),(R u57 Z2070 57),(R u57 Z3123 57),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4077 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1000,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨Z334,Z1235,Z2372,Z3572⟩,⟨Z583,(R Z1495 u94 94),Z2643,Z3906⟩,⟨Z802,Z1758,(R (R u120 Z2909 120) u128 128),Z3991⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1054,Z2170,Z3253⟩,⟨(R u65 Z424 65),Z1282,Z2427,Z3653⟩,⟨Z644,Z1564,(R u120 Z2680 120),(R Z3936 u62 62)⟩,⟨Z879,(R u37 Z1873 37),(R u121 Z2935 121),Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4120,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1126 u94 94),Z2253,Z3327⟩,⟨Z480,Z1358,Z2488,Z3724⟩,⟨(R Z704 u94 94),Z1595,Z2786,Z3954⟩,⟨Z909,(R u37 Z1910 37),(R Z2998 u124 124),Z4033⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,Z1193,Z2325,Z3434⟩,⟨Z526,Z1425,Z2583,Z3833⟩,⟨Z775,(R (R Z1654 u94 94) u128 128),(R u120 Z2834 120),(R Z3972 u14 14)⟩,⟨Z956,(R u101 (R u71 Z1997 71) 101),(R u121 Z3040 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1011,Z2117,(R u121 Z3149 121)⟩,⟨(R u7 Z341 7),(R u57 Z1248 57),Z2376,Z3579⟩,⟨Z595,Z1501,Z2647,(R Z3916 u100 100)⟩,⟨(R u1 Z823 1),Z1765,(R u57 Z2921 57),(R Z3997 u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4106 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1067,Z2198,(R Z3259 u128 128)⟩,⟨Z443,(R (R Z1312 u28 28) u58 58),Z2439,Z3663⟩,⟨(R Z651 u69 69),Z1581,(R u101 Z2732 101),Z3942⟩,⟨Z894,(R u37 Z1885 37),(R u121 Z2939 121),Z4018⟩⟩,⟨⟨⟨Z164,(R Z4128 u62 62),Z164,Z164⟩,(R u7 Z1141 7),(R (R Z2273 u100 100) u124 124),Z3337⟩,⟨Z484,(R Z1366 u28 28),(R u121 Z2519 121),Z3762⟩,⟨(R u7 Z725 7),Z1603,(R u120 Z2792 120),(R Z3960 u14 14)⟩,⟨Z913,(R u101 Z1934 101),(R u60 (R u57 Z3002 57) 60),(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4148,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u120 Z1215 120),Z2356,Z3446⟩,⟨Z538,Z1434,Z2590,Z3868⟩,⟨Z787,(R (R Z1658 u94 94) u128 128),(R u120 Z2841 120),(R (R Z3978 u14 14) u62 62)⟩,⟨Z966,(R Z2035 u56 56),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u188 188),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4089,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1020,(R (R Z2143 u44 44) u58 58),(R (R Z3207 u94 94) u128 128)⟩,⟨(R u71 Z366 71),(R u121 Z1268 121),Z2404,Z3613⟩,⟨Z599,Z1553,(R u60 Z2655 60),Z3923⟩,⟨(R u65 Z849 65),(R Z1814 u100 100),(R u57 Z2927 57),Z4001⟩⟩,⟨⟨⟨Z87,(R (R Z4112 u62 62) u100 100),Z87,Z87⟩,(R Z1075 u69 69),Z2214,Z3263⟩,⟨Z469,Z1330,Z2463,Z3708⟩,⟨Z687,Z1585,(R u101 Z2745 101),Z3946⟩,⟨Z901,(R u101 Z1891 101),(R u121 Z2944 121),Z4023⟩⟩,⟨⟨⟨Z184,Z4132,Z184,Z184⟩,(R u71 Z1165 71),(R u101 Z2304 101),Z3359⟩,⟨Z491,Z1389,(R u121 Z2532 121),Z3780⟩,⟨(R u71 Z742 71),Z1610,Z2796,(R Z3964 u14 14)⟩,⟨Z917,(R u101 Z1939 101),(R u57 Z3012 57),Z4043⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4156 u62 62),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1222,Z2362,Z3512⟩,⟨Z546,(R Z1445 u124 124),Z2597,Z3883⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),(R u120 Z2889 120),Z3982⟩,⟨Z980,(R u120 Z2057 120),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u188 188),(R Z4067 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4093,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1025,Z2166,Z3211⟩,⟨(R u71 Z370 71),(R u121 Z1276 121),Z2414,Z3618⟩,⟨Z629,Z1557,Z2663,Z3927⟩,⟨Z864,(R Z1839 u44 44),(R u121 Z2931 121),Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1109,Z2220,Z3319⟩,⟨Z476,Z1338,(R Z2484 u128 128),Z3716⟩,⟨Z700,Z1590,(R u120 Z2780 120),Z3950⟩,⟨Z905,(R u101 Z1898 101),(R u121 Z2979 121),Z4027⟩⟩,⟨⟨⟨Z285,(R Z4138 u62 62),Z285,Z285⟩,(R u71 Z1172 71),(R u101 Z2316 101),Z3386⟩,⟨Z503,Z1393,Z2557,Z3789⟩,⟨(R u71 Z749 71),(R Z1628 u28 28),Z2804,(R (R Z3968 u14 14) u100 100)⟩,⟨Z947,(R u37 (R u7 Z1971 7) 37),(R u121 Z3036 121),Z4049⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4167 u62 62),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 Z1226 120),Z2368,Z3566⟩,⟨(R (R Z570 u28 28) u44 44),Z1469,Z2618,Z3899⟩,⟨Z798,Z1712,(R u120 Z2901 120),(R Z3987 u100 100)⟩,⟨(R Z994 u28 28),(R u57 Z2074 57),(R u57 Z3124 57),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,(R u121 Z2106 121),(R u121 Z3142 121)⟩,⟨(R u7 Z335 7),(R u57 Z1239 57),Z2373,Z3574⟩,⟨Z588,(R Z1496 u94 94),Z2644,Z3908⟩,⟨Z803,(R Z1759 u100 100),(R (R u120 Z2910 120) u128 128),Z3992⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4103 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1056,(R Z2191 u44 44),Z3255⟩,⟨(R u65 Z431 65),Z1288,Z2430,Z3656⟩,⟨(R Z646 u69 69),Z1565,(R u120 Z2686 120),Z3938⟩,⟨Z882,(R u37 Z1879 37),(R u121 Z2936 121),(R Z4015 u62 62)⟩⟩,⟨⟨⟨Z141,Z4121,Z141,Z141⟩,(R Z1127 u94 94),Z2256,Z3328⟩,⟨Z481,(R Z1362 u28 28),(R u57 Z2490 57),Z3746⟩,⟨(R u7 Z713 7),Z1597,Z2788,Z3955⟩,⟨Z910,(R u37 Z1913 37),Z2999,Z4034⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4145 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1210,Z2329,Z3437⟩,⟨Z529,Z1426,Z2586,Z3841⟩,⟨Z777,(R (R Z1655 u94 94) u128 128),(R u120 Z2836 120),(R Z3973 u14 14)⟩,⟨Z958,(R u101 (R u71 Z1999 71) 101),(R u121 Z3041 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1017,(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨(R u71 Z362 71),(R u57 Z1250 57),Z2377,Z3589⟩,⟨Z596,Z1502,(R u60 Z2649 60),Z3919⟩,⟨(R u65 Z840 65),Z1773,(R u57 Z2922 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4107 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1070 u69 69),Z2201,(R Z3260 u128 128)⟩,⟨Z454,(R (R Z1314 u28 28) u58 58),Z2449,Z3666⟩,⟨Z679,Z1582,(R u101 Z2736 101),Z3943⟩,⟨Z895,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z4019⟩⟩,⟨⟨⟨Z178,(R Z4129 u62 62),Z178,Z178⟩,(R u71 Z1158 71),Z2276,Z3339⟩,⟨Z485,Z1378,(R u121 Z2523 121),Z3763⟩,⟨(R u71 Z736 71),Z1604,(R u120 Z2793 120),(R Z3961 u14 14)⟩,⟨Z914,(R u101 Z1936 101),(R u60 (R u57 Z3003 57) 60),Z4040⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4151 u62 62),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u120 Z1217 120),Z2358,Z3469⟩,⟨Z540,Z1437,Z2591,Z3875⟩,⟨Z788,(R u37 (R u1 Z1666 1) 37),Z2843,(R Z3979 u14 14)⟩,⟨Z969,(R u120 Z2051 120),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u188 188),(R Z4063 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4090,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1021,Z2158,(R (R Z3208 u94 94) u128 128)⟩,⟨(R u71 Z367 71),(R u121 Z1270 121),Z2409,Z3614⟩,⟨(R (R Z621 u5 5) u14 14),Z1554,(R u60 Z2656 60),Z3924⟩,⟨(R u65 Z851 65),Z1822,(R u57 Z2928 57),Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4113 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,Z2217,(R u60 Z3270 60)⟩,⟨Z470,(R Z1335 u94 94),Z2472,Z3712⟩,⟨Z691,Z1586,(R u101 Z2746 101),Z3947⟩,⟨Z902,(R u101 Z1892 101),(R u121 Z2945 121),Z4024⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4133,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1167 71),(R u101 Z2310 101),Z3372⟩,⟨Z493,Z1390,Z2537,Z3782⟩,⟨(R u71 Z745 71),Z1615,Z2797,(R Z3965 u14 14)⟩,⟨Z926,(R u101 Z1941 101),(R u57 Z3013 57),Z4044⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4157,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u120 Z1223 120),Z2365,Z3531⟩,⟨Z548,(R Z1446 u124 124),Z2601,Z3896⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),(R u120 Z2891 120),Z3983⟩,⟨Z986,(R Z2059 u100 100),Z3105,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1032,Z2167,Z3237⟩,⟨Z386,(R u121 Z1277 121),Z2415,Z3641⟩,⟨Z631,Z1558,(R u60 Z2667 60),Z3928⟩,⟨Z869,(R Z1842 u44 44),(R u121 Z2932 121),Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4117,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1121,Z2221,Z3321⟩,⟨Z477,(R Z1339 u94 94),(R Z2485 u128 128),Z3718⟩,⟨(R Z701 u94 94),Z1591,(R u120 Z2781 120),Z3951⟩,⟨Z906,(R u101 Z1899 101),(R u121 Z2980 121),Z4028⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,(R u71 Z1174 71),(R u101 Z2317 101),Z3390⟩,⟨Z522,Z1421,(R Z2562 u58 58),Z3823⟩,⟨(R u71 Z751 71),(R Z1629 u28 28),Z2806,(R Z3969 u14 14)⟩,⟨Z948,(R u37 (R u7 Z1973 7) 37),(R u121 Z3037 121),Z4052⟩⟩,⟨⟨(R u71 Z331 71),(R u120 Z1227 120),Z2369,Z3568⟩,⟨(R (R Z571 u28 28) u44 44),Z1470,Z2620,Z3900⟩,⟨Z799,Z1726,(R (R u120 Z2906 120) u128 128),Z3988⟩,⟨Z997,(R u121 Z2093 121),(R u121 Z3132 121),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4080 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1005,(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨(R u7 Z339 7),(R u57 Z1242 57),Z2374,Z3575⟩,⟨Z593,(R Z1497 u94 94),Z2645,Z3910⟩,⟨Z804,(R Z1760 u100 100),(R (R u120 Z2911 120) u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4104 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1058,(R Z2193 u44 44),Z3257⟩,⟨Z436,(R (R Z1310 u28 28) u58 58),Z2432,Z3658⟩,⟨(R Z647 u69 69),Z1566,(R (R Z2697 u100 100) u124 124),(R Z3939 u14 14)⟩,⟨Z891,(R u37 Z1880 37),(R u121 Z2937 121),Z4016⟩⟩,⟨⟨⟨Z161,Z4122,Z161,Z161⟩,(R Z1128 u94 94),Z2262,Z3333⟩,⟨Z482,(R Z1363 u28 28),(R u57 Z2503 57),Z3755⟩,⟨(R u7 Z719 7),Z1598,(R u120 Z2790 120),(R Z3958 u62 62)⟩,⟨Z911,(R u101 Z1932 101),(R u60 (R u57 Z3000 57) 60),Z4035⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4146,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u120 Z1212 120),Z2340,Z3439⟩,⟨Z531,Z1428,Z2588,Z3861⟩,⟨(R Z782 u14 14),(R (R Z1656 u94 94) u128 128),(R u120 Z2837 120),(R Z3974 u14 14)⟩,⟨Z961,(R u101 (R u71 Z2000 71) 101),(R u60 Z3057 60),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1018,(R (R Z2140 u44 44) u58 58),(R Z3205 u128 128)⟩,⟨(R u71 Z364 71),(R u57 Z1251 57),Z2382,Z3591⟩,⟨Z597,Z1505,Z2650,Z3920⟩,⟨(R u65 Z843 65),Z1787,(R u57 Z2924 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4108 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1072 u69 69),Z2205,(R Z3261 u128 128)⟩,⟨Z456,Z1317,(R Z2460 u44 44),Z3696⟩,⟨Z682,Z1583,(R u101 Z2738 101),Z3944⟩,⟨Z897,(R u101 Z1889 101),(R u121 Z2941 121),Z4021⟩⟩,⟨⟨⟨Z179,Z4130,Z179,Z179⟩,(R u71 Z1161 71),(R u37 Z2278 37),Z3351⟩,⟨Z486,Z1384,(R u121 Z2525 121),Z3775⟩,⟨(R u71 Z739 71),Z1605,(R u120 Z2794 120),(R Z3962 u14 14)⟩,⟨Z915,(R u101 Z1937 101),(R u57 Z3010 57),Z4041⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4152,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1220,Z2359,Z3505⟩,⟨Z541,(R Z1443 u124 124),Z2592,Z3880⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),Z2850,Z3980⟩,⟨Z970,Z2052,(R (R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60) u188 188),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4091,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1022,Z2164,(R Z3209 u94 94)⟩,⟨(R u71 Z368 71),(R u121 Z1271 121),Z2411,Z3615⟩,⟨Z626,Z1555,(R u60 Z2661 60),Z3925⟩,⟨(R u65 Z856 65),Z1828,(R (R u57 Z2929 57) u58 58),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1102,Z2218,(R u60 Z3271 60)⟩,⟨Z472,(R Z1336 u94 94),Z2479,Z3713⟩,⟨Z696,Z1588,Z2748,(R Z3948 u100 100)⟩,⟨Z903,(R u101 Z1895 101),(R u121 Z2977 121),Z4025⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4134,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u71 Z1169 71),(R u101 Z2311 101),Z3382⟩,⟨Z496,Z1391,Z2541,Z3783⟩,⟨(R u71 Z746 71),Z1616,Z2798,(R Z3966 u14 14)⟩,⟨Z940,Z1957,(R u57 Z3014 57),Z4045⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4160 u62 62),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 Z1224 120),Z2366,Z3563⟩,⟨Z551,Z1447,Z2615,(R Z3897 u14 14)⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),(R u120 Z2895 120),Z3984⟩,⟨Z989,(R u57 Z2067 57),(R u57 Z3118 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4099 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1051,Z2168,Z3251⟩,⟨(R u65 Z415 65),(R u121 Z1279 121),Z2418,Z3651⟩,⟨Z632,Z1559,(R u120 Z2674 120),Z3930⟩,⟨Z875,(R Z1843 u44 44),(R u121 Z2933 121),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4118,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1123 u94 94),Z2222,Z3322⟩,⟨Z478,(R Z1340 u94 94),(R Z2486 u128 128),Z3721⟩,⟨(R Z702 u94 94),Z1592,(R u120 Z2783 120),Z3952⟩,⟨Z907,(R u101 Z1901 101),(R u121 Z2981 121),Z4029⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R u71 Z1175 71),(R u101 Z2320 101),Z3432⟩,⟨Z523,Z1422,(R Z2563 u58 58),Z3825⟩,⟨Z758,(R Z1631 u28 28),(R Z2829 u56 56),(R Z3970 u14 14)⟩,⟨Z950,(R u37 (R u7 Z1974 7) 37),(R u121 Z3038 121),(R Z4053 u100 100)⟩⟩,⟨⟨(R u71 Z332 71),(R u120 Z1228 120),Z2370,Z3569⟩,⟨(R (R Z572 u28 28) u44 44),Z1472,Z2641,Z3902⟩,⟨Z800,Z1735,(R (R u120 Z2907 120) u128 128),Z3989⟩,⟨Z998,(R u121 Z2096 121),(R u121 Z3136 121),Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
