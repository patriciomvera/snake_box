import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2255490 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649252048936) (lf 57349) (lf 57349)) (lf 100617059377319) (lf 1468216364241534982) (lf 15906611389)) (node (node (lf 112710479093893) (lf 16107724912) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 679955) (lf 3490077)) (node (lf 88520954929289) (lf 11437260579116744491030) (lf 13134568226422340206628) (lf 3490133)) (node (lf 35736342732817) (lf 69823350956087) (lf 62129856897071) (lf 12886007872))) (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 745539) (lf 17114579134)) (node (node (lf 1187857) (lf 1695844) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 6241869851) (lf 3522857)) (node (lf 10404369013426501148690) (lf 106115288604825) (lf 1908841) (lf 3539303)) (node (lf 123705863905425) (lf 140200686117047) (lf 140203773452463) (lf 17046757502))) (node (node (node (lf 13221798021) (lf 12482895930) (lf 13221798021) (lf 13221798021)) (lf 102816082665643) (lf 14027432133) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 17046683748) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 14832738461) (lf 3359031)) (node (lf 86322065875085) (lf 103366643761306) (lf 131957033582760) (lf 3359091)) (node (lf 2751766563) (lf 11806208975238779502624) (lf 132507192107185) (lf 16107372656))) (node (node (node (lf 110511187370117) (lf 126456722931776) (lf 110511187370117) (lf 110511187370117)) (lf 130304007577741) (lf 1827023) (lf 3211535)) (node (lf 86321931657363) (lf 417811) (lf 123709890896033) (lf 3178821)) (node (lf 6375596059) (lf 12953559227) (lf 62129722662989) (lf 3408255)) (node (lf 94569074278532) (lf 869299194036617376) (lf 1040503) (lf 131951865233436)))) (node (node (node (node (lf 286739) (lf 11543273516) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 8486466157489704943750) (lf 70927023726655)) (node (node (lf 918828892453707908) (lf 1695944) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 761925) (lf 3277089)) (node (lf 720660063086346376) (lf 11437512784544503480342) (lf 1892455) (lf 3318163)) (node (lf 106113677910173) (lf 34638576148511) (lf 110620845065368920025317422) (lf 1105999))) (node (node (node (lf 4630585349) (lf 12214460470) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 1695949) (lf 8658083953)) (node (node (lf 5435957257) (lf 17047347326) (lf 5435957257) (lf 5435957257)) (lf 35737416572945) (lf 14967087323) (lf 3309867)) (node (lf 120409073885339) (lf 1531963) (lf 7584161895) (lf 3244397)) (node (lf 8265006124671624773776) (lf 105015911309471) (lf 9372022478413690945710) (lf 12215058486))) (node (node (node (lf 319495) (lf 12483067962) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 15906480325) (lf 3449251)) (node (lf 82814444134824463330082835) (lf 132503030833297) (lf 123710025195735) (lf 3522871)) (node (lf 121508719730837) (lf 35738222026797) (lf 7449976939) (lf 3252619)) (node (lf 3020234789) (lf 11806492703664705503264) (lf 1085498367919390896) (lf 100066027552796))) (node (node (node (lf 110512261177481) (lf 1638595) (lf 110512261177481) (lf 110512261177481)) (lf 8707655931444491223180) (lf 123709085556937) (lf 3326223)) (node (lf 1237015) (lf 3959840803) (lf 1013431976714698912) (lf 3342663)) (node (lf 10805829783) (lf 106115557073053) (lf 13429720636300764741676) (lf 1245319)) (node (lf 30239321546787) (lf 680003) (lf 8523800631) (lf 102265856147496)))) (node (node (node (node (lf 1335429) (lf 13892943916) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 936859236700815496) (lf 115457138711704186634747966)) (node (node (lf 385055) (lf 15436677222) (lf 385055) (lf 385055)) (lf 12819226791) (lf 122609976533143) (lf 3211559)) (node (lf 828750302635262088) (lf 104465954168998) (lf 108203214782563847118569510) (lf 3375461)) (node (lf 123708011454623) (lf 69823216672815) (lf 140203907735787) (lf 1835143))) (node (node (node (lf 9463472261) (lf 12214632502) (lf 9463472261) (lf 9463472261)) (lf 32438747504683) (lf 1794243) (lf 3187075)) (node (node (lf 10805715085) (lf 16107880560) (lf 10805715085) (lf 10805715085)) (lf 91882494582086001678942224) (lf 1810525) (lf 3178801)) (node (lf 981886983952621714) (lf 94905178124558541550665754) (lf 62129454227497) (lf 3244399)) (node (lf 2886000675) (lf 140200551833775) (lf 70926084202545) (lf 1597592))) (node (node (node (lf 1368199) (lf 12885450816) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 15906480269) (lf 3514795)) (node (lf 84672462880915) (lf 132504104607889) (lf 123710025162911) (lf 3244349)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 109412288176133265261609002) (lf 3449251)) (node (lf 55528088969221) (lf 106115691421857) (lf 974947) (lf 13087506460))) (node (node (node (lf 24740957921293) (lf 1753283) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 123709085556881) (lf 3277079)) (node (lf 100615582834835) (lf 169328817618964) (lf 7181475939) (lf 3260747)) (node (lf 12819095707) (lf 864795044787617948) (lf 16175177933) (lf 11275395112)) (node (lf 56628540153895) (lf 1613893) (lf 8523833451) (lf 13423149096)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (lf 10920940892388331913224) (lf 647245) (lf 115457101795695841518534718)) (node (node (lf 1302673) (lf 1753295) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 14430027926) (lf 3326247)) (node (lf 50029725442067) (lf 104465886920854) (lf 1071984270166769830) (lf 3539301)) (node (lf 106113677893777) (lf 106115691405471) (lf 140203907735727) (lf 15436144742))) (node (node (node (lf 11074117765) (lf 105565599039546) (lf 11074117765) (lf 11074117765)) (lf 10994736874783114616866) (lf 5436448837) (lf 3252619)) (node (node (lf 14026940553) (lf 16107962480) (lf 14026940553) (lf 14026940553)) (lf 106114751783081) (lf 123709890977949) (lf 3424565)) (node (lf 85837127663781805736280084) (lf 855787295844155546) (lf 132506789404841) (lf 3441009)) (node (lf 11476983971) (lf 9371806279240076607646) (lf 111225344864161882050265136) (lf 1753240))) (node (node (node (lf 1188959098322862084) (lf 13893107776) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 90673421238059478307602444) (lf 778319) (lf 3227913)) (node (lf 1946329093) (lf 8855301943827497287824) (lf 140202699579551) (lf 3408193)) (node (lf 2214846487) (lf 4094009373) (lf 130857723322538) (lf 3219847)) (node (lf 95119098552483) (lf 7121298999747529801888) (lf 1007667) (lf 14362574876))) (node (node (node (lf 95117487743109) (lf 1597540) (lf 95117487743109) (lf 95117487743109)) (lf 3154468903) (lf 132506252353681) (lf 3244315)) (node (lf 118209782161559) (lf 1499191) (lf 59930162520101) (lf 3244369)) (node (lf 14966841503) (lf 35738356244511) (lf 1080994218401956012) (lf 12214919222)) (node (lf 88859811120685952352403462) (lf 112713432342661) (lf 8255135803) (lf 15033761832))))) (node (node (node (node (node (lf 155653) (lf 100067101294636) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 127008023060679) (lf 15839494332)) (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 11879702699) (lf 680005) (lf 3178785)) (node (lf 101715631349911) (lf 11437512784544503578662) (lf 13134550210374361710628) (lf 3359067)) (node (lf 1297054836638056464) (lf 69823350956079) (lf 69826572574767) (lf 1597575))) (node (node (node (lf 872488965) (lf 12214362166) (lf 872488965) (lf 872488965)) (lf 6789194545579406164104) (lf 876611) (lf 140203706269886)) (node (node (lf 1140957193) (lf 16107044943) (lf 1140957193) (lf 1140957193)) (lf 62125695672361) (lf 6376087579) (lf 3195179)) (node (lf 102815008792731) (lf 105565532897448) (lf 62129454243941) (lf 3391851)) (node (lf 123708011454617) (lf 140200686117039) (lf 8855513644349823500462) (lf 10470227996))) (node (node (node (lf 7231862348606289805445) (lf 13893058618) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102815948431523) (lf 14832771277) (lf 3326211)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 1008927827197264028) (lf 3408183)) (node (lf 103914386186389) (lf 104466155389082) (lf 128108541313192) (lf 3391859)) (node (lf 55528088969251) (lf 11806492703664705601584) (lf 132506789224625) (lf 17046896766))) (node (node (node (lf 110512261111941) (lf 131954281152576) (lf 110512261111941) (lf 110512261111941)) (lf 130303739076749) (lf 1958095) (lf 3244303)) (node (lf 86321931657349) (lf 3959873587) (lf 123709958095056) (lf 3227975)) (node (lf 4228112407) (lf 103916399599773) (lf 62129722662957) (lf 3441023)) (node (lf 94569275629700) (lf 869298094524989600) (lf 974951) (lf 139648446742556)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087637548) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 128107132035271) (lf 69827243663455)) (node (node (lf 253969) (lf 1753288) (lf 253969) (lf 253969)) (lf 11745452199) (lf 761877) (lf 3326241)) (node (lf 828750302635278484) (lf 105015777091735) (lf 108203214782563847118798918) (lf 3342687)) (node (lf 123705863954589) (lf 69823216705591) (lf 110621361578709332567638062) (lf 1753095))) (node (node (node (lf 2483200005) (lf 13893025846) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 1679555) (lf 8658083905)) (node (node (lf 3288604689) (lf 1835222) (lf 3288604689) (lf 3288604689)) (lf 62126769446953) (lf 14832853147) (lf 3440941)) (node (lf 102815008776339) (lf 67624059232299) (lf 62129454243881) (lf 3309933)) (node (lf 1335331) (lf 140200551866551) (lf 1974385) (lf 12483493946))) (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 13758931085) (lf 3457285)) (node (lf 10134659219) (lf 106114751733905) (lf 140202833862875) (lf 3359035)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 7315742763) (lf 3375481)) (node (lf 55528357437477) (lf 11806492703664571285536) (lf 1085498367650955440) (lf 102265050841116))) (node (node (node (lf 110512261243017) (lf 1597519) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486540) (lf 132505178579145) (lf 3391763)) (node (lf 30238650327059) (lf 4093943829) (lf 123709957996704) (lf 3162443)) (node (lf 12819112095) (lf 12953559213) (lf 16175177963) (lf 10469212167)) (node (lf 56627600613411) (lf 811075) (lf 7986798647) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 14362705964) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 1044945627757707400) (lf 115457138711704186634616894)) (node (node (lf 647199) (lf 16107765872) (lf 647199) (lf 647199)) (lf 16040583343) (lf 14899929286) (lf 3227943)) (node (lf 1269787) (lf 104465954168982) (lf 131407143297191) (lf 3391845)) (node (lf 88521223381137) (lf 69823216672799) (lf 132507192090799) (lf 819207))) (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 32438613270563) (lf 1925315) (lf 3195139)) (node (node (lf 14026940557) (lf 17047404670) (lf 14026940557) (lf 14026940557)) (lf 97318524526761) (lf 6241869853) (lf 3260721)) (node (lf 1286173) (lf 94905178124558541550600218) (lf 7047258153) (lf 3285391)) (node (lf 87650737709102135901454371) (lf 140200551833759) (lf 70926084186161) (lf 1638552))) (node (node (node (lf 1630343) (lf 13087801408) (lf 1630343) (lf 1630343)) (lf 59927477755949) (lf 8707854109071898083468) (lf 3547567)) (node (lf 1220629) (lf 7084346957107568115856) (lf 140202833862815) (lf 3277117)) (node (lf 8117414155484147122316) (lf 4362575917) (lf 16040960235) (lf 3473785)) (node (lf 3020201989) (lf 106115691389105) (lf 974899) (lf 13423050780))) (node (node (node (lf 24740957888517) (lf 1835075) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 132506252353737) (lf 3293463)) (node (lf 118207768879251) (lf 169328146415636) (lf 6778806307) (lf 3293515)) (node (lf 14966579355) (lf 1564735) (lf 16175177901) (lf 11543085063)) (node (lf 56628540203047) (lf 6778626117) (lf 8523833435) (lf 11274936360)))) (node (node (node (node (lf 1597587) (lf 131952938975276) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 630851) (lf 140203773386943)) (node (node (lf 1433745) (lf 1835087) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 122060220711062) (lf 3375401)) (node (lf 50031738724379) (lf 106115288719529) (lf 127558852591782) (lf 3359079)) (node (lf 123705863938193) (lf 140200686117051) (lf 140203773485287) (lf 16107044871))) (node (node (node (lf 13221601413) (lf 12482797626) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609451) (lf 7315529805) (lf 3260675)) (node (node (lf 11879587985) (lf 17047486590) (lf 11879587985) (lf 11879587985)) (lf 132503030849705) (lf 14832853149) (lf 3473717)) (node (lf 85837127663781805736230924) (lf 104466222637226) (lf 128108608430249) (lf 3457393)) (node (lf 93469629776035) (lf 1581121) (lf 111225898279995991730552880) (lf 1835160))) (node (node (node (lf 84122371432581) (lf 14362869824) (lf 84122371432581) (lf 84122371432581)) (lf 130304007577771) (lf 909391) (lf 3326217)) (node (lf 1946329093) (lf 450611) (lf 8265145767599913156766) (lf 3440961)) (node (lf 4228128799) (lf 11658630518499585654812) (lf 1941613) (lf 3416479)) (node (lf 95119098552453) (lf 869299194305118384) (lf 811091) (lf 15033663516))) (node (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 7449468971) (lf 8855378520966094717072) (lf 3293467)) (node (lf 118209782145171) (lf 30239992635415) (lf 55531981545509) (lf 3260753)) (node (lf 8191210140627843104918) (lf 69823350956091) (lf 1957999) (lf 12482723847)) (node (lf 96218610196643) (lf 109964384813188) (lf 1941725) (lf 11275108392))))) (node (node (node (node (node (lf 286725) (lf 102266124582956) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 7896134315035445444742) (lf 2089087)) (node (node (lf 918820095555379332) (lf 17047249022) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702695) (lf 679957) (lf 3211553)) (node (lf 101715094462601) (lf 11437512784544503578646) (lf 13134568224772871192612) (lf 3211615)) (node (lf 1297071879269629968) (lf 69823350956063) (lf 69826438324327) (lf 1638407))) (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 876635) (lf 140203706269886)) (node (node (lf 2214731785) (lf 16107823216) (lf 2214731785) (lf 2214731785)) (lf 35737416605713) (lf 6107586587) (lf 3244331)) (node (lf 120407194837147) (lf 101717040758936) (lf 7047274597) (lf 3178861)) (node (lf 123708011454609) (lf 140200686117023) (lf 9372026984762365821102) (lf 11275534376))) (node (node (node (lf 73735) (lf 14362820666) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 15906513101) (lf 3350935)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 1826911) (lf 3424567)) (node (lf 121506572230805) (lf 1548349) (lf 131957033337000) (lf 3424627)) (node (lf 3020202019) (lf 11806492703664705601568) (lf 1085498367919587536) (lf 92369446043676))) (node (node (node (lf 92919001391241) (lf 139650862661696) (lf 92919001391241) (lf 92919001391241)) (lf 6936768500368374268044) (lf 1712209) (lf 3260687)) (node (lf 83572884127876) (lf 3691405347) (lf 1013431976714698912) (lf 3260743)) (node (lf 6375596055) (lf 12685107373) (lf 59930162339885) (lf 3539327)) (node (lf 1368103) (lf 565315) (lf 974903) (lf 94569274638376)))) (node (node (node (node (lf 1106053) (lf 13423181868) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 128106595147913) (lf 69826438225983)) (node (node (lf 385041) (lf 1835208) (lf 385041) (lf 385041)) (lf 12819226795) (lf 565269) (lf 3359011)) (node (lf 828746454143238280) (lf 105015642742935) (lf 108203214782563847118798886) (lf 3514795)) (node (lf 106113677910169) (lf 69823216705583) (lf 110621361574202983892762670) (lf 1753223))) (node (node (node (lf 4630683653) (lf 14362787894) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 1794253) (lf 70927023743041)) (node (node (lf 5436088337) (lf 1753188) (lf 5436088337) (lf 5436088337)) (lf 62126769446929) (lf 14967070875) (lf 3457325)) (node (lf 120409073901723) (lf 94902964506261946789871642) (lf 7047274537) (lf 3162479)) (node (lf 2617548835) (lf 140200551866543) (lf 62129856946225) (lf 12886147136))) (node (node (node (lf 1122439) (lf 131953878499386) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 15906611405) (lf 3482023)) (node (lf 10403094675) (lf 132504104607913) (lf 123710025195679) (lf 3391803)) (node (lf 8117288054694580748428) (lf 4094124077) (lf 7449960491) (lf 3408249)) (node (lf 2751766533) (lf 106115691421881) (lf 1085497268139327664) (lf 105563585773596))) (node (node (node (lf 7379454313395251101828) (lf 1695939) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709974640019669132) (lf 114912724066449) (lf 3211543)) (node (lf 10256632915856606773254) (lf 1387141673934684180) (lf 123709823778976) (lf 3195211)) (node (lf 14966595743) (lf 12953559197) (lf 132507057873069) (lf 10470088732)) (node (lf 30239724216359) (lf 1614019) (lf 1056873) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 15033794604) (lf 1204359) (lf 1204359)) (lf 10920940888539839889416) (lf 1044949476249747592) (lf 115457138711704186097745982)) (node (node (lf 647215) (lf 17047289982) (lf 647215) (lf 647215)) (lf 1450033) (lf 122060220711062) (lf 3260711)) (node (lf 32437673631771) (lf 101167352037526) (lf 130857454854342) (lf 3424613)) (node (lf 106113677893785) (lf 106115691405495) (lf 140203907735783) (lf 1106020))) (node (node (node (lf 13221568645) (lf 131953610063926) (lf 13221568645) (lf 13221568645)) (lf 58827831877675) (lf 1925339) (lf 3219847)) (node (node (lf 10805715081) (lf 1835108) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 6241755165) (lf 3375413)) (node (lf 51131384569883) (lf 94905178124557991190806554) (lf 7584161833) (lf 3309935)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 111225898279995991999184976) (lf 1245263))) (node (node (node (lf 1122313) (lf 13423345728) (lf 1122313) (lf 1122313)) (lf 59927477723173) (lf 663631) (lf 3383707)) (node (lf 1946329107) (lf 8855234388183685070992) (lf 140202699612375) (lf 3350935)) (node (lf 8117414157133615890572) (lf 4362575901) (lf 15906726059) (lf 3539321)) (node (lf 6778363941) (lf 106115691389089) (lf 1007715) (lf 10469629980))) (node (node (node (lf 9887797112474236461060) (lf 1835203) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228259887) (lf 123709085524113) (lf 3326231)) (node (lf 100615985504407) (lf 1387141673934684180) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 12819095703) (lf 35738356244535) (lf 132507057627309) (lf 11543830572)) (node (lf 88858040197222780681601030) (lf 6778560517) (lf 8523833403) (lf 13892911144)))) (node (node (node (node (lf 1597603) (lf 139649520484396) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 745551) (lf 17114710238)) (node (node (lf 1433759) (lf 1835215) (lf 1433759) (lf 1433759)) (lf 62126769446959) (lf 122060220711062) (lf 3408169)) (node (lf 10404224882845128286226) (lf 106115288719513) (lf 1071984270166769830) (lf 3408231)) (node (lf 123708011454621) (lf 106115691372719) (lf 131407411994799) (lf 16107233392))) (node (node (node (lf 11074183301) (lf 13087752250) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318601250) (lf 7315497029) (lf 3285391)) (node (node (lf 14027071633) (lf 15435874404) (lf 14027071633) (lf 14027071633)) (lf 132504104607919) (lf 15101305037) (lf 3506485)) (node (lf 88521223397525) (lf 104466222637210) (lf 132506789159081) (lf 3482023)) (node (lf 1351717) (lf 35738356260913) (lf 111225898279994892218925104) (lf 1245284))) (node (node (node (lf 92918464454789) (lf 15033958464) (lf 92918464454789) (lf 92918464454789)) (lf 130303739125901) (lf 1712335) (lf 3195149)) (node (lf 237589) (lf 483379) (lf 9371950412022486253726) (lf 3522881)) (node (lf 6375612447) (lf 106115557187757) (lf 62129722712165) (lf 3359103)) (node (lf 94569275629730) (lf 869299194305118368) (lf 811059) (lf 10469802012))) (node (node (node (lf 112711552868493) (lf 15436636262) (lf 112711552868493) (lf 112711552868493)) (lf 4228243495) (lf 8855446076609906966672) (lf 3440925)) (node (lf 7896026205551422750854) (lf 34638307581975) (lf 59930162274341) (lf 3342673)) (node (lf 1318945) (lf 35738356211759) (lf 69826572574827) (lf 12483354682)) (node (lf 100616656707747) (lf 112163408068740) (lf 1941693) (lf 126455112319016))))) (node (node (node (node (node (lf 548869) (lf 105564659515436) (lf 548869) (lf 548869)) (lf 127005875298467) (lf 8486430125394151096454) (lf 70927023825007)) (node (node (lf 918828891648401540) (lf 1638479) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 5570600981) (lf 3244321)) (node (lf 6789122479188201341064) (lf 11437512780695877238806) (lf 13134568226422339960868) (lf 3277151)) (node (lf 88521357631641) (lf 34638576148527) (lf 69826438291503) (lf 1638535))) (node (node (node (lf 2483101701) (lf 13423263798) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 140203706269886)) (node (node (lf 3288473609) (lf 17046683727) (lf 3288473609) (lf 3288473609)) (lf 62126769446957) (lf 104576584825608357357961242) (lf 3260715)) (node (lf 102814874558611) (lf 105565532782744) (lf 57731273498665) (lf 3195245)) (node (lf 7084274890716363292816) (lf 105015911309487) (lf 9372026984762097385646) (lf 11543969836))) (node (node (node (lf 188423) (lf 15033909306) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 14832738501) (lf 3416479)) (node (node (lf 1812127763) (lf 139654083887216) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 1576312102422429726) (lf 3473719)) (node (lf 88521223348365) (lf 4362575931) (lf 1925227) (lf 3539315)) (node (lf 6778298403) (lf 96718788228421268288176160) (lf 1085498367919587504) (lf 94568469331996))) (node (node (node (lf 110511187435657) (lf 1638467) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486564) (lf 1513254010252525584) (lf 3293455)) (node (lf 85771907383428) (lf 3691405331) (lf 123709958095008) (lf 3293511)) (node (lf 10805829787) (lf 12685107357) (lf 13429734148749316948012) (lf 1245191)) (node (lf 25841275035683) (lf 581699) (lf 8523800679) (lf 100066832859176)))) (node (node (node (node (lf 1204357) (lf 11543371820) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 1044949476249747652) (lf 115457138711704186634747998)) (node (node (lf 647185) (lf 1638500) (lf 647185) (lf 647185)) (lf 16040452267) (lf 1531274456344330260) (lf 3522851)) (node (lf 828750302635278472) (lf 855785096552431766) (lf 108203214755541699262988326) (lf 3309923)) (node (lf 123705863954585) (lf 69823216705567) (lf 132507192090855) (lf 1835015))) (node (node (node (lf 78582687194285503361908741) (lf 15033876534) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1400875) (lf 1925325) (lf 8657969217)) (node (node (lf 5436219409) (lf 15436791910) (lf 5436219409) (lf 5436219409)) (lf 91880723694654925561987088) (lf 122060556427418) (lf 3522861)) (node (lf 981871590655615122) (lf 94905178124558541550665770) (lf 7584161893) (lf 3211631)) (node (lf 2885984291) (lf 140200551866527) (lf 62129856913457) (lf 1245251))) (node (node (node (lf 1237127) (lf 139650460008506) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 14832738445) (lf 3490053)) (node (lf 10403111059) (lf 132503030800529) (lf 140202833862871) (lf 3522875)) (node (lf 8117414157133615939732) (lf 4094124061) (lf 8255266859) (lf 3424633)) (node (lf 6778331173) (lf 106115691421873) (lf 1007735) (lf 10469531676))) (node (node (node (lf 1155085) (lf 1753155) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 132506252353741) (lf 3227927)) (node (lf 1252017190627065862) (lf 169328817618980) (lf 6913040483) (lf 3244363)) (node (lf 10671579287) (lf 12684992669) (lf 15906726061) (lf 11274616839)) (node (lf 56628003282983) (lf 1630403) (lf 206716776923240) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 11543543852) (lf 1335431) (lf 1335431)) (lf 10920940892388331929608) (lf 1044949476249731208) (lf 115457138711701987074490430)) (node (node (lf 9961593105864873607174) (lf 1753167) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 14899929238) (lf 3309863)) (node (lf 32437539397651) (lf 855785096552431766) (lf 130857454854310) (lf 3457381)) (node (lf 123705863938201) (lf 106115691405487) (lf 132507192058031) (lf 15435874311))) (node (node (node (lf 10000375941) (lf 139650191573046) (lf 10000375941) (lf 10000375941)) (lf 10994520702001000833058) (lf 1053962173398220994) (lf 3227907)) (node (node (lf 11879456905) (lf 15436873830) (lf 11879456905) (lf 11879456905)) (lf 132503030849709) (lf 15101305051) (lf 3391797)) (node (lf 85835946946058649289785356) (lf 105015911211163) (lf 132506789404873) (lf 3342703)) (node (lf 11476967587) (lf 9371810785588483047582) (lf 111225898279995991999184944) (lf 1695896))) (node (node (node (lf 22541129293829) (lf 12885549120) (lf 22541129293829) (lf 22541129293829)) (lf 90671650296583557193433100) (lf 647239) (lf 3211529)) (node (lf 172051) (lf 8855301943827497320592) (lf 140202699612319) (lf 3375425)) (node (lf 2214846491) (lf 35738221912093) (lf 16040943787) (lf 3187075)) (node (lf 6778298373) (lf 106115557171377) (lf 1007699) (lf 13892812828))) (node (node (node (lf 86321394720901) (lf 819267) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 132505178546321) (lf 3195163)) (node (lf 118208171548823) (lf 169328817504276) (lf 59930162520133) (lf 3178833)) (node (lf 14966579351) (lf 35738356244527) (lf 15906480301) (lf 12214255623)) (node (lf 88859811084653856798556166) (lf 11953940561512599404548) (lf 8255266875) (lf 14362673192)))) (node (node (node (node (lf 873787397950718084) (lf 102266795671606) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 876623) (lf 17114710206)) (node (node (lf 927837191354318982) (lf 819279) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605737) (lf 1794139) (lf 3457321)) (node (lf 10404368998033204142098) (lf 101717107875993) (lf 130857387475110) (lf 3457383)) (node (lf 106113677861009) (lf 106115691372703) (lf 140203773485231) (lf 17046683655))) (node (node (node (lf 13221666949) (lf 13423296570) (lf 13221666949) (lf 13221666949)) (lf 96218878664867) (lf 7315628109) (lf 3293443)) (node (node (lf 14027202705) (lf 16107044964) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 15101304989) (lf 3522869)) (node (lf 88521223397517) (lf 855787295844155546) (lf 131957033582792) (lf 3539313)) (node (lf 24741763391523) (lf 70922862583857) (lf 132507192107217) (lf 15436284006))) (node (node (node (lf 92919001325701) (lf 12885721152) (lf 92919001325701) (lf 92919001325701)) (lf 130304007577765) (lf 1695943) (lf 3162383)) (node (lf 172037) (lf 417827) (lf 123710025212113) (lf 3547567)) (node (lf 2080595991) (lf 106115557187741) (lf 59930565189677) (lf 3383707)) (node (lf 92370051022980) (lf 869299194305052832) (lf 13651140118577370775602) (lf 126454307012636))) (node (node (node (lf 95118293049477) (lf 16107044931) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 745555) (lf 3473693)) (node (lf 101715094462613) (lf 65424633159703) (lf 13134568226422340206660) (lf 3391829)) (node (lf 35736342749213) (lf 35738356211743) (lf 69826572574823) (lf 12885426183)) (node (lf 127004935774371) (lf 1630279) (lf 1810621) (lf 131952670539816))))))
set_option maxRecDepth 524288 in
private def p2255490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ec09087a682f70bec07480a1004e0094014805512a224ac42a8943063e20844c186bb0c9a1c5c0bd853b129321844b5885e9273076415981fb044d05ee02a8029004a009c05080e902262544495885505f6250c18f88210bca0b6c4c186b50caa1b0418183730f02216442e8939013e063c0bd84d110b524e60148025004e24ac49c898510bd24e64a882b31256215401480250042015401380a101d20bec4a1831f1042260c42e86bb0c9a1c5c49c894d1291250e4a185210a7a14ec431886110be13bc2f1896b0e221c5c32a864d0e361aec286857f10ca260c4c38820931307f418a49878f02216442e810f031e027c4c283b1061d250e3c0885910be250c04f82b304562616101820110c225ec410494f83f6088a495c0e900aa24ac4a7498385b60bca4b5c4ef0a4a140a495c95101d202840138025005201544b585210a7624aa4c0c3a10c3d25de1cf831292570c8449382bf12ee1e44495889d013e06341cf89809257249c49549778642249c4b6892b925620bc45b82db09de25da4c0c36b07b125fe00f897d87da0fbc209497b85b625e6277852512ef0bcc4b9c8e70a0525ae15f8321045601444b9896a92eb0b6c1814973864208ac4938969040622dc41782db05e61aec39e892b09de149438b850292e309941338451010925be1cc809e92db08044b6486d850e11f60b5809e88570fb41f7842b10da11f4208496d873a0c3a4b5c10f031a259404f49698572080411549678c9a1aea4b2c45d08be10524b1c73d0d59254607480550242201c19088d7924e2052389c8d70e2524de15c809e8ce71d6c3894121814e02940458027004a008c001800106b20bdc35c86490cfa1aac09d825904ae10fc09085058c6a19b407742ff845a08ac0da81e085f7029c0528057011a022c0138025123e0bf417d850512a224dc17f46418c8219ca4b0c415082611041fe42ff80ae1fc4045808d123e0bec17f80e9014e009c01280290046015401080050006000449e87e50ff60bcc35b86bb0c8e19343a6871712c2148428184ef03ee1a5431e867101dd25863f587f90ff61fbc4af87ff0a5e256a4afc2c712bb11cc20b85cd0aea0ff24adc5ef0c52200447f87f692a325440128027014a029c045808d00ae247c17e82fb126d256623985cc91ff133c24b48ed8a5e18bc2f788ed07911b7636e88ff0bdd25460118029004a009c02b80a70116023448f82fb0a0a24f44a887b30f4e1eb415f87bd05e61aec35e864d0ca21c5c380895312af1eec4ab87c10a5e141c281855b0bb6123c1b584b10c05255e23989558ae617324a9c5210a76140c27787be92a301540118029004a009c050805701d20794045808d123e008405382fb0a0a24f449c82f30d76193438b894110aa253e190810f034622324a0c9410642253c290853b0a0613bc430494f92820c844a2c85d129a25144a4c94910c52536297850309de218442d894b8806146a4a4c853128f11cc20b83fd089217324a0c9410a4214ec28184ef10c2043c0d188b6928308ac4a088590f02201c159809f1287043c0c7885c92830afc4a0493d86b20bb412b89218d721d443554505811a015c490893d0116247c17d808d00ae250c01380250052001400082f30d76193438b8504928b251415f82c310c5251640382cd1035141628185050a9608e435186350d2214940fb4943800a000427784f103ee08e44918690928304cc403894103c20064073810c928320443ba82230572027c0c6810e927b015c3fd893d0f7924de1aa8937127524fe46986d8927b022c0468057123e0bec17e80a7014a009c01282f30d6e191c36c893912770d541e0493981d2015442f83211255248e3ac86a28243023400286a31246048249bc6d90c8e1adc176493588e61052490c08b0002000c49080ee926714a42f7493188e613b238ac7510e2924be41e877d003d24b61908926924b2494087492b821e24a642f81a311691a9e39986a6924f068c08749218116023402b891f05f6029c052808f004e009401180070cda18d43768920924b1fac0d187f89247109408d823c82431bb433b808f0116001c0018121046a109a490c35905da1ae4324867d0d5604ec12c843f0942152c213491f800a000c00080ed03ea19c43998694923b05cc097491b8716184a364c097084e19843ac86ec8ca7194c364475d8ebe1d7248cc7510e9d245e3b186c58ea21b1248ac4650b71244e0f8850c8d7f194c35f49118342027a3a0c7410bbd243e166818d07c12436091833c921717ac28685dd060d242603d826e8cd3025c3228668920f0724177490583aa0bba481c12b003d24060c881a5013d23fe329875491fb0a542e648fb839e0bba47cc6510e0106de137826b036e093a47bc61d0b2a1e1c4448869080e124c44548f58bd613bc0e581f10a021434479c71111e31d7c38d48ef8ebe1b02476c74f0ea21b6a475c00b012e18cc3ac866091d3002c31bc6390c6d239e35d88e58e7a1c5a471c2db05e1238632986dc8dff1d6c37f48df896e12f421b48dd87e6236e00584270c6e1d2437748d98c921ae246bc75b0e9923563a688d38eb61ada358c65f0eae1ac2468c19b0316027a467c369033a0f7a2c0c539040a08aa219c433003d07ce0f985810a19233646688bd0a5222fa466c52f0a4a230a465c8310a5e20d2464c2a70785) (q (ReplayFast.packedGroup 6 0x886190831f1042260c35d864d0e2e201c3c088591366027c1598241067625c41488221128a217a076c02100aa008c01280270142029405380e9023a0bfc0768781124e1e4209bc2dd069e0bb2076c02100aa008c01280270142029405380e9023a0bfc0768345069e0d644d68639026d19f61cb896e826f04dc46b8806894309041cb833a826f04344a189a881db008402a80230052009401380a1014a029c074811d05fe015c046808b000a000c00081370cfa19fc324864d0d721ab44c182f501da247c16e866d0c6a1a8c4d6823d021e043431c84a11287006c073463990b2249c44e44a19286128440181670c71128617d89b10942027c0c683a9135e201a4d8c82110060f444d7c257045e0d0a4a1c9a906ba250a4d6c839124e211a17fc2ff063e26943e8876d0fae1f244c186b70c8e1b644d68345068e0d4c3e587c71362027c4d7833b067a090c48149af86e60ebc4d749b382ce0bea4d8c24106760dcc1d689af879218ac3f149ad93061ae432486ab0d6e191c36c87d70eda1f440d483c10c5e18ac1b983750fb61f843f187cb0a7a11cc4aa87c704ae0964117855b068617342e282bb0b22027c46f816709d926ae066801f03b2090c19d897102e2269a17fc9a5135618bc3f0853d05fe043a4d5c7d70eda1f440d48345068e0d4c3e587c71353043c08682fb02ce03344a7c09f003e0acc0ec894e85f70cf41a0816b05f5269e159809e934b0d544cd471b8a7a1c6a4d1c5990c3d050e070801f048e0cec0a1834283f714f40fd49a1921a027a4cfc3ad067526760ec8264933704dc33e86490d720bda31cc09f094308041d3830e85db04dc17688d90cf908f612b82590a9608f2090c1a907920d141a38373067a1eaa08ec4a10242022c0138025000600044c182f301da0b74337811d0c7219e2250c6bd0ca21c04250467788e6065c252c4bf09d91286090808b004a00a4001800101de19b431a8677023e1294250848e9333043c0cb888c932f25a44b549958fbe25ac3ee42ff92ca1db43ed8473031e255417f809e932718bc45c499186a60d1c402498f87460e9404f498d872a0c4a4c5c195021d261e100809e930b0d9c19e497b87560c4a0fdc10d021e03840c3801f013e07ec15d822a85ff0aec17f4977832e043a4adc6b70c8e1b641e4849b86e60cf217dc28d013d05ee267849a8243048402b817b0f4a1fc40748027004a00a402a82fb0fd6256c29b87fb0ffa25ac38b864d0d76260c3f3831d1249256e0bd805700aa009401380e90fe21e9417d895a92bf17944bb46e591aa17ba17dc12100ae05ec3f880a7014a009c012802906aa0bec17b862f0d761ffc32685370e2e1fec4b587fc824325ec0bd80570dca1fac3f887ef00aa00843fc812112be1f924bdc17b00ae0154012802701d21fc43d286e512b7256c3ff49778bde23544c1495b8fd61fe4492831d0fce17944c186b70c8e1d344ad85290ffa24ac3fb46e582f6015c37287ff00aa009401380a5014e1fc43b887f50fde0d5409082f705f61f9435b862b0c8e1fe440086d90ae611cc1e085c5082a0dcc2ca8621099e1022372c025004e0294053862f05f70d540d4c3cb127e0bda0bdc2fb011e022c0138029000e000c00081a90f6605ec290853b0f7e1b943de4955858625520d3c4e309da05b40d3494787660c4a49dc205045105ee0d487b302f6029c0528027004a0d5409082f70f4e1adc32386d9079618bc3dd87c10e3715cc1618958835305ec05380a5004e0094014835503521c6c17b86b70d76191c32686d90e2e0f2c317888f112625ac29c88908e3706a43c3888902f60d5405380a50142009c012812105ee203435b86470db20f2c317862b111a224c44a8573058623dc2e384d30b32027a0d4c17b06aa029c0528027004a00a417b86b70d76191c32686d90e2e0f2c31781a90a7a14ec4bd41a982f6029c1aa80a5004a009c17b86b70c8e1b641e5862f00aa06a4029879d126a1e420d4c17b06aa02940128023004e0bdc35c86490cfa04ec25880a70d6e191c36c893b06e60f2c315862f0d76193438b812101d202840148055004206a418f871b102a22e4417857306ea180c1b288468e37008402a8029004a009c05080a501d205ec090835505ee1aec3268717014e1adc32386d9079618bc315893b06e6008c35c86490cfa04ec25881a9063e044c4a3871b103620744b5881912bb165430f494792ca257404f818f09da11cc4a3495d92fa0acc4ae894786e620d41ba8977109906a608783bb0266251c0d488bb02da18824a3c965031e027c4a382b30576206a4a3c97d0456251c101897b917e25ac461497786ca0cf238dc121102d1b962f184ef0a061c4432a871b0a1e03bc20086710e661b924b4c7170bde255e3268752885310a422e845f07fa10424a8c375078124ae20184988dbb1b741e5417b85f603a40138025005205ec3d987ad1256148429e853b0f821efc3de85e309de25ac38887170caa193438d86bb0a1a260c2bf87a90f860c6c4a6c3a1062524ae0bd87ad129a0c6c3d48029004a009c4c186bd0ca21c0435d864d0e2e24ac15f87b312ae1ef24a6c17b0f5a24ac15f80550052009401380a101d20bec3db876904561ef44a6809f12a225dc3d449518bca0b6c4c186b50caa1b04181837306d60f6a4a6c96904061ea44bd87be9257) (ReplayFast.packedGroup 6 0x19c431e8695000e0d343f281a906e60c0c0fb896b0ff5001e0008003011600a4012805701da03a43d2819501de19b431a86ed0d461fdc01080a10fde1dc43fa836d047a1fa408e80a7011e02340138023000e001421487e504b2095c2a5823f06620dcc1c588010c3e0f7c24b828909b2027a214c25103520dcc19683310a9e08e20d4c7710fea1fe425f88cf09ce0ad4268809e828f1dc43fa87eb0646051c0d4834706a61fa43f2834505db04fc04f81fb82460ea419e41478c5e1fe433b87fe826f1dc43fa87ef134a04dc3f587e9063a19f41b087e706760cf416d822f127a051c3f2412182421f144bb87f8827f09040fd4121934a2492076c0ed0046009401380a502421eb408e813f06c20db43d581370f4504fe076802100aa00a40128027014204843d687b70ed21ec43d982ed08521e8c11e87ab05ba04fc29d87bf12f21ef209fc7b10ed21edc21487a3047a1eac16e82f30d76193438b813e88531edc3b487b1069e0d643d587a70cfa0cec19e81478482090c0a342ed81da00840118029004a009c05080a502421eb43db87690f621ecc08e899b0f460bb43de89530e2e193435d82f505ba08f43d542ed81da00840118025004e0284052811d02421eb44cd87a30f6e1da43d8823d0f560b7417a86bb0c9a1c5c076802100aa00a401387b3027f04fc3dc423d8cfa0cec19e81270246007c123809e8443100c24e41479206027a090c0ed0f66047405380a50142009c012802300aa008409041438dda109a09fc7b10f7a25844b584030f7d04863db87690f6226943d1813f068a0d1c1a987ab0f4e051c09081230286027c290824112be1ea40fdc3a7067504863b487b706820cf409082410db2027c32383a90d6e260c3d441478c5e1eec38d87c08287048c093809f1272007a09fc7b70ed206a417b862f0c561adc35c87bb0f821f0c32386490a7a11cc36c86ab12aa0f043d3837304b2156c2e682bb013e134c310413d8ca21a02076c11d01d2029c05280a1004e00940118055004203b409e8855064204fc4c587d2827f04dc41f885506421e1c4448869021e063404f896d104e0b6c176834506b226a4406413d934a1f4c4cc831f104e260c35b86470db204f441f8787111221a40a1834506a604fc40641438f0e222443483c106e622340cb83670286042209ec34712a103b6076814701d2015409e87810642262a0a0c3ad075e027a09ec0e90142009c012802900aa00840a0813d063e0c8441089830d76193438b885b1256252209ec429021e065442c81fb100e0d3409e88388283015405080e908520084215831f0642208442c8221065208f44038363027f05040848187013e0904159813f068105061b180e1003e07641218141068110ae02a80a101d2043c0ca8859027a0882214c853125a10aa110c0e900aa0884214832110ba216c0cb84bf09ce13b4267847310ca18a4431442992ee10a2110c221087e0c8442e443f81d20154214c10f032a2172110c11d01d2029c047808b004e0094014802300aa001c001800112ee0c7c19082f7104220e435a86b90d7a0b6c4af84bf0caa192432886cb0d561c04077885b0cda18d437682210c060dbc403825704b208d411f833106e60e2c43282ff899e188211fc5d70bf2123c21f84268443156c12c88070ae6217c2978862828f03b401080550052009401380a1014a029c0748146827f049c09f86228283048c0a08221013d050e0a189a083f7043c086818701c2253a09ec3670279051e0a3831f03f60d4c11f87750ef20bfc31787910e361e7217fc0530f06257c290896083f706a40fd862f0f2219dc3ce423f86a60d140a3831f047e0bfc4b2882b0a4214f44af862f11490bfe17f8123030e0424070867f085218bc315846b003e0d0419e8243075e207233fc8251006007c322c243068110a64ad898285ff027c32282ff0c5e18ac21483ad103a22ec38d88c68c8b20944178803032e0acc12083410212049c0a08623933a007a17fc98312be1adc290864712fa1b641e4837306760cf41238127003d08fe1a383451322211c0a3831f103e260c35d864d0e2e210c41e8197097e0424070801f108a08fc04f84d109cd08fe0ec823f056624e413385210ab6141c42441fb828e0c7c0d482f70c5e18ac35b86470db20f041b981fb06ea0bfc4c28123085211842318623115110a604f862f08d610a40a18505832e0422235c97d0a7a2202214c62b132621d445d853d05760d9c2cc85cb0b8e0cf419d846b0aaa04a421b42ff908e19dc42641fb905e19dc41a414792ee07ec3c8834512ee043c086818701c2051c17f842b085204f6087810d027a0bea215c97d0a7a10aa17fc347068a20f44218991003e027c0ec823f04430acc13241fb92ee06a44c988750f2222740fd40ed823a03a405380a50142009c012802300aa008417f80ed044108f6053808d0116009c0128023000a000c00089830d721924355823d0a0a1a8a110c0e90142009c012802900aa1f3419087d70eda043c110818d1306027c4b687c88c73191437a42218d76193438b87d912562652076c02100aa008c0148025004e028405280a701d2047417f80ed063e0c8441085e505b6260c09b82ed0d6a1aec41c834506b2195432686c10e2e18e411081088c73201c429878105b621644d5833d06e60c0c0f2894110bd))) (q (q (ReplayFast.packedGroup 6 0x17ac0f9490f8642243a3c1c53d136d1a560d189308b1b15bc3c141478a4a051a09bc3ef026d0016171800483f301240fc41f5809207d20fbc04903ed13d61f584f48b17116c2c543f787ca0fda2c4c45b0b11131e22d858c88cf11642634059808a0162200c04b0801118e22a846681df011c077442988c610a223dc4610d2901b6026806c88bb117423d40fd809e03f2106c0510419168e23185a28417014410543fb87da0fea2d2c4630b49169e23185a689bb118426e44db88c2136a204c3ef081110161f784048b53118c2d4440787de101a126c28f04991ab60a286ac946711d404f4a3187420f82517c57f145b13bc2864a2b899e139a4ccc4031331199633280968ec319d436a87368c6718cc005405d80ba088a366c6cd0eb61d82514c0d3029d21b62998535117d1b3e36f86ce8d971d7c36540bb817621b2513c5dd0a01289626586209447177417947418ebe1d02164c2c9056e027a510c243067518de08f800b0c6e19e250fc47509c91bb621385890dda1d6439749c38eba1d2a359c6b30e661a2201bc0651386044422780370111287625486209437013c0288318943303c40734a17802a013c006804d01ce041a50ac5990b91284e07c84949423034c17589410221283e04f8a0d809e01441874a0b8a6a10aa504c06b0221281e1b18a05848a0cea345c7a5039e1ef2341c1cf117d18e621386390d15197e04b865f0eae1a0a501c57b0b8d280604d8099077127fe2cd861e93fb03dc268849493f7118422e84ea938b1df44e288448ccb1ccc332494f8bc2253a113c1bd044d27e60e7881693ef0b6c37549f589560cf24f9c5e51059278603d814a93a7274c4f043fd87da0ff24f8c37307bd27be1ae839b07bd27b6027804d0eda14143b449eb8a6e16542e549e986420f8a4f3c98f013e0ad41ef49e58806124a4f1c2f30d3e084a243c5db090e140a4c3c313062203d44c349e18b9617342268553086d277e01e80e693bb05d404f49258bc224924edc4470886103a49bc3dd07c605d449b49d9873e0e7404f49c5899e13ac23a89c493af07540e487fa93ab0b6c48349d387da0fbc20749d1899e1884275861d05261c5a4e7c2cb126d27361d883b3013d272e23a84ea939303e408749c781a60bc24e2c98f0c41270e03280c09383118c22e85ca937f14d42f7424d8aae09324dec1d9048609924ddc1d903fe26e612181ba936f0b3c4dac069045526ce03d89b280af0bb402b89b3832605524d8c273060526be102806b04551d3e2dd874f0ea21ce232cc7490cb126b62ca851492db0c6c4b649ab857e0f6a4d4c44f01091bd637a8426934b073c2988218934313bc29386b9128a14024cec2dd068e0bc24cdc2db060d11f618a8313052211f24ccc06b0825259e0e789828d3f259c34f4995839e230219cc1230671262e16282b5013d0abe15786b18d62025a4bcc57b0b911986330809692e313bc285496f91ce0bd24b2c37307c1256e16a83de92af05cc098495392ae1a7a326c64d0d3d2546102831081f703ec18a494f8bca20da377c6ef084d252631788c6928b19cc34e494381f212624a0c055043120f6067883c927b13bc2b18500927303e4189492d86e60c42492c5e31189247e07c8911863e0c4a481c0d302a9237e4b981a888a30db40ca860308a20552080c1010445235e29e85cc919f178c2f288c5047a20da378c1fd062118f6213863d0de12276041826e911307b41c38302849f0a2c0dc824e907b05bc098471b869a1c6a3c1c365048a09b238dc2dd120d1c5e0c789108e0303e418a46eb8bd607c418146c1808e012418346b98a4e07c410946b791aa0bba0f1c395067907760ee801103c51ab606686ab895604ba351c19f05960c841f0469582da1a0605d809e88d711ac3e9449181ee125a235c49108d519fe2c886508cab15ac2c785c48ca315ac2e244918fb6148424887d9080618c43f08473082a1f7429987a300d61f12324c4c90925191e07a809e8c6b132c30e42bb8576027a318c52f0fb91856102851a8a97100c28a44918fbe14943ee446b8fb612443ec85e30fbe17843f1846b099e1f842ca861c892317bc2a587e30c5618a43e687db0fc21e8c3e984730c2a1f5c3e8876d034613b446f84bd0ad61f6426885d70b9217342ab85930a7a027c03380c10c2e02241fe836b0822099c24881df0212188e00c80e68c2f00dc01d81090922104230ac7a30c2a1f4a2a5c5ef0a961f6230ac473034613aa2ebc2d1057a027a2a5c54b0fb5153e23b809e8a971f5c3b684cf0a961f8431787cd0c3a188414983a5013e069427584750fa5152e3eb87d10eda187431085990b22237c27384e302d611e404f449d88f213aa235c42b0fc617943ec87c9099e1e8c21fc0f9092d10ae31485e10bdd10a605d8289013d08fe31886eb084d08f607c892a83530b741a382ee828f13bc2804137881214ec2024121814e02941e4411d8c2e173c30a40ed8bea0cba045c5d30bb2184a02bc07b05d9008e281802191ce0bba003c195032e2172002c5e907160c12001c1a307c5000607680570f4a1fc43b887f50fde047407480a7014a0284046808b004e0094014802300aa008400280030002048409b87c5028e06541b6823d063a1fa43f382dd0bca260c35a86b90d761af432a86490c9a194436086cb0d561c5c38080ef0fee) (ReplayFast.packedGroup 6 0x157452d4ac78be61b22562c0e909292b0e2e685c5051216a2521c1cf14852b062b185b691f70b6c47d4abf8746168a55ec19915770b2c1f14ab98526168a55bc67101dd2ad60eb82f29567049c19e42cf8bd2037455942bb859e0aea559c35507021d7a558c2db07020c12557c473082d2ab61aa862b15571b941784aa983e21bac2888aa78cd61b1a552c31d01f22a944934a3389ce13b42698a32952717643084647863a276418883130412191a2afc55f15252a9618e81a300ce27641f04aa383960a8c2b189a09543167c30f4a9f86d20f7a54ec98f0c422a6e26989e695330e241c3864a952f22ec4988894952b223420188aa92130b144844a9389e228fa548c5930b91055e1bc81570789248e491872f0b11198e17484f30cc52a3e13f82770425055e0ab8330951b0a544f8488985c62222545c5910c392a261098a8783ca0c42542c76b0f9e1b22541c50d03e2207a14cc29907060f0a540c6ef0dc71b8c2004207840e145a53fc38b0c2129f62be861094f7058c0af833494f31b043bb46f78dee118a0e1c4f3038529de44f88770f261b221fbc3f70f4929d61d082fe94e714bc3fd41bf837e07a41094a71843206b410b4a5994a62964537c561028529b639784c694c315ec2ac4879898a184a3dbc37b05562982272c4c508ca13921fbca6f0f5629b41fb83450bc217bc3aa86bf05ba1c6c17887a701ba0dbc3d143f78f5629b430185f50bc217bc3a587550e9a1afc339855b0f6e1ed43b387af0f7a0b74345871b05e6140428387a701ae037c24384f107e615dc2b783f7093e0074009887894db29b43e14a6f8a661ef2536c7bb14561ee24c3c5730aee2296452801d0026006c00f48a1917e22842b8801d0026261a535c2a30556201a534c393072219820e1c1c30a0129861a383c2804f084c01382168e8f298417188228dc3115422d85ba85370a6c13e8281042613f42db43f78dea08fc32186e105d21d1c1fb4a6785320ddc1e147058e0a119a1c7c5f502ca0e3a532c15b02ba184a531c45b08b2183a530c3e907d61d0252fc2e9038613cc243874094bb17d41c685830c212966529850707e6050a3fac7f514b1296e2b086ee94b3004c00e801b0e05295e1bd8a38927b0dac49e45c18b82187a52ac57f0bce183a529c55d09e21402528c57d0aba16da1c7c38f0c25293e08984c5095d293649f82ee927b0f8c1ee839f1315216642c893c949724fc1e1486b802621aa4fcc1c913f12926371875708020bcc2858a478cd61aea522c383070a192a521c4ef0a4e1402520c57110e128fe0e58500947b154c2d1482b90560074009801b0e5928ee45681cb102528e62fa8a28946f035c06f88da946b187414986209453179c2bf8610941f17ac0f8852709de143a438c01310e1274e1b589c58ae6180a4e0c55b0c050a86150807104b126de408881b0ae21bee00986fa930f006c386493d803a006c0098726922f245c3084885822628a2440c0e9000921f62a686a980161aa411c46fb8036007437d487980361cca43ac403082121c600e801b125d21ae00e801b0e1d18de251863690d308c44754853854616f2412c1cb1279202e40587c706921f2a405c34b06ae20123f7c5e906051f462cd85148f6322d429987f88f431fcc3f688ea84cb0d8c03d8264843f079418380e90212087c085479d8cd21c2a3c4c59b0ab11e0616082b3141d1dd612181d903fa06ea3b8c39506ba0c741ec898b01ea0c4a3b6c2bf06420f623b4c2c707bd1d7e16d874305e21d6e46986c28eb3019c23b80c08eaf0b7c17088e88ea30eac19d433986ba0ad416283388e9313c43a0474789e61d0219cc67d0672027a3a2c7c5039e1f723a1c2db060915b613582650ada007400981de8e7b210c4e242ed86c60bb200fc79d003d1cee3c8873c8e671da439d472d8ef21cca393c7810e591c8e3c687268e3f1e64391470f8eda1c7a386c7950e1d1c263d0870c8e071dc438446fb8eea1c0a36ac7870df504de22f8136886f1e2436a43ef80a60fba204c45f0811101622f8404880f117c203440188ae0f9c200401d803a10da009c013086d006e00d8436803f220400f473d90ea007a39dc7b1003d1cce412801e8e5b214c00f472790e2007a391c87d003d1c7e3e8801e8e1f21e400f470d910a007a384c7ef003d1c0e405801e8df721a400f46d590d6007a218c431003d0fbe1f7801e87db0fb400f46438daa190a34cc6d50d3119d636a86748cb71b5432d44278e12109a04bc709012d002e384800a8cf71c2433d46e78e121b9a31dc7330c751bce39986fa8d271d24349466f8e9219ba371c7490dc5050e3ac81428c671d6431946df8eb21c9a32ec7590cb91abe3ab872c83671b7c0d946a18dbe1a82347c6df0d5d199e3a886668cc71d6c33145518eb61542064c75b019118fe386863e805f1cf4017468d8e7a1cea335c73d0e3d129e3af84a68c9f1d7c32745df8e8e177a333c7450bbd198e3a185de8aa31c8c2a844f58e1e13d2253c703094d109e379842683671a3c0d9464f8d1a06ca064c66b0191025e33380968c97198c04b402f8c9600ba31fc64f005d002e31f800a8c7718ec00546438c86002a02bc36300ad24de027893692fb0c7c4c346179382274a018c0310c2d1bb622d86ec919f1784467496192fa258247ac52711e91146260845083e7)) (q (ReplayFast.packedGroup 6 0xa6a50ec43514392b361b48acc95b7012456d4aa98bd62b7a519c5eb155127ee4fd8a32957b0c6c55e4a858faa2a123dbc62d0f6d1e863b787a088fb014423e4ac98bca17ba52bc62d15910176160805c92130da448449b78c5a295a4c3c811136d21c629b8af2902315bc4c346fb90221bea421c84310e104de02981368813014c204440780a6101a5a0c36302aa053c03f81270e1122a6454801316812d460dc820c969f0aac1094b4d851a0eda5a5c4a909b92d2634f82ee968f09141a04b45813201945a1c0fd021d2d06454801d00361c2259fc36f0ade180a59ec395062101760ed805c966b08144a5c53b12952af659a8abd13b110160298404967708041d38310967313043014b3783aa158c58e49ab86d626aa59ac3db07ba0ae45774b3383fe145a598c31502ea0c42479c8f30a152cbe1d5861e898710bc261496f8ac607544b78b1c80ef01dc0a54b2d8c3e18740bc84da80a3013c028831485af089457282d6965708041d883109653179c1c185870c21130e21a84c2964f216c592c2a710252c8e201841296430e541ed4b1f8746268a58ec4ef0a461402517c5e7145d2c6e2a985a8963301ac1164b1780d208b2587c58f0a3d01b6036810e8067042c019810e806b00d41fe4b0b801e00640ef4ae5844a02dc114486b886a155c1a080cf025d1f5e3eb886a95a30aac1e146818c5222ea0b3c1670d01147629d84030a3906ee146829103752ab61a88330954b176c27f4a41840a0c524f5c1e504451df607883148e7b15fc286465586420b2c15c89d9013e0c5e07a831682f7211c32a817b1072210c3be8aad13d6290416682b9109a2404215873c948305ec41c8a410caa210c3be87ab0642068c00183e1068a0dcc06e883f108a01ac552810f103e03a43af473d909e1cf441f49eb82f620e432a8aad0bda2904421877d0bde1484292852f107e212c4268473059a25644f585710ad6165c4388901096e13b2556c7ab02f620e43aa86bf0caa29d44028a9b86b207545884a7586420dac15f8002948317942f08845103e29d442746558f561fa432a883e8a9f2b944ae85d70746153a511c3f101a6288c2814655908e19540bd88390346073c29988430efa03744af88450e7a207c55280f9109e0c7414a89270bc201542f789530431274638985008cab05ec41c81a310861df432a834506b220144e884ed1262139c23a884d153618a442749d18346210c3be84bd096e21c4422873d0ade213c314884d08e61da416384eb02f217245528593077119560bd8839108627444258a41109a14dc2398695097a12dc32a4a4182f620e40d18a40950716841d1861e93a313bc0bd88390346073c29980dd05ee1ad435d88f111ca14042ad884513a22134520c6290e7a213a4e8c5e30346210c3be847309d613442eb85c9154a15ec541417b90861df441f884702f618bc315884d109e11cc42289d10f5505ee0bd884b0bc6149406e8aad06aa1dec41d88410bde1d5435f82f705e2073c0e381d705b61fa4587881f14330dcc422891f0f5505ee06e883f06aa28643f48533039e0bdc469874d108e21143d584031482257c2f7881f0bc203e40bd884e948318bc5208537109928663d5883f0a7628642f28845103e18562018614943320fc035853b01ba0d54099884714822c5c16d8b0b103e0c7c102831515a22862520c62f0c5621342398a40962f0bc4469874d0bde14bc422884d080624d249dc31f12752c3e2f185ef0eaa23841aa8b0f07852c5618f80f5021d2c4e18f85809617210c3be82db1616207c18f8205045602ec0884b1181ba0bda587c5e306aa17bc3a5875511e2238435f83c502fe0604586864b11d21d5c57d4b0d84ee09cc2864b0b85b6207c584c205063e0c42583c5e5108a207c582c20516070c7c3804aad907e13bc4258355155a14ec29b87e9109a18bc5804aad955a211a580c5d10bba14cc0e78aff8d6e17ba556caff109a11cc5564aff95fe13bc42585d10bba0d54317852f0bde1d543a986bf0d1a0bbc27c85b50af6152c42246558caa21c2556c4ef1096290431585d10bba0d541dd8133160225543f4853301ba2ab2580c80503aa0bbc469874d0bde14cc58087e89483210c42785950cfe18742e284cb14812bfe277884b1086119457f862f0c562134423884f0b2a20fc30e8537099619fc52085c495ff1194277884b077604cc57f85210a6614bc41f87e9109a211c580c8451086100c579840f0c921054438806b00d2111c0d34aff8ba217741aa85ef0eaa1afc06e82f095fb071c0eb87570c662bee06a82f095f30bbc2ee850295ef071c4744af5839e141a577c19915dd2bce2c7854a95e3163c28b4abf908612ec55f4aef8312027a227c14f0296113c04349eb88e6172a2a7c9eb15ca153a576c52f10912bae05380a90b792ba60ca89e8957f1304438416987420f741ed8169085128762548a1d157e1872573c4cf0c392b962ca861d02f2187a571c5e30a5a17ba570c125095d2b7e37581f10bba143256ec2db05dd2b6e0f681e911d52b662678492922f17a428d851503ca15ec48b897495af2a3c2c54ad5944e0bba0b4c16906252b360cc818913b22b32569c531039e084a568c033007a08a2567c5230bce15fc4b84a2f8a4628ba566c98b07b52b2e51485d50a152b1e2f88ac695930e0c14e83c894b7) (ReplayFast.packedGroup 6 0x2d8a008c45f0021059e22f81668cab117c32a4abd88be2af2566c45f15992bbe22f8aee8a9f117c2a74a9d88be2a72323c45f0c8d0aee22f82ba927b117c49e401388be004a00dc45f0035262e22f898a8f03117c3c0433988be0ce200ec45f00391dc622f877093b3117c4ec40bb88be02ea4e6c45f1399279e22f89e68283117c0a0498f88be263a49bc45f126d25f622f897c8593117c164447d88be11f202bc45f00ad175e22f85d68e2f117c38b490188be240217dc45f05f50bb622f82ec8cfb117c33e409f88be027a468c45f11a12b6e03183f91645125e0bc8175092d12ae0a58155095604c205cc0b9017e08aa536c5d10ac614c451f4a4d8ba62d2410c423b8ba629341e541b3847606ca51bc37b068e0f12511c34914230dd41e149bd81ba2672464c3531191269e1b0833c92d314bc56448eb835a23aa4a9c07f02a5036606c82f6928b01fc071815491db251410a48cf8cb20162327c4f30c9d22660dc820a90f7072417b4875897e0d9c301464580b21964325446183e206aa22fc45f08c219123f7c2e316dd1d3e1ca83dc8e57254c2f74713839e0852252c52509491bde16d83810fdd191624988988b4f2dac35d457580421402252c969028d109e26084bb00390c263a6842a8603079459e42d98a52178c4b48b3684db2cdc0ea802084cb2cc459d809e84bf21b43ff4243927e238a11fc1cf117906ae18485d3060105162db863314a62a3c53640e58ce6290a008c9bd0486005c322836300220994072862f0aea180c13584bf06722172072c3631022180c13584bf0672264c43140118c8a15d400880e50486005c4de836304d60ce413681d9037a19140d5833b04ca0dcc05d82870ffe228c3cd887f05b221b405b80bf028a1d4446385e10bde1d2c3aa874d0eba1afc3398a23003a151c2ac857b0c2217642ea85f305e6140428180df01ae10f446d4145906a0c8c2f28ac912be1d2c06988ef028a1f02072c265117d00461b180170c8a090c4de801116da1d4419d8373075e05044d380a101ca1fec44f887710be20c42ba853505561794564826d0e961d540de88ef11c21d0c4ba83c915b6257a072c0170022090c1b1833b028202844de83af134e0dcc1a0875116da1914297857504da09ac0de8295017602dc05f832301ca1f9c5bc85e51592034c3a587a511de051608380e90e85039629780e51042257c06981110f59039629780e50eaa2b24252882e81cb14bc1b988e10d7e1a841e180e50ce61d3456485ef0ba60bcc50887a881cb1afc29781450bde1d4c34680e4828b178c2f288330f121bda072c6a106e623841e486530d7e14bc3708373144600743c48603028a039408887a881cb084c35c895f0e8621ec56d401186c6191412189bd16ea0d8c322824304a20a545be825f146e14d4008889f10ee23042f0842b06761d2c3a983730eba1a340728b39003903962a385590af618442db85bb0be610ec213872b0ad1004651b853506c6005c0088645048626f45be825f03b206f45bd85ab047e0cec1a080bb050e05c416c8b71016e02fc07283fd003a15642d388b310ea2252072c011003213040aa845301ca0fc41fd88b3119e08f42f78713118918f6339896a847f0d8c11f8373144108fe51b8535052a2df40de863d08561d5435082190e9a19cc35f88e10bc2097c0ec8b7b0b5623b4090817d047e15ec3a74adb81be035c0ac8ada8e9f26f4121864506c60cec14382d9017e156437bca23003908fe21587530d1a1b843a6867314a61d2c3ae85e10b6e1d3c30885610baa17cc28183e5047e1bda51bc363002e191412189bd052a2df412f81d9037a2dec2d581ab0fe61fb43b787fb100214bc2f085ef06761d2c3aa874d0ea60dcc05d82870eba1afc339868d05b2294c05f8a23003a15642bd85b70c2215842ec85f3146e0bca5bec3630c8a090c4de857504d918f65bd85ab06c6005c3228243137a0944194886510be0cec1a0837302e2269c3f5857504d60a5405d828705b202fc29785e110a2215c09981cf0bde1d2c3aa874d0ea61d7435f86730d1a294c511801d14c216dc30885610bb217cc177863d0da60d6a511c4c108a6288c0aa4b7b86c6005c3228243137a0ce45bac57504d526f61b18b7514411ade56482db0d6d269e00b89bd0582269a389c71312d52de64af87e68d071a0c3ff456d8816145c204426584860d8c19d834102e22dd400b8645059209942b64b778ff20aac45c4b758486005c3228363010601ec00e867d02820d040b882ed076e06ec14982630ab10996121801706c607641328341037605c404f45758aee15bc00e456d84d615d42b64b71850e2dc25b9c5270a62230a5b8c339076d2dbe1c587ee81b303643ab464586c604a43224b6d87360cea5b5c8e5028d074e0e9875696d315ac3014b67812e1cd25b2c39704920cea5b1c3e307ba0b444c74b6182520cf22aac55506752d7e2b5882a93bb01341f183dd050e02dc4ee4b5d91820e0441841c1839a07044744b5b863a0c4a32fc65f03052d661b9862096af022c37549b983b226e24a0c52709de073c32688e51486140c2ad83f10b9a105c14a894096ab0d8c19e4b538a4e2d4a558c5e915612d361a0817916992d4e27785eb03e2259c523850e95e704a4257474f8a5e1d3c2f74adf864201940834a8187ce1164540429b8a62)))) (q (q (ReplayFast.packedGroup 6 0x2f561fa850296af23bc3ae8b5697a70e041bd881e97a319941548026881b10342034a558cae0162520c1d505ed016e02d88ba816b23c43ae850d0baa295202dc85d00b602d43ed83550c561e4418f88ab111a037407c806b021e05f448f837301760f1436c86db11a6246417b85ef037a148411640b580b622ac18f80b501c229025e7c2bb04552bee29e8a3694830c7c07c80b51286262407183ee8aeb17642ea8574946f11dc20a405b90ba18ac02d87b10bdd016e42e862b0ff21e443c7887311361d2c3aa86cb11c21afc3508a410fb628dc423836703f62f3c40a813f00220bb45d38afb00b52f3e42e87f90f1e226c3d88a66979b238435f8a40979717bc5e1c5331179016e0c989e10222016c39d4afb86c61e44176813f03f6064c4d989e10976130439d8b8500b62f0c1858a0694830d5452081c183820b8457d4a418532286c1e28a41079502d607c810d021602d423e4bc981f222aa5e3c1d904460acc160809e978b231c59b881c9783038c070871e925f0d543ec4187863e24bc4c8800d00be061c15981db176b08041114baf878a0f0c05582970cbd2e9e07180e10e75061e02f80e30492041c0c3809e849301940c98106848f061c5d7408186ce261419d8129048e09245c480810e452e2e5068b8b061d182e2ea860b0a192e862608b8496a312ec5c24b0385162d42533c62b06a60a7c5a781c916060a641c28219014b029432f4a378bea0b741a38a3714ce055c32f837b01560f0a583c4c1115106e60dc8b06973700545c9c00d0e0501360268ba693c3005409389e1013d06e618c81b906752e061aa87c696ff12ec0a744ab895605c40a54b4f86a60a7c1e14b0786320cec145820c96070a7c1e54a4b82f621224dcc31f040a0d541a98b990f8e0c544dc805104ca03c402e870e925b0c7c102806b0a7608ac14a892d078529061548a44943705fc0c0864a8383070406c494b839e22d2373c6e70d2d036606c82ee924b20f40a74081898202040aa48ff80a20bb22e9c0e101c61c8a104c209074e0c62103c35505ed008e2f185e500462e4c49287bf10662e8445b40238bca23fc0118205040e2c0c0118205040e252c3d9420780462f043dc85d31162081c3bcc3a10d4617422e9c2050b2a2e8a103c02310b618bc3dc820706e62f041d58b070ba6222a011c77900462f043d28ba10fed034609380d0840f081c3dc47798bca1de447fcbc113e61ea401187e711fe209a4f2c6a309b3136431048ff880601ac29d89990fa21054220882b11cf135424947798f7622ac07c8a4100461fe22e9c347040a0c7c035853b127608ac0de8295149606a2103c02316121fda011c0231782081c2f285d313e61ea426781a30c3a13ac273859b088612dc41545d38046081c5e085d307422dfc17f88b10f7222b418e81a302d2073c506893d068a0bbc4738812840f179410387bb105e2f045dd802282d30e8418e8a0d02d108ee009801d1769081e5e080230ba627cc5c087b907420c745068169068a0dac40989070d76239453688ac80472f042f289e51436008c42d8ba11041008e50d89e51782179401184cf0c3a166c2d088ff009e03e438b8a2b096e12f4415402393ca286c3bc8bc10f16225c4568533039e008c1fa888b040e18bc11d4779978217941aa8353068e2d3c267861d0b3616845d087790f922e6c38b84e69743133c21f4b4f93e61f644098845097e2cfc1d58875144a15dc5c44a1b90ba22ac4f285e5105e083c5e08a1b0f62226c3c788b5039e008c1fa888d152a2dbc4c9823b1171286e07c8bc1068a0d4c1a38b4f102a211c1d5801114362acc5e2873a969f0d541078ba108d61f743a283ab171e1d54299895d03ca1a845a787e09787038c5e14bc585da038c02d8bc3832604224f2c7b917821eec26789e50f652f062f087c31166253c07c8bc0968320740088b4097831784459892b112919561028654977f01ec25548e791ce29b226cc4d9013d2ef6102865504552eee1d080f916b52ee60cf818d013d263607c898c976f135430e4bb580361cca5d9c78510ce221c4478af70c952ec61be829d07852ebe0c9809e975b004c00d801d0e192eae1228788975320542b78b84949b0aec2c045d1863e174214dc5c5017e171a11dc5310556293401185d305de236436d86bb0d1a193411d8ad1014a056c14d86448c7318e40c145d180a227344be40238ba2174c0114ba580ce2e925d3c067013d2e960c9811094830c7c5204ba38a3e04dc28b45198a72165428c4b9997322e861aa83470f952e7e29c8b48973b14bc45a492f868e24ba5cdc4bb098220aa5ccc839069e1f3255ec36d15792e5e04f8b95824626125c9c5e3115d2e465c68892971f0eac18c4b8d8a5e223a5c5c201013d2e26009801b003a1c8a5c3c36b0c052e1600d8013003a1cea5c1c533111d2e064f988b116ff0e844ae4b7d80360074009871e96f711cc5bc42078bc627cc45788b10a6e165423982070ca218745bc84cb0ae2006c009872295b3100c56c4b798b2a14dc2e249ad8a4226b44364b75803a1b525b8c3470fd12dbe29b89ac96db14cc4604053809e014c24c4b6b939a188430f84d90b32027a4c0c407092505a60b4898096c722ec25f87e29693165428b445f93ae27e43f2442788be109a132c45f04c9277622f89dc939f117c4e74b2388be) (q (ReplayFast.packedGroup 6 0x17bc3aa86a114ee0d4c1de83bb162e15a4050804f0fba2acc40b8a2105da0206006870c809f02841de8373039e2b4c0f28a890632013c07c80f501e2040c07f809f010224ba2b4cbe506e60d141a98b930c5a17bc3a9868d077a1b841c283830ad219825c9c4bf097a12dc3e38a050fad15a61a9834506e62e4c3ee8ab3102e28842b4870c97270d4c31685ef0ea61a341de86e1068a1d3433987550d420dcc0e78ad303ca2e4c6168a890632013c07f8056985b079418c8c2b81f2204a5c9c33d0f9e296424f831901ea03c40974b17864e0c440f28ad30f79106e3168be506e6108453985ef0eaa1a8453b87530d1a1afc470838507060e0458b8c250c5a07343e284bf130a0d9c093841b054e1f94538ca210e0615a600680e300ad106e3e28985024e0d9c3f983cb0cbe118405085bd0ff6158c3f282ed14422e4a0e6c62d05561b841e58a6708c202942dd85bd14e2269410b82190afe15f40fc81cd0d2218cc36f841b0ad1309606b82e105e12c5e31683bb0f6a1e8c3d28327130a0d9c29a8a0d0622048c19d85ef05161d5404f88e101422c5a210c3810c5a10841aa8a630eaa238435f8a1f06aa0e043bb882310520e141c1860501b22d72531c62d119617ba39ecaed0bdd1086612835506e618b4210831f123e2544616875511c21e2c50f862d06e6309418f8951185a1d2c3ae835501ba1d5435f82f10bb2298c16f88f1041e0e0c1c08a450d2607d461580dd05e2177439e88ae985b17bc615c529115d108606e83550c5a30ac3a587550eba238435f86a105e217645318a77143e108253bc04500921dbc15584238a6a085a210c35501ba1afc17b8385070610843f680d90ff510865e681cf083610842118a76985718b4614c5ef14e714d45394c2586aa18b461282ad03020f2c36d8919184f308c2f74c2586aa0e141c1862d1822308e29787bc98231d9c3da87af0bde1d5435f80d90f79300e2db85bb0876118a5ffc4bd1821287e156818107951aae035831f06ca04fc19e871717fe2c54066812f013e1aac2568a1e95631d2c3aa88ef11c21afc55883c511c6300c56e4afd8afe14a42f7874b0eaa1d7447086bf0c2204741e183c50bb20574156829d15fa0bc2610c11d0be6119a60fc7a7123e204a5bfc6110b5e0f0a565cb7f159530763de8687863e247c1888205115d079e052818303ce23a43434c1b86c6004460480e301c2007a12ac255043130260088c08814b01140524c1981c61c32562c8ef00b62b14182422791c21afc1e183c5055a0a741134c17896e1fd232dc0590cb6118a5bac01b00262dd260ac4bd0aee180a609c5771055304625b823a981f12fc1b78602981b12dc3eb4c0b82ba197a27dc4fb091d30260a78155024e01fc00f48ff86c623fa603c32f036207da602c3e507d613fa601c15911d52c5e155829915a20f2c1c2865e8437080410d85a98b9617342b585a8844b14f415d8b170402089258bc53d05762c5c04f410d80d624d408680f908112a96552848e850b102449a422d8a7a01ac114822d050a0aec38b80f7021d3006032811095830a9c56048ff936623fa5ffc7170216044407a804c878f0d5c0c082a5078d24d629e893497fb101c509888a97f70f9c1f5850a955f01ac29e8aae97cb18141dd8be497f314943df8bf7966a1eca5fac563116906de14781b697e72cc415d82228dfb15dc42c465b8cb61bf25eec4810e811e460088791170a2f742c681db086516360088791170a2f742c6807f08652fc62b7824504cd1ac635882b097cb010c3dd4acb93c2055403f873295130dcc1de8a8891d700ac3a180c511d5245e4b98adc91d70f0c1e28975015609cc4754043808622ea113c17f01b1016e2bf88f10eba2b2a021c85d00b620bc5f2862b0086211c1a3888d00d62fc41138ac90bea0e0445a8525116e2a5448b4bf18c56148429d853d159222dc45c874b0eba26da021c88d00b620bc16d885d0c5622d402187db01ba0b3c1aa82f101d222ac469874d159214945f7c92b116d010e42e805b105e0e043c7889b17ca04cc021881506a6075456e86b511b223bc36d874317db0f140ac8bae80870d9c035808300222e9c39d81db00fe163402183f9170a04a425d815295fb037432f40d98cc2192c57e80d8895f04a425d84ae92e314944b84beb90c224ac42a4be981be2ad222cc45b08b20472113c3810e961d5447788e10d7e1bdc1e18add03ca0a54113458786ce161a5f3c353120d2f9644d88730f1e016c41787f910ba0b9445b862b0f6217bc3a588ef156203a4455892b11190b96315852d15c61d2c3aa86a105c90ede19d83b706812f8e29985ee816b15fc05a4be1890203ba4e2c36f13890ede0b8812e829703dc24a408386ce03840938ab30682091412083b70296053c04184bb00352f7e2b5898697bb049c5a3801a921707c4296851112162b161ff8ac4945b07c45164bd584e609dc549ca930605090e1aa80dd04860f120e8c1d117a9009e013805897b7149c4fb84ef0d86234c339896717b31234281495381c6254a068c0e101a10aa6154818107912f4606e88e28357011c02481aa96ff048c0a74b5781c6038438140d181e603421dbc16b076d161e0948b7e88c302b432f42e591e223bc1c081f10dd62d5c2308aa905ca0b9c0b2858701de19b43388bd10c652f5e00d80130da9) (ReplayFast.packedGroup 6 0x4fc3738205125a23fc132805d01c21b52373c4590f2e1e641a5809f0116271c4d946cd87860c7c1dd85cf9032081418a80f9164d07361d3831f0f8e073450b87df137604fc1d4809f040a017418a80f10e1d152e2d5800d0c5a17bc3a5875d08b223c42bf8a2915fa047402485ce874f0d9c1b287c683cf16ac006862d03ce0e9c36b86db0eba246439e842b0bea26dc29085350c221ff43f887f70af6152a1d3c1e705d616ac006862d074e0d1c5b8877b0e7a14d43a587550e9a1d7435f86a10ce613960908848874f18b41e183c515a20ab414e87f30ede1fa432f834b0bea0b7430981578d9a055a0f3c5ab14e6079a175c5ab074e0bac36c86db11a6246431689bd0e79108607c822085d7013c17585ab074e2494006862d07860a54330842b0eaa1afc06e899d14950bae2d583a7124a003431682eb07861b6c48c8c2885d718b415582eb0fd21ad446985f50eba1d3430885af0bdd0bae15589bd0fd1013e2d5800d0c5a0bac0278c270f5617d43da87670c5a1d2c3aa875d11c20ef652e8613068e0d2e1e283c30156302a027cc2305d61eac1a585ab001a013a175cc230b560e9c3d1836717ca12fc17c800d0c5a18141de842b041e13943a58755052a0a74153875d11c21afc3d3813f002210843de805b0f7e081437382eb0bb20bcc3dc81bd0f6625d42d2851c8dcf18440fac57b03e90bae0698a5513da23420fac7b30a3a1ee202dc42b0e9a19cc3aa86bf0e961d74478857f09de28a402d8a2f023a17c42f981f505d614042b08a8083eb176417981c703ea1b9c20048eb85d623aa113c355044d17ae2f5890a8437087410d4a55802229524e5c5eb1395266629d899892d318bc4b4492587762492222c443088a180a524c0231491179e2f38ac48437081410d4a5586c62b2a516c05117e5286618d8bbc93c30d8c604446188aa118205ac5e70169016e2f3805a8ebf0d8c4f0426580a20992305c0230ebd173e2e7860a9397149c5164017802e2f1a4d7c53b15b512962f184a49343073c4d0456d8ada10124c6c1a1139525d61b28bf080d301a457d492582662e62465c31d131922760cf8ade8e87008c3a14899804625d2145c28b113113963d1862d0bde1d5447087530d1a1d2c3ae8be5097e0f240be84e50f7e2fdc3dc44e58afe16ec272811c884318b446487a70f461ed43b383c3078a0ab414e817d0cbe2b2c53280d30bb20bc20f3c3a7001a18b45f283bd0bde1d2c3aa874d0eba238435f86a10ce629dc210834503ce020409087c5097e00445cd82ed16ae26ca040c7dd097e004404082ed1366038460c4081802a0202090c1cf02420f941f5850283cf00341d3862d0bde1d54470874b0eba1d3433986a114ee232435f87e51012205c090c62d05560f2422c81cf15a62694090889d05e62fa406b81e714ca17cc52c8a54913b17642ee82e114ca07440f344218c5a17bc3aa86a114ee1d2c3ae84590e9a19cc35f88e107860f1415582ad053a1fb432f8a6502ba1fec2ec85d50be217cc08e8c2505de2fa42d681c711d213fc1f986ee877b18b45f287670f6a1e8c3d284bf06ce0aac2f7874b0eaa1d7447086bf0d420f240be8a670f4e04fc0088acb0f7a1a2c06989a505e604842ec861114ca160c32f43a786aa0ef4290800d0c5a2f945398c23063e14a429780dd0e5a0f0c36c8c1d11a60ea41d3805105ee027c38b81bd00ca1084572472d852a198618f8521119a26bc5c842d7863e0eec12888c90db2307446983a9074e014417b809f0e2e06f403282d708430c3408743bd86aa00342108661063e04cc31685ef0e961d543a6875d11c21afc339845907860f1414a82a7055a0a740be817f01ba285c17b82f1037a176451486110b5a1cb41b2813f113a0ef43cb83a9040a027c0328222913b238444e88bd125a223a44ecc05044d1cb63b9880901b2205a370c5db091d19861aa862d0bde1d2c3aa875d11c21a8422c83c314ee0aac3f682270ff515a6258848e88430d54027c62d0bde1d5447083c3078a0ab414e817f182100363168be50c0a0dcc1bd838107060e14210800d0f52207c41487770f9212fc0cb836714c61d543a988e10d1a15a440188cb009d15a65598a2102072514396404f86a60a9c1e584610b7a158c5ae400d809e00341bd8a18801b013c2108373001a14a42978c1c801b0dcc5f283bd02060d141a98b93001a0c7c48f8a0d039a19841b98c1e839b247c3ec400d8f461e9c5598b611442281c399823b001a076c2bb81cd05d90ef63b3891f0f15040e31685ef0ea61a343aa88e106e60e141c18be502060c7c48f8a0d077a15a41538b930fb22c94330c77505da174c4d9456982060c7c506862d0dc20f2c32f841b814225f21dec3670fb1040e3d1836715662d840fd81030f4e04fc5108a070e6608ec00681db0aee027c0e6c2c11139040e3da862d054e0f2c23085bd0ac61ef2027c421070a0e0c1c0837b0c5a2f9402787ab10821dec39e87cb0fd21d543a68753097e065c29a88e10d7e1a84339868d14ce2014081836f06f61fa429a82ab0c5a21244d281cd015220fc2dd857f109608f442241cd86f60aac56981e5039e1dec41d8841070a0e0c1b9866114b2127c544831901fe2492081c535184a0732027c42106e62f9420d834506a62e4c02787a50f8a1f945598a70809f0dcc1a28a730c5a))) (q (q (ReplayFast.packedGroup 6 0x15fc51c811d098a179c42241cd8b56003402780fb015a18b43bb8829035e207c3a585f503990bae2d5800d009e03ec09080ad0fce0bac3a589690ff50bae3f485f50c5a1dbc3f9875d14ba184c5b8834a84ab308c05687ab0bea18b42d5800d01f61ed43b3842b0e9607363ae83bc82af18b41a2836f07860f1440788050ee6200c156829d05c617d432f8157039907d612882a713220f0a081c62d07761f543b5846b0f961d2c2fa875d0c2629745cc834a815b048407d804f0b5600345f2862d0c0a0eec08181f5015a1b5c36c86db11de234c48c846b0bde25a40cb84bf0e8603a412a835308c6205c04180110b5e1c3212ac2db07760bc4069810b02120c8c0358b90815b07d4302862d17ca16ac006804f077609540cb84bf06ce02b429788c905d6205a056c5ab04aa2f9425f81f5032e040c302862d001a013c09083bb08561d2c477875d0356116425180ad055a0a743a186f701d2079423184e5010600442d7805b02ca0474391857b0afe1c7c28e86d489cb0794215874b11de1d0c3ae84e502ca0474409857b0afe13d440c44e588561d2c47787430eba11640d5805a88c70d9c3f280830022251438140ad8b56003407d862d02060954251842b0e961d743a9868d11de0f2416b80ad011a160c0c185b70b761a2421d86f308c502b631685ab001a2f9407d8605009e048421587530d1a1d2c478875d015a040c47782d7035607d40cb83bb08c216ec2bd87430dee03a40f284e50a96020c00885af07de147c38f45af80be038c282454b90322e8c27ac51d101913963f28323010600440198702894718b4464425581f618c4081862d0b56003407d812108d61d2c47786f70e860954156829d03ca11ac3a5875d0f8a1dac3ea805b02ca04743ec857b0afe1f7c28e87d280b71d7402d4255820618b42d5800d01f60484235874b11de1f1437b81e50ea61a343ae87cf0faa0f2416b87dd14a2095423587530d1a1d2c478875d015a1f7c47782d70ed611842dd857b0a3e2e8c20187d283eb040c0fa86db123225a43de41f582421e94081862d0b5600343de89690e9623bc3ae87430dee07940fa82ad053a128c0b2811d0f7215ec2bf87bf0a3a1eca251c75d0f6a1d9c02dc0970cd2199434b870b0ce2016c004c1f7001203ba0fac1030c5a16ac00680fb02421ef44b4874b11de1e9437b81e50ea61a343ae88f10a5e1ebc3da83c914a20b5c05687bf03ea09560468583030618442db868503f717cc53741f58ece11840fa85ba820718143168be50b56003402780fb07761f243d481af032e12fc1b3875511c2232440180830022040a090c0fb0b56003409081fb0a6a10ac3a587550e9a23bc3ae88e10d7e1a8433981ab0f6e1392090c2ab041e03ec0278be50b5600343168605077607ec29a842b0e961d543a6875311de1d740b088e10d7e1a84339868d035611641e183c9068a05f416b80a504aa08643458121102e1f7425f82eb810600444a2870c85af056453285d90609095623080a504aa16f20fdc5ab01f6013c0068777035e14d43a587550e9a1d7447086bf0d4219cc090883083cf0b8c2fa800514ba079c1c786970c820cc406380ee83cf0b8c2fa8c070fdd03ee07d86d90db6234c48c8187035f013c2d58a62830f03741aa88e282c31d74477858303da2a4a0aec75d11de05840af808b060903ee02785ab001a18b406e835507860f140bf80fb0eca1d8c35f891911c6298a07dc29d055a0d5406e804f0b560034316845901f616bc08e86110bb217cc17886b511de119c53c879c81f70d5406e804f0b560034316842b0eaa1afc47188230eee089c418408187e61584552405b8afe3084514404f8b56003431682eb0102013c36b86d90db61b2c3ae88d31232016c1a3873c80b724643168c250e7a17bc2fa82dd035226dc4ce84850a5e184c308832f0662199c2be81af02c2128c08f867b09e9013e040804f03ce083c17c85ab001a18b41dd815d17320d1c5768187053a03ec02d8848830f18b42d5800d079202040ae83470e7a1d4c346874b0eba23c41dd8b99009e079c17580ad01f7212c4228205063e03e407d8989030d057631685ab001a013c0f383c3052a198431685ab001a2f94175808107860a741e2817d1192013c0f3854b0bde1d2c3aa86cb0eba1afc0e681fb097e0dbc0ae892d107e17d416e8265933a2214198415d88b21e5c0ae884a83f711643b5815d0f95073622c88050ee605762fa834b0c25020602781e7063e0bac2d5800d17ca18b404086db123211ac215819706ce07ec29085290a5e07341a982d700a22cec0698c01013d02065f285ab001a013c17581e7063e083c3168605077623241d386cd039a057414e80810b9e1dd409f8639097e07ec1324639877626e43ef45cf863e173a040c3a705f2016c040415d97ca16ac02782eb03ce003431688c9039a05741e441cd874e14bc040c081102d05760be83a7063e16ac30285ef0e961d4c478875d0d1a02b40e684bf03f60574008813f04cb18e410288ff00a20c54132805d01c203e421985a5174518e63cc809f178226ca0aec31f103208146158314815b11642bf8a290b7616dc5fd811d0be217cc21d80ad02ba18e2366c5ab05d618b400688c9074e2f9402781e7063e0f0c1e2829d0e5a05f42f7874b0eaa1d7435f854b039a12fc0fd86cd0022) (ReplayFast.packedGroup 6 0x1a43d184bf138a1e9c1a981d515ba1ad446c88ef0db62fb43a1406987d61e9400687c10bc218ac1dd813300d20ac43aa40698bde14943dc87bf00d21eca028c00d0f8217841f5862b0a6617bc1528754802b00341f58257002a22fc028808b8fba19dc44740518c5617841f58257002a003445f81a700a21fec04587550d7e23843a5875d113e21dc3c980dd06aa081c17883c3078a17640c0817f0c2209dc50d81d30d61022e18f87950bde1484456888f01f208f41168473131204344aa803d03c1014600688bf0bc218ac045875511c201443ee84bf138a2d3c40b408b8bde2b8c5c188bd047a22b2028c89f10ee1e4c3158bcc802b095c2f0800d034e0fac315860500a21d2c3aa874d0eba238435f867303ce00540fa808b06a6099423986770f8a09543e3408b801a022c0fd82648117178431583c3078a02ac612845903aa0a5c17b82ef01a6037c2ec82df011629941a587a10f0a0c7c496810c84370e9c60a89750c0621d460641f5801a178431580dd06aa081c17883c3078a30940eb81d50bb206040bf81fb0c2209dc5d940158c560eec14281cf169e081c10d834504ca19dc5cc87c7027e15cc60a8603096e2e4c3eb83a9048a01341db8341002a03c435681f484cb1f4c0ab880c843718ac5a78533001a07ec1c2883e840f037410342098c560f0c14f81fb88e618ac1e183c5052a05f449884eb096e131408e857b17be17220f3c1a70c5618142f083eb001a095c028874b0eba11643aa86bf11c2079c0fd83eb001a1f843ff831f053a01ac4bb80f9116107ee00687ff0f3618ac22c80dd06aa0f0c1e2829d05ee0bc40c0817f125a07542ec82651185079e3cd887f0d7e23843158285179a2d3c42687e11036065c25f8c1a80a317bc292853306f601443fe87f1047a1fda028c521063e0824028847300d6079c0fd821b179d0dee290825f119a2e4430a88b084af178400681a707d618ac3b387b50f7a1f0412b874b0eaa1d7447086bf05621e8c25f89c50f4e0d4c0ea8baf078a0bbc2ec8a6485630fac06e8462854b23843da87af0ece18ac5e68b4f0f46055c3d342578bde14cc3dc8bf90f4908262928891160a222a0c1c2b10d66060a0d3c38106e60fac302800d034e1ea45ae8bd3106a07343e484bf06ce21d45b4857116c220aa0e6c00d106a178431580dd104e07343aa85ef0a4a14cc41987e7105a01ac2018934839b11cc1aa88230eee20a431586bf179a0bdc3f381d50a7a255440141a7801a0dec1f58461034e2124426817b0f9619dc41f41a787d60dcc23085e1001a18ac0d3879310ee227c45f82570fba223c23981cd0ff62f343aa85ef15c6148445e82091159095e25f836716c221d45b488a0834f0fac1b98461001a069c20d8257039a152c33b87c50a660a941a2835309c90a962f0862b0bde1d543a686bf0ce6128a12bc00d06e6178431587e110fe1e6c4518383032e12fc1b385ef067613d43aa822f06a6075435f868f05de0bdc61282df01a6037c4748155148a01bc15282568837178400683730c5603741aa841b08e607342a582f711a61d342f785210a4a14cc3fe87f704130824210454b839e117c1b28573140a305460b860288370d5409985e10c5621fc3cd88a3070617bc3aa86bf179a0bdc3ff81d5063e206c50686aa8707097c58488cc834f00341b983eb0706069c1a983451726106c27ac7e11036065c5598a21003f2784071801e834f18ac2f081a70bde1d3433987550d7e00341f5829d094607541d384e59726106a251c2f7091a2be220dc3a716d2180c2b9898716c21f1a1c2c1cf160214042ad88750fa50e0e1aa862b0bc20dcc0d385ef0eaa1afc1c1838501ba0bdc44388670f0a1e1c0e780d908361fc2230c5e1001a0dec1b983eb0c560eec3de87ab0f8211843d180dd0f66118c3aa85ef0a4a14cc3dc87bf0f4a01a6201887117fe01a2231c00d0f8218ac1aa87b308e61ed43d787670d7e2f3417b87a503aa14f44aa87a688c30d9c43a8b610ae208ec25f8b6887d717845f2420981f213442018209009a10521dec1cf1602140a0d3c5250a66224458487f080d311cc03481a685d7034c471429d801a224a142c1cf035109965148b290d61095629e895482430d4c09041fb831e2c520fac7170211010602083ec83cf01ac49a831f127608b420441cd863e01ac48f8951050906be2b9887482af15cc6074121919224fc56e41038ae22d7a07dc8fb0eb627da056c6990e6d023641d85f50e8d016e1f283eb10ee14bc281400d8bc20032027c04d0821003631685ab001a0484056804f0dae1b6c47786cb0eba24642f781af12d214a4424834703cd013e05680fb009e2f942d5800d0c5a040c25f81f502ae09540cb81cd00b60b6c57685f5068e02345d884630eca1ad43678264811b18b42fa834716fd016e2d5800d01f602b4316842b0e961d4c3ae868d08b2016c0468091053a297452b8583030620ec42486110b6e1a1452881fa80b718b42d5800d015a073407d812108561d2c16d88ef0e860ef417586f703ca1d7422c81ab08c60d1c4258461055a016c0b284a30239118631685ab001a02b40e680fb08561d2c16d88ef077a118c1a3884b05d61bdc0f2875d03561d4c34683c905ae11842dd84a38af62e8c28e883e88c718b43ae845911de06ac1e183c5055a0b5c32f43bd8eba)) (q (ReplayFast.packedGroup 6 0x8640ad827d0149118629b858f0b8d11661b98742845301ac29d82288087008c249864909aa010a225c4ad12ad00ee01d844b07f910b65f7888c884b008c16e85f50e8109660e482a305ea248412c40f381e61262210c3e307b6067c33e441b8bea0cc40768115022e21a2036c03300d90fae16e80230c5e0d1c55543e7825200521f2c3070606058c07743c984f600ac1c580050fde03b430880c5035a21f21e3c9cf12c90ea63108aa109be27ea0eec1e5113106d60ee81b517450e061c08806871b17d453f43898392084a1c2c28d0ab10e0e2ca8b2e870315bc37e437b83ca2c0c530850c83db05040f6862102e60cf21abc02309de149c4798a4286970e2c305433992e60bd217dc33b011a187a174c63515722892172c2dd03aa0d3417742d78cfa1552167c245067209aa158c525132d09ee1c6832f04f61842154c5ad0d710a9629785ee853b03345a34299885a10d42bc42978a621c5448c8a6d0bdd0a3e31484a481170a8c04542778e221ad4251401783fa005a0b2c38902ca1d0a132c1a11772010a12bc1cf0431095622d8b670b15090e2f18932847b081428c423383aa2b72055c62f015622ea116c1d715ed086e26b8ae084230d4c5c0415382a602c40a74209921a027a0fdc811130e15ac40d41f587fe124a0f6c09f0282268a0f3c47711ad074e16d82dd103d07365c2856b117106be450856b117d06ae0b583b4834f11cc26784ea830714ac412414d8dd62a9c507410d87560c42055c157118d025e4238375105d02362ab828f0b45022e29881cb0425020e26a84ae80a3225c0284069895a2472028c86f0f161b2200fc2e9046603b200ac153029e01ec17d400987d6003400487bd117e022c0068009002a20c40d383eb003e01441aa810c80a3003445f889f10ee1e4c1aa862b179a1d9400685e115622f442f788d917061b6c104401f801a002445f80151062227c43b87930bc2069c1f5862b06ae2ac45e885ef11b2148436d81e7111d002600a800d034e0fac30283bb00a20024046834506a6007c1a38069097e27145b48603100a261c0948af3169a2d82034c08d07d60024302800d002a069c028806906a6007c04b8347068a1f1c3e585730586305410d81db04ca0ff4557401f86a60eec3f0881b032e12fc1a3884d0106004400f4097835e1ffa046c009011a069c00a806900a20fac04b814d015611ac33b826481571784006862b0e961d54477875d11c206ac22c83c3078a02ac0c182d70bb226c432f41af8fca055c3e2414d801a1784315887f0f36228c3f087ff1036065c25f836f156217bc29088cd172201ac4588403128a258204bc009011a069c00a806900a217841f5862b029a06bc04b85ef08d614842928197097e19dc44884e709da222c3c384c909a211e4237809f0406165c5788b3317ad025e315874b11de1d740d58459012d06be3e286770fe10536004808d034e005403480510bc200341f5862b0f36228c3f087ff032e12fc0d788c3012e17bc2908b9100d622c420189990c922584071803b0a0a05540a683671079025e2f0862b0e961d54477875d11c20f1416b8bae80130d5404681a7002a01a4006810d039a02340d3801500d201441f5862b012e074c004853d03ce1b6446981d5040d079e23981e68013178431588870f0a0b6c06e8243059e238c0bf86b511b223bc36d8303078609cc50d866f0d2600220e9c5e10c5614942f7874b0eaa1d7447086bf03e9025e3f9876f0fda1fc423980970a4214943fe81d30fed079e1e183c5052a05f449884b70c2d074e2398871080627f432484150fea01342b885970b89025e2f0862b0bde1d2c3aa874d0eba238433983c3078a0f1c14b817d02fe13ac04b8878821b037447186b511b223bc3ae86db021907360d3800d011a06bc461829d059e03a449588b0835f0034451879b10fe17843158525156217ba0c1c0ab0c22299413b8182821b18ac22c81ab0bc20f0c1e2818102fe2f5435840978baa2b1c1f9856509fd02360d3801500a200341f58835039a0432034c0510bc200341f5862b0a6617bc3a587550e9a23bc3ae88e10d7e1a843398459012e074c0d581e7011a01a430885d90baa17c42f9830303a207a40e789670a06035c46e40698bc20fac006862b0a6617bc3a58051012e23bc3ae875511c21a840e981e7011a23c422c81ab00d21d3433981fb0bb217542f885f3060607b437683f3039e140a046c87f0f9e02340d7880883f718ac2f085330bde1d2c478875d08b20fac028809703a623bc0d580690e9a19cc3aa86a10d7e003416d81cf0dee259c5f48a8f03d2035c243800b0e821cd4278858883cf18ac22c85330bc2072c14f8213079208640f682d70149074e0068835021b1f2433b8826812f0fac028862b0bc214cc2f7874b0eba11643aa88e111e223bc15481cd035601a404b8611023a17642f98305060605940f686650e0e119a04bc62b0bc214cc2f7874b0eba04343098355012d043631585e10a6617bc3a588ef03561d5447082a90eba11643a68673001a17642ea85f1060a0c0c0e881ed03d2162439b87350cd205fc07583c9001608441f28502812f18ac2f085330bde1d2c47781ab0eaa2384154875d08b2003414c83c502fe199404b87070e6a1624212846680d30b941f38a0e80a300341f5862b0ece1ed43d487c100a2) (ReplayFast.packedGroup 6 0x16641d1862480070ba400144f58a1213d20f3c50903cd128e28484a2811b1424046446188c2000a1c1c383000506d60da800286f714241bd42fb8a120bea114c22900051b365cf80028d672d2400146b18a1228f211ec23d00051aae58980028d33254400146938a122ff2206c509081906e628481b88cab1954001468f95b2000a342cbab000519ee52680028cef27fc001466f96f2000a334cb7b0005199e5b780028cbf266400146499432000a323c9ad000519065d180028c7326bc00146358a122dca318cb350005088611080028a3b1474001462d961e000a30aca830005184e2848ac28bcf21c400145a992ba000a2a7c54f0005169e32380028b472a5400145a18f12000a2cec7d10005166e49580028407080c00145138a26000a0ffc1ff0005100e20180028b2f165c00145958b42000a2c7c59b000516262c780028b0316740014205840a000a29cc539000514ee29d80028a8714242a145378a6e000a106c5090419150628485a28a3f147c00145178a2e000a28dc51b0005145628a80028a7f142446644d78b2a000a204c509081112762848540880f142429f43c78a12101a1d4c58100050bfe16d890503aa169a029c0530f190ba62ca8634853b0d3c5e8423f91d61d0c11cc159078905ce29785ba806f0b6c2e24003916e08e4430823f006e20641b58c150006274c30188c30ade18a45be82e91189000e11c88610f7e22dc01b881914ea1ff445e836b047e30540d18023096e12fc2fd8b7d0fbe03744578173118a18a446182c70ed2000c1b9831d10660b6c4b386b511de2244182847312b203a427585c9093205e42c98557081a0ee4084829d076d05ce3df88b70472218401b881906d6068c3cc8a9d099e26344c04037806e03743ef80d3116e1efc11c8861034605cc1b684bf08a2180c27384c916fa15ac1d44173806e03743ef80d3116e1efc11c886103460db425f8451029e055445b87bf047221840d1879909da139c05984ad02e6027c5be84dd07462a8211ac3730c1500de45787bf116e22f40ea823910c2068c1d48037078e0bfc45b87bf047221840d180230f32131426885d707c20f7c18e834506c20bdc419884b0d6a0e2c2fa875d0c3222442bd893108e618042e4403787520bfc30285ab0f7e22dc128823910c2068c3cc849d098a13442eb8235013611e427685a9097a12fc26b8543064200da26bc7590062022211ac373117a075411c886100461e644ec867d013e20cc0e9884b04e2260c1a685f50d6a182c365875d06620cbc30c80c702be08d42c4876101dd127645b87bf047221840d183c789d611cc44842ff8f7e22dc11c88610f32231426782ff093a263a1d4c7bf116e08fc11c8861118618a446283a9112108fe26b88b70472218430987bf0346008c3cc823f106624f440c83c70ffa179c469874d17950f1e11f883309ae08e443087bf0f32185211fc4d7047e034c45b823910c2184c3df81a30f320b6c2e28891115e2f0c3fe806b021e03a407b83c70c15135e11f80d30c2608e4430862d0f7d08fe309823910c21efc45b823f097e1f7c06e84d70c5b0c7419088330ffa0b6c5e185c489af08e443088b70f7e068c088810b13ba0d8442582dd01d208fc25f87df01ba12f425b8b7d0c260bc42e286b50a4223bc44888af00d603e43fe88330a6a001446184d7118917160118aaa847f22dc11c88610c261efc0d180230f3222f42e2884b06c2184430187fd0ab608fc2998b0113a217ba2e2c8b70472218430987bf00460b7431688cd0b8a206453a87fd047e2bfa316c8b7047221843df81a31262224230ac8910b0622ba309c345116e1efc11c88610346008c3cc86150ffa18b427684e70c061194262855b047e22f429985ef11221d2c3a687530d2a11d43ae86730d1a230c28085bd0baa0a541ef8373131e184c462462d916e08e443086150ffa1efc3cc84bf0fbe22f411f80dd06b20d3c40c884b0a5620cc299895e8c2b1efc11c886106420d1445b81a30f320f8c1ee89cf057e0e6440c834d10951846190836108420f74165867c8bcf22dc11c88610f7e068c38d890710960b6c1b08833098f0c743a740ad815a131a2e7c61f0c42173c126833a8b9f0064034833c893b068424e45af8eaa1d3435f86730a3108e600488c5047222dc3df8799112222bc17f84cf131a050211cc84b0b5e08e4461862f0b8b008c45e88cd0dca0b92174c43505d116be00488c5116e206411c85af0ade15dc1748b7c8b5f08e446188b7103223341f580dd181e1f7a11cc009118a1efc45b879904721c5c45785ad8b322b9a2c1c06b01f227244b68bb88a970e8431043c98bea0f22295c36b0ee204fc5dc4519920a07542b18a26864f0c9c19283950675143603285d08a0b06541908a0889eb0e6c17d446383921ada104c3690cfa1284104435f86be13d40cc8aef0cfa118a27ac3dd09ea0f8a27fc67d172d13d6168867c89cb0c8421044d9931e136226dc36d15d1079e23b809b0a7a172c58d81e689470eac1b389850c422d8425180f9123e06e226bc4730cfd05861c88160895f17d448d44a382e6136a1d4c4cf0f32068c4c68a2b09d6263c50e844307522df2233c099016e2d0a231c2bd07b509f61f183dd073e273a124c31f01e209242e84239801222bc44881a71189056e4918238814b1a8447083c30426))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2082c31d146101d65078b530e3a123431e40079296083c3dd83bb0f1e226c45d88b50f622234455812506da001c167882f06be11b41ef837317b6179c2d18105108e05942168075102a034c4e9845116a1041629b859b0c4a041451b446d8f760db41dd8007059e20bc4a5888d11761e3c44d82c705a20af440a842d09fe211a216c1650e350d7e3dd83bb000e0b3c417878f11360d7c1f18847058e05941728814859f0c741ee83e305a21bda092c20f0f761ec4455894b116a223445d878f11361f6c06e80750d6a1aec4728125108e059441780f90932168c0dfc96b09de120c21241658d6a23bc00280a301d2166a092c7bb1296008c10787b111561f6c06e80750d6a23bc45a888d0f1e226c465882f05b6028c29b85a30b3603a418381e50a35028e35d88e50c9a1ad4477896b07ea191203ac98305e620bc16e88cb108d00e64a587bb007222ec4558bbb0f7620bc03a88b50a6a16ac092871900461d543ed80dd13061aec32680a30d6a23bc455888d0bde1c840df86150b461cd426c80f300ce096431084d5170a11b40b2803b08920fe422380c101ce180c1eb811084b30dcc3a180e9085906fe35c85b11395059630a85a309b2019c20840a3885e10d426188b5014620545d48b8681470e2459b816480eb20bc3dd85ab07760db40038075116a20bc16d802301461ad435d88ef0c9a06fc1b98bdb060605962c785a303ca147a051c435085e20bc16d81250e32083c0b2898305de211c246834d12d62ea42c785a30b420a2c28f40758f7616ac09288ab0e3222d425589830d76193445a85350f7616ac0928719059e158c28383f3054622ac255813305b613d410c82590052028c02c80750cba195a27ac3bb000e0db429a85ab024a22344558719059e0a8c1a68b370ac6086442386150b46141c02a839b09b20fc420880bf07bd0b3e1b685ab024a22ac38c881509ea2e9c21386030ab615dc5d48b1d059d13d61b68451170a12ec26a89b30dce1882255c0d3091a11444b58b85059f168c473412587761afc3508165108e0b7438d82f305de205406980dd068a1f6c0b488b5000e114441782cf170a12ec0a789b3024a1bb2167c20f0ade06fc373807b12122c2c25541bf87be19dc14a86b882cb0eec1cd836102d220bc4c180d301ba1f6c00384510b0e2e1427a867680731eec1dd862902ca211c1b0871301a6037c06e80d70fb622ac0038451119603442c38b85105e06fc40a8ba90022163416780390e75059650587550d7e18a416e871b02ca0bcc40a882f01ba0c743ed870f0e15059650587550d7e1c6c3a5875d004629742fa86cb11de1e3c43987ef071a0e2c25781e90afa059428c833585ba037c06e80d70d5218dc19a41bf94161d4c34687550d4214d43c78873054608640df86330cae016415180a917ea16f2389ca0b0eaa1a8435f8535130620bc18e83950a56205454383888a33259c45a438985460e221ecc3d90e9623c40f28a2f11690f66294842a845315fc011838d138624ca101cb9d10ba0c8401185ef0e961d543a688ef0d7e19cc45a822903ca0814101882f0e6a1fbc44c884706e60d841ec833d0eda1c5c09188150fb60d6428c4229973a21741908713105e1cf4114888c8e7b0b6c01185ef0eaa1afc3a588ef10ba0c840de898305de034c06e83450fb6001c39e80e902151cf60028743108e0dcc1ec833d02461c5a389c32117920c5236fc35311c20f2c0e480a48d070d4c28c423f8f760d541038bd1037a073c417888d0ff20c7c1028228802b00445d389b3002a0504091833b0482027a04bc7550d7e008c5f288bb0f76211c1f582850352034c06e87f9012e18d43ed4097908e0d1c3aa88e10e9623bc011878f10e6226c4178097047d18d618f8249165617441238099177d08e611c88ea85eb0d3c17a42558d7e0b92129c7ff0c6a13bc34188a30f36094c4c186b50d7623bc32688e503a21912129c7ff04a623ec35a82550d75094e06f87ff03e218d427786830e7a1934472866b0d721c4c52185031396094c0538549087a016432b86df0acd1cf606f87ff0c6a13bc34188a30f361b1c322869d0ce62f62322c1f105b6008c18389f702c61ae43898275014e191212ac7ff11de27dc47889cb050207c416d8023060e058c31a84ef0d06228c3cd887f0c9a239435c87131486140c24380a70a9210f43a08ac704a909f60ea84a480a7014c13e473780a62af2308c0530c21160e02985828a57014c295420980a608221afc05306bd13fe02984fe89cb014c27244d980a61362132c05304c90b3e02982ce83db014c0f642d780a60b5a1f3c05307cd091e02982468083014c020442180a6108200ac0530029089602982248cab014c32a405780a6015a39ac053177119ee029867a8e5b014c4f2471f80a62daa324c0530c911c5e02989ce8e2b014c591416780a6059a387c0531599153e029854e8e1b014c4fd45a780a6169a15dc05305751c2e029893c8e0f014c4c543ed80a60fb2218c05308611c0e029897e8867014c21946fd80a61dc237bc05313b102ee02980ba8de7014c4e646ed80a6279a0a0c05302811b9e029898e8dcb014c4be42c980a60b22214c0530851175e02985d688f7014c23d46cf80a61c5a33ec05312010bb602982ec8c4b014c33e409f80a6027a20dc351083514261ac887a85d3) (q (ReplayFast.packedGroup 6 0x249c0888611101e03a40698841069a0d2a187c85700120a6a152c4030a350a6e44b8887114e055c347427791f6291c4e5415782ae13bc44f41a78d3e0e220abc023113e149414d88f10e9617bc15288a302ae215c3158007114e069c3da88970b5a1b3a0d3c8a7110e069c44b4157854a228c011889f0a4a0a6c39086bf000e09dc407836b02ae1f5406e87b5034629d416787f312ce20a213bc89f0a4a008c14d88f10e3a19cc39086bf03aa0b940a388410ab621d43ea835904ed0b2e1ac8904854b008c44f852505361c7433987210d42116c22b8b37101e1ed415286290c5e229c42b800706d629d40b487f31052073c1ab85b30d710a96011889f0a4a0a6c478874b12650a6e22b845b0a150a462b78684850704a45aa426985820acc04f41018e6a0804080896c84b30a441d4424f863e092a11cc2db004617bc35b85c50e961d5447788e104720c12125c0f112f508fe29e8b18847b093c1344203833e1b9a0f1c31f047a19ec0358404839b081418d87830dee1a620bfcb1f013d054e07a806c828b10840c685d6824b100c079410589ae187201dc31b007503462c48558812f14e4166856b0b12171a041c735021d01de16e834f05dd005627780230bde1d2c3aa88f111c21afc00a80d906ee2c341e1401586f205fc1e24007800e217400a87f900ee025c06888ab0ab6008c5f288bb0f76041417886bb11a623943a68125102a020c2d58571039a22d45db81d5028e135a092c5730107020c45a40d1800e00543fc8077012e21743dd8355068e0d4c3ed8847102a00445d38144812f21743dd80d102a6180c455812506aa0d1c1a987db108e025c40a415381a20d144558125804621745f288bb03c622d427785250f76041417886b511e22234035853d024a15ec2c8850b07fe010c4b0841307f22e12082c2db05ba20bc42383ab123d034642e89931172008c5f288bb0f761e3c439889b116a054c041852f102a1d541f586bf108e0d9430188ab012e1f6c11f822706e60bea04bc365002212ec26080d10496163203bc0150ff2008c003885d17ca22ec3dd80d301ba1f6c082820306de22d430184bb09822e1403b88b91326020c2978791012d092e0ed873a80ef164454580770c3e15640bc8635051a0ed2101c0dd0fb6008c42e8be511761eec40a88b503aa054c0f182030d762394246896a840707541a981a90466211c251882e83c7135c29c812482a707541a988b9132614bc2b186b7094a22ac4468631105d04862908124820b03743ed80d3002a1fe4011800710ba2f9445d88b5020a211c0a288150242156c0ea888d0f7615c42248993094a197c45541218bf622d440a81d506ce054c21a8b690aa615540e68993165e0dcc090882e82a72e142bc812902a607b20a2c3670ade15dc5c285fb07cd04160118329020a20541b785731172264c041852f012d04162ad802317ca22ec0ea82e50d76234c472874d028e020c2b884d70ad62e145db88aa810722e44c982a4802b001c00a80d301be037406b87db03c6211c107802310ba2f9445d88b50f62073c101855b020a15ac2b88b85010622aa082c20f0f1e21cc45c899316ee041425287550e9a1d4c35086730d1a070c0a24203916a073c10787b106ce008c42e8be511761eec3c7889b0c0612ec2608b8504061d2c3aa874d11de1afc350867300ee22e434188150d0a281c32283ab105d01de0f685910326187c596855901a20cdc12580770e75080e107885d17ca22ec3dd810503da16444468ba5165e0c8a0f1c20f004621745f288bb116a1ec40e782850d76234c446848d11ca1d3457a896b020a156c29b84d70249041645c8993137d00564a58023000e21745f288bb0f7604143aa86bf1306267410382f7105e211c3ed834506a60eac3a88b2f102a2d842ab8ba10029041642e8023020a059e31789be820b008c42e8be511761eec45c88ab020a260c4ce8207105e211c3ed84a307050416011885d17ca22ec45c8105111a1e3c44d86b50d7623bc47888b502ce1c7c41780a304b216a20b3c8e50c9a22e43dd8023014211dc03381670a6e13bc0a3896b03a2156c1f8841107fe142c2bd8a8f0a9217242c582950e62233c12b41679282168c20a41258c3e18742e3829b02f2050414386f30769041610787b080eb189419e403b86c20e5419d81e300a62c841418166800f1eec00387f9064200ec45c80750e2e04144178655073e03d4187894707b222ea082c0750e2e0634308884705720b2c01d83bb020a13644554075807622e419083bb09b60d7c3ed884701ba01d4092882f17a21aec4728105040626ac1f088150e6a185459b88b484070c841b9860b01d20e8c373873503cf01940874105917222ec3408229040500ee190803b020a20bc0f386a3121e2f245c541e7859a1bdc03286ab03ce2232210c2cf07b60e7439a435f86c21392148c69900ca1bda0b2c6f707c1049619088ab0b062232082c321059a136c3ed8075007622ec5e886b511de04941b088470fde07940824125859a0c841f183db0e6a0a44082c88d00d614f41154075868a0d3c210884680770b3426d87db01ba0c843bc882f11562c7c39a872d09b21c541b98065068a182c074810e80730d6452040078f7600e445c8007115622d458f873509b20b44082882f129622342a7875908ee019c01d841107fe) (ReplayFast.packedGroup 6 0x12ac2ff8514807b081418f87010d0e0e8418a80f10b4e067c04d865504b210cc01e81108cef18a44604433886616943204165863e088c080806502c9063e0d0818f013d06ae00481aa8cd30eac5b0465d89fe187404a865d095514fe12883708357231c3e0866910fe1e6c0d583570ca21f841aa88b111260ed427f864b0c3a0dcc41a858f0a7e000a0d5c8c70f820eec4588893076a13fc30e829309fe0ed43258649095605040d546698f8218ac463889311620ed427f86490c3a0a4c248809e8ccf11a404f4665812a12ac30e86210cbb1bcc0a08293035519461bc84731149192e1da86490de613fa324c1a108d2001a323c46908f1191647789f68b5b0d1c2d642a586c603845598141075a0ebc0c9875e83ff07fc152463d854a08840f280e90b1518de51a809e89bf23a426f463585721cd2318c1a307c1145618d80530a2a064438b83da8c2f0c6c1028b3c81b7036c1fa86e103a117b61f984e08bd318941ef459780f601d22c5c0231335122644a83570f86114e22b843d832e11e220ec4bb160d0efe1b989f6815702ac4a4437b929e17ba132c473115107be29e8457082d04e64e480f904ca11f208cc0e301c21c22055c0ab1002230408c81d5103a0b0c2b98051112904662f680ab1002008c3e188951166115c29e806b12aa105c20a881d07e20ffc201835312d613bc388891711e220dc287831f0b2d02ae1df88c109de26545b680ab106e16ac3e1820f00462254459845701f2046454b84a302fa09940c7819708ee027c3f1835501ba081c35a86bd0d7623c409e88e5028e25ac2ad83f1091204ec03784531152164c1bd841d0b91046644a84ef0046220c3cf84b106f22d8c239835501ba081c45486b50d7a1aec2a388f1027a1934472814712d607441f8843d0bd2159c14f8213043207bc0f5805508220ffc285858b0e621cbc32c88e90286016408c8181027117a6441879f0e521c9452486af15ad0efe46083bb077e234c0e787c3040e1f8c5b18197152d0efe46081cf16da1f0c34e85e8815702ac46983be81570b6c5f3881d0156061c3f143bf8f860eec34e83bf1182073c2f443bf8d3a1b0c0f889f7077e265410945e9912a22cc22b85370806010c2f38157082a22a402a844911fa08622e3c4150882104a12ac2550ea916c622b84108b5b0dd40014015868e149400a419b8336027a2d4c6250675168e0c8842d000d16861438aa08b3b14f41668616888712ac22180068b2f079438045158dee06940294117822e046c270428d880a1452058c26f04ce02c40b5c16b051906de0db826a8b1b100c2a24583859217222acc191034a027a2a7c4770945152622b84148a7311b40034519833a0f7a146c28d013d014629e805089ff0ed431044f588e60de416741538132054a276c0f9063a068c08780670dee24e2275c4570a6e100c261815708f210544ed8034898706940c884c285a3069416883de847315bc6094003800608e200ac0030029028e00180a289d3000c36f44e780061912052c0030149138e0018a5a8837000c20d44e18006236a113c003044d036600180d889bf000c50d42af80060aba26ac0031531134e0018a6889a3000c36441438006050a267c0030de9133600186648997000c37744c98006192a237c46f08f1116e1c1847888ab0bbc17b82dd01ba1f2a167c00910b105160a282ce883f0f741f1839f0e0d107605d831888330ed4249432380d6068c08783e101ee1c5a14dc469034a001a0b9c3b50945055e201840e817b11b43734095895602f4251400382ae000a049c3b51515023e1bc860280a3115c2e64003910e0c8c42b80090646215c001802305361fcc20f808f012a024c20c841d00a2229c201845b08aa227c32386670bde228c3a9868d02e512fe20a84130882004a1a5c3b50c390c8e1a588a3064612fa261c09f0bae13062cb85ca897f115c3da84bd834611e2191c53706f2115c239833706450d2e14d87f30696008c20f841d08320254049808f08b6115429a85ef0eaa1d4c35f868d0b6a16ec2ad82950546203c1b58603113e073c1ab87b5150a068c06e83e313060c7441443c98bd20f2213dc5f504f505862f4816082bb17a40ae44b9839e2f6a080c321020109661908258828b0c740a2438d8bd20e32257c5e9095d014e18d805284670d4c119426581360992003c4eb000d12de27480068957139c00344a389c6001a23cc4ed000d06860d08006834b0694003418b8316001a0c7c18f000d06460c8800688ef132400344758972001a239c4b7000d068e0d1800688e31384003446f88e2001a236c479000d11a623a800688af11cc003443789be001a216c4d1000d1086269800687b3133400343c58996001a1dac4cf000d0e0e237800686f312f4003437788d2001a0cbc197000d066e0cd800686af12fc003419d833a001a1a5c88702ae001c0018857069614dc4518629114e185433e870d097a12dc191858f0c3a133c44b4003800e18ac31788a7114619a4001856b0ae20c8a1a5c157110e001c1a588a30c52229c30a867d0e1a12f444b84b70646100c2ce434b82ae221c0038473066e0d5c19184bd06950d5e25b834b8d2a1ed219bc5890ca105ce15581728647007400d8013086d0a6e14d8006861f0d8416684e485370a6c0ab88870a761ed4035830f0c920c840d18a751052))) (q (q (ReplayFast.packedGroup 6 0x207440d8149017607ec1e28115101902ee317881b0c5620740d080b910060d1440b81b10af6135c13b80bb0fc906c6315881d026f04dc30e41a180ba2014317862b103620743d3814902b7092c0d081ec82430d9c127405d8652264405c880304921b6c48c805d020b25a440b405d83ce02e4401824906ea0b8c2f286d711de0c0c36d89190eba1b2c1dd881b00ba056c40e810502420f140fd415b85c60e3413d80ed0a9a06c40ad41218172200c26b81211591017640d80b9100609241ba82e30bca1b5c477830303ca18ac40e8105076a01720f3c0b91006092436b88ef06ea0b8c37587e503ce18bc315881b103a02ec0fd847304d102ee409880d076a13fc22b80510176001a0f3c0b9100609242f286db1232079c2f7424984920a54194825908e60de41ab86fb1016002440e880d102e09f440d81fb0b22115c2e4427d8172200c1ba88090ee618bc297800284b30964004881c84b3096431780b9100620243b988170a5e16b212cc25903f609a61e283bb0cba204a12cc81b06520eec301837104d21e9a124c32907760924317881b0f4e09642ff837104d3114c40642598172200c124862b103a1e9c317881b06ea0ca4127880b078205f40a4824a849f0d5c0cb824b8c0607ec1e280790b7e1872124c0b910060ca44c88a10848f2204402423f81a61f9440b823d8172200c4b38533039e1ad44af84b911de204c4068743080613ac074849510360ed4314881c84571b9c4ad40b5816a13142f54225832a08761908164840318bc2d64025804a00ac10a41e18b6e07842da41ff8bca14b448941fd85ce2f7208dc1a309da0f741f183a1073e1bdc05f8649169611e205cc0b90235079e292881680fb081429d807c83c7151414641e1815e0aba0ecc2e90ab212da0a4c47306f21bec5458137876a204a08dc7a7100e046c31580ab026e203208dc11b102d04de32588128237046c40380230a6617bc3aa86a1026e29ac56981e50d7e0a1440287a7001220746158b8e826f046c40380230a6617bc3aa86bf050a20143a68673039e20243b9820700121f1c40e8149077a2b5417783f507e6156c3ab87290ace151c1d38b2f0c0604dc3a8414990360d143a8866903f62cbc3018591026f109c126411b8fca003c3d3411588ae128a086c53b03fd040611684ca81731e9c40984ed101901ce22f84e680e301cc03882e303cd01f618d839f0dee1c5c4da40538a7a014a03cc3c508e612da02ec6b309ae14dc202851e80af25ac24e83f10b61014e03585488083046c08a84d0802b0cb42ec8332801f005400780f9063e1c041008205002e11f404f816502f20f1c509401780ca076200ac91f001f00f442d800f06a608ac18f803d10b6003c1a3884512f603d400a824f0e4617441d58345102628143c0807903b624bc13785d30506015c2268b88802b003c115803d10b60c7c0fe810d002e21141a48812801f08ac01e885b063e22b405c83f1001e07f4286810d108a00542778525008228b40de88de808322b400a831f0456003c0fe810d108a005c409830d1161005600781fd002e204c115831f16621bc4456803d10b6078c45882a70a5e0962007c0b9063e08ac007877d07da00fc28680410446044405d8310801f0814029822b0ba2026405c800f00820c7c11288b10172081400a83f1115a00f442d81d5004618bc158400f840a005412880b904560c7c00780f1049609244a3805d07f6089421988b080bb003c00a825103c1005605c83f1115a08ac01e885b063e204c00a824b0efa17444228205058213bc03e8449088201740de821d0b9a198446f407d801e0ff202ec42f089201f411e4015902602e4115831f0a1a01041f680150446017413486f3062d0056409822b0a1a02e401f831f029200543ec824702210056409822b0a1a04dc4588205026600541b283ab06760cf40348100802b081442288ad0a4600f442d886f0f1618bc00a82ad004600540c086dc826f0c7c16183a9047e014a05cc0b9026e22c429e888a826f22b401e885b0c5e04dc409856304fa0aca186c2dd04d90ace01e8137164e204c42d88ad01721484102868704b30dcc31786410af62b0439f88e1078504de09b8205002f08ac18f877d0a1a1744598805d002e1c8a09bc5ab0172101c03581370456104423485d08493092411540b9911608ac2e8806b063e096410280b9082d09660358409082509262e98248845700f442d8009116507660d0810e82930acc5da4101811a189a029c03d10aa014c44583b50d25014e0048894807b076418f830d0e020c3418f841b0e2e08ac01e81a300a6101c3bc8083862a18c426e84a90dee11b423c4053863e04040d18111010603c44ef831f0346044412c80530dee05243234433908a1f64456881301ba067a186c30d04021cd418f810e88370e7c18b4083863e020a0cfc2dd033d0c560d186310a721bda041c96d01050bd616e82f483cf007c20d416580d6043a080c16502020c7c18a81e70ded0c56488816582ca0c36100830c82cb0404029831f02ca1c5c1e78316861b03d418686a3013d040631a810084b30c7c1f08b150e2d076603286f70dc906d603289ea833f0d344b7403d863e081432a803d033e088a01ec03d033f01942d3403d8b4e067c04c809b0caa0964102831f0d0e1c041d0803d03b206d42d2843509ba) (ReplayFast.packedGroup 6 0x1f043de852f04221f0c215874b0eba18a40cf87ad04da1e8c0ce836d095611e430184c508ee111423484af039a15e416b87aa84db05cc3e087bd0a5e08443e1842b0eaa1afc0cf87ad05b60b2c5e8800d068a0d3c30187ab0aee15bc0f6823b0ab2093e23b84aa8423067c3d687b9020a1eca0e6c357167e180c2bb823a833f05cc3e087bd0a5e1d9c3d780090c5e25a42d687c30eaa1eac35f80d904661e8c1d3800d06ae2cfc301857704760f14579403b8f7a00ec3d680090f86067c0b987c10a5e008c31785ef0eaa1afc3a686730d06003400487c30ece1ebc1b986f307620eac11387ab0f460fac1b78357017201ec481419f89fe1ee201dc03b0f8607343dc403b82e61f043de852f0c5200ec3d2868b14161d543a687530d7e19cc346819f0f46037403b803905ee0bcc3d5800d068a17741ca8a050a020a0c4e0419f833a0db41ab83f70c060e54108855b0b7a01f62328478807705cc3e087bd0a2a1cdc18d803b06d61e8c3d5800d01ba067c34c807d0f6507361da854a8203176c241848108fe040419c41bf869a09b20b9c0930f8600243d6829902e60d843d589d3001a1ef40ea81cd0f4a1c6c35a86bb11ca1ecc22b8479037e115c29b84c2839b024c3e180090f5a0a644e9800d0f7a07540b983610f56008c17286b50d761d7447287b300121eb416685f508ae14f402885cb0ab615ec0a384c3039a12dc12787a882e705cc14c86030ae22da411d854f0f710a660b9828305320cdc29b87b285330d5c3d182990f7203740b982830ad6024c3e180090f5a17fc3de868b0b46175c2e4857b0aae164c2ac83df07c60c94185832709321eac1ff82f5148e09f214cc2830ad6024c3e180090f5a0b3402887b282e7115c3d9409381260a6c14c83c504760e0c0b9429b8506024e04987b882e71ee40b9809305050a6608a87b2851b18bc464428388e60de411d4015870e23bc365889904f2005213ec5e312e108fe22b823e830b1334344818484f715ac2a9851f0b1a145a134c5570675096623a8246849f13141c586188497115c25e424986ba067423a81290b2e0542123c37906ae1f5a11fc18f000d04e607c831d16b6253409c80670ded08f63a58ac881db0b8c1c580ec844b160428f42218e16003210ec2c70019084614a82a307be06361ae800c80db02640c6817700d9017602e862084070a1c30f41ed86ba12820f3c6e3099106c647a800c82930c840a4873507460ae41ed415788ae055a0cdc4570a0e051c1f881578a6e055a0bac3dd07c628040ba8287013d056e1a2836b04da00320a6c36b001904de3ee846b0eaa1afc09b836b05ca003209bc1370fb905261ee83e3074a1c5a09bc46b0eaa1afc3a5875d026e1f8c3d1832105ca003415f89ab04060f8a09bc1370f921f641c586290c0a16ac19484af147213143d18321034612ac1ee800706f2280422e8937044104de01e87a282432f14460411786a217d4556801f022d02e60c5819a8147209c01e87f080c314bc030408791a60c22030c1d50a0d003640688130f4e01843e38121010e028c0908345001a201c09b80610fca1f1c40b800d100e037411e40a380c21f1c090800d100e02e440187730292205c1a780dd100a0c3c3f2845f0a66259c05184ea82930dcc03087c702420d1400688070172200c40d8817069e037429788050b9e2074314895f08be04de27280ff8c6a1842043c34f100901860908345001a201c05c880300c212ec3018299010e0dcc5b087a7100a06541c583df0b822072043c00d100e1e9c04380e901ee052409b83210fc9021e0068807102e1e9c05c880305b608942cd84990fca0ffc0a640618f4e0034403819501fe056c10e800d100e06540908345047e1144084806700c2021c1ab815482b703fc0068807032a02e4401881702420d141b983dd07be0c8414a87e50342156c4d0859a81ff00344038121068a03a407b8137064203fc3f284510df605240ad81a186ae180a0adc37302420d1405c88030aa6187c40e838b0aaa20120a4c00d100e205c29980b910060b6c09083450bca0c1411e86c30ce612341ab89c115e904de0068807032a04841a283e313ba0f7438b811106e608fa05ac8f111de14d42bf81f10169048605c880305b6203409b88e305de048422f4137801a201c4068813026e1ad446988ef0e9a05243f28a0b1036115c2d185d7001a201c3d381a3101a02e440188d30e9a04dc35a88ef02921f94505881b08ae11e41bc84730df607ec2e484610af609dc40b4149801a201c3d381a3101a04dc05c8803064218441238164826f204c40e880d001a04144034121801a201c06980dd0f8e14143d34105876a13fc14d86e681770b8c1c585f50662293c257405d8c920502006c1490176003440e85ab0532017437d8553026d017605c880300ba201408287550d7e04843d38379088a061c21e87c6820b02ec05c81051005052605d80b910060524469874d0209052602e88050172200c09081870c060d5c3e34027804e108a090c34517a20e9a05dc80d0172200c40d8009103a205c05d805d100a04841a283a701ba115c01b85210a4a19fc26b866f10262edc4c341219036002440e88170f4e017440280bb0172200c22b812102b611cc3e3821103f603743378525006d036635f88e106aa089c50f8bb106fe036205dc62f0c56)) (q (ReplayFast.packedGroup 6 0x8a62ea85f90bda140a10ac74d0ce61d2c52f81e90656193a0dcc7cf0ed618ec55b418388d61d2c47780231112073c3a686730a660b743aa86bf05e6121c06b8be905ca1b2c3e7876b0bea10940028a5f09e21aa431d8a7b156d051e0a381831732051c3e6805d80121f8c3d187d900ba1f4a0c1c1b9028e1f3400487e3030611ac3aa86bf05b61f7429289050fa6085412081da842b1f3c3b587e10c5e16b400187cb06e608f417d41db842a01420dcc1470f9a00243f181830f8a00942bd834b0fb1060e3e487d3028e1f3400487e30f46192c3ec416f86ee11e202ec3b500b905ae3148228828f05ac154816b06c2060c3f087dd0f8a1d1423587d30e9a19cc0a3855b0c06076c1bc836108d61d3433981470ab6180c4fa89a70eaa1a843e287d708ae0b441348b650b92027c14a816f0d7206e43e441db88d61d2c4778373072a27dc3e4416b862a1f740c180b18fc21e8c3e282cd0f9600f4190846b0eaa1afc172824105860534169814907c628040b580b104d6076c4d4431583061f843d187d90fa6092c276845708e61f242d18247004a175c2b589788307060c3e281370f960aa607f87a283071f740c187c908d61d543a686a10ce6073c01282a9028d060e3ee87a30442060c339874d08d5088618e814d04421cd41ce82af07b50ba6149818e82a7015412b406d8346175c2e1806d000d020e0d181530bae020a0fac129054a07d400882e90861094615c82410b99009e0d587fe801b009c006424984920032115c251045501ce128807282430944090423984720032188c58300190a96152800c836f06dc00640b181620032148c29100190c3e20f800c84130824006430d8a560032185c2510b9d07b60f6800c86130f9c006430784a2113a17bcb4700190bd64e2800c85db25d400642e992a60032008c01100190b9e59f800c85ab288400642d393560032165c25114750b2612889f8858f1db400642c58e0e0032161c9d300190b0637e800c857f27bc006424d84a2093215cc2c900190ade502800c856b26cc006413f827e0032159c2ed001901ee03d800c84bb0974006426184c2003212dc25b00190ac615b800c855f0ad4006408984a20222122c2450019098e131800c855b15bc006429b84a215e203fc07f00190a661b7800c85070afc006428184a20b4a13fc25105a909ae135800c84ef15dc006426784ce0032137c26f001909062b9800c847b0d9400641db83b6003210bc2c100190856161800c84270b1400641ff86d200320fac363001906ae0d588630f8203fc3e0884d04260854463838b03ce07fc3f081a306420d3c06e860b01d207d210ac1e711260414458421383ce20d401e87c083ff1f040ff832103cd07fe0d5886306da06ac431803d032a052407f817503eb059444941e78356218a0d8c241001903fe07f835e82c709fc140889881cb208400787ea816b15fc01240a98be229f2053c47f17c219d426740278e0e2a7a012c1b103e214b42f282db01520094013862b01560ed405a86eb06e613fa012c2db0a5a179417c89cb0e42194c53c8024804f217c01388bf01ca23040b180a700761794363866b0d8a1d8c0ff85d50716186426281a3000e115c44740a78bca14b40f881630d8e19ac28883ff0d86234c01d81a3004e06c41078277014e001c24a846d08ae03dc04f85d703ce0f7c1cb883e83cf0d141b589d50019029e107802704ee179429681f102c61b1c3358511009607fc2ea86c50ec600ec0d181b1098a10b430c85d706e60e441c980a707bd058e01d81a3004e0b6c0d881f1041e179417c8a79060e1bac074816306e60e4413b80a707be175c15e842d047e0f1c24a40a783e214b42f2834506d600340e489d50d6a1aec478864d0a22084c10a80a703cd039616d81b103e217941da80e516b21baa072c3b50a5a02d6363866b03ea1442054c1b10a5a1794141823d15921d2c478875d03fe17ac2ea84c5076a183c460402783e214b42f280b50c5e059c14d80a90e961d4c1bf88f10d1a009c28840b585b600ec0d881f10a5a085c1c4800d01ca0a0c11e8ac90e9623c405a85eb076a0a6443240e5842e07c415689cb15a61c742d980e4855b18a40f8852d042e0e2400682db036200ec42f8299834616ac0d388c109fe0a641da86e707460f4c30e800701660234358826a842f06c434d80a911de23c431485eb13960ed446041b183e206c410b82af0d3623c415642af95a622b20d3c36b04da069c00640cb821e032c088429987c60f7416286e6842f06c410b862f0a5a0a643bf802510bd0a660d882a3052a00ec0d1814d07be0dcc29682db1466012c01288ac842f08f445640a98a5a1794395402780960df415585bb042e02a414c8026804b07c44e581cf0e421afc32986a1004a259a11ec52d047a272a0d8c1b1041e09de12988be836306c413b860306ae22b43ec89cb01ba1c8435f896684ef22b41a282768363156c2b981b11159009601284e6855b272c456429b850614b4554823d91e208f214cc65909910a0e29685e511de1d2c2f7426d868a0dac483800c8423158c42941cd8dee0f6a0cfc2e30e8105ce00487ac807705cc3e087bd0a5e00ec3d4819f0f5a08443e1842b0eaa1afc13681cd0f7109b616d87bd06ae0a0c3d180dd05962f44179800d069e06f434587ab057e25d20e6c7b302e6) (ReplayFast.packedGroup 6 0xf8c16d898306e60d1435a86bb0c161b2c0748017021e189402a883f0bea0cc400f80c702be136c07780150cda01c431983f5005d01660d181d50046092c22b8007095216743f6876f0fee05a41bc84eb09da168c00a87f50a4a13bc3f385d706b2151c2b582db1306172417f83390d6a15ec2b283f509061d0452485f3099500e60ea800d0012218c0c180dd06b2215422b885b00721fac072853d00d6058c16d84170a4a13bc1f883388073002442d80dd10aa115c3bf885103aa008c107853300721ad435d88d30d7e23bc478864d11ca1d340cd85ef0ab6054c4b584ef12820fd42418073104203e40cb805707fe09f4287857b0c0e07940f585c90bbe0c6414a82e1050e095c31982810cae028402c4197881a250a0a9c5370806173420a829502a5060e006800910c6005442a816986ae114a0b1c06b0a7a179c2018069008612fa0a3c0cb08cd04de0cb8014824309dc5d6406580ca032c5a240d9850605341f140b188f22d2c00340ab84e207da045c1ff002900363e180d9026e02c4400808b0f3e230400682ad0156053430184b116c6068c06e88b3112a259c0e782db00461ad435e86bb11de23e432688e501b6139c2cd80e901ee0c1416289f081570364460800d055a02c440081cf026e022c43280ab12be1adc06e834503420052006c00d002a037406c81370162200404581cf12be02ac4598865029a068c08c88a904ee023a08cc473049d003606c84890532107446388c10c06156c13b88a9112a127c09080ab10ca068c21e84ab08d212b41ec814f02a2027c006811904c606ea090c0b11002073c09b808b05f2220c3cf895f06f6037c06b874d0ce6294c0e185ed15e903664608121069a213c1ac801506a621940ca80b11002022c06c896701a6161c44a834508a222a400a819516c611e4301846905ad0366058880101b2022a090c121118104de0588b6d1001048605888010392022c16d82ef01b3234c3a688950d76239432682f90a660dec05588b310ca068c06c8a97095611e44638121085a11dc1bb84690712100c04f88a903ca089206cc0b11002225429986bb0d1a239432686bd11f21ad447781c901161e7c2588b6308e60de406d88a909ce179c20188c70ac60184151838907e226940f280550a3e10442bd89148163083c04582db118202c401380d910ca068c19082cd07c60f841a2814d06e6241435a88ef0e8603a40b2889481b302c410780271182022c17c80ab01b2234c3a6837b0a42149444a806b08ae07bc19b8137094611e40b6818f0576130209bc44704c903662448015030e022a058c8c10116220c3cf852f016202ac4b485ad026e1d5442786bf01b208cc00a8b63032e04645a040b19182022c43281a3064202c435a88ef112a059445980e908b20c8a09bc52f0116220c3cf80ab12d216b43aa884f0d7e0364119811f80220052086cbd1002902c604580ff109e0b9414184db053a0052045c7c3011620040078836811720dc04580ab10ca1f0c44a84ed1165022e3e188c1011620dc058810d002a0a6408f8347109e0044159811906ae0ad208fc0b10116047c0e785310556008c052c1670dba02943aa411f802a1224463408b8162005441b8489118e1f0c045822110c9043605880150912231c045c08b118102c641b80b1118e1f0c08687550d7e23040e7811f028a081c432411f821a1d5435f81cf068a2c42086c02316da17ba058c83701620d541a7835910ca213c18687c28163008c29a85ef0eaa1afc46081cf162102b60ce801481170a8c2b181cb0a660a5c25287390b6e022c01185ee8117158c0e587550e9a1a84339808b151e157c0e180ad03f101de0bd81cf00ed02460b185b704e609d444c405d87361564310805d057d01a629d806b021a0494381405d88420b1200ac01500d21f2402e87cd06c202443f081450f45024600a846b0eaa1a8403487c9028e01743e686170f8a14d43d1830d063a0c041c4405d80ba0052034c7d908d61d5435f80910fba1e8c47d8345002a051c3e982db0bca11ac3a588ef080604942cd849301d201a424d830481231f7404887c5002a1e8c1dd846b0eaa1afc0a3823300121f8c14887d90fa614ec03584030086171c3eb40918f8a005415487cc802b1f7405887cb002a053412a846a802b1f2c16e8345028e1f3c3b587cd0a7e00243d187e308d61d2c3aa86bf050a2fa40d48c250f8a06f40e3822d001619e434b8015026e1f2200ac6cb11de0b740118375060607dc048801504f2047c2fc832e81631f2c0a387cf0ed61f7401182dd01621f345cc80090f461f8c235874b0eaa23bc47086bf050a0b945f481a9184a1f140de81c700161a5c09b87c906ea0c0c0f281f70d9a09cc3f0862f078504de102831f0ba2143410b822281631f2c3ee81690f8a04dc058416985ba11ac3aa86bf17d20b943a588ef00461f3c3b581cf05de0bcc3d180d7037223a40c181690fc60014135416982d209a43e441b98a661d34339874b14be08542fa87c902d21f8a0c1c02305ba11ac3a581cf0e9a19cc29987550d7e0bcc243822901ae1e8c5f482e50372060c135c2210f9106e63d1853308d61d34339874b0d9623bc3f181b902d222243e442298bee1d220dcc7cf0ed608a40dc4269828e1854235874b11de1dac18284d5014213643ec41b98f9e1dac3548a7b0371)))) (q (q (q (ReplayFast.packedGroup 6 0x7c45f886d00f2005402884ff06960ed414980b9095501e606e80370c5e01e442f4051803e21b445f835706f211cc00a8bad17a2037435a8037115a23bc33b84ff077e0142044c353003e22fc436862f08c5021600a853515921d5435f874b0eba1b2c4778085053209dc1568bad09761e4c43b82db05e20bbc06983c906122122042c53508c501e64478105115901b6036807881070d14301835700f30d6400a406d801a0d14151805514161d4c346806d0ab60682036c00d006219dc2de846506ae067423c406782aa005202bc34d00ad016604c846900ce105408780cb080603f202bc8fb0eb61fba02ac5350a66007c45f405389760052028c58f0695011602b839b06c201142ac82fb0c2901161b0839b06160afc157805c803f007c01d403986c217a200fc01f08e600cc0d1824b0232222a019c057001a16ac0188009007600e4120885508ae00cc00f84730c0601b429b85cc806700ec0198057001a007c23985ab006200e415c83d9095500ce02b800d0b5600ec0c782b1007200c200fc01f00ae003402282cf070613d401880330b56002422d84a3007621540b680390a6e0942022c057001a007c0198055008900ce02b801f0b5600cc02c856b003e0144036860306ae076c029824505ee0edc0958b0b0572099a029c057001a00c42928b9900a501b602b800d006214941a2806d03b608f4029406d80ae16ac019405980a2115c02b800d003e16ac16784f50ae2180c30983450a4214f4029823d00670034019803080a7015c006803109de16ac00488390fd600cc0e7805308aa1ad435d88e500f1014600f805080a70d5c17a405180ae0034022c00910a900ce01c803a8063002442f401f803e00c40198031003e01143fd8b8309d622b2022c031003e14cc3f884eb0fed00ce292852d0ff500c60188097006615c400e801300360fb436a8157171100ce0188097059a007c29080510b9a0e0c5ba4031803e16ac29281af00a2223a00fc03b00a60214022814d06c20d1402b800d0ad6007c0688097045e0154018846d0b4e209c00a89d708aa1ad436580ed149500c604b80450ad601542c483370b920f5c036401f8346014c0428045029a0d841a2856b085e015c0068059003e115c2d180070bae17242c9809f0eb200c4044401f802a0f1c0198827107e03741c588e30d6a23bc4fb801f111d00ce18e80f901e6042c01980e680b3014c02b8059007a0c74041831d007a068c042805708ae02c404e80f50836042c01986230419016602b800d0ad6021400a8045029a01643fb805111150166416802501ba14240e4895f0d6a18243224045810a15ac02b860301260444022809b07be03dc02c803b028a03ec1dc8179047e10140af81031059057e2b580d1051618b2081c0250a86280a02cc045012600ec2b5860301360f7c07b808500ae040a022c1110ad6180c2588085002a0a542eb821d0076051401d80dd0592142435a86bd0d7623bc47c864d11ca08640228115111620b445680db00b1045621684908223024c04280150ff6044410e80dd00ae003400f803a822315ac0498603010a015c04d83df01ee1fdc01d8103828a03ec24b83b881f7026c1ef8625073211b42e485cd0b12155c43585430682019c356810881270b34049803a81ef164c1c2409b8ab211c45484093834627a2042c35706da2da203cc4250906140a02cc1cf09ce015622b8537066d0146166805080a70154107805300b20b0c0a6821d06ae0de400e80130036077c1fe83ef04de00ec04280b3013602640278b7480b3014c02c834506b2091c301405980b2014c049803b034601e41e683d30c06023c1ab8169108618943ac8b7480f3068c03c835706f2054c5ba801b1086115c4d385a3025d024e01d81a3012601e405ec3791759024e02c805500ae00340d1831d00f20de40a9801d0026006c41586d5071603ec275407988b611e422b8b7480b301e402c4041865e2ab4118804080b30074009801b00b21ccc1258b7480b308ec0d1824706ae004c00e801b07de039c06e81531286042c088882b01d203dc4ee8059068a08d202ac05500f30de422d81a3007501563fa82cd00a601445ba40538ae20074009801b0e6615c400e801300360fb41f785ab114209042ad8b8916ea250c0ab845700a6104408184ef0fea015451f81cb03e223b202bc05700f215c40b18093022a076405e8620812717ec03cc17f022a024c0d1805700f2057c1bc818282bf04540af809303b2092c21085d7013e17242e684d70c361a8c2a1417f822a11b43738621084205fa0b4c0130111057e15e8a14822b04540af83790706116c0b4818f012505a62cc82030b91057e02b815f030504562b8805702d2058c08a847303070074009801b018d05a62b8805711ee058e1da83c51711057e1e284730cc903be239837910b1015e2c8834b11160d2c22b80ef0ad619fc2e4853d0fee187421083110bae0b2c02b885a81df0d2c0a9811508ae0d2c1e280ef1711054e23983791711015e1078009001a0d2c01d888b02d2005410386bb11ca187422b834b08420f140778b890ad6015c2e485a1009903be2b883790b92116c101847a80af115c2b5867f0cde102402b88ac818f0fbc20c872280e704cc12c40598bae18c2017c65f1059007e0ea81a300b2219c3c287f1007a0c8416688270c62) (ReplayFast.packedGroup 6 0x2eb203cc011024604b428b837302360a340c7807880d300c442f8009010e048c00688ac80ab004401186dd000600dc049809c80a300c442f801300121ef4447816302aa180c09b801f095611e4095844508d20a6c04f811b0aa9010e018885f0066004c00f88bf054e0024008802310ee1e4c0cd816710da05d43aa87530dba15ec35f80850d1a060460181c10df1004e00f88bf0062217c00480550f7a037402887fb016a21241f58b8d0a5222b400680690806048c31c8043002502d602887fb0062217c004801f0f7a08f405a883101f605d409f82b70a821a1a05ac05501ba007c45f803110be00240198011006e061c2908b8d0a521ad447780391159014602a80dd003e22fc018885f001200cc008802302ce21b415580510ea60fac418868d109203ec0ba823d056e15ec04389c10b6d021e23980bc80ab05b4018885f00121ef409b81630c060ab413b8bad00a7012425540158252062400a862504ba0cfa018c0530bfa00c201cc0450c7900c6018801f00721ef2018c7bd010e20c405a87fb00620d84424871b11a61d3435d868d00aa014c300855b003e068c23c88bf08ca0a8c50585b90af606c2043c0b50ff600c41b088490e36234c3a686bb0d1a015416e80530c02156c00f81a308f212ac45f84650546069c50585b903ca07c4022857b0ada147a018c7fb00aa02d401880511062068c0a288bf063a131c1ee8849020a021c38d40b58f7a00c43fd822100a220c2018c0bb069a21241ac87fb068a1ef40ab84c7106222b400f8163006222fc25580b5008902ee4568053055a09dc5d687bd010711cc0d1824e80a71ef400f81a301e6014c01c80ff007a0c842ff884910620a7435a88ef111e01ac0b284ab019603a40bb80fd000a0112029c0f301ba1ef43fd8053003e21b445f834506c20144424883105ba0c740d381e50e0222b2029c7bd00a6020c05d40538f7a1fec456811501e6014c11082c5106201441a7884902fe2c2c17640f382c6064a05dc1a3115a223c276883100a21fec07983730c160c84074816480a7014c5d683790f7a068c0b7888e80c722fc01b82430a422e443de88ad00d2018c099405380a6008c00f8473117e180c1b08849017620c444788ad02721ef205dc345053a1ad4365875d017601240a083d1095502ee31480ba82bb0c3c0af815d058a07320ddc1a5157506e607d831283630414096414b8256052a0d7c0450281040e081812d07c2042c13f4103820604b20d4c02300ee23545f141a1820a0f820cec045000d00d64ed803480830e2c020419b9062022442f400d808a00320ccc111021e027a0cbc43f10b506560828140806b103c01a841480a70524029860283270524301418b803e218a0c4c07b0029060e255804510b500860e7802115e905fe122843505ee0cec0b8812e82f304bc1a1417581f604b20b4c1270e4d0546091800d0a3e0114202413386ee0fe420b40e381c603843934095895602540b4809e81cf04cc073412f826604ba00ac1510029053e0a7801482db0a6400a4169831600520b1c3570029057e0c4801480f701ec00a407f80fe0052071c0e3002905760cc801482af065400a415586ce00520a4c36d002903860708014825304a400a4127824e0052006c61d00190506310800c825b187c006412b88420032091c58f001904862cf800c82370eb40064119875e0032088c3a50019043e1d1800c821b0ecc006410b8b2a0032083c39b001904161d0800c8207135c00641018c36003207dc3ab001901061a8804081ef121408040f5839e139a038c35100e103ce190832281db0b740df40b185c602c206ac5310421029e1f480a681a30c7408d40618ac60182063c1ab04a502e61c9815c813b004435b409b80222b7204bc01f0ca101b60d5825e80bf01cc4104049878a0032019c3bb0c5e00cc45f4011807601241aa801506ae0d4c1a38355002a017c04b82a5002201b407180c6812f064c03d834501362afc15a815101c2112c255405f80920d1c1aa8015012e0d141a9809b157e017c421821b078a18da04dc2ad0341025e1aa801506a60d1404b8123013a027a04bc355012e0052024c0090019011e02380490b161dda036c29900da0ad404d40b186ea0c0a04ec00900da003204dc09f02822e5204bc985001205040064093805607141be80d509bd021614f84e880f30b6c01186d70db223bc46982eb043d01d600f81e680e714bc317802306a616bc2f7406d8362267a02fc2771671017621c843b0a0d01161da800c807300e41dd8929064218441f18849069a0a0a01cc023077624a445f803d10620c8402286050cee18441f18175050605945c880370bde034c3aa80390d7e0432022c149001900e644e8321032a136c1b681070e2e0f7402f8171060d00c602883450072217c01887bd01120d540068291002a01cc30181f5024100e60288345003e083c01c839b0c2a011428c805d0ab208ac1ab80bf08f100e60288345003e21b445f820f001a01b433b8a0b0e9607b4477855900f2005406e895f037a021403a80390b52027c122825b025a023c5d640858ab2007c04c821307be0bb41b985a51132079428b851f0a8a100c20580b080f307b42ac824906ae0b9c104846f1759014603c805105b6007c43688bf001a19dc0188a0b0b8a1d5406e86bf010a09b43014079915a)) (q (ReplayFast.packedGroup 6 0xa432d400b8016000c004803b0042028c42a4021800600ec0048021004613b401e87f68047000c07281728043004c000805f0fce008401d853b03460c84035805902ca282406589370292039c01f802e8043004c0ea80010006158c147400b802600042d5804d03aa158c00186290bc217bc3a686730a0213cc4af8061005a1d2c47787530d1a024460282db0d820b6406b800b0c761a5c33881f707c900762bd860d03ba1472006c5f5033d000601280030012062c018801f0002224c27688b08003224c41a800d009a009c009802306b2275435d88e50abe1af447c86b505b621fc3cd80dd1162100c00e855b0aca03dc000817b06c200cc30183f10ad1000600985650d9623bc16d81d5000617d4002838b084a0104038811709ee000431f401d8026009c01183591162100c06e804d13aa1aec472855f12c61ad436588ef05b621fc3cd81a303aa000c2ba802105420fc41f9804102f60d84019801d012e09ec0f28899151a278a019c3610c06045404b8b65092610dc027400d801a004a018c01f035500ae2c285508047008c012c01f0f81008e00180090032062c00f814902c603cc00ec20f0026000c44980d1097a00c441a800d06ee0a6c16b884d00ae079413d88b08033007c013401181ba149c4b38b530d6a1af435d804b11de23e432688e501b603d2007c08b001d00360638834800f09dc02940038006004401d80070346006400683e08033000c0038011033200ec00c802b034600f402840198376066400e40118076000c0d18013000600641b0814902f60b7400380110342065409581b10512027c05f801f004606bc23c8153006610240ad8035112500460018007004600ec0d183e10032007c00981af029a0044416802506c205240bd82e302b6031a011c013000600641b981050222066408783d1079e00ec011802b8bfe010a011c36102920eec41680230075006600380030032007602a812c8033000c0cc81a5000e0f8c0828011817e000c0d2819d0076000c0d28007002100360068716800f000c00383210075001e0018007063a00ea003c007035e0c940038141105a004c0018007025a00641b080490256007c0d18045005600cc0858153013e00c42a284050a36082c237801c803301240958003000e007c0d1804500260f7c144827f017e018c00c802b0066054c23c4019867a0cec09780190499018e0b18478808b000c0a683df058a00360958140800f0c9400183d50332041c0098007008a19240318083001a110c413802b02462dd2031c00303320114324888a808b001c00183d307aa043c0cc8111020e0dcc1dd8013008a0404032806302c5019600f80130062078c413802b803e00ac07680c68057213455187e8800f000c1e683d307aa043c0cc8111020e0eec009802b00ca1924445800d0086001c05985fb092606dc1e3851302a101961b9804500c7008c416404d802614bc036402382f6008c05087f70f1601dc1a780dd0d6a1af430588ef027a222c444804d08d2030423c806f096204ec0ac81848057058c015405587ba0f6c0c8842880a30c840324039815a022c1ef4033824604b2018c469097900ae03d8067031203842258094804b06640814011816e051a007c31d02b9000e01580250026007c0d58073004a00ec0078025003e06ac01580130076000c022814100860dcc0b1852f0c5e008c00880dd0bde00dc3aa87771046089a001c013004a00ac00f81ab0a5e27cc31785ef0e9623bc02387550d7e004401d882d10de061c01b8003040205b409b816301a60dcc4228067029e0b5403f81270e4500ae3d68025001e2084012802b0026007c0d58563006621541ac8a9b05fe1ad429d88ef0072216a015c7ad004a083c07280250056008c009801f035614bc42d8045001a0504021857b052603bc09184ef10aa192404f814b02320ffc0bd850b148e0a72012c031002600940284031804a1e9400980250fd600c400f80270a5e18bc00880dd07d600dc3f487e70fe208f407d813f02820cf40c7812b009204bc067804d019a0422029c2ad0fe9009601280130062008c0294035803e11e40a98035093a048a029c05311a61d340b3807480a7073c10340258076009442d8043808a003425582e902810096077885b008a00340a0857b02460484012818f10422154003810d0ccd00c601d80130062010c028c7eb003e01cc0134043803e00c40b18013026e079c019862f052e1ce403e80d4806704dc0b18182806304dc018816302da180c156827700a61fd2018c013005614cc0118011039e01d431782ab014900ae09b816302da180c0298380802f03a400b40138f7a007c0158831002621b400787fa802700c442f802b1062010c42482dd0066004c00f88bf054e1ef400880230dba17bc1f5817d0eaa034c35f8be70ff60c7c504888e8057010c424803110be00cc009801f117e0a9c3de8011004621dc3c980890402288c1ba87fb171a14a436b86d900d623bc46980b10e86238c04d81ad01d2034c01580c5021218cc0c786910155010e018885f0012007c3de80430ff6014402a883101f605d418f86e50d0e05040dc8099011a0124078817880ab014402187fb0062217c0198013003e22fc15380090f7a21dc3c980550a4214a40348079006600440c380dd11b2234c36d874d0796018c456817d049e) (ReplayFast.packedGroup 5 0x4409b8172800f006400880ad0002022c00980030c5214bc215874b0eba00840b18603000e00541fb87e9044200ac25784c50955008600880ad000200a401d401782c602b40458603002a08e2008c03b002e00940008003004218a401680230022007c1108834802312c406e801312ce004435a88ef0002000c009814d003e025c4588403024a12640bf80e9000a05ea016c0250002008c125814d004f180c0fd80831161008600980170a66000c2f085ef0e9a1bfc339802101b61d5435f874b11e200940d1800101ba073c0d4896705e606341608777105a177416f82e11046209c2808643003e156c37488350106023c200882b159e04940bf4021802e12d425980130a66000c2f085ef0e9a19cc3aa86bf004a068c00080dd039e06a44b382f305821ddc2ee82df05c2208c0e8850109c2007c2ae8834802f000c00b86290031005e00b8021003e0132010c001004a088401582db01ba068c00185e1002617bc01b895f0e961d343a98345069e06f40eb88ef0eba1bfc339868d02f6011c01e802d0fda1fdc00f80830042009c1bc80810fea00c4061817e805b0c8414182c706e618940da8898802f009400084b1044200ac00b80130a5e01341258022802f000c2f085ef01ba005c012402b83461f9c014c32101b1005e3aa86bf0e9623bc25880010026238c14e834502f6005c01487f6802f068c0108321058e0dcc31280170e850086041802080530a0c27240258052000c004877f10a21784009802d0fd603740c586290a5e10ac3a587550e9a1d4c478875d0d7e1bfc339868d005e0b6c4c1829d156a00cc040885b007a00c42408035091e00ac27e80b9004900f600185e1002617cc23f84fb0e8100d6240848f07e2197c42a4033800600240098029005a062c297842b0eaa1afc06e802f053a0b6c55a88e313061d4c346874d0e961d74314877f10a2178425984b5026a00ac0188481019203a45f5885a8063004c0e38003045a18cc27084e30afa02a452885b5015e134a015c2db0eba23c4009852f000618a4004877f10a21784277857f145e07cc015848103fa03242f880eb05fa050c382811c8057004c27781c70002000c11684e10d4a138c2f88237005500be001800901c900b6014800300121dfc42880130a6603740e7818b10aa18a4505895f0e961d543a6882111e21afc33982f30bba0b7c17081d10c861ba442d840101f22b3c2cd402982e6000a012c0010006004c277857f03e60782011c01f1125008600386028017019c0a7807f02d1000600080030c5216ac02685e10026158c0ea800b05460a5c5f187390eaa1d3406a86a10ce601744d2806115d6))) (q (q (ReplayFast.packedGroup 3 0x73c35f80010006259c47d816105b6035c06f835b0da21b4c47486a709e607a40d9400d80060044003801314161d343aa8673039e016c01d853314a61afc3a588ef015a000404581630c06003c2ad8277055a011c0e981c315ea2fa417983f301a6035c2708067029e127c130801b026205c401c4007800e0034017803a801b000c00480070316004c297842b0e961d74477801102c618a43f58001002a00ec005883902d612bc1c68855003a216a005c16d023e038c0054005802615742b080030a5e10ac3a5875d0d9623bc3a686290bc200042fa800507162974257838f014e198c006833509f2257a00ac003000e) (ReplayFast.packedGroup 2 0x1d3433987550d7e17d40b6877f10a214cc2f085610aba073c16e800505e6208406980d714be121c0a7811317d2122c2708197098a129a006c03b001a0044000808b003e058c013400d802202b400980070a66000c00480010c52282c3a587550e9a23bc33981cf00b6294c01d800d06520b0402380170026)) (q (ReplayFast.packedGroup 1 0x4dc0068007000600240c581630002002c41c82dd0026073c001853314161d543a686bf0ce6001457a848d05e50016000800b1072000c0098a0b0e96) (ReplayFast.packedGroup 0 0x110076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2255490 : (runProg 6 (evenMask 217) (s2255490,get4 s2255490 0) p2255490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h42 h44 h60 h122 h126 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2255490 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R u1 Z3 1),(R u1 Z3 1)⟩,Z948,(R (R Z1787 u36 36) u43 43),(R u126 Z3204 126)⟩,⟨⟨Z291,Z4096,Z291,Z291⟩,(R u7 Z1149 7),(R u57 (R u42 Z2074 42) 57),Z3456⟩,⟨Z577,(R Z1362 u28 28),(R Z2563 u58 58),Z3713⟩,⟨Z772,Z1560,Z2813,Z3910⟩⟩,⟨⟨⟨Z35,Z4035,Z35,Z35⟩,Z1011,(R u37 Z1882 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z334,(R Z4121 u114 114),Z334,Z334⟩,Z1194,(R u37 Z2285 37),Z3515⟩,⟨(R Z625 u5 5),Z1437,Z2647,Z3792⟩,⟨Z802,Z1586,Z2850,Z3938⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4054,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1051,(R u101 Z1932 101),Z3326⟩,⟨⟨Z386,(R Z4157 u114 114),Z386,Z386⟩,Z1220,(R u126 Z2375 126),Z3572⟩,⟨Z683,(R (R Z1498 u89 89) u125 125),(R (R Z2695 u114 114) u124 124),Z3833⟩,⟨(R u26 Z866 26),(R Z1627 u28 28),Z2889,(R Z3956 u12 12)⟩⟩,⟨⟨⟨Z182,Z4074,Z182,Z182⟩,Z1118,(R u101 (R u71 Z1999 71) 101),Z3384⟩,⟨Z467,(R u57 (R u26 Z1245 26) 57),Z2476,Z3632⟩,⟨(R u7 Z720 7),(R u126 Z1530 126),Z2765,Z3882⟩,⟨(R (R Z915 u90 90) u114 114),(R Z1657 u128 128),(R u60 (R u57 Z3000 57) 60),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,Z961,Z1817,Z3220⟩,⟨⟨(R Z298 u69 69),(R Z4104 u36 36),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1165 71),(R u44 (R u42 Z2128 42) 44),Z3472⟩,⟨(R Z594 u108 108),(R Z1366 u28 28),Z2594,Z3756⟩,⟨Z787,Z1565,Z2829,Z3919⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4039,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,(R u101 Z1889 101),(R u60 Z3269 60)⟩,⟨⟨(R u7 Z341 7),Z4131,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1199,(R u101 Z2304 101),Z3524⟩,⟨Z635,Z1447,(R u60 Z2652 60),Z3813⟩,⟨Z808,Z1591,Z2858,(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4059 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1064,(R u101 Z1937 101),Z3333⟩,⟨Z410,Z1224,Z2409,Z3579⟩,⟨Z697,Z1502,(R u37 Z2703 37),Z3854⟩,⟨(R u26 Z875 26),(R Z1631 u28 28),(R Z2909 u128 128),Z3963⟩⟩,⟨⟨⟨Z186,(R Z4080 u36 36),Z186,Z186⟩,Z1125,Z2048,Z3390⟩,⟨Z493,(R u57 Z1253 57),(R Z2485 u128 128),Z3651⟩,⟨(R u71 Z736 71),Z1540,(R Z2778 u62 62),(R Z3896 u12 12)⟩,⟨Z919,(R u37 (R u1 Z1677 1) 37),(R u57 Z3012 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,Z971,(R Z1866 u108 108),Z3233⟩,⟨⟨(R u7 Z314 7),(R Z4109 u36 36),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1172 71),Z2214,Z3500⟩,⟨(R Z598 u108 108),(R (R Z1389 u89 89) u123 123),Z2619,Z3775⟩,⟨Z794,Z1571,Z2834,(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4044 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1025,(R u101 Z1898 101),Z3318⟩,⟨⟨(R u71 Z362 71),(R Z4143 u43 43),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1205,Z2329,Z3545⟩,⟨(R Z651 u69 69),Z1470,Z2660,Z3821⟩,⟨(R u1 Z823 1),Z1597,Z2868,(R Z3947 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4065,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,(R u101 Z1941 101),Z3337⟩,⟨(R (R Z436 u89 89) u105 105),Z1228,Z2415,Z3601⟩,⟨Z702,Z1508,Z2722,Z3861⟩,⟨Z880,Z1635,(R u57 Z2920 57),Z3967⟩⟩,⟨⟨⟨Z261,(R Z4088 u43 43),Z261,Z261⟩,Z1129,Z2052,Z3427⟩,⟨Z522,(R (R (R u26 Z1311 26) u28 28) u58 58),(R u57 Z2493 57),Z3666⟩,⟨(R u71 Z745 71),(R Z1547 u90 90),(R u126 Z2793 126),Z3900⟩,⟨Z926,Z1712,(R u57 Z3116 57),(R Z3987 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z996 u28 28),(R u37 Z1873 37),Z3237⟩,⟨⟨(R u71 Z320 71),(R Z4117 u43 43),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3506⟩,⟨Z606,(R (R Z1393 u89 89) u123 123),(R Z2643 u113 113),Z3783⟩,⟨Z798,Z1582,Z2841,Z3930⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4050,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1046 u5 5),(R u37 Z1906 37),Z3322⟩,⟨⟨(R u71 Z367 71),(R Z4149 u48 48),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1213,Z2359,Z3566⟩,⟨Z675,(R Z1494 u89 89),Z2680,Z3828⟩,⟨(R u65 Z849 65),Z1605,Z2882,(R (R Z3952 u12 12) u43 43)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4069,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1102,(R u37 (R u7 Z1973 7) 37),Z3353⟩,⟨(R u26 Z457 26),Z1233,Z2427,Z3615⟩,⟨(R u7 Z710 7),(R u26 Z1517 26),(R (R Z2748 u113 113) u125 125),Z3868⟩,⟨Z891,Z1653,(R u57 Z2925 57),(R Z3972 u43 43)⟩⟩,⟨⟨⟨Z285,(R Z4092 u114 114),Z285,Z285⟩,(R u7 Z1141 7),Z2057,Z3445⟩,⟨Z529,Z1341,Z2548,Z3691⟩,⟨(R u71 Z751 71),Z1556,(R Z2802 u114 114),Z3906⟩,⟨Z943,Z1751,(R u57 Z3124 57),(R Z3992 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,Z950,Z1799,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z293,Z4101,Z293,Z293⟩,(R u71 Z1158 71),(R u44 (R u42 Z2119 42) 44),Z3469⟩,⟨Z578,(R Z1363 u28 28),(R Z2565 u58 58),Z3733⟩,⟨(R (R Z780 u12 12) u48 48),Z1562,Z2815,Z3914⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4036,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1017,(R u37 Z1883 37),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4124,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1195,(R u37 Z2291 37),Z3519⟩,⟨Z628,(R (R Z1442 u90 90) u124 124),Z2648,Z3803⟩,⟨Z803,Z1588,Z2855,(R Z3939 u12 12)⟩⟩,⟨⟨⟨Z87,Z4055,Z87,Z87⟩,Z1054,(R u101 Z1933 101),Z3327⟩,⟨⟨Z387,Z4158,Z387,Z387⟩,Z1221,(R Z2377 u106 106),Z3574⟩,⟨Z684,(R (R Z1499 u89 89) u125 125),(R (R Z2697 u114 114) u124 124),Z3835⟩,⟨Z868,(R Z1628 u28 28),Z2904,(R Z3959 u12 12)⟩⟩,⟨⟨⟨Z183,Z4075,Z183,Z183⟩,Z1121,(R u101 (R u71 Z2000 71) 101),Z3385⟩,⟨Z477,(R u57 Z1248 57),(R (R Z2482 u108 108) u128 128),Z3645⟩,⟨(R u7 Z722 7),Z1534,Z2766,Z3883⟩,⟨(R (R Z916 u90 90) u114 114),(R Z1658 u128 128),(R u60 (R u57 Z3001 57) 60),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z964,Z1850,Z3225⟩,⟨⟨(R u7 Z304 7),(R (R Z4106 u36 36) u43 43),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1167 71),(R u44 (R u42 Z2130 42) 44),Z3475⟩,⟨(R Z595 u108 108),Z1373,Z2615,Z3757⟩,⟨Z788,Z1566,Z2830,(R Z3923 u43 43)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,(R u101 Z1890 101),(R u60 Z3271 60)⟩,⟨⟨(R u7 Z342 7),(R (R Z4140 u43 43) u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1200,(R u101 Z2311 101),Z3530⟩,⟨Z637,Z1456,Z2654,Z3816⟩,⟨Z811,Z1592,Z2859,(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1067,(R u101 Z1938 101),Z3334⟩,⟨(R u65 Z415 65),Z1225,Z2411,Z3589⟩,⟨Z699,Z1503,(R u37 Z2710 37),Z3858⟩,⟨Z877,(R Z1632 u28 28),(R Z2910 u128 128),Z3964⟩⟩,⟨⟨⟨Z187,Z4083,Z187,Z187⟩,Z1126,Z2049,Z3403⟩,⟨Z505,(R u26 Z1305 26),(R (R Z2486 u108 108) u128 128),Z3661⟩,⟨(R u71 Z739 71),(R u126 Z1541 126),(R u126 Z2781 126),Z3897⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),(R u57 Z3014 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4009 u43 43),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z992 u28 28),(R Z1868 u108 108),Z3234⟩,⟨⟨(R u7 Z315 7),(R Z4110 u36 36),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3501⟩,⟨Z599,(R (R Z1390 u89 89) u123 123),Z2639,Z3776⟩,⟨Z795,Z1572,Z2836,(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1028,(R u101 Z1899 101),Z3319⟩,⟨⟨(R u71 Z364 71),(R Z4146 u43 43),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1209,(R u42 Z2336 42),Z3548⟩,⟨Z652,Z1471,(R u60 Z2662 60),Z3823⟩,⟨Z833,Z1598,Z2874,(R (R Z3948 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1091,Z1957,Z3339⟩,⟨Z440,Z1229,Z2418,Z3602⟩,⟨Z703,(R u26 Z1511 26),(R u101 Z2729 101),Z3862⟩,⟨(R u26 Z881 26),Z1637,(R u57 Z2922 57),(R Z3968 u36 36)⟩⟩,⟨⟨⟨Z264,(R Z4089 u48 48),Z264,Z264⟩,(R u7 Z1135 7),Z2054,Z3428⟩,⟨Z523,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u57 Z2497 57),Z3668⟩,⟨(R u71 Z746 71),Z1553,(R u126 Z2794 126),Z3901⟩,⟨Z935,(R u42 Z1729 42),(R u57 Z3117 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,Z997,(R u37 Z1874 37),Z3257⟩,⟨⟨(R u71 Z321 71),(R Z4118 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1189,(R (R Z2221 u108 108) u123 123),Z3508⟩,⟨Z609,Z1425,(R (R Z2644 u113 113) u123 123),Z3784⟩,⟨Z799,Z1583,Z2843,Z3931⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4051,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1047 u5 5),(R u37 Z1908 37),Z3323⟩,⟨⟨(R u71 Z368 71),(R Z4152 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1215,(R u126 Z2365 126),Z3568⟩,⟨Z678,(R (R Z1495 u89 89) u125 125),Z2683,Z3829⟩,⟨(R (R Z859 u89 89) u113 113),Z1606,Z2884,(R (R Z3953 u12 12) u48 48)⟩⟩,⟨⟨⟨Z178,(R Z4071 u43 43),Z178,Z178⟩,Z1106,(R u37 (R u7 Z1974 7) 37),Z3359⟩,⟨(R u42 Z458 42),(R u57 (R u26 Z1239 26) 57),Z2430,Z3616⟩,⟨(R u7 Z713 7),(R Z1524 u62 62),Z2753,Z3875⟩,⟨Z902,(R Z1654 u128 128),(R u57 Z2926 57),(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z287,Z4093,Z287,Z287⟩,(R u7 Z1145 7),Z2060,Z3447⟩,⟨Z535,Z1355,Z2551,Z3692⟩,⟨Z754,Z1557,Z2806,Z3907⟩,⟨Z944,(R (R Z1762 u106 106) u114 114),(R u126 (R u122 Z3201 122) 126),(R Z3993 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4001,(R u1 Z6 1),(R u1 Z6 1)⟩,Z952,Z1813,Z3211⟩,⟨⟨(R Z295 u69 69),Z4102,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1161 71),(R u44 (R u42 Z2121 42) 44),Z3470⟩,⟨Z580,(R Z1364 u28 28),(R Z2566 u58 58),Z3752⟩,⟨(R (R Z783 u12 12) u48 48),Z1563,Z2817,(R Z3915 u36 36)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4037,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,(R u37 Z1885 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4125,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1196,(R u37 Z2294 37),Z3521⟩,⟨Z629,(R (R Z1444 u90 90) u124 124),(R u60 Z2649 60),Z3810⟩,⟨Z804,Z1589,Z2856,(R Z3940 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4057 u43 43),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,(R u101 Z1934 101),Z3328⟩,⟨⟨(R u1 Z389 1),Z4161,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2382,Z3575⟩,⟨Z685,Z1500,(R (R Z2699 u114 114) u124 124),Z3837⟩,⟨(R u26 Z869 26),(R Z1629 u28 28),(R Z2906 u128 128),Z3960⟩⟩,⟨⟨⟨Z184,Z4078,Z184,Z184⟩,Z1123,Z2011,Z3386⟩,⟨(R (R Z490 u90 90) u106 106),(R u57 Z1250 57),(R Z2483 u108 108),Z3647⟩,⟨(R u7 Z723 7),(R u126 Z1535 126),Z2772,Z3886⟩,⟨Z917,(R u37 (R u1 Z1666 1) 37),(R u60 (R u57 Z3003 57) 60),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4005 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,Z1854,Z3231⟩,⟨⟨(R u7 Z305 7),(R (R Z4107 u36 36) u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1169 71),(R u44 (R u42 Z2132 42) 44),Z3477⟩,⟨(R Z596 u108 108),Z1384,Z2616,Z3763⟩,⟨Z790,Z1568,Z2832,(R Z3924 u43 43)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4042 u43 43),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u101 Z1891 101),Z3273⟩,⟨⟨(R u7 Z343 7),(R (R Z4141 u43 43) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1202,(R u101 Z2317 101),Z3531⟩,⟨Z641,Z1468,(R u60 Z2656 60),Z3818⟩,⟨(R u1 Z814 1),Z1594,Z2863,(R Z3945 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4061,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1072 u69 69),(R u101 Z1939 101),Z3335⟩,⟨(R u65 Z418 65),Z1226,Z2412,Z3591⟩,⟨Z700,(R u26 Z1505 26),(R u37 Z2716 37),Z3859⟩,⟨(R u26 Z878 26),Z1633,(R Z2911 u128 128),Z3965⟩⟩,⟨⟨⟨Z190,Z4084,Z190,Z190⟩,Z1127,Z2050,Z3424⟩,⟨(R Z514 u12 12),(R (R u26 Z1309 26) u28 28),(R (R Z2487 u108 108) u128 128),Z3663⟩,⟨(R u71 Z740 71),(R u126 Z1542 126),Z2783,Z3898⟩,⟨Z922,(R u101 (R u65 Z1692 65) 101),(R u60 (R u44 Z3069 44) 60),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z994 u28 28),(R Z1869 u108 108),Z3235⟩,⟨⟨(R u7 Z316 7),(R Z4113 u36 36),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,(R (R Z2218 u105 105) u108 108),Z3503⟩,⟨Z602,(R (R Z1391 u89 89) u123 123),(R (R Z2641 u113 113) u123 123),Z3778⟩,⟨Z796,Z1580,Z2837,(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1032,(R u101 Z1901 101),Z3320⟩,⟨⟨(R u71 Z365 71),(R (R Z4147 u48 48) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,(R u42 Z2347 42),Z3563⟩,⟨Z662,Z1473,(R u60 Z2665 60),Z3824⟩,⟨(R u65 Z840 65),Z1600,Z2880,(R Z3949 u12 12)⟩⟩,⟨⟨⟨Z141,(R Z4067 u36 36),Z141,Z141⟩,Z1094,(R u37 (R u7 Z1962 7) 37),Z3341⟩,⟨(R u26 Z446 26),Z1231,Z2420,Z3613⟩,⟨Z704,(R u26 Z1512 26),(R u101 Z2736 101),Z3864⟩,⟨(R u26 Z882 26),Z1638,(R u57 Z2923 57),Z3969⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4090 u48 48),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1137 7),Z2055,Z3430⟩,⟨Z525,(R (R u26 Z1313 26) u58 58),Z2511,Z3670⟩,⟨(R u71 Z748 71),Z1554,Z2795,Z3902⟩,⟨Z938,(R u42 Z1732 42),(R u57 Z3118 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4016,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,(R u37 Z1879 37),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z330 71),(R Z4119 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1191,(R (R Z2222 u105 105) u123 123),Z3509⟩,⟨(R Z620 u5 5),Z1426,(R Z2645 u123 123),Z3786⟩,⟨Z800,Z1584,Z2845,Z3932⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1049 u5 5),(R u37 Z1911 37),Z3324⟩,⟨⟨(R u71 Z369 71),(R Z4153 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1217,(R u126 Z2369 126),Z3569⟩,⟨Z679,(R (R Z1496 u89 89) u125 125),Z2692,Z3830⟩,⟨Z864,Z1608,Z2885,(R (R Z3954 u12 12) u114 114)⟩⟩,⟨⟨⟨Z179,(R Z4072 u48 48),Z179,Z179⟩,Z1112,(R u101 (R u71 Z1988 71) 101),Z3373⟩,⟨(R u42 (R u26 Z459 26) 42),(R u57 (R u26 Z1242 26) 57),Z2434,Z3619⟩,⟨(R u7 Z714 7),Z1528,Z2754,Z3880⟩,⟨(R (R Z912 u90 90) u114 114),(R Z1655 u128 128),(R u57 Z2927 57),(R Z3974 u114 114)⟩⟩,⟨⟨⟨Z289,Z4094,Z289,Z289⟩,(R u7 Z1146 7),Z2061,Z3454⟩,⟨Z545,Z1358,Z2560,Z3696⟩,⟨Z758,Z1558,Z2808,Z3908⟩,⟨Z945,(R (R Z1763 u106 106) u114 114),(R u126 (R u122 Z3202 122) 126),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4002,(R u1 Z7 1),(R u1 Z7 1)⟩,Z958,Z1814,Z3213⟩,⟨⟨(R Z296 u69 69),(R Z4103 u36 36),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1163 71),(R u42 Z2126 42),Z3471⟩,⟨Z593,(R Z1365 u28 28),(R Z2567 u58 58),Z3754⟩,⟨Z785,Z1564,Z2824,(R Z3916 u36 36)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,(R u37 (R Z1888 u5 5) 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4130,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1197,Z2299,Z3522⟩,⟨Z631,(R (R Z1446 u90 90) u124 124),Z2651,Z3811⟩,⟨Z805,Z1590,Z2857,(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4058 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,(R u101 Z1936 101),Z3331⟩,⟨⟨(R u1 Z398 1),Z4164,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1223,(R (R Z2404 u43 43) u48 48),Z3577⟩,⟨Z689,(R u26 Z1501 26),Z2700,Z3841⟩,⟨(R u26 Z873 26),Z1630,(R Z2907 u128 128),Z3961⟩⟩,⟨⟨⟨Z185,(R Z4079 u36 36),Z185,Z185⟩,Z1124,(R (R Z2033 u36 36) u48 48),Z3388⟩,⟨(R (R Z491 u90 90) u106 106),(R u57 Z1251 57),(R (R Z2484 u108 108) u128 128),Z3649⟩,⟨(R u71 Z733 71),(R u126 Z1536 126),(R Z2777 u62 62),(R Z3895 u12 12)⟩,⟨Z918,(R u37 (R u1 Z1672 1) 37),(R u57 Z3010 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,(R Z1865 u108 108),Z3232⟩,⟨⟨(R u7 Z306 7),(R (R Z4108 u36 36) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1171 71),(R (R u42 Z2142 42) u58 58),Z3486⟩,⟨(R Z597 u108 108),(R Z1388 u89 89),Z2618,Z3773⟩,⟨Z791,Z1569,Z2833,(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z61,(R Z4043 u48 48),Z61,Z61⟩,Z1023,(R u101 Z1892 101),(R u60 Z3282 60)⟩,⟨⟨(R u7 Z344 7),(R Z4142 u43 43),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1203,(R (R Z2325 u105 105) u125 125),Z3534⟩,⟨(R Z647 u69 69),Z1469,(R u60 Z2658 60),Z3820⟩,⟨(R u1 Z817 1),Z1595,Z2866,(R Z3946 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1075 u69 69),(R u101 Z1940 101),Z3336⟩,⟨(R u65 Z424 65),Z1227,Z2414,Z3596⟩,⟨Z701,(R u26 Z1506 26),(R u37 Z2720 37),Z3860⟩,⟨(R u26 Z879 26),Z1634,(R u57 Z2919 57),Z3966⟩⟩,⟨⟨⟨Z247,(R Z4087 u43 43),Z247,Z247⟩,Z1128,Z2051,Z3425⟩,⟨(R (R Z515 u12 12) u43 43),(R (R (R u26 Z1310 26) u28 28) u58 58),(R u57 Z2490 57),Z3665⟩,⟨(R u71 Z742 71),(R u126 Z1546 126),(R u126 Z2788 126),Z3899⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),(R u60 (R (R Z3074 u28 28) u58 58) 60),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4011 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z995 u28 28),(R Z1870 u108 108),Z3236⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4116 u43 43),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3505⟩,⟨Z605,(R Z1392 u123 123),(R (R Z2642 u113 113) u123 123),Z3780⟩,⟨Z797,Z1581,Z2839,Z3929⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4049,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1044 u5 5),(R u101 (R Z1904 u69 69) 101),Z3321⟩,⟨⟨(R u71 Z366 71),(R Z4148 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1212,(R u126 Z2358 126),Z3564⟩,⟨Z673,Z1487,Z2679,Z3825⟩,⟨(R u65 Z843 65),Z1604,Z2881,(R Z3950 u12 12)⟩⟩,⟨⟨⟨Z153,Z4068,Z153,Z153⟩,Z1097,(R u37 (R u7 Z1971 7) 37),Z3352⟩,⟨(R u42 (R u26 Z450 26) 42),Z1232,Z2424,Z3614⟩,⟨(R u7 Z707 7),Z1514,(R u101 Z2742 101),Z3866⟩,⟨(R u26 Z884 26),Z1643,(R u57 Z2924 57),Z3970⟩⟩,⟨⟨⟨Z284,(R Z4091 u114 114),Z284,Z284⟩,(R u7 Z1139 7),Z2056,Z3443⟩,⟨Z526,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2547,Z3689⟩,⟨(R u71 Z749 71),Z1555,(R u126 Z2799 126),Z3905⟩,⟨Z940,(R Z1735 u36 36),(R u57 Z3123 57),(R Z3991 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4034,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,(R u37 Z1880 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4120 u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1193,Z2276,Z3512⟩,⟨(R Z621 u5 5),Z1428,(R (R Z2646 u113 113) u123 123),Z3789⟩,⟨Z801,Z1585,Z2847,Z3937⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4053 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1050,(R u37 Z1913 37),Z3325⟩,⟨⟨(R u71 Z370 71),(R Z4154 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,(R u126 Z2371 126),Z3570⟩,⟨Z680,(R Z1497 u125 125),(R (R Z2694 u114 114) u124 124),Z3832⟩,⟨Z865,Z1615,Z2888,(R Z3955 u12 12)⟩⟩,⟨⟨⟨Z181,(R Z4073 u114 114),Z181,Z181⟩,Z1115,(R u101 (R u71 Z1997 71) 101),Z3382⟩,⟨(R u42 (R u26 Z460 26) 42),(R u57 (R u26 Z1244 26) 57),Z2463,Z3620⟩,⟨(R u7 Z716 7),Z1529,Z2760,Z3881⟩,⟨(R (R Z914 u90 90) u114 114),(R Z1656 u128 128),(R (R u57 Z2929 57) u58 58),Z3975⟩⟩,⟨⟨⟨Z290,Z4095,Z290,Z290⟩,(R u7 Z1148 7),(R u57 (R u42 Z2070 42) 57),Z3455⟩,⟨Z575,Z1361,(R Z2562 u58 58),Z3708⟩,⟨Z761,Z1559,Z2811,Z3909⟩,⟨Z947,Z1765,(R u126 (R u122 Z3203 122) 126),Z3995⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2255490 ok2255490)
