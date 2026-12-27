import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2480397 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 11611218085) (lf 126458199326806) (lf 11611218085) (lf 11611218085)) (lf 119310502125705) (lf 1044961022799544484)) (node (node (lf 1302673) (lf 11275395112) (lf 1302673) (lf 1302673)) (lf 792728653582860428) (lf 132505178546321) (lf 16040960235)) (node (node (lf 118207768879251) (lf 138548935098396) (lf 118207768879251) (lf 118207768879251)) (lf 11946721428) (lf 5973401625) (lf 508967238281003088)) (node (node (lf 12819112095) (lf 12885450816) (lf 12819112095) (lf 12819112095)) (lf 7084410014100092207262) (lf 1826911) (lf 8523833403))) (node (node (node (lf 10000343173) (lf 3211543) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 138554572243056) (lf 56628540203047) (lf 56628540203047)) (lf 1679555) (lf 127008828350631)) (node (node (lf 9731940489) (lf 14227767303) (lf 9731940489) (lf 9731940489)) (lf 16040468655) (lf 1744981) (lf 132507057873125)) (node (node (lf 119307817394327) (lf 131952670539816) (lf 119307817394327) (lf 119307817394327)) (lf 532535) (lf 123709622493337) (lf 9445818464107209818288)) (node (node (lf 53330676293661) (lf 14227767363) (lf 53330676293661) (lf 53330676293661)) (lf 1597507) (lf 140202699579551) (lf 68727664771132))) (node (node (node (lf 1368199) (lf 3277119) (lf 1368199) (lf 1368199)) (lf 3288670247) (lf 14832738501) (lf 7047274569)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 972894631594852500) (lf 9298240007368016167116)) (node (node (lf 120409073885339) (lf 16107536496) (lf 120409073885339) (lf 120409073885339)) (lf 1126002723126591642) (lf 1810525) (lf 2056419)) (node (node (lf 123708011454621) (lf 117661166649416) (lf 123708011454621) (lf 123708011454621)) (lf 97926090784102505085681668) (lf 141302345474265) (lf 572024230804963390))) (node (node (node (lf 6198790635083801870468) (lf 3277149) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1342130966160039970) (lf 53331750395977) (lf 132506789404873)) (node (node (lf 117108525670547) (lf 92369446043676) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 122609976533143) (lf 132507192090855)) (node (node (lf 88521223348365) (lf 138550679928886) (lf 88521223348365) (lf 88521223348365)) (lf 106115691405495) (lf 139103322218715) (lf 7986798647)) (node (node (lf 11476983971) (lf 15436734566) (lf 11476983971) (lf 11476983971)) (lf 98530627489893313900199942) (lf 15504023779) (lf 141304359002337)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 15369314469) (lf 125359358771296) (lf 15369314469) (lf 15369314469)) (lf 7969930299079227113608) (lf 61029808365639)) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 1062944631225090188) (lf 5839167571) (lf 16846282987)) (node (node (lf 100615985488019) (lf 102265856147496) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680279) (lf 5973385289) (lf 132507192107241)) (node (node (lf 14966579355) (lf 13893107776) (lf 14966579355) (lf 14966579355)) (lf 9371806279240076607646) (lf 53332690001951) (lf 16980598971))) (node (node (node (lf 11074117765) (lf 3277089) (lf 11074117765) (lf 11074117765)) (lf 100616656707747) (lf 1925327) (lf 8781695141208057757862)) (node (node (lf 10805715081) (lf 15033171975) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 51132995510293) (lf 130307900350637)) (node (node (lf 720660063086346376) (lf 12483657786) (lf 720660063086346376) (lf 720660063086346376)) (lf 532521) (lf 1008925627771322520) (lf 974947)) (node (node (lf 87045020344130017658339344) (lf 15033172035) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 811075) (lf 436900847076180048) (lf 141304224653533))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 40134926016521) (lf 40134926016521)) (lf 92919941079177) (lf 14832738445) (lf 62129454227529)) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833321) (lf 52232641372183) (lf 9298226494919463764140)) (node (node (lf 837756402579759250) (lf 105565330604086) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311901) (lf 68725718605909) (lf 1859763)) (node (node (lf 123708011454609) (lf 131954818023496) (lf 123708011454609) (lf 123708011454609)) (lf 112713432342661) (lf 9445746397716005191888) (lf 141304358985951))) (node (node (node (lf 95118293082253) (lf 3211631) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 62128917192777) (lf 132506789388457)) (node (node (lf 10268876933) (lf 105563585773596) (lf 10268876933) (lf 10268876933)) (lf 1532083) (lf 9076770979996205891734) (lf 132507192058031)) (node (node (lf 990879889489084564) (lf 13087752250) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115691372719) (lf 123709890928845) (lf 17114783927)) (node (node (lf 15235113123) (lf 16913129596) (lf 15235113123) (lf 15235113123)) (lf 7896134315035445444742) (lf 15504007331) (lf 141304358772929)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 139653010145376) (lf 125905692565637) (lf 125905692565637)) (lf 8560262142083443753096) (lf 4353927054535982366758)) (node (node (lf 927837191354318982) (lf 12886007872) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 5839151123) (lf 62129722712165)) (node (node (lf 7895918115861830975622) (lf 109962437656616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617327796375) (lf 5973286937) (lf 141303419347177)) (node (node (lf 8191210140627843104918) (lf 125357211287616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197744817) (lf 105784551419033653416149022) (lf 16846250171))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 1053962173398220994) (lf 1908841)) (node (node (lf 14027071633) (lf 15436144742) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 414377900465750036) (lf 132507057823917)) (node (node (lf 972865490711117960) (lf 13423181896) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638710399027) (lf 14832853203) (lf 811091)) (node (node (lf 106113677910169) (lf 15436636262) (lf 106113677910169) (lf 106113677910169)) (lf 1859779) (lf 436899747296051232) (lf 139105000063196))) (node (node (node (lf 110510650499205) (lf 3162443) (lf 110510650499205) (lf 110510650499205)) (lf 128104984289445) (lf 647239) (lf 57731139051561)) (node (node (lf 46731190542357) (lf 116558433779736) (lf 46731190542357) (lf 46731190542357)) (lf 106114751733905) (lf 4353854988144777674774) (lf 69826572574827)) (node (node (lf 981886983952621714) (lf 12214460470) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956087) (lf 53332555767837) (lf 1040503)) (node (node (lf 1335331) (lf 14228774996) (lf 1335331) (lf 1335331)) (lf 125908377247941) (lf 9445746397715736690848) (lf 140203773386943))) (node (node (node (lf 918820095555379332) (lf 3252619) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053944579064430763) (lf 101553901283135817486237712) (lf 1049465172316979368)) (node (node (lf 14295474325) (lf 10469629980) (lf 14295474325) (lf 14295474325)) (lf 12282388643) (lf 53332287348821) (lf 140203773452463)) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (lf 140200686117023) (lf 123709890863261) (lf 1144050110474928310)) (node (node (lf 55528088969221) (lf 123159530176596) (lf 55528088969221) (lf 55528088969221)) (lf 44535120453701) (lf 55531981545509) (lf 141303419248833)))) (node (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 139653278580836) (lf 56627600613411) (lf 56627600613411)) (lf 876623) (lf 128108608643239)) (node (node (lf 5435957257) (lf 13422878792) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 14698602707) (lf 62129722662989)) (node (node (lf 88520954929301) (lf 117659019165736) (lf 88520954929301) (lf 88520954929301)) (lf 1107989974220161174) (lf 123709622509769) (lf 141303419314353)) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (lf 140750441922720) (lf 140202833862871) (lf 68727732019261))) (node (node (node (lf 319495) (lf 3211569) (lf 319495) (lf 319495)) (lf 6715398561535624495238) (lf 7315497029) (lf 57731273498665)) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (lf 97318524526761) (lf 119311307415701) (lf 139104127590605)) (node (node (lf 10404224882845128286226) (lf 14362706006) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855786745484361882) (lf 16846151899) (lf 2056439)) (node (node (lf 106113677893785) (lf 17047249022) (lf 106113677893785) (lf 106113677893785)) (lf 55531042054213) (lf 123710025212065) (lf 69827243663423))) (node (node (node (lf 92919001391241) (lf 3342667) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 1695943) (lf 7047028777)) (node (node (lf 86321931657363) (lf 126454038577176) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 119311441649815) (lf 69826438324327)) (node (node (lf 33537319477269) (lf 123157516910646) (lf 33537319477269) (lf 33537319477269)) (lf 69823216705567) (lf 51132995575837) (lf 8523800679)) (node (node (lf 11208532131) (lf 15034081376) (lf 11208532131) (lf 11208532131)) (lf 8412634141899923931268) (lf 7181475939) (lf 9445881521099197104318))) (node (node (node (lf 647199) (lf 10201653272) (lf 647199) (lf 647199)) (lf 130303739125925) (lf 132506252353741) (lf 7449976939)) (node (node (lf 47832447000599) (lf 123155772080156) (lf 47832447000599) (lf 47832447000599)) (lf 12013838485) (lf 53332287348809) (lf 1974385)) (node (node (lf 6375596055) (lf 126456320278586) (lf 6375596055) (lf 6375596055)) (lf 140200551866543) (lf 139103053652125) (lf 8389615707)) (node (node (lf 125905424130211) (lf 138552693194836) (lf 125905424130211) (lf 125905424130211)) (lf 3837319128084159954952) (lf 468429893160960036) (lf 1157564758318907584))))) (node (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 95119098552453) (lf 131955757547606) (lf 95119098552453) (lf 95119098552453)) (lf 128106595147913) (lf 1062975421309026468)) (node (node (lf 1433745) (lf 1409031) (lf 1433745) (lf 1433745)) (lf 1062946280693907620) (lf 132506252353681) (lf 15906726115)) (node (node (lf 100615985504407) (lf 139648446742556) (lf 100615985504407) (lf 100615985504407)) (lf 1343636) (lf 53332287332425) (lf 508967238281003056)) (node (node (lf 14966595743) (lf 13087801408) (lf 14966595743) (lf 14966595743)) (lf 9371810785588751548590) (lf 53332690034775) (lf 17114833147))) (node (node (node (lf 11074084997) (lf 3277079) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 139654083887216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1794253) (lf 131407143297191)) (node (node (lf 10805715085) (lf 14228185172) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 51132995625029) (lf 139104396091627)) (node (node (lf 119307280507017) (lf 138549740404776) (lf 119307280507017) (lf 119307280507017)) (lf 3691323417) (lf 119311307448473) (lf 9445818464106941382832)) (node (node (lf 53328528744465) (lf 14228676692) (lf 53328528744465) (lf 53328528744465)) (lf 565315) (lf 9371954918371161129118) (lf 563017030879117372))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (lf 3288670245) (lf 15906480325) (lf 7047274537)) (node (node (lf 14161191059) (lf 102264782405656) (lf 14161191059) (lf 14161191059)) (lf 132504104607919) (lf 990909030104334484) (lf 9298240007368016167084)) (node (node (lf 120407194820755) (lf 16912842876) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026781) (lf 53332555817045) (lf 2056403)) (node (node (lf 106113677861009) (lf 123158724870216) (lf 106113677861009) (lf 106113677861009)) (lf 97926681079912863791333380) (lf 123709890961569) (lf 572024230268092478))) (node (node (node (lf 7379382255801213173892) (lf 3277151) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 96218878664867) (lf 62127843418185) (lf 132506789404841)) (node (node (lf 14295408787) (lf 11544002588) (lf 14295408787) (lf 14295408787)) (lf 3959840803) (lf 9076798002144061571270) (lf 140203907735787)) (node (node (lf 121506840682645) (lf 139650191573046) (lf 121506840682645) (lf 121506840682645)) (lf 106115691405487) (lf 123709890977949) (lf 7986667575)) (node (node (lf 12013854883) (lf 16107044943) (lf 12013854883) (lf 12013854883)) (lf 98531217785703672605851654) (lf 15772459235) (lf 141304359002305)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 125905424130181) (lf 126458870415456) (lf 125905424130181) (lf 125905424130181)) (lf 8560226109437932765320) (lf 4353927054535982596166)) (node (node (lf 1433759) (lf 12482723847) (lf 1433759) (lf 1433759)) (lf 1062946280693858444) (lf 6107603027) (lf 16040943787)) (node (node (lf 118209782145171) (lf 105564391079976) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 5973385241) (lf 141303419363565)) (node (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (lf 1581121) (lf 69825498701855) (lf 17114816747))) (node (node (node (lf 13221601413) (lf 3326241) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 1794243) (lf 9076843046387410583718)) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 414379549934633028) (lf 139104127639725)) (node (node (lf 972865490711134356) (lf 12886310976) (lf 972865490711134356) (lf 972865490711134356)) (lf 532505) (lf 6376104027) (lf 974931)) (node (node (lf 88521357631641) (lf 15033983072) (lf 88521357631641) (lf 88521357631641)) (lf 1614019) (lf 436900847076180000) (lf 1153060609606910172))) (node (node (node (lf 40134926082057) (lf 3211591) (lf 40134926082057) (lf 40134926082057)) (lf 128104447402149) (lf 15906480269) (lf 62129454227497)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 4353854988144777773126) (lf 9298240007367613317292)) (node (node (lf 981871590655615122) (lf 12214362166) (lf 981871590655615122) (lf 981871590655615122)) (lf 1423172670715281436) (lf 51133398294557) (lf 1728691)) (node (node (lf 7084274890716363292816) (lf 138551887888456) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125908377215173) (lf 8302034753247350751392) (lf 141304358887647))) (node (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (lf 129205167038635) (lf 53331750363153) (lf 128108474212521)) (node (node (lf 117108257235077) (lf 10469531676) (lf 117108257235077) (lf 117108257235077)) (lf 1466531) (lf 9076798002144061472918) (lf 140203907735727)) (node (node (lf 990879889489084556) (lf 109963645616186) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115691372703) (lf 139103322218709) (lf 16577781975)) (node (node (lf 8338730055520019054755) (lf 17046683727) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8486430125394151096454) (lf 8634112179769926238370) (lf 141304224686305)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 126459138850916) (lf 15369281669) (lf 15369281669)) (lf 647245) (lf 4353927053985891008550)) (node (node (lf 1187857) (lf 1105987) (lf 1187857) (lf 1187857)) (lf 4228243499) (lf 14430150867) (lf 68727060930667)) (node (node (lf 7896026205551422750854) (lf 11274936360) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 123709622509781) (lf 132507057856721)) (node (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (lf 141300197744801) (lf 123710025195735) (lf 16846119099))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360931) (lf 5436448837) (lf 62129454243941)) (node (node (lf 14027202705) (lf 16107233392) (lf 14027202705) (lf 14027202705)) (lf 62126769446953) (lf 414379549934518292) (lf 139104396091597)) (node (node (lf 1269787) (lf 1409103) (lf 1269787) (lf 1269787)) (lf 4501284810151336230938) (lf 16846135515) (lf 811059)) (node (node (lf 123705863954585) (lf 16107724912) (lf 123705863954585) (lf 123705863954585)) (lf 1613893) (lf 123710025212121) (lf 140754468831452))) (node (node (node (lf 92919001325701) (lf 3195211) (lf 92919001325701) (lf 92919001325701)) (lf 128104447385737) (lf 778319) (lf 7584161865)) (node (node (lf 46730922074117) (lf 117657945423896) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607913) (lf 4353854987594686316566) (lf 69826572574823)) (node (node (lf 1286173) (lf 13893025846) (lf 1286173) (lf 1286173)) (lf 69823350956079) (lf 53332555702301) (lf 974951)) (node (node (lf 2885984291) (lf 14362001487) (lf 2885984291) (lf 2885984291)) (lf 125908377182341) (lf 9445746396616225063072) (lf 9445881521099734106334))) (node (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053944579064422562) (lf 123709085556937) (lf 1080992019110232232)) (node (node (lf 14295408773) (lf 13892812828) (lf 14295408773) (lf 14295408773)) (lf 12282388627) (lf 48934106603593) (lf 8855513644349823500462)) (node (node (lf 4228128799) (lf 117660227125306) (lf 4228128799) (lf 4228128799)) (lf 105015911309487) (lf 139103322218653) (lf 2056315)) (node (node (lf 1315073083908046852) (lf 125358553464916) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 3837319128084159971396) (lf 59930162274341) (lf 1157564759124345056)))) (node (node (node (node (lf 2483200005) (lf 3293455) (lf 2483200005) (lf 2483200005)) (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 876635) (lf 131407277777063)) (node (node (lf 3288604689) (lf 1695751) (lf 3288604689) (lf 3288604689)) (lf 11879702699) (lf 14430134419) (lf 68727060930637)) (node (node (lf 84122774184073) (lf 123156577386536) (lf 84122774184073) (lf 84122774184073)) (lf 1107986125593821334) (lf 123709622509721) (lf 9445818464107210014928)) (node (node (lf 53328528777241) (lf 13423370312) (lf 53328528777241) (lf 53328528777241)) (lf 1153027620231053472) (lf 123710025162911) (lf 68726792364093))) (node (node (node (lf 581639) (lf 3326257) (lf 581639) (lf 581639)) (lf 8486285992611741450374) (lf 14027432133) (lf 7584161895)) (node (node (lf 1812111379) (lf 85772107743256) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 121510330671253) (lf 139104127590573)) (node (node (lf 87421711769747) (lf 15033794656) (lf 87421711769747) (lf 87421711769747)) (lf 1126004372998078634) (lf 14967070875) (lf 2023651)) (node (node (lf 123705863938201) (lf 13422420040) (lf 123705863938201) (lf 123705863938201)) (lf 55530236715013) (lf 141302345490649) (lf 69826438225983))) (node (node (node (lf 110511187435657) (lf 3178833) (lf 110511187435657) (lf 110511187435657)) (lf 1044928033423917192) (lf 1827023) (lf 132506789404901)) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (lf 8855234388183685070992) (lf 122609976631495) (lf 69826438291503)) (node (node (lf 51131384602653) (lf 125356540198966) (lf 51131384602653) (lf 51131384602653)) (lf 69823216672815) (lf 68725718556701) (lf 8523800663)) (node (node (lf 11476967587) (lf 15301640271) (lf 11476967587) (lf 11476967587)) (lf 8412670172895966150788) (lf 6778806307) (lf 9445881518900173848766))) (node (node (node (lf 647215) (lf 10469212167) (lf 647215) (lf 647215)) (lf 97318390243469) (lf 132505178579089) (lf 7449960547)) (node (node (lf 47832447049751) (lf 125354795368476) (lf 47832447049751) (lf 47832447049751)) (lf 1458340) (lf 6510288983) (lf 62129856946257)) (node (node (lf 6375858207) (lf 131953878499386) (lf 6375858207) (lf 6375858207)) (lf 140200551866527) (lf 9298167940976811344076) (lf 8389615675)) (node (node (lf 11611185315) (lf 139652204838996) (lf 11611185315) (lf 11611185315)) (lf 114912455614661) (lf 486445941139210276) (lf 1157563658807279808))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 138552827412566) (lf 125905692598437) (lf 125905692598437)) (lf 128107668906121) (lf 1062977070777794724)) (node (node (lf 1695889) (lf 1409159) (lf 1695889) (lf 1695889)) (lf 8707655931444491223180) (lf 8855378520966094717072) (lf 16846266603)) (node (node (lf 118208171548823) (lf 11544100904) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 6510288981) (lf 508967238012370992)) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (lf 9371810785588751548574) (lf 69825498701915) (lf 16980599019))) (node (node (node (lf 13221568645) (lf 3195163) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 139654889193596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1925325) (lf 9076870068535266394310)) (node (node (lf 11879456909) (lf 14362001415) (lf 11879456909) (lf 11879456909)) (lf 12819226795) (lf 46734814781461) (lf 132507057873069)) (node (node (lf 88520954912905) (lf 139649252048936) (lf 88520954912905) (lf 88520954912905)) (lf 450601) (lf 123709622395033) (lf 9445818463007429755056)) (node (node (lf 53330676293657) (lf 14362001475) (lf 53330676293657) (lf 53330676293657)) (lf 581699) (lf 9371950412022486253726) (lf 68726725247036))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (lf 3837138962656239321096) (lf 13758931085) (lf 57731273269289)) (node (node (lf 10403111059) (lf 105563317338136) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 990910679573102740) (lf 8855504637150434525356)) (node (node (lf 120409073901723) (lf 17047060606) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 68725987057755) (lf 2056371)) (node (node (lf 123705863905425) (lf 125357748158536) (lf 123705863905425) (lf 123705863905425)) (lf 117111747322053) (lf 123709890896033) (lf 572022031244836926))) (node (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082665643) (lf 62128917192781) (lf 128108608430249)) (node (node (lf 10537345173) (lf 100066027552796) (lf 10537345173) (lf 10537345173)) (lf 3959840787) (lf 8191327264458147414166) (lf 132507192090799)) (node (node (lf 121506572181645) (lf 105565599039546) (lf 121506572181645) (lf 121506572181645)) (lf 106115691405471) (lf 139103053766869) (lf 17114783975)) (node (node (lf 15235080355) (lf 16107823216) (lf 15235080355) (lf 15235080355)) (lf 98531217821735768159698950) (lf 15369789603) (lf 141304358904033)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 131956428636256) (lf 11611185285) (lf 11611185285)) (lf 8560262138234951729288) (lf 4353927054535982596134)) (node (node (lf 1695903) (lf 12483354682) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 5704933395) (lf 15772442795)) (node (node (lf 118209782210711) (lf 11274838056) (lf 118209782210711) (lf 118209782210711)) (lf 4353710854812276670486) (lf 6510288969) (lf 132507192107217)) (node (node (lf 14966579351) (lf 117660629778496) (lf 14966579351) (lf 14966579351)) (lf 35738356260897) (lf 69825364451415) (lf 17114816731))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 1925315) (lf 9076870068535266164902)) (node (node (lf 14026940553) (lf 15301640199) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 414379549934632980) (lf 139104396091621)) (node (node (lf 972861642219094152) (lf 1409091) (lf 972861642219094152) (lf 972861642219094152)) (lf 335897) (lf 4501428942933745877018) (lf 1007715)) (node (node (lf 106113677910173) (lf 15301640259) (lf 106113677910173) (lf 106113677910173)) (lf 1630403) (lf 436900847076114464) (lf 140754468946156))) (node (node (node (lf 79790579942186610048679940) (lf 3227975) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121824393) (lf 1695823) (lf 7047258185)) (node (node (lf 46730922074131) (lf 10201194520) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607917) (lf 4353854988144777773078) (lf 1957999)) (node (node (lf 981886983952629915) (lf 13087719478) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 53332555767885) (lf 1126035161941164210)) (node (node (lf 8264866511433774596240) (lf 139651399532616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 117111478853765) (lf 9445746397716005191840) (lf 140204578824415))) (node (node (node (lf 95118293049477) (lf 3309935) (lf 95118293049477) (lf 95118293049477)) (lf 102816082649251) (lf 62127843385361) (lf 132506789159081)) (node (node (lf 14295441557) (lf 13087506460) (lf 14295441557) (lf 14295441557)) (lf 1466515) (lf 9076798001593970114710) (lf 140203773485287)) (node (node (lf 990878240020267148) (lf 12482895930) (lf 990878240020267148) (lf 990878240020267148)) (lf 140200686117047) (lf 123709890928797) (lf 16577781943)) (node (node (lf 1351717) (lf 17047347326) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 1876069) (lf 141304224686273)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 131956697071716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 745549) (lf 131407277777123)) (node (node (lf 2214731785) (lf 1597575) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 14698586323) (lf 68726792478821)) (node (node (lf 1253401) (lf 13892911144) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 119311441764553) (lf 132507057856689)) (node (node (lf 53328528793629) (lf 131954281152576) (lf 53328528793629) (lf 53328528793629)) (lf 106115624206496) (lf 140202833862875) (lf 9372081034554964132026))) (node (node (node (lf 73735) (lf 3326251) (lf 73735) (lf 73735)) (lf 127005875298467) (lf 6241787981) (lf 7047274597)) (node (node (lf 7674638256168252833928) (lf 16912449543) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 117112149942421) (lf 139104396091565)) (node (node (lf 32437539397651) (lf 1695916) (lf 32437539397651) (lf 32437539397651)) (lf 4501284809600976371738) (lf 14832853147) (lf 679987)) (node (node (lf 123708011454623) (lf 16912449603) (lf 123708011454623) (lf 123708011454623)) (lf 46734412161093) (lf 123710025212113) (lf 2089087))) (node (node (node (lf 110511187370117) (lf 3244363) (lf 110511187370117) (lf 110511187370117)) (lf 792726454291169416) (lf 909391) (lf 7584161833)) (node (node (lf 46731190509573) (lf 123155503644696) (lf 46731190509573) (lf 46731190509573)) (lf 132503030800529) (lf 122610110882003) (lf 62129856897071)) (node (node (lf 18143888236565) (lf 116560447045686) (lf 18143888236565) (lf 18143888236565)) (lf 69823216705591) (lf 68725987057693) (lf 974935)) (node (node (lf 2886000675) (lf 14362992726) (lf 2886000675) (lf 2886000675)) (lf 8412670172896167502018) (lf 1859683) (lf 9445881521099734106302))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 97318390292645) (lf 132505178579145) (lf 1080992018976014504)) (node (node (lf 7822122132367603810436) (lf 116558702215196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824099) (lf 5973401685) (lf 9372026984762365821102)) (node (node (lf 6375612447) (lf 123157785346106) (lf 6375612447) (lf 6375612447)) (lf 105015911309471) (lf 139103053717709) (lf 8523849851)) (node (node (lf 95119098552483) (lf 126458065109076) (lf 95119098552483) (lf 95119098552483)) (lf 3837319124235667931144) (lf 486445941139456068) (lf 1157564759124345024)))) (node (node (node (node (lf 4630683653) (lf 3326223) (lf 4630683653) (lf 4630683653)) (node (lf 56628540153895) (lf 138553901154406) (lf 56628540153895) (lf 56628540153895)) (lf 12175328519692063703106) (lf 131407143526599)) (node (node (lf 5436088337) (lf 1105999) (lf 5436088337) (lf 5436088337)) (lf 11879702695) (lf 14698569875) (lf 68726792429645)) (node (node (lf 119307280507029) (lf 125355600674856) (lf 119307280507029) (lf 119307280507029)) (lf 1107989974220062870) (lf 119311441666201) (lf 9445818464107210014896)) (node (node (lf 35736342732817) (lf 1597519) (lf 35736342732817) (lf 35736342732817)) (lf 1153027620231053472) (lf 140202833862815) (lf 68727664902236))) (node (node (node (lf 1122439) (lf 3244349) (lf 1122439) (lf 1122439)) (lf 8486322024707295297670) (lf 14832771277) (lf 62129454243913)) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 990910679573217476) (lf 130307497500845)) (node (node (lf 102815008792731) (lf 15302230116) (lf 102815008792731) (lf 102815008792731)) (lf 1126004372998078618) (lf 14698569883) (lf 2023635)) (node (node (lf 106113677893777) (lf 13893173320) (lf 106113677893777) (lf 106113677893777)) (lf 55531042086981) (lf 123710025113761) (lf 572024230805094494))) (node (node (node (lf 110512261177481) (lf 3211601) (lf 110512261177481) (lf 110512261177481)) (lf 1044931881915957384) (lf 1958095) (lf 128108608659657)) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 122609976631447) (lf 110620845065368920025317422)) (node (node (lf 86322065875085) (lf 126456051843126) (lf 86322065875085) (lf 86322065875085)) (lf 69823216672799) (lf 105181121517887267174711324) (lf 8523800631)) (node (node (lf 12013838499) (lf 15302516836) (lf 12013838499) (lf 12013838499)) (lf 1630279) (lf 7181492323) (lf 9408965512754617893054))) (node (node (node (lf 9961593105864873607174) (lf 10470088732) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304007577765) (lf 132506252353737) (lf 7449960491)) (node (node (lf 84022336846697872777953286) (lf 126454307012636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1458324) (lf 5973401673) (lf 62129856946225)) (node (node (lf 10805829787) (lf 138550948364346) (lf 10805829787) (lf 10805829787)) (lf 140200551833775) (lf 8265136760400524181660) (lf 8523833451)) (node (node (lf 125905692565667) (lf 123159664394326) (lf 125905692565667) (lf 125905692565667)) (lf 119310502125765) (lf 1062977070778040516) (lf 3162371))))) (node (node (node (node (node (lf 1106053) (lf 3260675) (lf 1106053) (lf 1106053)) (node (lf 11342749829) (lf 139652339056726) (lf 11342749829) (lf 11342749829)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 1062946280693907596) (lf 1728595) (lf 15906726059)) (node (node (lf 118209782161559) (lf 100066832859176) (lf 118209782161559) (lf 118209782161559)) (lf 4228309015) (lf 53332287332377) (lf 508966138500743216)) (node (node (lf 12819095707) (lf 12885549120) (lf 12819095707) (lf 12819095707)) (lf 9371810785588751483038) (lf 69825498701911) (lf 16980599003))) (node (node (node (lf 10000375941) (lf 3178785) (lf 10000375941) (lf 10000375941)) (lf 96218610196643) (lf 1794255) (lf 9076870068535266394278)) (node (node (lf 14026940557) (lf 14362402902) (lf 14026940557) (lf 14026940557)) (lf 16040452267) (lf 51133264076869) (lf 139104127639781)) (node (node (lf 119307280490633) (lf 12215222326) (lf 119307280490633) (lf 119307280490633)) (lf 450585) (lf 1008925627905638600) (lf 1007735)) (node (node (lf 53330676293649) (lf 14362894422) (lf 53330676293649) (lf 53330676293649)) (lf 680003) (lf 1843297) (lf 141304224768237))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824421) (lf 15906611405) (lf 7584161893)) (node (node (lf 14161240211) (lf 10201096216) (lf 14161240211) (lf 14161240211)) (lf 97318390276241) (lf 1761367) (lf 9298240007368015970476)) (node (node (lf 120409073868947) (lf 102266795671606) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 53332555816989) (lf 1859795)) (node (node (lf 123708011454617) (lf 126457259802696) (lf 123708011454617) (lf 123708011454617)) (lf 125907840344261) (lf 141302345474209) (lf 141304358985967))) (node (node (node (lf 95117487743109) (lf 3178861) (lf 95117487743109) (lf 95117487743109)) (lf 102815948431523) (lf 53331750395921) (lf 132506789388489)) (node (node (lf 117108525703317) (lf 102265050841116) (lf 117108525703317) (lf 117108525703317)) (lf 1499315) (lf 9076798002144061571222) (lf 140203907735783)) (node (node (lf 720662262378037388) (lf 12482797626) (lf 720662262378037388) (lf 720662262378037388)) (lf 140200686117051) (lf 139103053766813) (lf 17114783959)) (node (node (lf 12013887651) (lf 16912449615) (lf 12013887651) (lf 12013887651)) (lf 127008023060679) (lf 15772475619) (lf 141304358904001)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 138553498501216) (lf 15369347237) (lf 15369347237)) (lf 8560262142083443769480) (lf 4353900032388126785574)) (node (node (lf 1695919) (lf 12885426183) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 6107619411) (lf 1941613)) (node (node (lf 6715326495144419672198) (lf 13087604776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841255) (lf 6510288921) (lf 132507192107185)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (lf 292768064666468384) (lf 69825364418591) (lf 17114816699))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 1925339) (lf 9076870067985174806694)) (node (node (lf 11879587985) (lf 15301927012) (lf 11879587985) (lf 11879587985)) (lf 8781505959783715651750) (lf 396363501956268052) (lf 132507057823949)) (node (node (lf 972865490711134344) (lf 1597612) (lf 972865490711134344) (lf 972865490711134344)) (lf 1531963) (lf 14967087323) (lf 1007699)) (node (node (lf 123705863954589) (lf 15302418532) (lf 123705863954589) (lf 123705863954589)) (lf 1728707) (lf 436900846807679008) (lf 140754468946140))) (node (node (node (lf 92918464454789) (lf 3342663) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402121) (lf 663631) (lf 7047258153)) (node (node (lf 46731190509587) (lf 13892780056) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833297) (lf 4353827965996922093590) (lf 62129856929895)) (node (node (lf 981886983818403986) (lf 109963377180726) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956091) (lf 68725987057749) (lf 2023543)) (node (node (lf 8265006124671624773776) (lf 14227767375) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125907571875973) (lf 9445746397716005126304) (lf 140204310388959))) (node (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 62128917192721) (lf 1080992019110461640)) (node (node (lf 10537312389) (lf 109961632350236) (lf 10537312389) (lf 10537312389)) (lf 12550856883) (lf 1777753) (lf 140203773485231)) (node (node (lf 990879889489035404) (lf 13893058618) (lf 990879889489035404) (lf 990879889489035404)) (lf 140200686117039) (lf 139103322218701) (lf 16577650871)) (node (node (lf 55528088969251) (lf 117661971955796) (lf 55528088969251) (lf 55528088969251)) (lf 1646665) (lf 59930162520133) (lf 141304224555201)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 745551) (lf 128108608643271)) (node (node (lf 3288473609) (lf 13422362631) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 14295916691) (lf 68727060930661)) (node (node (lf 3246771085906328846344) (lf 116559507521576) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 1107989974220161190) (lf 119311441764505) (lf 141303419347121)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (lf 140750441922736) (lf 123710025195679) (lf 2072701))) (node (node (node (lf 188423) (lf 3178801) (lf 188423) (lf 188423)) (lf 127005875364007) (lf 6241755205) (lf 57731273498697)) (node (node (lf 1204243) (lf 16912539772) (lf 1204243) (lf 1204243)) (lf 11215908654132681310224) (lf 121510599237829) (lf 132507057627309)) (node (node (lf 32437673615379) (lf 14228488276) (lf 32437673615379) (lf 32437673615379)) (lf 105015911211163) (lf 14967070931) (lf 549504032302579762)) (node (node (lf 88521223381137) (lf 16913031292) (lf 88521223381137) (lf 88521223381137)) (lf 55530505183301) (lf 141302345490653) (lf 69827243663455))) (node (node (node (lf 110512261111941) (lf 3260747) (lf 110512261111941) (lf 110512261111941)) (lf 1044931881915957412) (lf 1712335) (lf 62129453998121)) (node (node (lf 10182728842672787832836) (lf 125354526933016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132504104607889) (lf 122610110881991) (lf 69826572574767)) (node (node (lf 51129237069845) (lf 117659958689846) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705583) (lf 68725718556749) (lf 974903)) (node (node (lf 3615787041520735256611) (lf 15033172047) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 7822338331541218279556) (lf 6913040483) (lf 9445881521099733975230))) (node (node (node (lf 253959) (lf 10200743943) (lf 253959) (lf 253959)) (lf 130304007577771) (lf 114912724066449) (lf 1925227)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 48934106603545) (lf 9372022478413690945710)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (lf 140200551866551) (lf 139103053717661) (lf 8389615723)) (node (node (lf 11342749859) (lf 131955623329876) (lf 11342749859) (lf 11342749859)) (lf 3837319128084159971336) (lf 486445941139456036) (lf 1157564759124213952)))) (node (node (node (node (lf 4630814725) (lf 3277077) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 139653412798566) (lf 56628540137507) (lf 56628540137507)) (lf 1695949) (lf 131407143526567)) (node (node (lf 5436219409) (lf 1695879) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 8043744303020015894674) (lf 13429788193594314408012)) (node (node (lf 88520954929289) (lf 126455112319016) (lf 88520954929289) (lf 88520954929289)) (lf 9076653868811560468630) (lf 123709622493385) (lf 8892402629997261095088)) (node (node (lf 53328528777233) (lf 1695939) (lf 53328528777233) (lf 53328528777233)) (lf 140750441808032) (lf 140202699612375) (lf 68727664902204))) (node (node (node (lf 1237127) (lf 3277117) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 15906513101) (lf 62129454243881)) (node (node (lf 10403094675) (lf 11543969816) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 990910679573217428) (lf 139104127393965)) (node (node (lf 102814874558611) (lf 15436447846) (lf 102814874558611) (lf 102814874558611)) (lf 1126004372998013082) (lf 9224371956933029675162) (lf 2023603)) (node (node (lf 123705863938193) (lf 116561655005256) (lf 123705863938193) (lf 123705863938193)) (lf 55531042021381) (lf 123709890961617) (lf 572024230805094462))) (node (node (node (lf 110512261243017) (lf 3342673) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915941000) (lf 1712209) (lf 128108608659625)) (node (node (lf 10537312403) (lf 139648178307096) (lf 10537312403) (lf 10537312403)) (lf 3959873587) (lf 118211661586583) (lf 110621361578709332567638062)) (node (node (lf 121506572230805) (lf 131953610063926) (lf 121506572230805) (lf 121506572230805)) (lf 96111964126363120197550110) (lf 123709890978005) (lf 7986798679)) (node (node (lf 15235063971) (lf 15435874383) (lf 15235063971) (lf 15235063971)) (lf 56630687899719) (lf 6913024035) (lf 141304359002353))) (node (node (node (lf 1187975) (lf 11274616839) (lf 1187975) (lf 1187975)) (lf 130303739076749) (lf 123709085524113) (lf 4501501009324950700074)) (node (node (lf 100615582834835) (lf 131951865233436) (lf 100615582834835) (lf 100615582834835)) (lf 11946721428) (lf 48934106505241) (lf 62129856716849)) (node (node (lf 10805829783) (lf 139650460008506) (lf 10805829783) (lf 10805829783)) (lf 140200551833759) (lf 9298154428528259072156) (lf 8523833435)) (node (node (lf 15369281699) (lf 125358687682646) (lf 15369281699) (lf 15369281699)) (lf 110514274869385) (lf 1062977070778040484) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2480397 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x293c4cc832b1456237a5d3c231062d2e4e0098272949f1e0c3a28a4f124a2f0c17d4ad185520e2252bc7450e72004c05e8a5706360aa418c4a4f8e8a0bec17e802d01961e0c56889cd137227b459988b90f0a1ce419688df01ca036c481801903b22e4c50384f50912293c5d34bd38aa212b2527c7ef149d2f4624484ac977b032c2564ad18f0622e44dc8745177a286417d8ad10412237c5e7c32d12492f3610482fa9797083c1804bc98cb617fa5e3c34d06312b463a28ad0977b19345de4bc588d216c25dec3b90e8a142417d8bbd05f92f0e10089449783042c18d4bbf83da0bea515c7450f0622e44dc8a2a90ab215420e4bbd819607b45da4bbb8bae17d25dcc10709d119261dc86490bf52e760628b9c976f15445d94bb58bf21cc42574bb38a062ec2569c3b915a52ec61dc84b2975f0d3418b4bad876612ca5d5c10706312ea632f85fe974f12b42a88a10974b0d34158839497471afc4a2411f823e095259ac66d0e49293e52781c70a4a2cd242bc229062d202620e880910ad2e8610b860e973f0a8c0f08272973b06140a84b9b8e82178c52787aa97330f3c3004b978e5a17da5cac70507e61b341ee862e96eb2dd4105825b0bfe1804221802507ad29d60d98a7497270c94196896311be0b9c5c8c10706352e3e2f0876b07ce19743154b8d896a0f5a5c5c75b0eea2cf25c4c5f70e5a1e7a33dc67b0f5a11045994b798aca2de25c3c2ef06c20cf25c2c0bf170714d40a54841903221ac4204b818d2e1e7a5bfc20b04b52df60c180af01212dee1e884bc96f312542614b778bc20f2c32e860096eb082c1e9860096e7040c0484b71858202425b7c6a10bc617f25b6c7410fa92dae1b687d496d30b5c161809090a302bc15080908fff1ffc428841c96cf041c1f384e896cb1b4c2c387c296c7175c2fb4b6187da19941f44b5f8eea1e7a598c187029119ee3d987af0d461acc59846798cf219ec2fa4b5d831214ec2d14b5b891213323e2c3f501320fca3e1c7c50e4e1f0a5acc48709cd2d2e1328b4a96af1b4c3804b558e821ec25a9c76f06312a763f18a9c96a30f9c2764b4f8bca17fa5a6c85308392d2e1b9833a9693082417f4b4785ce0bf25a2c76906312d0e1bc837b01212d063f085990ece1f5a59fc54f096515de0738577092612fa1b2c36306c92cf62c387c0967705f4590c33d068206045904b3986ee0c6259bc22d06e60c5259ac4730ba52cce3c28b318f0e10c2597c36f06e20242596c25d03b2097a595c36106312ca61168090964f099c1414b258592081412f4b238a4a06ec0974b21854a024258fc1f904b52c760fd83009637083c58cc6bb0bfd2c5e0fd82fa962b1ab42ff4b1385921ad43924b1184020b2412f4b0f8462096a586ca43117d2c2e3c187aa96130f9c3b584e8960f125c2604b058ef61e82581c31916031ce419e4aff858a080412f4afd8796180257dc22905e20c6a57cc36d0ed21f5257bc5d70c6a17e257ac01915e70eac1d6840c95e30e7c1ca836d0fe52bbe1408283089601c21b2c36501212b9e1168ae706d20c7639f831c95db08a4178831495d70a7c574c18101212b9e1b4831495cb115c22c840e95c70afc0484ae183ee0bea56fc36706792b7617582fa95b71ad43d6443b881e103421d83da95b30f2c3014ad78f5a1ecc3c28a5095ab13d4569c489095d2b4617d82fd01b62a22567c3e70c55209643a8824959b0bb4565c0db05f92b26162820104a92b1e56382c505922652563c92b05a62502558cab113152b1635d87ac9587148c06e812c9583154428284b2957f080449e49a39346006255ec47d081d2aee3a384bc9573125c0644ab793362264520496992d2223400c4ab58fc2263a559c911138a19a44e44ab181da148c0964aaf8cd6082412d4aad8ece1f4a555c2d30e452aa63a48600954f06240a54aa581da1cfc17e4aa386aa1f02550c07d083a205443a8852953f0c5c18d818b02212a763c187ac9537124c2744a9985da038c17e4a978aa22a560d085aa95271e243a64a918bc2197c3134a8f85da0bac00c4a8d830a03140874a8b8b0e16aa544c1ff04260062543c5810f792a162bb87b095070b9c11883170c5618b42f382ad0de92a0610e860c94ff124c2714a7d81ba125c25f4a779132266c07680e901b600642f2860114ee17fa53dc55b0f4129e617482fa94ef110c1eb4a75838a0242539c0f1060129c62a0879c903b213c406c07d101a2072537c5550b5529b603480b494d7078411e4a69859a0e6a533c2c9126129961d984ae94c71ac410785fe94c30a2c14381db04e5297e07282fc94bb0cac4654a5b80d20a2a52cc8670d3d295e00c823b017a0c6a52ac00900260852402c1df0bd5200e00288051005294e24c84ec94a315942ba8430949f15842b78430949b0ef4525c005083a200c438885494931dec3cf4a478ef629161a2879e906f204c43988368ce3080410786709487080417d4337866e0a1a520c1f7040e006251fc6630462097251ec96b12ee25c41dc84aa9477076c137842d885a0062110c2210daa183251cc4650aa616c251bc4fb0a1e234a51ac9ef09f627c2519c3cb097928b6514832b06420ca44a688c1145a241a518ca31142618ec50a4a318c8e18d450d4a2f92b6191c4af4a2d8e7e28ae17d82fd01b603a40fb801894532224513c3211121) (ReplayFast.packedGroup 6 0x21964cd8018909b267c00c4843933a0062215c42b00310eb61d6801887430e8400c43af875e0062210c42100310eae1d5801887630ec400c480b9086202a41dc843107520d642188349067210c419482b908620aa03ec86500f900164358004906321c4418482f90e220ba423c8711099206e43a8b4c900321d4400481790ea211a409c873102501f640d807c9027204c03e4807902e01f2002c8070009202e405800487e313e41f84ae3807e2b8a61ecc331879295e00a8a5696eb00345ba441d88aa10725f5c3a917d52cee27a8bd08cf70eac33d4af3811a2cea21dcaf308752e6e1d88b9a96070bbc58142218ec20882516c38b145930763368c1c980712546014b8d87562e325b1c63516c52d861d68b6096970bbc5a54b3785de2cda58ec2eb16392c963348b24955f017c557422580720892111c039044503f601b80fc8dbf115436f4471889e11c21e1c3a307851b7622a86dc8b23114c2c843c187460f02026c03500990f9601d83e487c700ec1f143e180760f82656c3771959214622e885096fb116c5be4c6585d62c5a1ebc3ab07ad019601e806480c300f40304063807a018a242c4570909044601f8110822700fc089410f807e043a535c2a314d508ee020823a8de711743794239808208e211ec041047928d66328a348b47116c2d1449f875e127a1eac3ab07a90f661d583d88deb117437a4805876220122f5c3b10bd5169622d85a487db0eb41f643e9875a0fa237bc45d0ded0fae1d683ea948300f45204b8582be2e125aec45b16b92a3601f8a8c99730db43f3839c996f1b4c65ac5d70c1932ce5f387a09963156c6124caf8ed60f9c3124bed87ce2fb240cc81900f932b63b4878f0fb92106246873686bf21041af480190020012655c581183532a60278254994f1a3c64c4ca587720fd2651c6d30f7d32861d48736993f193c32a8a14993b1c0438386d1056a2a8264dc269050532662a7879c992f0ee41f94c95877217ea575c0af15d5324e2a787a0992317940f54a6d82160c6215ec2cf057a0242434c2670675214e02d8a6c870b16043e04383870a022c1c1441d883a1b74429887510d1323e27a850b11a532363b7810d0631322e3a287d6991314cc29787d6990f111c2248286990b041c272488d92de2232641c7750f39320634b879c98ff10f4223872098fb02ac0194c7b86ce1f6263cc58f0b1a2a8263bc4a509550fc62d483f1099531d62848505138531ce03e81a9102621cc4134c718f7e1b3438e4c6f810602041c444eb88b6115c2e844e589ca1cf42754c6d8e6212b2635c76b07ce13aa5b6c0f702552106420807c903321ac40c433f8dce2db460a4339867e1d1419c4c698a0a142c46a4c6783da0a2a632c50509ea27f2631c5330a6a0cf2536c48114d931863f8839e98931adc3904c3d987a312262fc20304bd0f6e1d583da98bb0d9c1cd4c5b8cc21b9c3914c5982a615fa62bc6e30d4a1c8262ac48909ea12aa252c731094a17e2629c10109cd314608384e6989f032c0954b2986320c5c0818b28989b03fc0944c4b845a0c5a624c7230e4a111c3408430988f0d3436687be988b14c429784e29887110421e8406950f1b345434ae387320e7c0c58ae298830dac1b48090987f1d0c3e94c3d87560eb42034c3b85a22b8a344c7690fb21f5c22e87450d120c5c11886f298730c4c12a4c3786fa0dfc0484c35820e04ba3edc05901691f663ed87390fb130ce22e84570e45309e46c8c27119530c63d08c2f8e5e12aa616c489099d30ae217857a9853199c2fe4b7f80ae2dfa613c231171d30963ba87a09847178460a488d911a0242610c76f0e99307e13381ea983b0b542c1c05d04b9123e24785830995306e3ba87c08ffb21cc3fe8004909321c4424481190e2204260cc0cb0bee305e0f68302982b1d94373862498271d942f4874c97f713a427584990b452a3e1628396948302a4010812500c5045e5fd817d030205fc05488b9022e26646098125182a019445c89b90642258c5478a41063130560298bd49827045c4cc8c0d8656237a08bc08b17f6273460681b1022d30463bd8c0f8aaa1e82606c8b913da144428688df14ea284242cc8590839290639e873f0192290417f4c0b85d20c02603c5410d1e1ec2602c73d09792fee0c0817f180a258c603831517f6237c02f81b118132494194899897f70cb45fd8924980f30141738962980b0c9c19288df00be2492601c5650a7d2ffe23583f695d30c6c18c82a915d1045e08b8bff00460c0a600c3450f411006273840109d92ffe45c80a900c2045c5e1830297fb0c5412482fe822f02a40c9804511be22e44dc89ed0196008408b8061151e0c9c19580f712c62664573809103020c545fdc24905f52fe63a5830097ef1dec3ce4bf58e8e18ba5f9c2ff0e9613025f8c48909e62fbe1dc84ae97db017c2064beb8bba177c5254be98a9e12b25f3c72f09592eee1dc8bba97cb0ecc5f1c68f0c052f8610c860e97bf08a454f4ba387be183a599c2cb0576024241bc2b7106e01f2544c19b0b61294656b87a70f0627b43c289b9145627ec5288b3311721d0c3a083d10c06130c0718a88902b205403e4ad78f0627b44dc8a2b13f62ccc5d18ad697bb175c3054bdb81da0bf25ecc0f105f92f5e0c48150949f041c0964a2b8f06293c4cc8a2b17ab0ca44924a2b8f06)) (q (ReplayFast.packedGroup 6 0xc5a6cbc9171a7207b4486887f122620546a5891d1b2b083c4824b518ed62d426c9c90d12260b9c5a382fb01be03bc0f688711a9607fc48e4d918d9e182a052c0a5065a237252dca5b188134fe1cf8d3f0731363e1b683989b1b17943014d8b8ea6182a6a5cd3b1a961a6440d4d898ed2361e173836d062d34ae3b482e706da0c624d8c9e9002e003400a892e814b029419688d08dff27444d840a58dfe0cb446788790f660ca419288c511820e7c1cc82e71a522d1c1b58c410f5e0bec0528787104e00b435c8215002634aa413c7870f0a233c00688269b0b0ecc3014d838d5a1eaa6c0c7850f0e33a2676cd7d19d933be6778d7f8d6a1afc6bd4d7d8d5a1ae46bdc9e5002e003400a801899db28544ee86b3002e00346764d798eaa2d6a4d3c9a7125535de26680f706311bfe37f8d75865a230a6b9c35d06b620526b6c1ef0bed336e06f8b9d81de25a237fc32d1ada1d443c08329118a1fbc63488d5064a23041738b4705f6032c0168d390dfe054c2a880f5095a004c06180bd0912234c3b7831906360d341b487c1047616046b94827919e1e143c38cda9027067c2d846ff918a1fbc46a875118d21fb446d86551a6a0d5c3c088cd10ee231c45d8d6f0f821efc6878d130da22e7468082b50dfe204c66e88270a9a35c60d485b0973b234c46c876b0b021fbc34787b10e861e1c6b88d6902d22e746b9c4ed09ce0f9c2944d7198ca22fa680c7071a0211bc40a4d6f86aa23041738b4705f635a40fd88be9adb237c3f18d6b865223126b4c0df01de2322650cca105be252a6b3c5430b55359623885b09ac71f8c3f78a10956b2ad44cc4d61889e11543824d59834a35626afc3af07621d326aec8590ffe202c4228d5b85c629ac1e14d59889e114c2d74d5793d61f8c4c34437895a10dc25745918fde1fb450644c98992182a0adc15b095914ae29585909aab0e9c1d184ae9a0f1dac32e8d069aa7275c3f589e28a5b1aec3d8452b891614ac25641758916150c2c2852c82e705cc0ba87c09aa3115422987bc99430e9c6504d4f85c6353a69ac7810b1634d26a7c1ef0bb6129439b4d018e0e1c0c2328d0086af1e041ab8d4d8dae1efa6a5cd3b0bf60ef440d4b5596aa180a6a1c9151a85352610683029a8f032c17e4d458d3221526a1c00d002e00544384d41869e343a69fc36b16d134f636987590f7934ee34885d90bed34e62458543095934de36886910e0534d61ac87c098530f1c6144d33878e19742fe4d3180d62982697c5d50bed34b63c286a70f6134ae0a8816b01e926c600689b09a530e7c1cc836b1665349e2a584ac9a4b03dc18f4ce9931233a2691c4891a2d335e0068cd69a431e041a78cfc9a3f1a043794d1d817a044268dc953002e003400a890e9a33083417d4d178a0e03445e94d15855208ea689c78119f934461098b989a1f1e046514d0d85ce0bea685c20f05f53426312862b05561bd2683c3e70bc22e3c31282ab0dea08e434081d90bfd34161dc85f89a07150c2a688589a031b4440d4cff87ba0fca67ec75b167933ee2a881a10b61328e3ac8ca299f322ec06f88c887c7201c42383e299ef1d8410e863919eb175c3074cf38ca20ee45da4cd9801a3362678c6b50f6533762c2858b15412fd65fa84ec99ab274466e8cd499df24d44a086b3106b003441a4ced802a21d2675c48d095933a600b8015001a23b24d3c7af0f0e1ecc35f86ab1312337400b89a699cb139427487cb19c9339e175892e99cb1d1c3124ce385da037c17e4ce188ca2a8266fc651194933763d787b30f0a1e1c35f800c906b005400b886a84c320d41304cdb802e00544644cd9802e00544b44cd7802e005443e4cd58f5e1ecc3c287870d7e26c600b89b099a7114440e83e499a318042ff844307ad333e04082da8ddb1d943768624999b0614062811299970bbc13381f5045207ac39d831b062e040c1b9809100b20b1c12a4cc986c2331c1ca82bb1666040c6624cc7858a0e52662c2ef062a0c6439c876d0676099c11d4cc393b2143c4674cbf997e2762660c7930a7d32fe27d89d4997b253c28888c09977143c28688ca98071394273876b07d52e362f1874c96c3111c22184c2969b1e4c4d9833c96031e3c19d4af3809e02d256fc78f15bd2a0e39f8b0094d7176c39b4a57923a1a5c49049b78a6a1e4c4db82f5068126e63a584c2936f1e4c21589b305ee0d02314c6290e7618b24d9c147085526c600a88a2935f0eac26149ab84ca099c4268090934f005447649a38eda2a0a4cec00f14ad266e2868bc49307021c5794019916600624a6c8ab133924be45b899a919321e4464490f91122532476c8911305228e45189a29163229c49748999162243a43ec87d11d921d6457887490e722e44394871910221c2435c88510d5219644c8864933f1e1c601489d805e2e32449c45916c110c644f84309087227442143ad80860eb21d0c893074122560208a6a87db11641f643e988b20fa21f5c45907d5213644f884c87cb11441f243e388a20f8a1f0c45107c10f961d283e487c70e941f143e1874a0f82218c8950861005e00b8430801b00342184015802a10c200cc9b3003126764d58018933726dc00c48c9919200624a6c94d0031260e4c18018925f269c00c490f93620062476c8ed003121d64d7801890e726e400c4871921e0062435c92f0031) (ReplayFast.packedGroup 6 0x116422d845d0ece30fc2764e7583fe2b72739c3cd17e539c65f3879c9cdf1f9c1b68396895f12bc736c7310be9151e2a385850b5539ae23485a89cd3078412a43598bb20d62733c6d30c192a6e083876f0a2e2a6a732c6970f49398e28483b90ab630c272ec7651cb939862a385850b512dce3b68b729cbf1b8c57c4e5d8de20dbc3ea4e5b820604ba72cc13102fe04b272bc7830fbe1eba72ac65b0bc217f2729c5790d661ec2728c28b05021a941394e4b837a392a727c6e10bce32ba726c2d304ad392e0d680909c9317845c78dc5195d026604b80990e0d2dae3b48b6b06da1da41cc8397191621426fdc52f191237ec3e94c238cb6308a723c6e70eca1f4c0c787d49c8b08743084e4387be132a720ca4105fd38fe0c6810e9c7b0bac176896899cb0f9c6724e3b8d2a07bc5254e398ec203e41ef8c2c9c6f1a5c2fa4e35819a034c4004e33869a064c1ca4c8b82fe060c6454e19837a06b46208e189c63387c2fa4e2f8dae1b445504e2d804200b412d4e2b88d218f45ab4e29833629ba713c2170c2111b6024846d1c4902e605c80fc9c4b18f41ef83f69c4718cc3ac86d317b932de3198cb69c430aa41c34e1f8e5a1e7270ec0ed17e5386e1d985f49917322c18c4e1996660e5a70bc4690b5d3856651872d0c15384e074896897f713942748bfb0e96063c6464e11862e0d343e14e0b8efa382a707c489099535163488d449c1b124c25e4e0b8efe2a82704c3b707e5381e398860a9c0b179c3a64e038aca12fa700c77f0f7933862378ce085431c9438d82a10ded37fe1ef860a8caf11a432b87049bfb1e1c2b287ae9bdb161c2d44de392de37b435186b31bc637bc66c4dfb86de1bca6fcc72f1b8d37de0de8df585a20e7a6f9c55117a128f624484a112d613cc51e4df181c603cc4b44def8f0e1eba6f6c7ad0f661e146f14bdf85d62f7a6f1c96f0aca378a33dc6ad0f5a19ec3a085fc9bd7081c0fb89689bd3081c2164de792de1a9c35c8cd89bbf0bfc5f982ed05d6377a6f2c5e10c55378e2ba8cd89bc308241814b158cd22c526efc3d3075537764a3877b12c102961a280a49bb7212c1f04dd78546375a434c2f510d1376617b813f0679375e0f0826e96e30b545b84dd5840229e26e9c02d01e92cae1778b2a975f085c5d74dd187c2211c42a481d8c1a182c10d881d07c1373e0bf810e9b9b11f42084dcb897e00bc1ec41e38e7e1d24312862f0cca078c11c4b7398820c5c18c823716e53726173831a98930bc417983aa88f70b3c23d8c4899b703b460540a5869224a447380a5041a07ec4b48cdb05da0bf26e3c75b0b0e1ef26e2c2ab0471370e2fa873109552aa61078aa91a153706107821303fe36ea6dfc2fd06060bb4175820f1b7b084c4354dbb91c6338c4354db991ca03bc4874db791de03bc4324b098216126c5844db581be0c026d9c4f717a136c61aa8d129b471274176874c9b170b341cf4d759ade2fa26a6c0731a9935be0658b468003000432a86430c9e18c419688d711b2236c2f08a63117d353606f816e993b03442ad8cb2949b2eb4526487987320e7c1658b2e800300041968d6b119e21e445f8d29191f0c94460417182e205e42d54b9d81de037c4514a6b85c629aa52dc2e51081277e3bd834714f521161078602906717642fa45f18dc61e2c3e944a788aa11442ea85e11b16277a1e1c3f313750d6642a85db10050cd643d88eb154109862a78c24848b206c6b98d4d154100060008d7484871db42f482350c4d029617d830305da0bac5ce4001814a0cb44688d6b0ef60c9446080010f3e1e842ad854f11aa1fc446d86971b3e235a000c3251182233c43c8347117e22ec6cf88d71b46032c6b481d103f60004347869711b60b34112ca5b0729000619288c1068e367c46b88bb119a21dc463877b0f3a153c2a4855711aa1fc43f488db11be35bc112875106ae21641308000844b0c944608509191e129c465876f0bea17ec2ea85d703da090c46c83030e060f9c6b486cd046a18ba000c8590002202c09bc3bf03e22ed2000c7ff108a2164419835700020b942468137095e1cdc64e8aa1013e0264236870307861b4c2f88225048904de1728359026e0cd26b7c34711761dec349879d0a9e23543f488df0ea21b446b787be9b5f0d543df4da39b4605ba6d6c48b0955368e0348c411b4536ae36887be9b530e546468b32968b0db45a24da791f2037c077894c9b4b012c1fb4da3860609ec1ca4da18aae1a6c3ce4d9f85ce2d1c17d8213041e07fc43580df11c5367622784530b51366e176890e9b330e9c1d184aa9adb113c22a8700975b176c6b6479b8d1e1e6c5d686029b2f178432e85fe924b032c53247a793b626b44568aa0814b029448488bd1246249419583271216241c17382fb1b2e2d1c01682e70fda248432986470c76244448e891f1a5a07fc2f0876d10e2030c3a687870f4e34cc6a14d979b2e18c4323863b123a247c2f08b1b1209351e24c874c924b248c4928d469b2f24846c9c7b30f5e1acc35187871a85351e3d987af0f0a1e1c6a186bf1209249648b88bd0a16248c43f891306560c9c48589070fc61fbc3f682e7124a246c4908d470ea20d5c69a8d391b2e068c0cd88151b2623826cbc907168e0b9c17d802d122a245c4408d97012611bc62085b10b5e15442c388e11232037c3b7887103b2))) (q (q (ReplayFast.packedGroup 6 0xc0c06f8db904c6249a796c15d0372230449382011e6d26de0ae81b91112254c0d68b6911820cb4483892704020c0c0b08280866f1c8c21f871c82bb249c166839502ba249c16689b71112254c1b2806902d60cdc0a086b70d4a346a0aec927059a26dc44489531e9a3cb47a1839518de061c7a5809102ba3cd415282809e9b249c4db816b02d2009c6cd8f3505f53d2e0b7806d1b360bf27a4c64d1e8f0ee428484ae9e8b07fc1804c61838231827a1c7e71daa3ccc0d68b689e7f3d0c18149b79e7e366c4db82fc9e8708044934be199ca2f826cdc2eb1b353d063e082990f793cfe4db83031e7b08344934f3b80fa21b279cc2e905f93cde19689069e670e7c1cc82d7165d26de4db89269e5f1a842ff49b7936e3cbc35a8ddd1e653cd606f81fb121d3cce35a89611e631a3c5384f2f81de0b340b282870516076c79749b781de0b340b289b71e620a1a4dbc889088e1a9468d89b71e63099c797c0df121d3cb6005800902a6249c1068db906053cae2a08c829e531a8c3d64c538936314a0f5cedd062e07ac15283869e4f1d9431486250e8217a457c8e5d04713c960fd820d125d307e17a85e903ea307a791c6b70d4a26c2660c14119813c863a385fc9e3f191c3824f1d80b204a277dc73f14bd09163ae82449bf71e346fd4ce5874a3392665c01119952d9e3b78b6699171da46454147801e051a76fc78f0f161e3466c46cb88b2117431446c38d8610943654d5d87463572122cd5104893b161d18ede96b713c45ad4dfb885e37ea717c4551c5d33862278ce098f3114c63c4dd18eb61ef266ec45319b933962298dd096ff1d94672433591e20cd2574cecb15d12dd65bf8b74822f02a408b4b678a3a2d9a73fc65f1cfd2f7e0088bde98230d1c6084e3989e638e2645c37f19150cfe3b2833e9c9319747244d938fda364a4cec0091339326e3548c9a828f1e4c0a34e93858e3bea188c73f06212eee31b8bba95cb3a4c5724ea78cd63a9a74bc75d1d2d39563b48ec497731dbc5dc4bc98bc22f220bac77f02e934ce2f08d3298531abc6144d7989ea35e2669c03b19a5260e040898297831dbc5e0446b8ede11aa727c6611c9d35fe3568e54973b03c45ce4d6981ca35a26bec6ab1afd358e3538d7c956b358c55a4e3d8fda33c2376c5e70dd920d649a883499b325bc66c489385d238f2021c04311250fb602183ec87d7010c1f54c9b83fa326a6e6c5251b993646245848d1016364278dc1e104753646427885907c236422d2c52f0b493c6605e812e9e2f1ce43d6868f177534162eb86371a093c56065812c9e271cec6684f1181d23c3e10382fe822739640894f0d84d60d02785c0ad00c1073e1e584c0822f045c0e74ea98d561eb2703c9c51dda27fa5a6c3630682076c1374147828e0bdc0098009085e2d3475483408c7b18f41ef8e07099d3c26118876d1bc93c1e1688e8e99530b446544f0586c20bbc18b4f0385621c1a77dc20319512b3e3b784c48c6719943b6823107ce18cc31582d1057e3bea319c2310cca18cc5674dd18b0e16146e84b7f8cd62dfa319c7490e7608c433286329e0319ac2fe4eef9dde37dc6204b5587a6180c5aa85e30aca15d40064de58cbe379277fc6a70f593bf61d983f286231d2c18884ec9df71d2477c4a9f9d962a7a1f4c04307d13be66208c8d01213bde740806304b50dce177822d06e60c5a77ac4c506313bce18b8ef18e96138a027c2d1009e097a777c39707320afc7254eed8c7a1b4c73e4eeb80160084716802f04be180414e85e104793ba60688bb69dcf17a4115862699eb18dc67a4bdf80262f7a235c49b021613b20d3c46b034e16c2772c46b0b5d3b8e09f816c9dc318dc5d1c5d717453b7e1db83bb14953b7618d818b062d3b6e0c784ec9db31dd43de4ed78f1e0ddc3ea4ed5873e0e5c1b78e4a9da7009412a430d8ec20c325fcc49717f23b460fb8207075d3b3e3ee831309d9386e70d84c09d9b130425f844107b13b2e01f804106353b261a388e89b6b0bb46da4ec7833615542d84ec5845a0df418b4ec384ae008c12e485785e2215a3d1c77b0f453a9e02b83cf081520c6118831a898b031426246339d4e0c5c12e805d1881184e36986970c661c0a111c2dd0e6d07562eb87590eea2a8440386950db219fc418861303aa088a1a9c75906a61b6c3df4ec18416097a75fc5510b553af63ba8ca29d7707dc103887295c30bac5704eb981de23b275bc69716bd3ad61a687c099af1e2466b4eb38a821eba758c44307b53abe2c38eaf0da6085c7084eaf8da61d6c74a4ead86aa343a755c4bf097a038c1d54ea9854a09ba753c03d00820972752c361072d3a8e34b85d70c6617da5adc75b0b0e2d6c1838cfc9d431a5c6414e9f8eb232da74ec69719313a6e22e845b0fa53a6634086f69d2f0b7c1aa830c9d2b175c319860c9d27107c22b84591d12101a748c05f04bd3a3e02e825e898b061408840e781ce148c2624e8d85e208d418d4e8b825600840974e89804a0f6a743c917123613c448c4e858ab636ca741c2f107593a0612b80ab04b52f061798bc09cff178410581f9075a18aa66bc2e906790c764798cd6862b0c7418a4e7d87be1d6c2c3860b0e5a1ef273dc7ed155518b63b5866507ce18b23cdc54f17d239c4397879b192539e64bf8347120539de35d8a9c9a8f1e343b38d46987f) (ReplayFast.packedGroup 6 0x176c0eb423983c208e20d2c0f709a1018603089e508ae11740d2871f050a233c196832b122a0b4c4c44bab85ce0bfa142c93513ca0694030845708ba1c7c1428953059a0c844c4471981fe0c6a142c2e7168e0bec06d826795de24d2128c76f1755069603089e508ae1174133828513d206943f5872106520c8448a895304a234320d2c267050a24d47c489e513d21c644f689d908b2116c17381a48e331da461941a5834a25bc69089d508d62bbc17d41a593b201844f2889f08b20234042845b0f121eb43d887190a8206947318cc30b56161c4ea846b15de302c141828b004e26aa731c2e7084e107c17e8a5f01da15f20d2c2e7084e10a420f81a50342233c52f831c850b099c1428f88962f083c605428584ce109c214841f05ce0a141a48935063a0bf406f80ef162e2132142c9e500c2109c0428429083e0ca448a86690cda27744de8f81126a08041818e69063a398c4e880ed01e6038c0318071109a09540f082849cd3080404280e501be03bc031884d1cd20a0a7c4c32112a53e0e2a78c31877230c27c0c2c91269099e03089e508ae11744c48267122a19a4331866d05a627744f089bd0e421fc43f689d913d238cc4e8854f07722ecc79e8af69ef7041c2764ec58406009c1454e339ba62a645708f829ba72a641818ae1040e2132697c2010605099e1338988987f03c45a34aef83f6083442646c99a1a374c5a3426793ca116422d8325065a254c46786c913d232b413387190fce1fc44f689d915de30fc65f89d50ede2a6c08389d109da121c6ba4cbf8b0e33f471985aa987f116422d84ef197d2bbe2138429083e1554572c31d0d9703945a346c980c22794213841f0fda1eb43d98d0d159a2d1c39c802d109a039407681d90afa372408e84ea84cf01844f2845708ba3e44390406193ca3e2413380611f01113622c845b08ba1d3c3a887530eae1d544f689e112a627543ec8ae5187e1d04189862e80c3109c2148cef13ca1a3c03082670d961c5438889dd13d210a420f86c91ef211344f08a7316c51136318845908ba19843b6844d0c5e17542fb8a7383da3432226c2350899226e22d845d1f151136656844d195a115c22d879d0a82173c7bd8717865a233a226c9bd113611342138429083e276464c89d114e62eb42fb85fb0f3a17642aa85451d8a0c7405b884d00da083414046cb84ce018434789e508b210a420f845d1f1a27743278f8f1f261c5c3f387f10fda27b44ec89e90d921dd464c89d11f2a27843658a731ef21db4697862494e708fc047808503da343411c800b05d629cc5774f959f2a07b46868f789f27115c22e8f929f2b2d8c4ee4f938e463e4616689349f1f3e041334f8d93ca3e263588934997f321465f44eb838e13aa791c02d1099099e4f28061122a24d4791826713c21ac44ee82c90d1e3e243888b6303da095a656c4270852116c20f845d0ef61dd466c8cad13d93e26164845708ba1c8c336808504020c0c12a802100c603945774f2393ca24d448a8f231f113e2e1b687d89f130b2422e84570e46198c125808f1a1a2b8411e4f878ede29fa791c91513ca24d42138d7d1f0e3c8a7bfc7530eae3dfa7c3c68f084e10a420f82011baa25bc3bd879d0f3e0d1c1a2831d13121fc418189d901e2153c4e84f8581da377a7bfc9e10462254a7bbc6690412393274dc3cb080d30ce3c187df1d3509de17382fd15c20bec18d802d04ed2b963b48e9a84ef02f44264061884e10a4677806084cf198c365406180c224d20f3c1c10b9d01867bf89e503ce27a4347826704f209dc7bb8c3300c21f9c3f889ed13b21dd464c8ae513a1018613c81e704ce0184572c2e91f090186358868f00c227444c489dd0bae1a3c22c84570c6a2eec2fa89bd0766102c02f832b119d01864ee89150c7227442eb8459010a115c5dd85f5137a0ecc572840b0606049c01080609eef27940f38f7f0c0e3dda7c2c30101c63e0e079884c98f7116c22e8c7a9eef1c4413b827904ce3e0c7bb8ea513120cac467830301b603a44264f7784f2254c44a83211eee26227c0c32913113dfe4f281e70852107c4f08f7f0d9209e413b8f810e22198c7c1c915064a0ca44a98ea513113e06133808f0d963e0411c82ef05f53e06365889f011a0214118825f12a60c9c467830300a6036c4d54f7f88521ac432d8dd70d953df6077884c97eb1dac5fa4f7b884e10a420f81c7037227642aa831c83cf023c214827303ce076c17d4f79864a254a7bbce4d06062b2433687111482362a7bac5790ace005a7b9c7e30fb1381e5098e0714113dc676e837301213dbe23487009edb242c7b5c321120d327e64f89209ed3077c17d4f6785ea2c5a7b2c32512913d8e07283029ec3245c32789f29ebf1e443c786f4983f08ac60f4f5d850e0a0434781ed0bed3d663548f589eb71afc355801694e707ec5394f598d7a005a7abc6970bf53d563d684470f5d2ffe0248bfe80e705a40b680a300e530ae2128c2a9ea715942ba8d1a99d7034c09b40cd819a33aa7a8c77f0b0a1ef437d85a89e9f202441f834a974b1b4c6518ba50e053d362828f4b8a9e306670f8c191ce13cf60658c169e6b054c6718f2d1e7a0bf40778f35124d2c061b38b009e87121c2564f3d82a6338c7968f3d1b353cb618182fb05d636e24dbc263050105760ae89531112392c0a989b71e5a)) (q (ReplayFast.packedGroup 6 0x332600a80170755330e3f386e715f132de1e886bd0c0932063f383e70dce19847934b3985de2ce263dc6ad0f592a7e11a8a9e98831b9c330871a982b198460a4c3b8f1e0bbc3a64c378fbe360a612c03f00820c525fdc21717eb0d3418a4a538b3e294a5f4c72717012e6e373862696e71d843af895696e338fc2714b698e4e303a213c493084d01860308f7496ab01847b8463380c218ca5a1c06118752cce0308f5a965f01847ac4b2980c23b52590c0611e650896030822495df01845aa4aeb80c23be2574c0611ddd2b8e0308e1894eb01845fd49ed80c2392a43cc06110f119ee030867a93d301845b949e180c22dc24eec0611b5127660308d3e93ab0184694400d80c2003200ac061002927460308b32937b0184665401780c2005a4d5c0611991268e0308c4093130184575496f80c230da4a9c061168524d60308b2e922b018457148f380c22ca215ec0610579233e0308ae8913701845b4484d80c22e6a409c06114e9192e0308b2086cb01841b2445b80c2268a048c0610121116602883c908ee104221ac65f0869113625e802f097d10d62f08e7f16ea3bda12ec0ad01660972214c5390e99109e28a8a32883f15043d843118c9617da13bc3cf0755099e2d584350b5d079e07b808585de0c6a030c061010a27a42268751084e27b446787e306562622047c2e71799018649a80611312023c1738f88811f290c133406183ce01844f6836d011d0236237881280c301840f3834d04ce02344a9836112de343c4f0876d046209da046c4590119079e04289e906221cfc39c845b13da116446784290fde330c0f389d5010a27a41338ae105fa0bec20f80cb040e1ec44268f8d19c623ca0f3c459119e0c443b781e688531ce439f808513d21eb420fc0610df2099c214841f179a290c362445d81ee0c5222dc08513d2116c22e8f7289d706e4663445988b2099a188c311011f099c047845995c22b344268457840e1c7a188c061010a27a47c589ed04ce13ac4f086d30c76215c22c845b0f2a085c74a861113ba115c1888bcc88af099c22c845713aa0f7c4de8ea7109a0bcc5e6479585ce0c5a275c26708b2117411883170e9218ba042c7950109023e4a9808d864e233a042c4eb13b202344e8808513da24544c488f3182225bc65b873f14f22a640478b008f2b02344e8826701e2374a275c08d13a202144f6891513121fa43ca88cf0a4213aa3cac08513da24544c4889b03cf0c9c4a9408d810a27b448a89890f2a24544c4873903ce25bc4d5808d119d26ae04289ed0ece275427a8489122a26240f3896f18f61fa44ec8be901960d9c39c8d1711e637645774795996e079e3bd806104ce277c47981e70f3a1a5c7bd41e7810a27b448a898908ae116c2a0854f13b21fa40f3463d81960c0a213c2671efe1d4c3aa875713c227544a9810717e902160428267084e274431e855b1ade23ca31ec0850eea24544c482670f3a1a3c49a82c5179a378457082ed1d8a2132213c0850f2a18f421389bc8c7b099c22c84570cd63a6a213c0851356278431e842713a91e5604280610df21ed43cb87950fe6144c28f89d5137a18f47bc408593ba24544c4826700c21a5c37c87b50f2e1e543f987751c661e744e885410ab623cc0e080850606037c0778ae1109902161338085083e07dc10082071a9a21323cac2670f2a01846128c8113b23b7c7bdc9dd1adf082473a8d6f1bc13b7e3ba8e9c990324544c48c2504ce070476f839e984b1e54479855b00c2309464183470d2e25bc49a89dd113f0ba4685479599022742213c4930f6a1e5c133889f08b2109c214845b041229e43ca8f7b12a61dbc23582e70e9a0bfc2f280f307613dee133820914f225bc3ba806106aa328c7bcc9ab13c13c8e28b8f849dbf0b1449a4c819c66099a4d5c26708b211742f0865f0c4a1cfc5e6463d80c21b4c31d87510eea13f41ef863d0c22328c07b821706160d3418a8952922b099c4d5891512dd26ae1a289aa922b375449a426784ce24524d5cf89135632044ee4d6f9b6a3df2656c06304a932061738267179a24524d5ccad1355025604a83f893572e04030471781de01b40b64267865a233c133871701d221344d58e7513b926ae03089ab083e109c214832d119e099c072831d01da27442ad832512a632b464042678e2e099c1814717959a1c5a65bc429084e107c66c845b08ba3b7c1b387dc95df0ba439c83010676023e047842903b62bbc13749ab93563de2046c2e9084e02342148acd14be29e40a58aef169b2d3419e4bf588b2116c22e8bf495cb087465b49ab935625bc4f48ae50e8a1d0c39c878313da1c5c7bd89d51ade2764689834d06320c5c07f8d0d168e07647914d6f9ade1c5a7bdc45908b63dea572c4270852107c19688cf15ca0cb446789e900c21be42138429083e054c6b78d0d159a2d1c577802d01da21342be81ff0d8a1ec26b7c329131227a422b845b0fde13ac0e384ef0a42146c2e789d113aa15042448d6f09592b3e18b8acf062926ae1948989135627a27c6c5411b6627442b589d90b0e066c2d549ab86c21e24177833b067a227c047808d010a10a46868b4703b602fc01689ab04dd056e0768b4682b305640ad4f8b88b611743c187690fb93e0624980ed098139a63978d3c9cc707fc1098c33892e0eba4f2c587152d1c7e0748302850b) (ReplayFast.packedGroup 6 0x145c28e831913160fac4c2834d024223a42a88385095a12ac06583b9169226420ccc0b9033203dc01f810701fe04745ff85231f933f047dd83031f8707dc10388a29f830c0c76dc1f7040e22c25ffc2e709de149c17f81f7040e22c4365858717fd066676d80b903323f042c38b4715c2036c07488b09f83148c27786cb1f6b2d1c57080db01d221f454b88a29db706640ad852683330b9c05c8a6f0ede145c28e8afb1d960c641f5812103321604276846b1da20ebc73ec0e905fd06661a68e7d13ea26fc47a89a11142273c27781990aaa1f044fc87811f9225c273ece7d0f821dd43c08a1d1f9225e273ec4ef0f821f0c3c084551db63f24473896b1116259c73e4edb8f86115460d89b5116a272c4808e7d8aa20662090c2e701ca04825fdc4cb0e5e1cc43e08bfb0c1d374e47f86b511c52ffe4d7887d0a822a524d7c3af135d2d7602c81b702512a2e6128dd306290e16243872f070a13b2090c1070ede3b2c18c831b02422d7411482a90252014c02c83af1db6024205ccc0915160b9c05c849197b6262a0b8c6431cfa1b6c2c383df111e261c18281151a6a132c2688bff09223f0205cca6f1516263c447898709de045405c89970eea153c7e687a1131a161c24481598b5605647e140b989de223c4c08987060a045436588e90aa23ed44c68587091235e42d585a9095a12ac0b880b9033e05542198821104605d440d88190efa3d027dac2e709de1dbc083851d1f92372418c83eb05520e1c7da818f01963d0c2764d159a2a3722545ca8b1fa72d1c06d80e9129a319449d4a8b86522a2c0ad891695170ca427786cb11c206842a88fcd151624627e6ca6f1f993f4606d80e901da3f3e4518c65126d3f363b782e7020e372418c82a904763f2e0ec82fa9f930b9c17e82fb023a37240ec8fb2871b09842a7838c9f8f0af41454fc585de021468a83189e370a8c78d4fc39e8216ac2d48173013a31ca1c6cc1b071a16aa0d3c3a5074e26942c384ca8333069c2d585a90f821f0c0cc84610db6382a7e0c819104603f27decfbb12713ede47e83df11dd3d6601b803b09a137a601e8f5894df1db41738ecb14de08c46e483171dba041c07f811d02463dec7db8043055a1bd47de81f71bd13ef63b682311b9204745d54fb78bd23c3c1d84fa387620ab40214bd583fe084c4764a6f97aa263c4cc86cb11d2242c447898709de0c147db89970eea155460889651f4626342c38b8b14de3d040ca819f06bd3e8e4c7876d05ce3b2c27781070a2e147418c8e8d131626141ba86591f460c0c6df81ed179226427dbcbd5131e26647db898d1f7a3ee6173876d06323a341a68fb31a2625927dbc76d020e14746e48e8d046e3ee47cfc0db01d223b25eacbd51f3e2d1a5eacbd51f7a3eda7dfc349181d3eee2c38d789f6f3edc7dd82e70eda0c641a6832912462e2c48c4fbb9f763ef608e8b469f771db47468fb30652246469089089f6f2f543b681071b9208dc746851d0a2e1b2c7db8f9f11f227c47dc8a0f19630d246584fb985ce0c647d98fb5070d3ede0838fb71f720ca44918909182223827dcc2e7020e0c647658375168e3e8e06d80e9075a10ac1d78fa29f6f0b9c18c8fb3070e3ed406d80e9065221c27dac06505fd3ece1738ecb0f122d1c7d8c0db01d2357a7d7c3291235079e4c6858704621db47d6872f0f0213340f389649f5b161c118876d19fa1ef41a686cd062e1d240214ee5833e3b927d5c5ab04ce150c40d4fa98b0e383a1f1c45107c53e9e01b803b185a22921ebc44107ad3e9603688a29f47168c2764e8d8eda3a325e4c3b918ee2eca1ebcd7f0d5a0f5c0188bc880cb02040c08129004601927d0c7890f593e7e3b680db01d20474746894c9f3b0bec10681fb168e036c4514f9b84621db4331862b0e920c6c76e81231ef53e664f288e0824304840db88ce96bb126c08580c916ba11aa7cbc2ff040e3b320f5c23105ce17a40fb81ea9ee717a47b94f95804600c42054a9f80262a7a76fc0e301e6357a6f2c74904623b7c6f244598a3a1162761c36d184a3b0a7c2c00d002e3e125b5c36d184a2daa5b3c6f106fa1f7222cc10707ce2d9c584865d171e31ac3768499008208dc11a85a1075e024422c800c9f271aa43014f9184620c527c7c78f1bb115ee220857a9f1b070c0d880909f1700947664f89820e2caa5bfc78d0b3e1f4a58cc205163109de32f851d07ce017c5c78b7f081a08ac08082768aef145c2bb4f85802a23227bfc12b0262041402c80909efb003400a801710e9324e3938c929ef7278451f48538de2010a167c2cf036e214a7bcc71b01661c727bac6bb0c053dce11a862a9ee302444b78c8c9edf3b2c4b788f2963f08a458f4f5b9eb613c428189c09eb727bc27c89be9e67016c7994f5980b60242799c1b70261195e15986569e4f1cac1dc850309553be64cc875d12913bbe46f875d11813b7e32f8b749433014c745812d131200b412a462797022862021c62f0086189a76ac6630dce18a2761c7e30f062daa753c6531edd3a6e16983969d071a9c3014e4b8e9208c43158ec31a9938fe2ba8d3e9c33386450a864d139138ce1bb82ef063d38663298647138937961188d4d1bc9374e11680909b530f443004d6f89361d326a6c2f31d0534fe00a800d002e25320aec15d12bd34a623885a887a30f4c1e88ccb8862)))) (q (q (q (ReplayFast.packedGroup 6 0x27d45d789be92f30b9c479834d14ea22641148b551a2625e253ac5871eb62ebc4328bfb1f5e2bea509cf991425116e02988b115f6046c7e0426185ce056405c8fb7138e09843b6823118da3b747bd8a750cca116c58781f7040e0eb253ac2e70eda08c418b8fb71cfe2f4c4e38a7513e2270c4fe8cf5141228d412a89890262032c5694a7585ce1db41188bd31b9203dc18b8fb71cfe271c7ad8e8713de270476d89ff04aa26240988a01819603945db88f6938f03b409682ff1e2200fc0fb8ed107561302130c0b902b23edc17389c704c21dbc7888a0115c22532500c3ed05ce3c441c6866b0cda280427d8b1f14ea27d258fc5871f6e29d44fb88a316ca39a4114834d08b929d62c38d7901ee04b40728fb4871b3edc206843b155e2c7c1e78041075509864e380b902b23edc1738c6d14360fb457a8b0704c228245068a0b19ea1b4c74a8d41042e25d412a8b55058e24ea130ca010b0e13ec53a858705ce28c41c6826113ed0e362c382e71d5e35e4690838d01ee25ec5108afb1f6528c61738a1514621b4c708821716b318343968d3c960f2bd4173866d1e2a10ec103825e94030fb41f78fb713a622944d28a0113de27fc51a85d70c6a3eac7e088f7019603a40d08551087622c4259866d03a212b42d88433077e36445014a1b820e2d640b88afb160d271e05c81591f6e0b9c50d8ebf0ede3d6c4e38ba30b0e149c53ac9f514ea3ee25fdc0e5152e23ba5d1cf5b13de270450184691f5633ec47b49c78ede1cec1738ba30b0e35347038a1313ea2fec4e34e079eb6149e624858705ce26fc53a8a5f0a4d3536104866905fe03a46684ba38ede3edc1738edb1f5a0bfc4ff80e90cd23c4a50dc3eb017205647db81711436282c4f889c313fa28d41ef8c2d01ee04b4576cafb15d9286e05c815907d605c463682e71eb62e8c0478e071f5a161c6a689f5138e286c23485a90aa23ee636588fc9a9b353475789c89f5b280431a85d71f592e8e7ad8fb705ce2e8c78a825f165a081c1048edb113221d46a688649f6f036c07f812c9e2b278416a8103119e396a5d1c6691746284c50089f5138e161c5fdc3b91af22b5407b8f14974719a43188f990bae3eb42c38bfb174623bc53a89be97473ee406d8ba302063b844f08fb69747372410b8ba29f73396409689e101fe3b847dbc21704aa07b46828fc297f703945fd812d1f5f03dc7e44fad85ce27bc4e083b90bf207b47d588f7176e032c17f4fab81ca2fec7e04f999eb627fc62489c49cd339a42664ac3958603ac1d64e878b0e13343978fac9cff08c43b6865f1cfe2c3a6f9c3dd1741149e4778fb70c82149a6bbc0cb1675359e01e812c9893190462441b78cda06da6a6c63518930f7c2c3852695eb017c3358b1f081e10341e78af5189203fc09780b1119d31b601f8041010e02246128085070d2fee07f80d902592ebe32083df0a4d29d62788a968a4f06945fd4491890e132a130c6d31d2a2ebc5b241b78902103a0b8c10714e905660db81710172149c4c982e717a626342488587111e261c08a8505091231b44cb87750a9e05641304c6d891214142c384cd01ee3ee25e9c2e70eda041c5378a751d1a2cf606d8b0781d20eb2558c1770999279629e849e8a4f05c405c8b470652247c06d80e501d203b429388e1122e246474389e48a4f1db40838a751d1a0eb20b8c171036f3ebc4c74171967a05c40db898d046713ec06580e501da23a46f9898a836f05c40658b3d0c0e02e43b7810714ea0f741f581b705ce03940768dc9063223a44c582a90a0a15441c3818f0a4d06de083876f0196242c32188910c0e0bbc0428fc50632085c1198375012237a409781b711d22ac4282855118da183a0b8cb3d121626044c3860701720c145e9896516b226342c38d4d09f6262c17382ff02e207b44c28b071322344c57b834d07661304243873d1aed2c1e10981ff07962c1c4764d4d8b0e1e0408a85051a6a3ea46bc8dc70c1203dc36c8a5b025603f40c98fab10412d663b7810714ea29bc0968b5907d52f4e17782fc967b056c6a68b4717a60ca459e4bd3978602e4083876f14ea032c28282e70d96036c0748dc906320eb41198387031e139c243832917a623826a6cb471fa2181c6a68a350d960ca47cc89189a9b0bbc3b781071f8a3f2c0424bc38652245a59ec90912321e041a78b3c96b301546a64a6f8ede041c096812b0152233a04fc09f0b5d149e5ac84ac824316146b3411d8e9635345dc40b9823a29bc05c89990242281c50884ef05ce149c29189fb09122f0c06580e517a6240a5e1c0b9023a0b9c5e145278a4e03b45e1cbc305fd39f60fa825505720b1c0484121942213bc3b781070a2e147457d89fb07d60b9c0908903152e160423588731d7639f21c6c5870719381e7038a1497ff33d4181411d85ce047405c8bff01b63afe67a82fa97ff047405c8bff175533d60fb820712992ffe100893a966f036c576c0e912990e16103830283332cdc455805300b22534048837515d9047605c82e703320e1407f811d05fe2fd60fb820711d90e160cc8a6f132602e42778385131a161c5fa8523131612245ff80cb01ca2f4c4744bff8a46262c02f858709de04a40c986cb1d7e23a25fac98d05ce13bc4c2852707be03b417f82091322132c67a872f042e2fd43e0438594de0b9c05c84ef0ede) (ReplayFast.packedGroup 6 0x206c40c83b50f892ace06580db15aa07ac6c243f587722efc57b4045969e079c75e8fc1008a0fd253bc5ed156629da1fac7750c0e0b9c78a8fc307ea149402f8fb7157a07541f6876f020e29bc57d8b2301d221f255ec8ff1eda3d8a1fac8ef179224c20eac66d157901167e081e7169e3af43ba82e709420fbc02282091e220bfc07280db1f8623fc43e85e51a99011630383ef07d63f0411f8775169e0c140f38f150c8214245b28c1b06a63f0c2c08fc91f4e07540dd80e51fa212241ef84cf01ee04a402283f507723f127e8c9ff07722bdc0f68f6283ab23ec47588f707722eec1ef858d0b1e1a743e281d49f832d3c3ba8fc31f813f36194891c9f93146c6424fc591f62f2449e4fc3869229ea7e0c3290d9623827dcc1ff042600621d2c3a50752182a279c48909e6390a586cb0d11792c56356884d16293ed676d82fa9f67116c53c8f39018600b41d74f19911208bc11588131e32243a7d8c8e1040e21f20f5c20903d52e9e3b68ba6969f22fc7968289865222f20f3c35107160a245a7881f03ce249c6ea8906969f0b9c17d8acd06520d3e1a78b33840207dc103886a869f241410681fb10e10a261a788c3117e0ca46ea88bc84d30cac46a416583fe2d3a030c1650ace0184599826905113e8e7d189009f5f0cac46e4fad8c7a12ca052ca7901493c563da838b1e292fee1a488bb014a2fec7cc88be9f57126c08584e69f4703bc4974f999ece35a27cbc6950f39321e34e879c94c3321c2248c7f054e29827b6c20703ee00627adcedd13c209527a1c8e1120a3d9c06f80ef10e13cce176886a9e5b0b9c5214f15865602e41948321117a2c344604f0d95c235a2586c2e716193bc635987b29db707dc10388c89a532c5c45f485f904e1afc45f480d901a337442f8d289d7f0a543064d838d7e33a26bfc7890f5d0966022825887af360c1eb8d7e9d5f0ef42594e838af2159c7c24e539ca61ebc3d685671d053a1e2f185fe9d071a8c7c24e7f8af21afc3d84e638efe16143e04e3f8a1e31a44684e159cb22782708c0e91c1b084c1814e0795c22b3475d871f10e5372e1e58dcb16ed380e1e58bf31b97398c2604dc581b603a44394dbd8bfe1d2417f4d498da63852690c9590642263a67dc2ed01b60bfa652c5e31d05025604a85ae989312547014c338cbe1802604cae1040e24ba5fdcf390149271e0768199138e125c5eec2ff04123e5a5eacdcb1c192f165e2895497a703947998e5901212f261008f62978b0c844c54bbd8c6a2f725d1c5050c9a2f224bccae1159a228c7e1871e817325e405c8b6d95c22b3422b88ec81730c8405c4b6588aa114c3e140b9817225e44938a4304021c7c6cd4b5985d22b8417e8f1101b6243a58fc8e5163e338c593c1f7040e243a58fc8e519c63cb227cc58709f239aa549c6ab086121be2f482f51525107667086dd083a21bc233880c961f1b4c5ac4acb9596004c4f74b079c5e382c3df4af581d20062565c78905d227bc17d81df03b61d3419d83410932061c0a54a7581d23522328c1fb10f90016328800494630ba452f4a1f85ee04fc7868014843b087465a4a1b83f62c9a509c43b006210320b3c1f102cd28460ff8dbc941708341804a018e7e3bc24fac5651c7d055e0ab84aa93df0ba43c48fb105f9264e0658f3887b300ac1ec497981723db440fc3291ec9035e3ba8da11c5d00161dc8bc9176612ac0f781f1091a001440f80d68af718ac31281d91b89149e0f685f888b70ba4549409f8136027a0b3c3bf0bf100ce036816f02ce00cc29a857a8807250c1a2892884c31cdc3dc860c8467107c2d541eb842607fc43841e786a20d3c4a3411b97aa0c0208bcecd0062130205cc0b9022e05c411941178236045c4fd415988060faa08bc11b1332284445c80b904660b9c3658903034215440f5805300b2017c08b89cd02b214142d5858103ce281c24483df095a30b40658b6c83d7046c50880b904661b2c4818551133206842828fb71d7607ac58786630cca288c5e289cc83d7046c11980b91f6e284436589030aa214140f58a0709122ef408d8233017209820f5c76f1435056650f876d04622d546e481eb02b109861738fb71d760bfa119c11b1811079e3b7810714de139c0658f4282b303fc439411b8172056408d817185ce06647db89c68237046c4c781590172262c282817117a6079a0b8c11b131e262c28281590172264c119805f130a0fac624898d0ede05c2119c11b131e0b9c0ac80b91f6e09843b78f11131a23b40fb823305fd098605c81591f6e046c4c9898f13161414173889114360fb44c68587175e26145838af514623abc4ca411b85ce056405c8261007a014c02c819902361db45e9823111e6372476e8b5501fe02440f58fa28333017c029803d01da0bfc0fb820918663b3208dc15904c20b9c22d8acb0ede017c0298045023625e45098f5b05ce06642938ae1113106664f789c11db6280417f411b8ede1cec02f805305ce08247898d4d05fe093c072811b062a0d344fa8a0b141a0664687897493eb3d6c53a85870a4e27d454b88fc94eb3d6c4f789c1140623dc0d085511789116e0ac826100b20b9c05c845b01b603fc467812a88b702e40ac826100be0fac0b88045011e116c4bcca0b13e2270c4fe8a09146a18d41ef8ca488b7017c02c8053007a116c2c38f5b12f2)) (q (ReplayFast.packedGroup 6 0x277661289dc8d7b0d2435e43a98eb22c3a1acc3a906b101960c580649433001c50c45038a063e0a5aacecb16a918e61058eea800308fc000421d8c7208725bfc75b1f512da60088e7c953f0bc454f4b678e7e392a5acc51d17d92b963ac8ae496431f9c590413585e604d259ec5e1186513ce3af84f287c700ec1f141b780ba06da59cc75f1dc12c9e39f8de496470d245b44b198ed22d9a58ac76918752b4e0e18f1c95971dbc7d54a778b4e38fa4fac56b13e9298e3b38b7e945f1da47194a298ed22ce21ecc76d1ee50a8e22283d884730a8c11c4a1f85ce366a50ecf0d1e71284e2f08b18935b195445e494b80b20952258c7310961213636582ef0f12335c5a3833b159a309453c80e903b610ac0a5808b0206331451d4813807e04340484791869e0c0a399ca1d1286080460f830301d2036c49746fd81ee30b237ac76d062d1af61a288e71792100a341c1d51a1919462ab8c868a7b1dbc5c8452785ce0d245fd8b470d962b3417d80e90ca2238a231c5ff19a21af4354800c871f1ad47d043838d0617aa1a1c68f0e350cce3c2878706390b962b0831c85bb15cc6bf41e793a611542298dd080df3b8c03781e685b3240406f8fa2848f0e8c1d485f483cf287c3c88014833b23946da8db91815055e1958042829f08b412387230e4a1a8c37b413b8cda2784099822d04ad04d6084813b019104ce33689e11d1e024207ec22904ad02967168ef68087079c02180a505420c84022838b14523c542508133109a198c07e82090bc2053c38f8cd081fb0114099884d0cc60e2c5148f150942256c07e86e50a4a017c23e8dcd026a2394658838d0fd6053c1038b271d62036c70a8724829f017c292866304be096c4f08e5901d23c6209ac1bb01ca04c207ec04502662134331894b12a2221c1c58a291e2a1ed41f785090c9a0ee437a838d0fd62d6458f8383128e054c3c083430f7e1f040ab86cd0b0203f4347871d08c6278428d876b18a606cc0828191180614f40a74133808a0e2c5148f1502661b94292866500be04d410485e1155e180411783cf10263c64098413582661b9437c84a11296254444380451e2a256c5178b59163e251c3c0834305b2118c09a86910d321efc3e083570dfa31e40ce838e85b3017c332852507ce10ec509871e826b1e0424484f50f7e1f040ab86d10b1a0ef41df8d5d05ca04d419941338942252c4a88887008a181c78a83ef0dea0e345ac8b1f128e1e041a187c10b020b644ad82090cbe178461985ff19a2110c3538f111a360b743a2874b0ac20ccc099853e85b3194c3c087c10f7e0d5c1a18509077203f40ab86fd0df60e3c1f98173033a334a0abc5f5095e1ccc3988157066503f62448ad501fa163425580d5019e15641ac42239cda12c20eacacd069d029602181e703aa0b64052832112b9029629382231e2a213410489ad071a19a419080a4935b1fac58a40a58eea02947e1879f11ca1a3c0728dbc909b0c844af422384461b94293832100be257c3368b11124d088e1f783eb06423c5444389511296256c5ac8b1f0c8214242eb83b9128e1e043e0858101fa118c28d8a011486249a07ec489044603f237ac775124e08047b18fc311c91b96190894e8a4f0c845ac8d0f128d118e1908956871b0c844b0435388c631e216cc04305430c8446041d5808601161c5881f1ed5010e5a78f150f6a12841c582e7008a0e341a982d90eda08c4636831706363b7407f81d500860ab41c3809100b23dec15044cf8eea1efa16cc2e705b10e365a78329168e03a406d887118ca241216cca43127d0a8637a8f5f085e127c3a641d58e8217a47888d5e81fb122456a84ab0196035406785590a960bfc1ac8526808b0b9c5a781e71e2a1ed4250838b0c0e011407e832903aa0a841a982091e220fb417f83f5071a25ac3c082d8871b149402f866b07190b666518a768543181c3da89111246133c1f683f512120a843c08ca312410a8629287eb0d5a11f4333884d0542298c20787250e36016c37282d887eb29e456681ea83ab3c5419482e70f6a0e2c1fa835303aa1e045218f11135a149402f8fb7069e29e44944abd8d1e2d8a4d6cacd15c221921a9c2e70a361dbc0838a6f06a62bec59e41d58c0e0b9c78a83ed148624c4292805f03aa2086651894087eb3c54194891112463f3429286cb11c2133c48c84f507ea1dcc3c0890914f23ce40f680cb16c6301c5f344cf8a4a0b9c3b7810714de372407480db1f9621c21fac91310fe244424484f50f7e1f0465186d90b02163449087eb08fa17242a08b3b0956032c00e80cf077a3ce46ae890881fb181c1738b4f03ce3c543da838b07de0fac1fa8353179a03f21a9c2e70a361dbc0838a6f177231b457d80e901b60eba07ec6410a120b9c1828fa710462ebc1ef80fd0e5a1edc30540fd8b1e16341ef84890a12133c5b287bf06a61b641ef85091e2203f455e82fe81fb142432081ed03ee34144d68875016e208407e4abd8196036c5698ab390ea319449e482385ce290c49c43f58c0e0fbc1f5804505ce2d3c0f38f150f6a0e2c320832912461b2c1fa89190a361dbc0838c8518da372418c859b159638821fac2e707ea2474489890d10fe14241828f1509122ebc1ef84cf0b1a163c6a489210fd61ab44268ab31e720bfc48481eb0f0202dc3df835301fa1b64410c8211046) (ReplayFast.packedGroup 6 0xb3e10681fb113106ae3a28a5e823734b41e98b790019034e35086af001901ce5978d8c80671d1c24b8eaf075d00164cb85a71fda262c2a7800500e60394069899102360ba458b830103fe00cc3d2411b800a3fb44c5899712ca153c5fb40d3800a265c7f6898b0a9e034c5fb896481a7265c7f6898b0a9e14140028153130e2604197879d0e5e1ddc3bc84ab0f4a0ef47a74073800a265c7f6898b0a9e141444789871302231464c872f0ef61ddc3bc89651ce2033425580d300e626443278a4c80e70ba47f14005800a24aa019c0e51f522d1c1748ef9023626946ec813f084a30ac0394005932e3fb44c5854f0a0a223c4c38981006619647ef8991000a23142818ceb0f3203347f740058a9e14140a98115000900ce7f6898b132e00cc34b8991041e36d475c8302806726544c28ff10d1e3fb42d38ff3059e00cc40f88910ed225bc5668f631f0623b2019c0e500aa083473e81ab00653fce11f8f989fe3169c11f89990ea202e47cc4eb981961e6c2f28eb89fdf19441dc8e3a9fdb30fc40f4feb8eca38125ebc4f51dc52ea602f866504b52b0e2f08ba8825b017c28b876f020e2a6c57d8ac30259111629d8bd687b700ac22283da8417082c0274fe98cc62d9c5d34fe7893604042744fe586da38ca7eec39f072e070c1b24e699d9a13040048fdc97bb0bb40718bdc9b9f046405e8dce99930f341e28cc89b07360c49544318862005c006801507560ebc25e475b8eb639a236ac6d5043618426d7c7811b5d3f7e6df80ef1fbd360e3558d8289af135c1f44fd185fa3f4417d4fe3934a3f7a055c0ab0815141e47483470a0d3f8605f833c9fbf338c73a88ec9fbb00940894ef99df202e27cbc2e714dd32763bb8f968a0f141c64e4fdb973a23d20abc15707163e641908fd791820b9c5708fd68deb0bbc37a4a83959e2a0a6f5c6cf1bd53f6635c8f8496930b9c5a44fd799420bf27eac6471ead2e6e331876517353f4601680e311da07ec4954fcd884610bc3624fc9899a132c07d83e29de73a7c7118ca31a7a085c1ee834d0b023bca7e3c7bd0f860a3c7054b6984522da2775c2e71dd53d7e7b98d0c9bb31e3c6ec813f1ebd044e089812c9acf00fc6b34853845e214a2bdc7650af53f164dc82fc9f8307fc4354fab842607fc1d74fa9880624aa787c2e71e1d3e8e5bb81ff04260eb27d0c17f02213e667cc890b065a23127ccc32b051138163c58e049f130824334825e9f0707640ee83169e7707147c680b88dbf115479d86de9ee72a641a74e878d4a0032354c6a91d0d29b61798a6c9edf1a5c4f94ed584623b527b5c1f904ad30de3c18c369ebf0de41378340980f03bc06f88728d1b03bc6dd44c585de0cf434684c5180d3d6e4708f2d11c53b462f28d47165d3abe597860282db05b405181689d0b0c046bec2011afa3b424f0c9e1059235f60078007002221aa677cd7d19de1a8c4a04e1f9c3e17da188c72d0621358e0688e849a7f120459a4ced8a9a3aba5f5cd3f0d46283233ecd6319da1a8c50a41d797d6183433e81d69e5f07bc4004d779aee0bf2792c55116752d065a087ae97f73d543d6868117f53c7673f8bfa854f1a2c15386f297f710c45fd4f19891612b25a0cb410ece3d54644857c97f700545fd4f17920215c45074dd19ba20c0a786c4531ded22964e988a49def114470789d29d6327847584eeb82162d4a771c7551c1d2a9e29d8aa6941703bc5054c6d8d6e39f24d2c0ef18d922964d288a5154106767b3819c9dc335443ba89e686b30d642fc42e58eea354216ec7eb0f121eb43d78f5505ba0b92758c05d01693a3e351831c9c7736b41ac85f91c7617d273ec00700da08347e3469f88361a7a710c2e71c412bd657a89409a5323746948349068a22ec45f8f99118539b60218e4b8652245c19089551e5a24da588c66d162138fe5668ae11c7e28c40728b549c7f239c7d88a7895eb08046328acd15ea0c0a6d6c5491b5935266a487b285cb1a8c1724abd957a1eb2710c94105f608345668e209367003c00388c8909b30943658f3919ae21345668ae101d226cc60381030295010e3a880429623017c58841578ea2055c4684e3385ce0942665c44d097a0f146654e2d8db21efa710c01903f6250270ac7470bd236f26f5c5dd0c1502b605684849bcb3d9c5ce8b1681c3038425f4dd19e4a250a6e6ca9901e624ba6dec44d1d55038625e844d01c20eaa6dcc0f301c6006247ec87d046a23f26cdc30305f60bac5ce4d918bc63cba6c2c7890f612cb633689e11659353601883aa9a931acc4134d29868a34a44614cc580be014c7664cb1897e1d2c17e4ca181e6038c4644c8781d231b610982fe9877190431a89c498671a742fa496792ce1e0465048318eda20c2346cb530ede0bec17e8ae1184a042c0168d5e8bd71a340f485ea980f1e24174833b19ae301c17d82fd15c2309401680bf0859301e7968dd70629279606389e497f7003400b8d5e97db1d440ab4bbf81b621925aacdeb0605088e1de86990445284e32f8a1283ab075417d472b89121caa125c6371e2d053e125814e8ec30bbc5aa421d8ec208725bfc4f116fd2e463b48f6e953f1db454f4b598cca2d6233dc7ed0cf510fe3b78f88887b10f421f87b2901b3674406472b8e563642583cb65160d1e6e282879a829f08c40a7441d88aa1072587cecb1eb5))) (q (q (ReplayFast.packedGroup 6 0xec2215c007085510b6003842c875f001c1d74421800e1082601c007180526ae00389aa9347001c4d14989800e26224b7c00712dd254e0038952926b001c49a48f3800e23ca15ec0070579214600388509137001c44d4b7d800e2df2325c0070c950d9600383648123001c0484caf854e1d92640c44718c635ea638c11d020e3a2a635cf6f13ed05764a4815d11c905ce2c581730b55318628a84e28173001c19588c907161084215842d0f6a1d4405c8d8d0b4e14844fa843096e32dc42744b798dd60dbc3ec46078c0e34523bbc60716f1131630384c48deb181c3bb45eb8c0e17aa153c607054d0b3e37a82ce8af715ec167485390a60b3a561cac3059d316e7f582ce97532ea41674c419fd20b3a612cfa3059d2e6e5cd82ce984738141674c1f8c0e347a60aced5059d304e70a82ce980b3b9c16743838c0e0e0a418c831059d2e9e5d382ce972b3c241674a1394260b3a5c7cdcb059d2cf659e82ce90df21bc16743d787ae0b3a5c5cf9b059d0566303815896ef3a341674a9f953e0b3a13bc277059d116622c82ce95232a441674b27964e0b3a5b3cb67059d2d667bd82ce96a33e441674b1996320b3a584cc41059d2bde60a82ce95bf32041674adb99860b3a1ecc3d9059d2af65ac82ce952731ac1674435886a0b3a319c633059d29ee5a882ce947f307c167462d8c5a0b3a517ce5d059d289e3038dfa93d332bc167433f867e0b3a4d9cd09059d267672482ce9173393c16748b79c8e0b3a459cc23059d078e0f182ce915f27a416748ab96120b3a453cd33059d22566cb82ce8487090c16746ed8dda0b3a446cd07059d222662d82ce910b304c16748818c0e2672402cb77059d1dc65ca82ce8edb2e3c1674237846e0b3a117c22f059d188e31182ce845708ac1674235846a0b3a1f3c3e7059d1ba637482ce8c37186c16746f18de20b3a370c6e1059d187630e82ce8bd317a4167423184620b3a3b2c765059d1dae3b582ce8cc7198c167465f8cbe0b3a332c665059d1bde3b682ce8cbb197416746618cc20b3a379c607112908ee303823a8dcf181c379423d8c0e08f2317c62f059d18a631482ce8c5718ac16746258c4a0b3a339c6e7059d185e30b82ce8c43188416746158c2a0b3a30fc61f059d186630c82ce8ce3181c40245e78bce0b3a2f0c5e1059d0fb630383ec8cdf181c37b465b8c0e19ba1f5c60707d50e1e51f82ce85bb196c16742338c0e19ca044c6070ce1021e303877080ff0ba456f40418a923c6201ec6971e91001e0038041007a01fc192888080ff289c0034043841e178c7c9403f8fc61eba008c6970e01003e0768de0800f22240448043065e01fc3b48087000e0e1c6124007911201fc3b682cf00861da445c8781007e010418a834d194622cc003876f114e33f44558c61059a2212003c88900fe1cfc02180410022001c01f800f10fa0c541a68233068e21ac45b8d0d1a1607b416e88ae8467010401e823311032204564888485bb222403f80430ed222e43c0876d059e1ce465188b30fda2af2119c889007e010418a834d008601fc3b488b90eda0b3c1198d0f116508ce119807f0e7e342c4424233847e001c008807f0466085444682dd116d223639c87ed15b50b76003800f002221f403f873f047e22bc119821505fa0b340f688890eda0b3c01f8041062a0d34021876911721e043a782dd01ea303c3d0879f15ee22ac2a0868f07661fc46388c050a3e19c216ec043111201fc3b488b90f020044003800f01da29ec45142339a1a2222042c7450f5d01fe4448007143e3b2a021c8890112021c03f888d008600fc02080848087222401f8041010e01fc044888d145e22e40088007001e1db43b788a71a7e0d341b088ed046622dc0218b8b1299010e0088007001e0b7408a8d670086228a16ec011065626ca119c8b90022003c00388ed059e1d3c39c873d046621f46ec8db50ae60b7454288b30da61f0c2c0886b198239fc5494dd99172004400780071e2a23b2119c8b90022003c00388ed114e0b3c6ec894d09f6161c0d08a7903da3a644578b630d1e08ca74cc89f11093766167800f1b6a15ac53c8d8503da1a3c5b188af065207aa6b3c52101da359a6dac011000e003c6c6cbed114534fe6128888888b02fc2224a49868e2922696cfdd07320b441b24d15855a1bda5a5c7690f060db43f187d689771e244d58b4b1f1912de25b84bb026133ae1b082ef06752bc61628af0844715341114c518a9e2a2227cc76f18a106562348e6109f2161c2a985af1dca06547178fc70e0931361028f74923f154448f4c358a3a30d2615c39f07320b2c1b24af98fc62be25fbc399073e0b5c1b24b798902020c33687231d3234fa597c0531d812c2e1148f6a9547124c28b84be95131a5c7384a5f8fbe2c2a526c2090c0928ee3bc85450f3924fe3c08aa291b3020c04581cc8f330ba458042cf8f322364167893e92bb0ba45e645038ab63a82167cacd18ca0b3c281494b81e60c0a48fc1950b551e663cc832712b922662a88a88909b29e45a38f2d040e02fc51d44c585ce21343c48cd70676131478d8ace91230e7c1cc836b16851e962ad8b3a8f3334343d28799123d1e96686832d11b224fc56682ce896b036c6264033892a12d40194799840224fa3bbc2e7002603fc68a83188d430bc4114894b1721140e18180e91131) (ReplayFast.packedGroup 6 0x2da2b9c573016d16ce2d980b68b7716ec05b47f18fe202da2e0c5c1016d148629080b68ad715ac05b47eb8fd602da3f0c7e1016d1fa63f480b68383070405b47ef8fde02da28fc51f016d31d605b856b0a3e27d43d74c6985663c7a5b0c45308aa1dcc3c187bd13d5229e35c88a6964314146ce4af197da273a509ca1312652bb600b8015001a210a573c7ed05a6365a51ac6f5119928363238700941313fc4a849f58e861e143c389f48c571dac1f3862a93e33b8c4e949c3840a2b0a4dcc32b1199107e2868453089e263c3478ee11aa216a43b9841e931f194c6b649758c9a325a4acc54f1b3925362a08d9c86231964188463788a2113c31b8c969277132c47cc73105bd23662a785a891ab114c22884fb09951bd62878d588c970b2449944ff86a22d92188c5111b490c363218455089e0acc38242df88a2115430542258e920f4c4dc8f310c05058634b83110f39053e27f8e24828f0b343f38b20816f1bd449d80b70f2e053c47c814711aa0b7c193832b12b2263c10083030c960b14574825702c22bc4388822485bf051c46a814f064e2564114864a85730b1c15c8090823f347c116811f15cd089e31e8cb2829f089c0a7893b016e34bc06580ed01d227c446c855b1a1628245d889c316222a24506422791aa2d841938958829f08fc0a788d518d20c9c4f88f5f12b1053e49d84ef016e1e5c0a78a3512b234841628d2f159203b407480db042e27c446c894d18ea089c0f0822b1622347c1ca839f025e0d343f980f7160225d416f830c946b053c2778fb705ce05c451a876f020e2bb45374b03814639424dbc17f02fa2c0a325c93b1b4e34ba0b0c9ed02c226da0b6c16d0c9605a2654c66d1d21321e07682fe8e330bcc38c4c818dee3c12623c1f70456198c7264b9b8bd208ac5cd4c258eca08d46c34bff85d607dc17f4bfd8cd62e620a7c14f00a62362590cb21072e070c49a4beb94c60fa25acc1c3115d2b4e1738ae715a6347c4d18bfd02512cde11882d3183a268c6204a0f9a8e0f424fec5e50761275e3b286730fa926a62f0874c92370d5465144b989720bfa46cc2eb05da2532361cc2501c62e3a10ac6c3036306c444d41199a1a2d1c01688a914aa0854364811916ed22a616e867a80c3018407a40b7816e1bd648d8325065a25647e988d48b230f9c7f342698ed21bd2125c2e7190d066633987d2816f051c05b414f89de066402f8c7513e1051e5708acd166e2ffa05bc0b704d2263a05bca0f15c2311c4f88c811b4e054c59b80b7141a1644169839f072e23640c08091015202c47c48a0911520bb405e8a4305f607b40a38ec316b21ddc0a789c304960c6a0a3c091141a0b4c2c883971352198c3928e7b0d662fac3398147071126a611e8d05183a270a454cae119022cdc6d38153188e1b2407a8cf5009e32a411e8662816f2d844ac8ae1188e27c46408da702a6235405b8a09179a1cfc3a582ed01ea18e432f866b138614a41f58b711c7227f205bcae11902369c0a98c47016e1a3c49d82c514863b1417680f4816f283c5708647188e27c46348c811b4e054c06580b714f20bec17680f50042009c49d8ac9058a0a2c3558b9f050102de25783bf077a22a44d489d703da33d469d85f7016e1cc42ed8d271495320617e830305da33d2623ca99129a33d44a54b619e5a24ea4fac9f519952b8e2f486f705e21d3254dc12d07d62a6a448c7691dad0e063ea87d30e3a3de40c78953053e25bc1c0410f821e062c0bf839a8d8f0d9419e46c393b20e5c1b48d1e8723150471e42f795c6275217ac10301210b3e623831683b70e6414e817f015f02bc04841859856365c0d889d0805725ec17a802b132a0bdc0a2818512be0c9c1c84185828a372c1b08145030a1ce47c182fa830b05141b08c81170e33ac4348b6103c2076c13686c70d863c1418a82cf159e347c221873d030a0e5430084bd1686148c11942f592f62654015814517b6224417a88da96c3051454c8f69003122463c48ceb1b96076c68646c589261dac3a642f7828a0bdc1c8cbdb11b50bde343868519d60bd6193895e828b0bd417b8018805700ac2178cef028900ae448899500560516005800905d236e41808fb9041a1b0a015cdd91afe00ac1c88f39004e00b41408940805703cc3c4833b0e960ce46ec84c316c20f4c018802b1af61b140a289d1050122464488ddf084633ba6efc6871bb235ec24a80f3098600c46054dd98aea15946bd4dcb9b720bf2448c00b00120ba46dc83011f7209e43614007800e2242696c0071a5912ee00384ba9857001c6154bf7800e2fda426c007109900ce00380329b7b001c79d4db5800e3eaa664c007199135360038d4c9b2f001c7ee40e1800e03826c6c0071d61304e0038c12965b001c5964133800e04ca6b3c0071b7904ee003813a9abf001c7d94b8f800e2e3a5e9c00717a534fe0038e0297f3001c5fc4b8b800e2e2a4d7c007135d27be00389ee84ef001c13b4d33800e3dc268fc0071f1934560038f7e96b3001c5ac4d0f800e3b7a684c0071e4518ce00386329687001c5a14b29800e2ca2590c0071641089600382249a0f001c7554aeb800e2baa574c00715d12b8e0038ae293db001c4f64879800e21e2457c007115d330e0038dde9983001c6af49d9800e27624eac00713a9274600389d08757001c1d543b1800e)) (q (ReplayFast.packedGroup 6 0x383a269c18d13a61d7c22984510b76134c4c38539119a140447c8e0f139d23e63f788f88a73063429c84ef0a4a282229cc4d3130e1fbc0e38399073e0a7c29c80b70a8215ac05989cf012213d40c58c4f17a1134e0c6875f08a6114426989cf16cb122427a84ca89a7134c47c4a09937619f6320893a89a715ac0c687e11aa627ac31d84d309de24ea269c4d3031916ee4e9818d0cfa27ac50487ef0b6e354c2dd898717da18ec4e784d39276140446680ed097e1cf4269486f86520c84195886e9413274c47c89b99b1a273a47cc56b031a1d7c5b087ae8cfb16542ce87e1031a274c47c89bb0cfa26e449dc75f08a6114449d49b98fc213d463a89ce8cfb063431886430c7618d448989e30cfa27844c7c47d0e4923e60c688a793a6190427e875f08a623e469044918b32229220fc9b9130d063620f89eb0f0606344dd8491131e3d543d687af0d1e159457686a3114d263e20f89eb0f0606344dd87df0fc2278c286898f0d1e25343d84491883e27ac0c689bb0832105c209807b00f201d44e78a350f4e28243ef84911aad282620c807500f6104c20b8079031a26ec4e78a350f4e107c4f5878314121eb251ac50914271144227897494131a3c1eb88a7931e278a437c951122605c4466441f90de1d445b0841e90df115417382e912a22de44b6441f831a26ec3a8841f06023544397878112da21bc2888509119a03b44e7486f914e06344dd864d0ea2106420b841300f601e403a845308a2113c1f984cb077222944e7876b092621bc687441f831a26ec453841f13c607b4326875116c2354439687810bee25b43478d850f5a15043f589f58a1a367220fc41f12260804499441f88aa113c20f8c69130d107e3a8841f0fde25763a8895d0d1e2d843d648a7883201d403d8413082e01e445387a691531d443de48a7914e25b444f8932914f229c1738d0b1265229e229893f12a113fe45485e1179a378432f8ae1011e1cfc1768639085a26ca248c9e30ca635841598a1312250636693898708aa113c248818d0cc2199432e8da713c5124669389870eca1bdc50489ea831b349c4c388a71af6273c51a818d13a627d424888cd06520c84489817112a1134e3a8845308a21d2c24384d309fe2d9407b8bc712a112463a8845308a2140437a856b092212fa4fac18d13a6229c6bd89cf0ea2349c4c3845308a203cc07180ed0172233417585e90a021bd44fa84910e9906366938987114e35ec4e78a350f6a0f9c24984e914fe06344dc80ed154631242d1856a9af7349c5f68986914f349c4c38d7b139e0cac46688a71b4a14746d748a79a4e261c6bd89cf065623344f5878301b603a442182eb110a229c6d7cd8d13a5229e2f48d27130e115422783e7093218ac3768af715da08ac4f188a71b4f244c1598f1f13b5369669389871af6273c19588cd13d6106420b841300f601e403a8da505fa0bb4175884300aa363445283e709c61bb4206859f07922bb26d2cd27130e106420b841300f601e403a87470e96363445283e709321bb457b8aed13c6229c4ed8455089e31a44898a4312653636229845117ad35ee4f58d27130e28d46c680ed189235ec4e987551b4e13ec6d24d7b87ce124c3768d7a9b4f349c4c38a3501da114c228844f0996121c25f85410b5215aa6c6c9eb119a36346d2c7e118e9363669386f5130d35ee66484c0946b148c51a851e9ab31e1c576856f1de1349e2298d59089e35ec6938d8d0f5e15042d44d599a4e35646c38d8d95ae1d445b04d878f5e3d546bfc56115d9356669387850f5a1a3c35189e31ab235b26bdcd270832105c209807b00f201d4229845509de077463a89cf0a1613d446688a5038e1dac1cc834d0a7215bc2b08aed0f0a1eb434087c313d616643e945398f5e174c2e685390f0a10f457641dd89de106420b841300f601e403a81dc9a4f106420b841300f601e403a87ef1a4e13bc0eec50f09f6141446688a5139e03b45ed8acd09260c0c26081dd1a99349e3f7894d1a4d356620c8417082601ec03c80750caa191c48987a717fb2f341048ae10bc20bb45fe88429a4f0e2c6ab87510fda278c4ae868f16c21ec24aec7510832105c209807b00f201d422984550f7a35b43c086550c8e25b4489895d0f4d075e048889b0dd21c8a001c00303ad2ebe3ac8bae8ec71d8c7e44d218ebe390a36ac63f0da933d611f8e3e999702046c649b7830226da2c8c51d0b212de63ae8dae927f1d7449f46bd8f2e1af24fac51f13e91fee3f38b788fe7020c6de45a78b4e1fca3fbc5a70fed14a62d38528839b169c0e6457d8b4e15f23fcc5a70ff117462d387fa8b47169c2d140b78ba202da2e5c5cb016d173e2e780b68b9b173405b45c98b9202da2e9c5d3016d07160e280b68393072405b41af835e02da0d9c1b3016d06d60da80b68b27164c05b45638ac602da2b0c561016d171e2e380b68abf157c05b45c38b8602da0e3c1c7016d144e28980b68a37146c05b45198a3202da292c525016d17162e280b68b7f16fc05b4483890602da2dec5bd016d11fe23f80b688fb11f405b45b98b7202da2dac5b5016d166e2cd80b68b3b167405b45978b2e02da2cac595016d16662cc80b68b6f16dc05b447988f202da2b4c569016d15c62b880b68adf15bc05b447388e602da3f2c7e5016d15b62b680b6837706ec05b41bf837e) (q (ReplayFast.packedGroup 6 0x143424889eb01f20fcc1e589bb0ca619044f181b707d222ca07cc2ed05d6210a052c18d014a03e43f481ca836f124c62d85e1141d03e605288a913d61f944f189870832105c209807b00f201d422a844f015a1e9c4028d610e02129c159868f122614441048ad9137502b60c689e708aa113c4ae40a5814a276c07c86311412193c326863513c6244c4dd847d015a1b843258722815b06dc23e851f015a0ffc39189e10582165c1e28cc908210ffe0db847d0a3e02b437483c50822332429785370b2e2cb46b343c58a3e02b402e83ff012212f40c18aed0ad2174a0dbc47d0a3e02b40db8407081e0f1426986e90dc202442cb8aec89a71c8c126862881f302b4136867d09a6278c056826d014a276c0c6845308a2274c43784ef0a42147c26b88cd13761b0c188891309a23b8407c89eb182a2542437c9d3015a09b405289db10de26ec55188f890df134c4f180ad04da02944ed847d092227ac2ce82df11120af449942df8bae0b7a280c501031a114c22884d11dc203dc07c89eb1a562542269c18d13ce029426989da814b02b405289e3141221bc4dd851f079612f4499820f198601cc54c80f310850b964f3859905ca27aa437c86f114f083c499486f84da106420b841300f601e403a85f109fa229433ec4910b3227aa288c419082e104c03d807900ea08242f884fd0a22229468488cc8be31154228844f094e0fcc5f28700814b02b42f880a5137517c628f83cb0cce2dbc25e8aed0ad22aec61444bd8a5e14dc25e40a5815a0294489865907de09b424889eb0b32274c1f484fd127622ca248c18d1dc10c46228844f062109b620c8417082601ec03c80750ea21d5424889ea814b02b41368669014909b61f784ef0a26135c33e89d2814b08241f7845508a2330c07980ed01c60294421821704561d4c3208610839721bc4f5414983fe210a056ca0d137602b44e18479115227ac0a48aed0be21d943b388a682931e3424a855f0b9a359c25f81a10a7e004c17580ed01e205f40a481cb012209b45804a0d941a02b44e1847908fa0f2c33385c916de157c5764a0d93b62834551c6350bae1d4c16f4a0d831a02b44e18479141a198423e85c9016e157c5768c3d11721b844c489d30fb21d542134a0d815a270c23c8419082e104c03d807900ea28343a787510eaa27ac45285f10ce6298c5764a0d9376276c4e180ad031a11e420c8417082601ec03c8075141a22943b58aa30abe2bb42f884269547124c5ea447988f215a42e44a0d9386193447cc4fd031a114c228844f09963b841f9848711f227aa4e1c0ad031a114c228844f09de144c290851f13a623344dd83e90eaa19f44ed864d0d86134477083f701f227ac0258951182a244a361c64d127519f633e8755031a22cc21340ad88a6114422789e3015a274c5048a0d0eaa1b0c27785210a3e23344dd83e9127613441fb80f9009625445ca89128d87278c0568a0d13a6282422a844f0d86261c25387011ac21a3c15989331226083c4e185ff127619ac27e89ba8d871b0c526c8a913d51b0e4f180ad141a274c3aa8a0908a611442278a4d0d8626ec27e84cb07e6121c47cc3b311f11b0e32e86c2949b278c5068a0913c6115422787011ac21a3c1588933041e0a0c14582a70fb224d40e480a7016d28364ed818d13ce278c34b8d6d1413201432389da900b18ec31886c30ca626ea361c51f0d860f2c4028b8f081a101c104821301da3c2a4aec697141902b60c680ad0e9e14e63b384279dc227aa056c9e30a26124c20c8417082601ec03c807514fe077405683eb0a721e9c21383cb0ad2157c2608aed01e6038c2f1884305d607fc5c686850c0514e60c689e709a711542278010815b278c0ee8539130e144c24983e7137622a44f588f90766134c05688cc91f3130425e80f301c615a42af884315da0bac62d40ad838e03b42e680b7026215a405648a9831a21be4f3845308aa1dd445445bb87ce318229cc51310dd077631d865307ce26ea0d0c5cd016217220c6c1a1031a278c6a9853903ba1e1479445ad8ece16642f84539834206346a989e319e224ca269c451089e14441f941dd834215bc6bf418d831a068426986f903ba27ac3c187670fc216643eb87d3055a307c3d641dd831a18ec0ee89870342134c5f689cf092615ac2898d671ac20acc570891283bb06843f781dd0a7225744f1453983421fbc29c87851ab115de2b787b28a7306843f78f291b0d07760d087ef09a627ac56b8a9d0b32361c3408aac834314e446681a115c2106420b841300f601e403a844f03ba15dc4218a9919c6273c44c83348aef068420c8417082601ec03c8075040e0c0c07980ef139e0cd42a88b208a7306845708acd08ae210a0d0c4d30832105c209807b00f201d4229844f11f214e4282850f139e23342bb80ed066a2a8c0d085410b5914e648988f9031a1d4c2dd85390832105c209807b00f201d42298455089e0b7c3de85a90bae27ac2a0830d0f4e30dc4f148f9930e23e44f187ed031a07743a98b61129a1eba47cc987122616ec29c818d08a611542278d3d0e0227ac3478a9c8b77190c0c645398e5a1c9c16f818c89a7063420c8417082601ec03c80750a72273c26986310c86190431d8635122626ec4f187a707961ab452644d389a6274c27d893b031914e64e984d309f606343af845308a2) (ReplayFast.packedGroup 6 0x14640558753031a02b429c84e2815b34344a885191402139402a818d014a273c3a384870932039c05b85cd08fa11cc2a089e30afe02b428588cd01ca0bfa056c0ab0c7602944e78419082e104c03d807900ea02b43d38325095635b448983b30d1e3c02055c0d313b602ac25e40e79b9e0bfa055c0d300aa02944e78419082e104c03d807900ea02ac27784f50a0a142445289bb07ce198423e80f9081e3a2422084430b92174c38d87250b362142055c0d313b602944e78451089e02ac4ba89ba815702ac05289cf031a09dc4f340ab81ce02ac0f381dd1375079e06989db014a284c4e740ab83ce039c06989db00aa02944e787290ea202ac4f589bb0ce619341dc83430be9079e06989db014a273c228844f0c62198464b89ba81cf114422783b301ce079c31886610785079e0698055014a0c341ea8e89066a079c39183370a4a23341958987059a24ca19bc0a5139e114c228840f07ce27c20f3c18d13ce19cc34081e6866b01540c689e70e362c2437081e793d62bb43ba81e70b2612643b583e70a32138a186c0d313b6015405289cf031a279c22084430e361c9433986e913d61dd40f38a35137614642e98b7d0b9109de4ac847c8157198402a8419082e104c03d807900ea1d443aa875713d622944a8867307ce22e4531833f15da25bc23a80ab066d03e633080a5139e106420b841300f601e403a84f50a0a03e445241dd81ce11f433080a5139e114c77b81cb87ce146420340f987ce146423e840681a7178407c89bb01a6244c0e589510dee0b9c0ee89e305ba09dc0a4830d16de17f43578aed093a1d343c68a4c861b03e44dd80d31226196405289cf0a1211442278efc84ef02943008cd1005e2eaa0eec659014a273c2848451089e0fcc6b683b312661a3c42241cb81f226ec06989130cb202944e785090bc21144227875703960c440ee89eb119a1d9478683f30a3616641d98c53029218042f882dd13c50526109814881a703e44dd80a5139e14242f080550cbe082466885ff0c0200bc5a48951039606dc4f589e30ce622cc5f580d281f303e45fe891283971d5c24840f9831a072c20c807500f601e4209841701f2233413b88a507ce1dac11f80a5139e0cac4c3850b0cba06344f38455089e2b7c37689e30caa256438085190b321a3c2718f2109320f1c5764277814a26e207cc0a5139e114c22880f917ae274a136c20919f503e605289cf0cba0f9c3b685e113d20aac07c81650a3a166c0488de908fe103a0eec0a5139e05960c689e70a9e2c8207cc51d07ce06344f380a5139e114c2278a93020a02446f4840f08fe153c28285a880ab106420b841300f601e403a80f900aa1e9a07cc0a5139e09dc28283350fca12f202ac0a5139e09dc28283350fca278c13689870a1226ec49980550cd61974186891280ab02944e782770a0a0cd43f289e3083201d403d80790826105c27a88a50a1226ec28588cd09de1154227820f01f20f3c02a8605081a1a3c0ee870081f3106403a807b00f2104c20b80a5139e09dc27a88a5066a1d9c277850b119a14142cc8c5301f2210c7688164866b09b44c380a515e227aa136c0a5139e09dc2828509137609b40c6833484ef06341fe80e704ee0cd63f4842684ef0ff44c3818d078a26ec073833513c61fd41ff8951083201d403d80790826105c05289cf1b1a22942cc832b119a149405687a708aa114413b863b064a18444898217155d09de3b383e704ee19742f086ed09c615ec4ce85ff0c021264221801687ff02944e7832b119a114c77b8769083201d403d8413082e01e405687a708aa114408384590c76389c6e443fd878a26ec0c689e7014a273c4ac826d8ea6106403a807b00f2104c20b8755114a0f9c3ab89510ea227ac28c826d0fd2321420f43c58832105c209807b00f201d407383c50e9e1d443a987550eae09b44f588a512a21fa417389870656233428d810718a629bc5bb80e910850f1607380a5139e106420b841300f601e403a8a350f4e0cd44f188a7036d0cd60c687e5084d06de32985f081cf06344f380a512b2273a052c0a5031a279c20c8417082601ec03c807501ce1d3c39387510ea61d543ab89eb114a25442498c3f066a15540db89bb0a2a0f9c4558c61154e3efc3d08987068e01fc4b641b7831a279c2aa89f481cf0294228844f036e276c07389bb0a1a193477e83c481cf0ff40db89db014a0ffc4e984fb01ce0f3426985e91086129c46686f50a02261a253c0a50a46253453e43ff894e0ff40db89db015a278c269851507fe304a1fec1b713b60ff425ec0ad13c50ff620c807500f601e42098417014a0ff427d88a50926129c28689bb0a1e233427781b713b603b425f84d307ff1dac1f388b9188a33221fec4a7036e276c05283fd0c9a26ec1e680f91b3a02940c689e70aaa2f6447843fd894e0ecc0db89db031a279c052845308aa114422784d31db20fcc2d489eb137615042aa86730cc22bdc47889e907fa03c44e984bf090e2352073c3ff09ae233407384bc89af029428783c489a718d416f40e7814a06344f385410aaa039c47844bd9b3a02920dbc1b7094f0f141ffc0a50832105c209807b00f201d427784fb0a1e22947c088cc878b06344f380a508a6114422785a90a82155447880f10986121c24984cb13a506de0528451089e0ecc1e583d31376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184410682751146181406288f506920872308c78f05d20cf429d833b04d61bfc0c48265012201ac43486110296228c0378b9d0c0a110463e46118f1e0ba419e80bf0605087636689f30f1e07b410089171ec218444aa8b8918d608744eb461185d20c62302c06f1f1e111c451820d051517f617489d1160231741328d1f13da024446888f5039229dc71445f193f21eb47aa86ab0dfd16ee6f28b17017e2a9a2cbc32b1cd915fe468857b864e25522bbc6f70e3114e62f082090cbe2abc5ba8cd08a2311f42074501890602da26bc7390e7e2fdc1cb89831135134e0e484d311ea1fc42e7856113f2150434782cd190627ec62e8971068e1e8a269c1c10ac6173a25ec9350fe20b3425e839a89871adc35286fe897b0b343f881b501221bac3fd85950b7a315c39086b70dfd0a961528090894f1f9438684830fb224d44a9898b093b291c4b844958cda263a248c7670b321f5a0f5c9e10e4505b6615839703920d920a0c6f703d501be7b382e9173a05040378a0b114504fe4c58349068a23d44b88f6705d22e740a0813f00de228c38b817d18da3a1c73e413f9ece05a40b7813f1f4905063c9814102d911d608381c7025e31c4128c05b13460942239c0ed022e04c47c58bf283af14ec2d141cb88fa198428c83e703ae072c2e9840f18863a220ebc7f1039206d40eb44599b2236a222ac4950abe28ca229c18d18f50f0617386f70e9906663b28198867f1dac24985ba84470f04424833e807f1e0c01f41958ad2157c68d418d832a0634111820f1255065611183290412365202ac0550329114602a8d4480070154001444f80aa38ea221c05514950d6602a8358886f0154705435f80aa0d7a214c05518e5109e02a872a883f015441b441980aa340a20bc0551039104e02a8d00880f01546b943ff80aa2a821fec0551ab90fee02a8d4a87ab01543ff43d180aa20221e7c05510350f1e02a8858878b015440c43c380aa205203ec05500f90cfe02a8854861b015440342e583b208ea10acb9504622f041f441eb84622a420f3c9a3063106360f382230f0e1e1410482e5042a0c34284833f1a8607ac56688bd031a248416e84691132338c47042dd8fde15da0c6c223041207ac56688bd05ba06341a1c327120d0cfe111820f03fe084c4358acd066f0cb445f43359aaa122421b8c78862307244d141b78fda1e140b28e83036d0c361728223041229443c48773061a2424488865d0cce0634490891b120d0c36111820f03fe084c1868acd10d50c360ff821304120cb446488cb0cba0c944608881168d08561118215041e24da172c223041e07fc10481e7042a1e1c3c287450e8217f41d98d4d002a2b3422087b30fde0bf467180cb126e2b04470832d117501261ab8d3508d20fcc1fc804919a50b7e3f787b284ef022c66742238e8a0bea10ac74505f61e143c383d10e86088c10a8575098607fc071842084471e1c3c28743005a00342ba84c2842b1e1c3c2820f1069082e6748015002e003405c41e78f0e1e1435c86bb106907763478e2a836f2d1c44086c8831b2d1c44081ea82cb08544ec414988fe1022073c5370851034e1938948815b0394055807b01be03bc63288ec8157039403d832b01de037c63288c880f722fc195892a80f30bac5e6404f80f601e41b6804e80f7013c1b683671e6a23941a38946809f013c03d84890a0a35d2052c209157d013e02784a112ae3cd403d89610fc61e0c5a0407b9e6a23944ef89470f1e01fc3cc86f3124e34bc5648869017e0084487407980ea032c79f404f85ce2d1472a804f05a20b144098938809f0b9c5e6804e80eb14142a78cb2809f015403c80750ed21e5410b822905ce39543a98505072e1f8c03d854f1b32029450a8a030bae32746998eeb0c1e00647b6804f0cb60fbc1f0884b0c7a010473884b30872206a052c505014a27fc6288f3d1d4502962a785051dd6029443a82070c7a39c434783031d8a24f2052c505166618f4628407b80aa01e403a87690f2a085c11482e71caa1d4c28289b5140a288450b8d331dd63a542eb8b33125e1b3c307863d009e34e432d83ef07c2212c111881a80f30b4c737407585ce395431886410c7618d403a89c113fe280c10487e705a632e4645813280eb1da43ca822905ce39546998eeb05a201d465c80a91f12097c103887480eb2854105801880ab02944e7816501561d4c05289cf08a6114402a8b6513a501560558753031a0b94055805513760fac056898700ea244c18881e7119a254428d8c8480eb106403a807b0826105c03c80a5139e02ac3a985090c6e1e9c320845508a208240db89e31c4e3dda056c0ab083201d403d8413082e01e405289cf00aa26ec28486370f4e0fac19588cd0a3632145008951064a2f34489405581561d4c20c8417082601ec03c807508aa1144069895101ce1e9c0ee8149130e09dc4f580ab014a0cac466891300be034c056851900aa0634104866b155e097c14e823d17a60bac2f28d470c020f1c1fd857f0b9109de0528af08293034c4a8851901561d4c02a818d01f2079c4898149126a109a0f3c0ab0ea6115422881dd8c8639120a4c055151e24ca07cc47f039202da069c5191596034c68640e7954602aa069c93303f6083442140ad8a3202b40558753031a3b844f5876709c6126c6be81491226276c32782de815b) (ReplayFast.packedGroup 6 0x231238bc05f0a4604c226bc717064e2a6400988d109ae24da38bc325064e36c437d86ff11a225e448b46ff81da03cc4648ae111791bee79c8b5512111b7e04e85a88c5b161c04f445d81c603cc210441d91c6319436f412d8f021d440968cfd11ee1f042c287bf0d9a34d443d88eb194608c41ab86d1160e334c20e862d1c1223ba096c5050a1e143427d88f5117623bc09688f6823f23847618903043a1d4428286fb072a0e5c3f688ff023e1dbc37b88f71d3e161c10b845d1af1047e47086fb10ae1bfc74f8217062e0c54179817f10fa238c1018e93023e073237fc8e10df60e2c43d86c104622e9c473874916ce34d41ab866511de11a41dc83f90ee2025c20f46fb858a238a10ec7ef000e08740da8b43072d1bd616986f50fe20e5a37ac7f104391bb619688e08dd30c9c47246e187a2218a36fca9910fa08344a546c39e6a2392360c231190119c61768d6e814f029c050840a896303541df84b102cd189e64e8bad0f3a1cb42fa8167077a110a253c2cb00ce0a2a1c1cacd14ea319443942978e960bb45b8418587aa296209fc66b15f9030e3608297133219e40618a25094e04fc39c8a79168e2cac05e8eba827f19e417383611c0e2e1c6758acf045a2132061c903133219e41738e0711be1b0c0478d0d15c227ec3648b471456030c05e8831030a348c503876f0e9a0e0c33887b1084a04fa0c2c08f1e5a2ad410e8184894f2664481897f1cf2304433c862714461fc425389448d9f1dbc4d18c4b15d5189e3bd89450cf20b9c68586268d8f1d2468783008d872a645708ebb129621ca360ce07181919e670388df064e258a168cb4305a204f436344f38fe2362a14bcce315c23aec603830282f30f7c2eb83b909e630b459c860b17761f141f98179052e19e437d86de882319b423e84108d5f123422144b3986a041c3f988ce894b12ac25980cb182e129233ec5090c9a0ee42fa8f470bf620cc39885db0036033c255880b0a9615641e342c18412002c0298b2f0496096c160823c826b036c07f8ad281b303fc06c8b5d026a0242057c1bf012100962f0865f04121804012802f165e14e40988e59053a02ba325c9d91d4a26dc44d463d8b2a06620c0c18103990b5616a87768c6f15842948c448c2316042cc850d152918162b787aa8bfb13f42c38bae8b7715f40e3406f80de24da2bcc371126a2d0c17bc1c9073d08764d181c9000d06261cb8399036a2d0a0c2cd0d072e0e640e081b50d922d0c52a413f885e15f2037c8a1134201bc4b8813f0d1e06144fc87b30f5a1e143c38541031a2b5c37f89f30ea215e42b788f5043a27dc348818911a229dc0cd8d3506ae3d4467085b0843b06144fc813f0d1e1eb456b87b30f0a1e1c37f806f14c20b3410e4185827e01bc4b8818505ce16ec17b88f51a16275463582cd072e268c60881c88b7716ec4c545f7840208c433182c904ad16ee5e18f2d030915ee1648b34830b2554190898b027e1a3c1928184897b16642714185922e080454782c5087a0e7a09fc06f12e206144fc877b027e12f221ec28b0506028c152413f830a27e403789710ef604fc3cf834711ea10f448b8201151e0b146fb8283054a0e7a21ec06f12e206144fc877b0f3e0d1c47a82f70879151e5248970889310941cb83691a62268a152c181054910f61928954830b04fc3d6818d0f0a1e1c4f986ff087a06143188f610c8e2c4c4fb4185827e1eb456b87b30f0a1e1c37f856f0af223d4224818d13e615040378971114226840c488d1030a27dc53082c9059a3e620c4c57b031225520c2c7510a1e066c69a83570b62151c67084131a760ac4633413f827e27e435f86ab0dfe1e1c3d785310d7627cc35a89f70b7625540c2818992f206222ddc64714e617dc5b185d5078115ee1738f9c827f04fc107806f12e21dec3cf83471b3623d226bca75093b2b34451413f893a262c09f84d711a221e468f836f05760e5a26bc06f12e21dec26b88f5068e1e7a26bc49d13160bdc2bd44d387ce19d209fc9f3027e27dc24e898b00de25c4269834711ea0bdc4aa81851ec606e413e839e89a73adc4fd44c38ede3bca24ec06f09390af6211842f0d8104fe09f8955098601bc4b8877b057a27ec3c68b6b097b29144c542bd80de25c415e834716bd129e164820113b22a3c56e89a306d22c0a15ec8f505ee08762cb898a827f04fc0c4c325122d04fe0c489fb043a0b2403789710ef630443ce879f11ea1504594813e843b130c2ca84a70642262c26984bc8313062419388d11cda262c0e38d8a831301bc4b88c1111ea2f240c2c32711a1052e520839e80df01bc4c5818511a201bc4c5857b06c230ac1cb89b713a101be0c4806f0f1e08743eb8769029628b44c5414b80de1e3c10e87d709ae01bc174814b043b0d9c1bb8bc482971e3c3eb833b195e1f62062c2bd0e4101be037821d018a22445e2406f80de0ba403f814b0b760cf43c985fd0b46060c61545fd80de052c2dd833904ca30ac2f8c1b5039202420a5c9f9029614bc66a45bb80de01fc4fd836112aa1d741a68581183627ea135c7511d6908764c581898b2e27ea0a5c9f90f1217c2037c53b031201bc10e8c0a80df2e1405f806f02950876174820d03f6228c05f82fc818b1f443c782e9067a14ec19d826b0dfe0624132809100d616ec43485810f961f3c2f885fd1316)) (q (ReplayFast.packedGroup 6 0x1dbc09284ed031e047428b81d715f603ac451842b01b2168c43e896f01ca2d7206cc823023a147408380d901ba0b9c41840d983ae154406c882317da041c3b7812509da1844061412590461d2c24d876f020e2bec3a18f1119810476411876f020e2bec12d811d17723f9c1d7411d84b6208c08e82530ede041c537812515f63edc1d6425b904604740748a6e823b061c4118107061e286408e4253830e208c083812f1d16017c02c811d0a7a08b411882530121075e0c388230ede041c28d81d7023a14f411682310452233c048838904a7063c1f58c84845301640e2812e83af208c28d81870ede041c7458a19038a0c3c46741879c66208a06cc8230ede041c57d813505ce20c46e48b531f3e08b4537851d07d6032478888ec819329bc28d810709360364064846b030e14ec0eb814d94520532101cbed1205037606e893103eb036c69740dd81ba273455b80eb10ca0bc43508b91058e24c2075c0e91e1d037609a898503ea272406e87530f6a1b4c5f689bf15362704114886500a603ac6a0896b04a61fcc13887610e76080c12a825b0562196c38183d317c509c610b822d06a20a7a129c129026203dc277830b0a4108a609a89851a8225ac4de893083eb2adc0fa825305ce04d44c28115060603b40748e6d10ca030c1148769161d094e1738135130a045402c8253172227346438e6c83eb299c498814310ca08a40fa82568287014c62f40dd8c6218ec32086351392271406e8b251261037606e82051261037602c805304e221941798b91139a04d44c2837501fe0bcc02c80dd15720a6c18c8a8b0e76050c22c429b80b20a6c0c38257045a02421bacbed137d0a6e07f82f300a627841268edd030e1cf478980dd019109c6178822903f23244585829b13c20b24081831506ea36441384135826a0fd2208c4830cb50fd65998d0c87e300a457943e383860e521c8c5fd1271080e10189308713017c292812e86a3161c1d4430b8b0e1d6a183c2e7115d0b4628984930ece12f215fc1c5053f06cc0484267892e0eba103c32b094239b451541a7838a11fc05b419f8bd208ac31541938022019619388ba8023004419088e88023004404e87b5060a071c3f78acd07320e7c14f8145047e0194074887d18ca238a032cf3906060e240c580650a4a04aa0a2cacd11c22b8403cc87d1f621c7a008c09d12020c8419288e911c2071c0a28193019603a406d887d00f2149402f812f01ee39d404e875711f623d427a8c2d15aa0f741d9843b08221024318866511fe117c369801080f3032c47a88ef00f22fc447d41939a5e238a0a2c1c70a4203b45fc813117fe1c5c5ee805310f9027604e8587028a135a0bec9a503fe2322002c00511d105161838d7882370c94491407d857e347a02ac5870996098473583e2805703cc08d400f813a0d541a8834d0b0e13ec193832500aa064c00789091242242c3f68d93159a335c5188b8302fa2fda007c4fb0b0e02741a68351064e0c9402a819316da13ec2c3809d069a0d441aa800f064e0c943ab805503260d6c1ae82670b0e3d6426381a70f122b9c0a285a904c201f4436819f13ee00ac3d88dd90cee1b746e3872f086e11843b1419f84c2122425583f10ec5051657387890a82051447f855113ee00ac3d8414583720e545a182d1027a05140b4802702d5064e46288bd0326236a02ac4fb0eae081c193800f013a0d6c1ae835506a20d342c387b50df20154316826108de15042d78707033e1a3c1c883f50616361446143f5813a0d441aa84fb0b0e1d5c103835d06b6003c193805508de16bc0cf862d0e0e1a3c38287b9064a24244708789150a2d6c48b43918ff21eca185c68f1b0a239c275892883271fb4169839b032622fc1c885aa818303047f0430994f224244618ae106062b347094207864a0c9c007809d06aa0d343ab820684cf24244b2897b0fda3a6a103c3070c62161c27d8d79099a13441fa872f07ba371c36686290f120ba466b8a791e720cec229820103ee081c05f842d1bad098636f85aa80ab161c7ac84c7034e01541f18763091e37e40f1c6d11c5e338413385a90aa610a202ac5871eb2131c0d380550852385a063c5a90b5e067c2ae400f864e0c9400740878b0e1cc42f584ca801f003c27f84890f6a0c142638087013a0d541a8834d0b0e1d5c6bc8b7f06120c2c2f582610c6218d4063896512f619ec4bb40c785d2078c5e680c68bd71cb43048dc689ff02742c384fb0eb618ec18583a8801f02741aa87b5060a131c043834d001e17b41fa82e9018e114e45e8bdb122d031e3c482e919ae0cec2f5874d018e279437f8e8487eb25c446180ed15321bea007c3f5121225c4461800f12ed0fd622988bd07ea2472229c2e90f1229e479c8ae10412343c4f941e39216248448e80fb8fda114a04ec4d7064e0c943c9875709f60c9c24481e30b0e131c5ad81a71eb235e46d887c301f61dc436d8551095616a42d5809d086610da0f1c325064e33f43ba878103c6248c46e873312f9078e67e8781098e078c1f484d709120c84192832709f61ed4395877709fe1dc42a884ad132628f20f1c4d7064a0c9c0f1879399fa1dde45e8781121228c479c88e10ee7032c79241e3864e135c2c383050cca2dfc6d887c307ba1b343148771045e15440f18d768ee333d445d8a1d11851cae485871b96da) (ReplayFast.packedGroup 6 0xe4e468851311a50e462c28e008703150c2554375963e241a14cc2991d7d0d4645b87650ce61c7444d8380835f122c2a584aa815f06bc05743378d76008a0fcc1f907e90c2e46f809d11a50bc63c28efe85cb34e422142e181da08fc16dcf730605061e11f830305fa0bb41a7407d9b2e01f469640238046249c19388bf0046249c5668187058f0c941a7418786060bec07481868587066c4cd429d879a03cc260428d836a21441cb42778df22b1c336871c814b1b4c05242718fca16b2135c51f08a9096e076871684871c04148841e83bf32743ce869d078d07665468c02830f0bac79941619b6a0c02097c7650c490496249851701da12fa088c731091a30cc22740a58eae190c540408785c2210203dc7f1038e0e7a011c0231262343403d86590c9a049203dc12f010e008c4988d0d03da044403d8337120a1bd410e80a51282250c1dc8f56825f021c011893102220e740c3893881671da41b682e70f2a076c5a240879a1a01ec059894506da1da47c182e7010e2d12092c0a5120902ce09280b301ee3434088823f069e042c7de40b385ce01ec0598b2b12521e043da80230222128418c831b069a0dac67e8939024a04d4118852907d6096a092c023126234340888905058e0cda059c02312621bdc3b78390804701ec0b08d0d05ce008c4a28769168a3e0c043c243168d008e173807b025e22fc09a8905004624e40b080b307de0c2c6868111125a220c0ef8319010e3bec47140878aa2161c09a84890eaa0c5418c8125042e1bdc1468643010e0d4430684ab0b52098448f86d908662032097c111004624e4244816101663434097831503b2345c172412f9a1a04bc11f834f017a2d1a121c02d017a21aa011cd0d02c21dbc5368f8310d600b4011826b048622fa135c51d149d090e19681610ede29b411dc34f1a1905860598d0d00f60da41b58161048603e445f832d120a0d3c12581f704762f0207ccd1f01f1090e03d836d128a0d84494834d04850586059807b06da25141b08929069a0584121cd131271058603d839306da25141b089290f021d444d1836b06d20d346868111094203e40b08ca31282120413580a50412090c138805d0cda30742eb83db1be6102a135c12f117d058645f807b049604ba07ccde9186902ce68681ed00f602cc14e851905860d341b68361128a24a43c080f90fde1fc44a18941194609dc12588ab0a8224145088161127903e603d82c313460a7428c80f90b0201ec1b6894506c224a43c0826a847701ec1b6894506c224a43c089a306d20d34651823b05aa2502161c29d016622fc686876f14da0cb41a7429d927202cc45f8d0d03da044403d8b47019600b459d854104ee069c4a0829d07321fbc4a18d631b8236ec49e8ea3153d0a76088893901962cec2a08d0d005a22fc250807b039207040da88e301ea34745458d6314aa250c0c687ef0f5d09de08884a100f60d341b6836906c225142f8892900021e04482824b0dea20820d3c7f107320b0c1cb412f865a2412059c30b1a1a044403d892d110604d42928475038e24e43aa80b30fde1fc43f489431282251406b839504ee04bc16d829d062a03fc0d38131004621ac17882fc834f044406587a501ca238a097c4890a4a020c02d812f124a04c206bc775069a268c3e087bf012616342c780d68167071c292847507320e7c1b6836b134602cc0d385a50ba50c2e088807b09de142c282837483b7076c1cb42c3836a226a0efc11101ee041c7de411180f6077c16187950ede0c54088893705ce2a645ed8fa107290b0e49b8b471a1a076418541119a1a077c173807b0222250444d82c307a624140928103066d04461e986f904ee127c6868a55168e077c49b80ed06163e0c0ec876f02220c5224fc9371532284468643d387a624da121c6311346092c78386350149077e03d836d128a0d8449487810ea20d3449b8c3f05ce1efc3e086cd0b022f6c5a383d31a1a2a641858a111662077c0ec849f1286267c25e894119461bdc54f824309a618ba25ec9a306d61be444d87ed19de27640588720893f01ec49b8c3f11c60db44a283611252343454c8a11127a1e041b4834718222e042f889410fe22762125c2310cca092a247c7f109290a7e5a1829e88c31f9c3c58e5e88b3085c65a823088a7124c24b873d05ce35f417f80ed17be343a214c2310aed10463df87c30e5a13220cfc665033d0fd62f2813e87a72b841858b4680f724ac03d83f4858f0b9c0c389390a7a076456682c7168d061e17382fb159a2d1c0c383d287eb0ca448243d381962fc449e439d85ce052429e80e901b63f2c435407b80f60b9c11f81d4824316143bf81211e8209840b9842886eb13d428488bf127211d4498430f8126268a185ca9901e621aa0c0cc6f03010b96471868d168d0b1e074886a853f1fa414dc5f1073909c64d183930902332a12dc4e909ca14dc2d1425385de2a0c782403180623b4a125c36b13462d0c2c140d98cda03620ebc02f0261039e17383c101ce135424f41878496083c7e0414985ce146c537412f812237a40e28149025e0f7437e4125862a0c6417286f6823b08c437b80c9098e2e444b78749062a214c17a40eb88fe104206cc05f0a4a1442064c823020e1dbc08e851d01920fac1188dc88193208c06c818705e62f0411680db019103660c38823020e))) (q (q (ReplayFast.packedGroup 6 0x22ea009c75111be004c1b685531f31039e521802280270b9c3a888df0ea61d3c5d388bd00261f743ec878301ce1fa46b540e78ea61be43aa88d30ea2237c3a785d1184a008c53680e680270b9c3a98ba7117a002446586cd0026195c46280230eaa234c3a78a6d0ea61d4446f8c2501cf23241068d0c80271d4446f87530de20b9c005875511a61c9c3a780130c46362418f88c509be204c26c810b0fae039c2bb410b8f8e1d32073c7d703421e3c2a08c011185004e3a888df0ea61bc436682e7174e22f43aa88d302821c9c16888d100260ca446285f11b1d02ae43c802280271f843f488dd118a0acc7e187031176008c34b80ab1796235a005c00911961d54469875111be05043a987290e9e1d043a385e111ae002c073801302161f74248861d0fc2138c46e8393077238da085c75111be1d3c3a9875511a6002c0738d89118a0b9c08588310511042e3a888df06ee230c3a787530eaa234c00580e71b12231400985e111ae1d04085861d0fa61f842c688dc82171d4c2f4875511a6042c464875111be25bc3a7800b01ce362446280130bc21d040048727029a18541448edb1d0105364b783771b12231446b86f90c521f4c33a87e11d2623742018b8081cf1d1c3a086210c3e3b3a009c75511a61d4c3a888df0e82002c58c80511026362400980090e9e3e642f488c90e8e1d041738edb1e1e3a0468786170a52138a005c7530bc2002437c82e70eaa234c3a888df0e9e002c009805109c20c5c3e886291f6a19d2028c2e70e9e0c6a009c7551782234a005c7530ea2237c3aa88d30b3e16842cc874700120b9c3a786210016135c08584e90a5230fc071814d1571002e1738d19004500263aa88d30ea2237c3a9874f07ce004c2c1823700121d043a385e70c3e186400585a10b3e0244006805107920f62005ca7b06261f72004c7530eaa234c004833f0e9e1d4446f80130b06102400588d103ae1c9c20588d71d3a23745a58f98801708dc1f3851915260c4c40987dd00a211fc30d840e801310243a980130b0608dc004874f0ea2237c3aa88d305ce1c9c2cc85a101221b1446880e70016237474e88d70817084c32e8b988017004c0058009081600bc6a683028817004c02885830e9e1d4c3a888df0eaa234c0eb83e7081a186c57c8f9888131d4c0098583046e1d4446f875511a60f9c39387430f061e2c3c688dd001a0f2420589e90cba235c2c485990b421f24048805108ee102428a8e9d00dd16263a787530eaa234c1f38727067e138c4688e9d0a31102e3c5878d001a0f243a1823707ce186c3e68a7b102601441ecc4770815004e3a9875511a60f9c3a888df0e9e004c46b876d0bc2197411a89e9119211ac3e6867080271d5446983d90a32145446884ef0e9e1d4c3a888df07ce0b9c39380130e82179c26b8583021611ac30f8a530b023a7446e8af90b122312009c75511a60f6428c851511a21d3c3a888df0e4e004c46480611d3a2372030c7830ce1004e3aa88d30e9e1d4c3a888df03ae22f41f382e70282004c6128235118a18bc15986cd00c10f663a787530ea2237c3aa88d303ae22f41f382e7028222ac46484d7184a0f6411a862f118a197436682b311ae01860118703119207ec26b868f0d2e23743c18b1d0f621b14030458d868a2fa22c4ca9700463c7445d45838e9e1d4c3a888df0eaa234c0eb88bd1b1235aa2bbc78311b90976106802283af0f9c1738231033e19940eb825d17823a047ca88c882831d5446987530282236c32389ad0ca6309c46b41418eaa234c3a888df0ea619cc2bb83e71196193432c88d7028222f22bbc75111be1d4c4598c1511ae193c45e455d877a30bc32845539e5a008a29dc6bf004514de52188bc8a5b319401140438086008a295c52d0045145e53c88c285231c1c14887008a231ac401144ff8ea62ef2264ccf1004510de35a8022818b031401144178aea297a102c66b040a3a421d4c7650f0626a210dc63f0da611a423784650722105c1d487c30f7a086c396872f0efa10dc30583cf0992376a20bc63f0da611a423784650b0e162c20b85dd19ba339436a44738a36071c2498472841f083c01144f79cee008a278c52f016d07f60fe802289db005c0068015075913ae19588d689af17a41d844d58656234a269c18d158913462788cbe899b13342b78f16899b26c42b9831c89972c9c5d342cf82821bdc1188b27059d13262c48ab0897b11bc04f8f1e893f0104370852a82db05b401144899e8209841e144818bbe086473343d7831a0f5a21ac9d50045085610a823108690a7e2ce829e88ab1e3c1b387d488770b3401141d383a607ca0ebc96f062d02c6207843b081a02c40eb444f84c23d0440643358b1e13dc19a8e35078510163ce87790c4d03362a780cd1476189a08fc3c703a2202a01ec40500c5004647d811f120208fc0088f5b11c90046032823f002223d45ed8a9901da0bac7d8830280231dec34b832f1932061c06580db01d221f40fb8011007a23ba008c1c7060a017c1c4844f0102041448a88f70fd2004433c444f96860e7c12a83950fd22b4208fc23f11f6047c1fac8e5028b0c9c0a288ba87b71fbc162c39f043b0b14011412d94d6200a08fc647047e2b846868fb11d86087454c890311ea047c323834d1346024c09643d3908e11421e6c361098a1b021cec51314fd) (ReplayFast.packedGroup 6 0x17844d48da305d623241098ac300ff0c9445e4067809a230c2b388bb0aca2344298852f085e002443b88c70f5a02fc34788d7018e058c46f819919121f4c51788db1f9a24d432382cb0cfa232c03f82ed05d62324139820d00ce0a0203fc74d110a175430a861d04e617d47ae83b3014d013629a85310aca10bc003800905d2318c22d807f06820d8c0f488df04de013405f838f012e235a026c2e90fda236c685804d11ad043e0038009007e1ebc46f87ed01f6236c02688c28217235c003810b02ee1fb43f1810e82ef0ba400380091eaa1eb45fd8f8508aa1a8c087c8df012f236c026c0970099042e46b88c301f600247aa812f1f0903ee3f1816311bd031e46b80090f5a1ebc0858565000e230400586f9144e237c185809707d618da05fc00711821d5c0058a7700121eb43478f550f5e21dc46386ad05e2134c46d8f850a6a02fc46f80c70da618ec5bc8b571186086c1748b4d0611031e0058007118202fc18580090f5e3d541788f850a6214bc3d686ad11b61a3c2f089a91b460bac464840b119614a4329846909ce3c0c08740bf80121ebc7aa82f11f0a14c4297800b0f5a1ab446d868f144e1f4c1d485e10d9a0bb417588c908163a9c46540098e72002204fc7e90311025e1f78647001621dc0ab8751118a027c36985d7012e0c14003876f11a628dc2c383130eb610440bb84bd05320d7a04fc157118a1ed4005809b1182323c18588bd0ed6067c004816311860ba41848d5f1baa3ce476d85e7017e2d3204dc6f7000d025e4608ae50c8e002c460800f0716231c04ac5d70da61d74711822107220f84427884710761144380870308de0ada026c647001623043ae838b118e232c234850d009a2b9436985d71c560e4438282210d1e1a4434c83cf10720adc04d85b10a823612026c8c111960c9400588c10a1a11a4323800f07161e5c43b88c7018e0d741ad804d082a106c2c282b30b52027c2a087070d1e3612026c469012e1b443dd804d012a078a063c00b11821d7428684690c8e003c3cb88c71cc603ec396877d012e1edc02683f30bea0f4c1f2404d876e0ee41dd83cf07a2212c407886107ca031c02683f6812f1c043828451108e20441f283f307ee0eec04b804c81f723043ae800b1cc614342348647001e231c3e087bf0b161b5c07d83f307f20f9466983d3013103ee45e83b901f623420b1c163000e230419280fb1179058e011800711820d543c0800b0f6a0c2c007875d10ee231c4688a770232236c3238ca3127e0d5c69a87bf1cc6160436686d119c206040d081630e920c9429b41a191a2232c29483b919fe138a0c0c75d06aa1e0432387bf0d9a328c3da830b0e8e121c0b188cb07722fbc02480cb1a5e22f20b1c32513d2199445e411980121fb4729832f0f6a001c3f688c100160c9445e82d3073e06041cb40fb95c22a646508edb060500260118009117a1d1452140c18d7e1fb41668a611c79002664780078aa629cc003802305ce342a003c023000e2d3c46283610f1221a46868b47098a357c10680c109ad001e18d88d1000e236c004800b14ee26b446b8d3b169e231443b88c711860b9c6868b47019600b47618d3919da237c01183571a6a31941ff88c9012602f40f3400786362d3c07d88d7000e29cc46287ed036e2d1c32589d90342058c08c82cd0d6a112441387ac836f1fb45b1868f0f6606dc3d6400781f6235c5a788c50fda0c6c468800b00120f341698ae9118622ec2a880071d860e5c46f834d13461e0416a80a90f82232c29483870b02161c5d183eb11a607b461c84e481f72d3c07d88c48637008c5a38c6519410c4e2c387811a790b563f682d5166d0b465478022856711a41e28cdd07fe20a470b8e61035106262bc8188836b008c4ea81b503922744144c9a3072d002e00587e10fde237c138c1571189092e6bc84591a4908d612584ca8017002c3d9800b10be1eba005c56f0016209c09741d78d56008a0d0cd490f5d05362f8839e825f3aa4011410b886e236a005c5610015018671e802280a31adc011400b8ade3e12004c74f0ea21d4c3aa88df11a60b9c00488db0ce6002c46e87df14c60184465805111a2124c6118f850d66105a030c6730fbe298c3c1866111720d443598f8480a31d4446f87830fbe1d4c3aa88d300c23acc25083ef07ae3c9c46b400b8ea2237c00488db05ce1d3c00588c506da1e543f3801383b60c62005c00b11a21d4c3aa88d30012236c3a888df0ce6014400988cb025e09c43f2810b14c625bc7c2814188f6008a097c7970a9e324c7938d2911ad042e3f285990fb101463a9875111be1d54469800911b61d040308adb118a1c9c00588d10a9e149c3d0400b8012236c3aa88d30ea2237c3a9800b0e820144030c7e50b320662028c7530012236c3a888df187e002c45d874115b62c8c46240138cc227a2005c75111be30fc45d875511a6124c58a88c3068e1d3c17387531846351c7c2800911b61284393800b181e1f941c9847880171d4446f875511a61c9c607859880131d54469875111be002446580130b02166428684690016237402888d1187e22ec2aa85a880a311a446c400b8ea2237c3aa88d3002616642c0800b00120b9c3a9874f0f06018436283c111a2137426d883100a208d4464810b1d862312085c8bd1196143437c86570d9a04bc54b8675134a)) (q (ReplayFast.packedGroup 6 0xc0c2406591f618d43a985d70f020c9447288eb10f634d403286d9012a29ac6a7821903de122c6798bb519da183c2518ce5079e122204ac8fb0f020c9447286350ea6175c52d80650db61b6469a8167001e23fc3f688eb10f6202c401880108320c3424485870b0a23dc221876f08ce16c40d18369023101962eb86350ea618343df8dc7042e0d3447b876f0f29003e47d85d70c6a1d4c475887b00ca1f8c3f789030a0a1b4c1c8800f11ce00443c088e114b6086c2408167100611445ab400f801e0c9419688e500fb0e0c45d400f91f601943f189030c6a1fbc2828e9f042e1be41c588eb11c20f34472800f012a0fbc1dc8d0508d2196c0f683f9043a0962032c44111c2004447088e7079a239403e806488831104224c32511c9110619688bb06d310d468f836905020e5a105c1210885081e14582ef16b106ae21b87ad0e8a11040378207041606ac462843d8a5a3e7c17e41ab8416110421b87ad0f0a1e1c39c84c90182001c0d585bb0595082e19684370f5a110403782070f0a1e1c56b8745099210f4485820b04420f0221ec0c10879110621b87ad0f0a1e1c56b87390e8a02fc2648de30aea082c7be8bdb02c60cb421ec0e71a8507f601d8cf7115901ce0fe80728187030c5e74423873e0ea41cb4421897218021b2c36503922fda0d8c1b11b2e0b5c1b2441b8c0e31fa028c0511a8506c61cc81b11b2d087e10f8219120d105e3228dfe882b21dc443888f026a21fa208c17512410f5e00b83d6881f18d432383b503d10e8624680cf095900fe01f8864858f0c944874075994e180a01fc03f168e243c1928790807f108421683ab08560eb41d783ef019603b407288a310fa141420788b10a3a2ee4487841110ea105c03a892f064a350c1a7834115ea2af417d8a010b022a5c0728421085603b42be83a111da025401f8dc480eb01d41638414882f193c31a8abd1a851056210842d08560d1c53c8cd888230eac1d8820f0c060cdc3cd892e881f03b445180e50ee621f2206c2e7143e03a4460440b92920cac46044098656141a201c20f02ee24721fbc43b072d0f76079825d1ce50f6612e81fb04cd0f5e00a800d0656232217cc2ed04ba0be44d743d381da32821e4c25d10f90f162758990825f1e1409740ad93be02b44744345868a3b220fac1fb1a99008e0fa80228133026401140c18182008a102c2050045050e0a180228783298401143bb8af6008a1dbc4a700450ed62fb8022875310f4011439394ea008a1c7cf6700450ae615c8022828f051c01140338066008a1c3ca3f00450e0e25d802286c73134011435d96d2008a1a8c6a900450d065888022867f118c011419d833a008a18fccb700450c6e76280228617326c01142f190d2008a166ce9300450b2e6c5802285932aa401142bb9a16008a15bc9dd00450ace58d8022853f331c011429993a2008a145c9ab00450a1e57f802285072b24011426384c6008a13dc27b004509d613a802285030aec011427f84fe008a13ec27d004509e613c802280db01b40114273850e008a035c06b004509be141802284cb0a2c01142618d4a008a044c089004507ee0fd80228423084401142218592008a109c2cb0045083600c88da840307fc79e8b3e83ff153c63b8b3e8033008c5668a7518ca00620f4c175124207a446d8e21064a257a0f4c175065a24820f3c377174d078e2848c30836f05dc53c41a19436008a0cfc23f1ebd06061048cc282eb060457a817483130ab437341818aa6257a0bec7e906da395414f868882ef0804011406980d2008a0bac32711b50416082838882ab099401141398502008a05dc3ab0981007624585850efe10543a887bd0dae05d40b984891a720e040bb82610b560c3440b8825003a055405d88031ab604e2096cbed091616143bf87510f7a1b5c0ba8e6302e634e41c0826106be0c3400e80bb025905de2868e6a82c31df46d5410f962e008a085cacd125d03ee1c18022818f29a401140ab838e1fa405540bf89a6008a053c1c7014b13cc011407380e6008a04ccacd14ea31941d58602812f227c011406785da038c026cbcb004500ae1758f4480130e3c01140078012002c00388c10056013408580970d723d542208a9d0fda237c46d830b013217543a485e1179a019a04cc6030ce207fc10988c8812f00ac0858007118200240058f850d4e178c54e830b0ce2025c249874d05d623241098aee812f001c460802b009a042c7c286a7153a00242f1800b061619c42be809705d623246b48e0c812f00ac026810b1f0a1a9c54e88df012e230c3c0800711820d5417887ed11b6002c651857d0012178c18586710e9a2f340be8161111a22746524097801200ac08585e30016001c46086a7153a0c2c33882e908b6121c6da81610926329406588d114ee2992026c02b00121ec408788d70d4e3f62015c00711820024005838b009a00fc3d7810f11be1fb446b88db0616126401588c305d2116c5e689a90baa019e05288bc8057002c00388c10616236c77788df085e1e041aa802b1946178432e83e7136500ae00388c109321ec43478423001621dc46388cb0ca611a42868b570bc226a46d182eb119200ac468852916e20f745bc83571a6a0fcc1fb86d1076a0264159404d800e23040048531009a230c03387ed0fc61ea407d88db11be235c3c083551946) (q (ReplayFast.packedGroup 6 0xa063c9cb1dda2812061c00304ce0382060c18d0a5502ce2b6800281570afc098812b00b20bd2050c2b71de9027e2a781ff095607c40884079874201e204cc1c10005002600481aa811f030c07d88de80f31a5c2ad8404809f0d1c582403d8fe217c4063402d8fe20d940d340258d1e09ba008c4690a1a0fe2001c003083a23d2007c0ed06563282001c0030022239c174800f11d22fb41948321120623840f388e4801f009445d801111ce00b40078901000600f447d8697040e239419288e100f2023c02781f7175201f4477408f8022239c01288bb0006081c47283250046238203cc01111ce009445d8003040e239419288e10456008c027c0030022239c01288bb040e23941928078804b0044473800306560cb419388e911c21b044724011801e240401680250132239402788bb08120cb4470808f0021013e0168025001e24043bd804f19310266012800f12021dec01683271d3a22ec01e88fa804b0094481809911ca0c8419388e9015622ea04cc025120600b437c82e7013222ec195832d11d205f44704099804a240c00789010ef600b400184a1015623a41a2832911c208c429c8b8111f5012610e8204804b00b45f688e90006128404c88e5064a0124193819316f2238445d88f70d9a004432f826d0a363014012887c8133000c173809f11c20cb445d809911ee052429e80db01d223f204fc00f005a2fb4474875112021dec00182cf00210266173800f005a2fb447487511202000c475887b038e22bc06b82130729020e34b8c188103032c254830303da3d5a03ec6470c923cf47a3402d805a23a45f6890300fa238401688e9065622ec00188ff0cc62e6c1108143010100b647f800300fa2384623802d11760e4c040c02310f900b6374807d11c223fc16980030cc608c459b88ef04ae1bd40f6800f1202153c5d1802c80fb23fc007890100060ca4196832511d222ec47282e7115e020c04082d7038632e4481877501320d3401e816511f61fc403e88ef19fa03e447b409980060b9c45782d707c501f6282800f1202193c032c3b9040101560e3828a80931d943b58903032623da007c00f013e2392007c00f00922384194832d00fa23a2024c00f05de000c1e681e7040623a2007c00f11d2012447f87ed00c204bc21d843707820ccc3d64049801e23a4473804900aa0ccc29d82dc80ab01243f787970f5e02643d640498006027c47286f70092238409a8011046a0852024c00300ca027c47286f70a0a240c3a8865506ae34d405088fb031a178429583370a82015457189a905e621f41088603112a0ecc4778c55009101562a080030bc214143a884870a62015425588f70766126c0398603042221f2050c7510a0a195469a835711ca000c475887b14e602841fd83c301260cb418388ba8143150c096409f864a0512032c00309421e0c3f18065153a1ebc7aa88ff013e15f42978b4b11ca0c9447084f70021027e3cb80998ac2075c266400f865223845f6890300060cac45d800f0eca08c408e8719010201641ae82cd10f901963ef81991cae1eb47aa852f1d1d000e00188e90642019204ac221092901964728553000623a44728bed12060cac45d82e704d20bec29683c8805b082447d400f86422392001c065005a000c480800f0eea00f447d86351932071c0528ba511fd019645d86e900ca239c1b0802d0006240400787751b3e094c47d82171932069c74f88fe80cb00b40018901001e1dd43a9887b1b3e23ec31a85d714b62eec2fa879f0f3a19441df84a30a921cdc1fe83311c5900b634780031202019447f869711f639d415d8dbf05da21f4016802f05f61d24301406580ca22ec3478095030e1bb204ac8bb012a05dc376409588761284132802701ea0bb417d40658d1e000c480800f0eea0e2c3a988eb10f6045401e88fb0c6a175c34a869d072610ec03280db10fa07440fd81a104de239c1318d1f014a153c282820114b60efc105406587260c0c0fd8acd10f900f673a8acd1c2221f2007c03d1176240c0078505000624042a78147041a18ec0278c991ce230643bd80cb11f6043c473404f8d1e1a5c47d82bb1b821d2404c403d9206003c2828003120223ac43d803d11ca013c173836d1b122d1447086431b3e076c47d87e700c900f619188e100062404481800f060a0454282854f043a05dc0c38add019636cc2568e7111ee121c347876704de099418d86f310fa095412b80bd02b2028401e84e880cb23fc34b80cc801f1fa400780b311c9003e192809f11c1000e00180bf001e239c25087ed0fc61fbc47f890306261e0447b8ca3069a0d54472876f1c6629b4364400f801e238419288e506c21312007c23f079a0fd2001c003001e23fc3f680088007003c47f87ed00062384169809500ca2a743d983970f0a106c1994095801e374a032c00311c2019400788ff05a61fb447d8d0d0f5e1bd45b5839703da15044d18ba305aa23ba032c3f50007000c27785050a1613d428488bb11ee23bc23a84488007003c47f8003120611242308b4b00c20304297831c800723ec473832511ca29cc3c0800f0bae18d43cb875311d621ec52d816700ca000c3fe880b10ce17e45b18095077a1a7a04ac00f11fe23ec2eb863511d617e41de83c70cee030418e856100c1000e2eb816714d6353c5d682e3043207bc2458bb50872) (ReplayFast.packedGroup 6 0x16d424185bf0552014c048823d0316079400b812b09ca157c0658b7304223344081820b06421b944ab8bf112b5022607b815f04c202ac02c8409088e1a3c2a0817d0e2619b4044825501b2040c06e852f0a6602dc0478127041103de0af82610156016420484470d1e15040be85b9019a071c07b82bf0e2a19b404480d9020631641bc85330552023c12a873f1c81057e02c840901f21fc416980a50be2171439183fd05520b420a6c099073d045e0768bf9022e38720a3c38d132d050e1b383650121040e0818210825319b423e87f11555048e193896081f3034c15088c481ef06cc2e281ea815709842048663088e02ac0ff83e301f203dc006801509ad02ae20484470442198c02c80ab04ae08bc11581230fe20532091c0d301b2165c4628f9f060503662af80d9032903de0ff83e301f20bd41ec40dd9a3603661908ce880b310240558059044204a202cc51108121d4c06e817d00b2048c0c280ab088e1a3c2a083c50c6a050c06c8533044203dc366870908b2095a0a1c17d030a1a3c342868101ef050c64180f68287320c0ff40dd80b2048c223852f01b904a6331823104ad048e37a840881bb098406cc3d719d102ae0bb840880b302ac02c8171081102ae02c80d9081204d42a08211019213d409a868f02fa040c1a280aa80b3036420480c9098e04d4223868f0a8205f42d985c10a42149410883e9171603740bb805902072fb40a140598d1e0b5c1a283330122278402c8f8904be1c240478bbb05e60b8c7be40f785ae023a06cc4090192131c09a810313c231041f680d901ba057c07b85c30b7e1704290821105ce04a4479809115160b5c11680ff02462fb45fa8254825304d41088c410d1e01647c484b50252097c38483791776051a094c1ed07e207dc682887481ef057c204810313c203dc15f8091090601643ed80b70e2209fc12f40f78812040c09480f713c2310406484c707da036406e83df09fa1d5409a81910abe30b41084191881208b40af810313c20644114870b0e220692114c0b70e261c340d2c25704f20aba0c8c409088e05f4066817118b1057e204810313c2310406484c707da036406e83df09fa1d542c085b3034a04a61148a8a8207102406481350a82022c0d98103062a2d441c480dd09fa09340598211025206442d980ab97a2032c055412982be04a41248302849b040c0d9844702fa09342d98521082e0642126c40902062d4418a81b30116111c0be80ab1cb6093c126841b032216dc20c441b8a6a03b462c4419811616d41bb87230d020dfa204c409014e011420484470d1e15040be89971216207c2888261132233a4327852f0a62157c1088c1909de13d427c898c882f14d462c4409881210161fa84051f3110261fa8f9903b22302202c32d03b2241a1fec66d030e290414143f987ea3cdc46043f5864a04721f1c2f50e820bcc17183d989da18921e6c1b9073d0f264ca817d132d0f1e4c8869700f90dee068855b1761000e034800285470a8c0b741bf86220dea05ac6cd06f101760df805d08fe01a405a43c186de023a1d9c0ef01be23b20c4c08f03120df20e6c2610189054e0a981cc82d7054c2be40f582a603d2038c15300e1000e0b58002837f06fc00143ad8ae6000a1d4c57100050e8e2b18002835b06b4001406980d2000a036c06d0005057e0af800281df03bc00141bd837a000a0dcc1b90005037e06f800281cb0394001413d827a000a1c8c7b50b4d0e063da87f686ff1ed4337408f8fa6023a1bec7d7011d0dee3ea808e86f31f6404743778b3a023a1b8c7e9011d0dbe377808e86db0de4047436986f6023a1b3c371011d0d961b7808e868b0df4047433386fe023a198c367011d0c8e1b6808e863b1bac047431b8dc6023a189c7d1011d0c461bb808e861b1f9c04743078fc6023a17ac765011d0bce3c6808e85c71e2c04742dd8ece023a16bc769011d0b563c7808e859f1e0c04742cd9aaa127a10dc731084d05e63ac821a81631d7c0bc405b80b602c2160c42507810a5e2ab855c85171d7c20b40118ca60042111c3a3044509b6245838084d719a416042698e7e0a5a133c49717b9079e0bb81e684c70b4c247425993120ea2129c2671a0d080e2b0820284a303cc78742358e86114a10cc76b0b2108560ba8c9e81a70cac069404586520112108ce4b131508363a28fd0841726344478991130a30ec27a817884131cfc17f40af815e000a103c595011d04363b7810d0b36139a102c7e1011d004e17380130f29080e3f78dee83ff1f9404741f58b32023a0f8c39300462b8443a407b85a601ea00ec5430039079e10e813883b714940ed416f82de000a0edc05b038a04c20e5c7f1039505a60b4800283b31fc44ec8311034d073e61f800280131fb400441c183ea0f6426041bb84ba061c010802703570a0c10e8b9f027106662c981d90a7d064e2b48b7a830b3ebc4cb417d8fd600220b3c2bf0a3634520a3c5971321051600b800d002a0f5c6a183ad01b1050e6418996800b0014485412d8bda295c524890905d23d7c5ed8907023b0c9c45e41199f8a0c041d981ed1fa903c607880028223124c28a81ce80e70f2c135807281af0b9c7f2876f01ad043e06580e5176e000a07dc6cb000501161c58f990d06011207cc63d011d03864d3856f0ac236046c187ac81af094425940cd8376))))) (q (q (q (ReplayFast.packedGroup 6 0x327406e8e3080170054005808f059e0dc41cc805306f216e43d7409181b6191c10a4015802a002c1b881ea802b002c0a183710392005203fc069000611140b74053851a0e6200ac053002a00f61968922802b014c005837101220054208843b007a01fc1bc831d053501fe056800a80a3146448c403d80160054208843b06e200f41cd820706ee0dc42f885bd063a03140e68050807b081c1bb837102860c4c2418141039a350a00ac00b01b6005434b864706e200f403f80951492242200ac0db00161a5c19889090ef61e7c1a38014815b0c8c1a1409586e205b201ec371007902461968052811f002c1b8836702860a6417b405f81a22a22029c05f00160dc40298013118101fe04c839a80a7014c005405f801601fc029c371038e09e201ec2b105321c0c1bb80b4802f0dc419882e9049217c401e839b04e6093200ac00b01320dc413c400d82a20af4132400b802a0cac00582a3001a014c7eb400d8016148415180ed17f2331425f8131001a0afc2e385b905c60dbc552808e80170a8c00a80170656002c11f80530726017650f81d480a70c8400a4017802a084419582a301b6005c0fa8053028a03e402e817503fe05dc173809500be04cc0488a5d090601ac2a0855b015e173a02ec053002a084419580db0546005c07c86f902ee0b9c04a805f0572024417a80af00d2061c132813901de037c15e868711923e141c783a902a2000a029c0db0546005400b84c70192051c00b821100a607fc058817480a7131c064851b03ea084402e8175044202dc05d80530d7a02b42ad81e30dc902b60fa851b02ea02ec02986bd019a02b42e6854103c502ee0e28500816f11f413f8494815b05d426380c9047e02dc372405d8162084200bc211065608fc00b81ff02ea02ec0a288c709aa1a5c27a82af148e297446180e106220bbc17982d5037e02b415c805c8177154c0a380b185e602aa00bc211065602ec0a2887709aa038416b875509ea005c0ba822102ee0b9c20783b50162297409d866d08fa3b7439186cd08b1005e3aa82d70656191c34b8a4711860b5418882ef002e0df436685810495038619582a0817708442a980bb028d02de0668525016d02ee05583490ab6078c0bb82f302ea0d044e084f5044d02b60aa80e9012102ae0bb818a812b0ccc646405f85ae017a029c1f505ba0b5405d828106f9005600a8997040a038200ac2a300a605dc05680f904a22eac11a809501c608340558513021a005447682b909ae03f40ac835c815b14840768cfb02e208245fc82ff198a12fc3a28113026200340fa81670b8e0f0204ac25117560b5c5ef80e311d9017e11681e480a70a8c06d80ad02ee017c4ca81ff020a03e416b82e704aa261423e80950276014c1bb8333063205fc2e7425584222314285837a820b017c4ca82a3158e036c10880ad02ee156c65480eb930a01ae28483b91f59017e06d82a3042202b42ad86f9078e191c0418985131a06cc46280c9020a017c28c81f502ee1e5c12f8255062a199407586f3038a1f6c2e5806b18b20af413741b38c8e1a5c2ad850b1831041615c81b302090c5602f817704be095433286f303ef0e4c13781f7027102b610882a302ee02b418142af877219346e18dad0aae006a056c3b3015a0e3c4b242a3855e0a8a0ebc1d71a8500362b4800c85eb0cac1798144855f0ca415742f38692156c73242af903e0aae7cc82a985ce10f2041c4f501050a9e1a3896485470114485428981f6207a0a2c00b11b902de0ff847d016e174c1bb82070752014c0a2831b018907ce538816e80370ee43268f490bf617d4419801b0bb60f5441681f2802f0b5400b4281855a0da40484127826a0d8414f81270be109fe02985c884f30e7c1cc8367053109ce1bb8298846308741e641f183ae06ea06dc23111ae036c13c823111ae07c41394279968e256a139c32512390986186825784ae050c1fb425783860b2a127c7750a8a16140d2424d85aa0de419d837d054e0bd2124c2e901d108f607880f701663f1428f82a2846308c41938d0d12b508c619684028457050c1ca4229868e303a105c435035a06f414c828883ef112c03841eb872e0e6414085f0839307246fa41e5868a0c5a0aac2d506d206fa074c2d506da055206dc0e901b62aca0dfc13d067900a6139826f005201c20d2c173089d064627d8dec830b1d24688818483170394181418585da339a0afc3e109fd004e16b8323002505560aa833a82af0c9c46e412785de08b4541837282072b846e640dd8866088a05cc0dd0b2e01145708a99001e0e1405c40dd81ba011207bc0f1016632c206ec59707163ebc0a380dd01ee03b45d580c90a42272c60485fd085103f60fb80fc81ef3ebc29180dd8716051c0b8804481b30cac0ab40bb83ea0b7404740ab83ea0b741ce401785ae06fa00ac2e7184100362af852101da003400b8015075e02ea02cc923064a2582029c44702fa102402c80530e121c2c340870f0e1a05dc12b825f0556022407c80d9057e02ac072812709e23162055c187081102262f880a480a7098402c817d00a61fc404481fe80a7057c053817d088e098402c805301120de429780dc8113111c347854101b2040a029c409044202ac02c805301120aa4296823c80a702ac0af840902fa111c130817719520fac07b80590d1e1504391825704be) (ReplayFast.packedGroup 6 0x39a02dc05b005100b601680f880b7002c3ba80db170205dc0c380f114f22b841a38df0805300a4022805b00521044053890a80b700a42088405117900a6014805b0682104202dc0290a421044110805b0cc605dc03c825e80b7016c014852107d6017413380ed00f2044a02ec0290a42271c092811700f228042dc84b680b7056c01440578d9a057a014c029033e03e2016c1771756038c128852d11d900a620887f10442002c01487750ea200b428f8129150e02da016c4110fe2061c0bb802d01460b2c0e4852d01e6038c22e8a41085a01c40d54029882205f400580b90792248c03d817d11ba1bd409140258206061a010c00b00361dd43a880db0a0a153c0148021121a21fc012804712220fd4483805719321a5434e81a50b0e24641f3823b1dd611ac1a68caa80af21fc486854f0a0a002c3ba875101b6175c31a8c990d2a1a7412781a50b0e162c672891909fe183c3b786db042e0ffc1878794804b008400d80db0726011c488802500b9011e2828064804b0084005809d12320c14014839310fe2434208843b00360fbc28e80250cc208641f3834f09ae016c0c5862b047207da012c3050a9e141400587750ea2036c2eb86351932080434a869d034a0efc672824f010e183c10f84428043006c2a780db00422ecc06581868043006c0148063082200840128553129d00963368177050e015c50f82fa8043008419388ca80431044193866d00160274182843b11a6061c0bb82870042393401280470ed608bc24d80bd00c1009600587750de6009464c40638052006c282841101b60d0403180658c9a0192031c43b0a9e002c3ba81770726008c0c5886519321e843478347034225aa014c01b0a9e002c20880db0b2e242c0bb806b02ee002c2cb8ac700c609c43cb8381111e260406d8985005225241da840f027602b4045868f04ee09bc345837e8053153c282800b0ea2036c6418029052e1a3c34a81a3049e0f3c13b84070d9a133a031c54f012a036a014c54f0a0a002c64185b10d1e117c1dd401b8822006c4fc82110fda01ba00dc4110016165c00d89230012242a00dc41101b62b1c01483ef021a050400488dd00363ba40c381770d1e0b64077826504de078403480630505043606d810f030d00a6563841100520504004810c8283154c07c402996da00a41a089ca805310dc014401b81b61934123801a82673c1c3674061826610040c1818f072900a603087ed15ce0b0411882d1058a070c1528028826b25247cb898c823f04d44e3847301da1d2c73440d3992a19f40f6818a819b071c12d40c9800e1dbc46040bb95c22a6443280f30709028e3f882d3029901e60768bf91989017e447898101963e7c69c811e808f22f462388c88017017c196800a802b099413780a3004e054c03880f5011610945c9400b80be011c05d800b01b601e406484110d2e005454c852d069e0c0c53c8a491be1005606484110366143c1c588a100290326186843b01520e5c1988c11121101e600580470176036c069809108221a5c7a6807901e20b6a03cc917030e037c0778fce80bf011c06d80bb0016050c2aa80c90c9e017c4638877009e230c16a833105d20bc40a088db0d2e01e470f88d103da0f4c180405f8c9e15541c9826103d21a5c7a6805f11262f6c4b882d506620bc424e40c98176002c0a1855501b6011c06680910822032445e81771cca0d1c28b40c98aaa055402f80c882ab1a5c7a640c98726224c5ed80c912e2092468f4151943e2f6a066c30d015203320a1c00b0176011c06d81430c9e054434b81550c9e0c943618f4d039e23420aac0e5031606e40f68b9703e601a413d822a82a3011c06981e8828f0ee404f4143801602ec02380db01a6024420886971e9a02c60a188bd016223420a1c0ab03163dcc48b405f868e399200ac19b0aaa266c02f801481a70c3406940798aaa193c282807882830cc418683f68193245c4b88331053d02ee064832d017604e646e810b872614b408540c98176248c064810d91ba0c9c074c55312c102a60bb821d05a20e7c198814304b2028c05481e70d0e06aa06ec923030e14b416c40c9801602ec0238187020627e428280cb02ee087406d89b5116a02ac1c980230aa224bc0e880c9061a2edc5108091139603a456083bf077a086c25640bb81ba0cb406e82cf008e0c1c7aa87af0026002c05d810d02d60c9429688c107262b34215410d81ba0b3c02383070f5e04bc00983251ea503760238307025e004c06e8327120e039c0db81bb143d037629680dd020b001c45e873f01cd037606e80fd872603ae566887081d3199474840e18a5e062206ec30701930b1416881c3028502ee18380c9042602ec14c40d388760322066c257117902ee0a181ad017503261cb839f037a050a062c55101a20e8417240bb860e0e6205acacd10c9011e1518047016a154c20540b5822a05dc073840d060502c60bb80f10605011e1908046803714141dc826d1b86153400d4047854602c42a980d28023141432383b908d209b400883f3008e0f94669884708a20a42058c71b054502be0bb8cda815b084453b8f4a80db0994137806900da1bcc65640158d2e28ec323850f1c62387c64e801f0446005423281a3032e090c383409582ee0d04075408f8a76075a007c2eb05f2003c181405385523d9200aca3b0b62)) (q (ReplayFast.packedGroup 6 0x39444982fc8053000c00580db11820274572800700431dac469401f864a1b0a007c6f9000a002c25085970006265c1c888dd12c208c408d4005804208fc0028f99000a0084196800300161dd42a787510a0a008406d864f0f42003c1a3801f08763664641869d0d2a1a3c74e88771186051c17481a1034a161c469802906c20e546468eeb02a6232412e83b6805300b4010400f80420cb4001800b0ea2036c01085050eea153c0b98d990c9e320c34e86951d3a12842cb88770242051c04f81df079e06942f7882b10ba161c67288d3001e1dbc17380290126268c5758795174208da014c4711ae1003e0078020803f000c005877501b63a740f44005804208fc001854f00161dd43cb84a10b2e036c00f80051302223c3a885051d3a193c64186950d3a01940a381a5074226142c3805f131a147419281348043002c3ba84a10006036c74e8020803f000c2a7800b0eea036c74e87a1003e00a41a381e902ca06c4020c325128d00a6105800e803f002c3a880db00061dd42a787a119061a7434a868f0f2e0e4421d801f09a200a41a38393008e010421f81a1159a22c2020c97301ae25aa014c003001614143a887750a9e05cc06d8d991d3a0454250859703720e541a689a31cc6024c03481df07aa0994415885b03da06a45d18d64803f000c00587750a9e1d4428280db0c9e1e8421d8d9919061a7434a868f1d3a003c1a384b107420c9402384d10402221c4a383930342253c4ab85ef034a093c221890f17c20862007c0030016036c3ba8e9d0942165c006c32502b9000e0078029001a000c19688d10726062c0fd849c8007003401480b1001e00341088917043a00a404c839f0fe20f6c4fc8c6b00160c9c4aa81b71e56000a006c029001a007c144801f1fe60032018c25d01de0c0200fc00d0052026419286c3003e01041b08395053204f419c82751a19007e06d800d00520c9436181b50fe207a419680310d2e193c005818b03da325407282e707261dd404c8051003e22bc2a085c103b6020c03840518016036c74f82410c250106007800d00520c9436181b50fe207a406d832d00621a5c0058775013229c4000403181f6051200fc0e505ce05bc03488ae801b002c006800f00d500360148099001a0294208400d808200a404c80db0c8e1a5c00680ab01ca062c486887f069e034c4888525025603fc0808ccd123205a42a08082801b00a402a8b0d00520264018800b00821dd402a80db0d2e191c37c8751001e165c2858c83170215042a4855700fa007c040834b095e0cbc1ab84a314d6000c488800d072a0ac438186d3072a0a6417382b70dee0c640508a9f021205a40778870801b21fc06d86970c8e002c1238751190615040148099069a268c60d8161012611fc03f833500a2172a001c21d030e05dc14f80df13460dac034800d00050156361832707ea061c06f80ef15c2232200fc0db048e002c41e883f105e0f442ec8d3b10661b4433f801f03a5010601480dd00630eb403d40298082003c014803100de1fbc3f889f918d60cb419288d112aa01542a340418052003c02089f9122e00c403787f113ee015c46881c70046115c14f88a3069a002c3ba80db1702328c1a3838712e1015e0078029008227e4018806f0fe231ac48b832712aa049c2a340418062003c01487ef00dd00a60208063006200a40f481d9005900a6030804100c600a2020c079011200c40318041117a0184042404180f20fbc044855b001600c406d800f0a160344641868f0d2e1a5434e84111b32358c020843b0fe211f41318919079e1c840e5884b00ad01e603180890ab600c400580db19061a3c34b84110fe201e445e891101a2021a044c03100c6051419380890fde080c03d81b5025e15bc68d408981d2248a043c50b1761021620881a701120ab4094407b8fde080c16f808501ce023a03cc177043a0b4412c839e80c700c405381e900c2018a038c00b01b6253c4e081070292130c5bb8bbe80c7018c0058031014e07a404883930ea2036c03c807100f6021c192896101ae281459d80cb159a3742043c393038e1fbc2968435159a0b1a03dc031038e150408587ef05be02141cf827d05f501e628483b900fa01943478691094a0ee42a0854b0ab20b7c45a89b500f233cc5f781ef0d5d01e606580cf060607b41ac40718a5a02d2031c00b0062029c0f480db0a06042c1c981c70a5a0f6c075405381b6193c258800b0ea214241dc867d074206bc34c835903de018a018c00f0016165c0188053001e002c035c597121600c4007800b0b2e2db2032c0d5026d018e00580db088620040b08d37056a101a030c00b0a06036a018c00f0016165c0188141121500c6005832d04e1003e007852101da2b340e08302801f003c018832d00bb2d1c29683d28063003c016c32d191d00a61968144801f002c06d8029005a00c448580b90d2e2d7c64183490a8203c40078118806300b401486f90062248c06d812d013208f2018c7ef0ad637f404787b2805b00a400580db0062147c01680cd00ba1a5c057806080bb002c066805c80c32d7c07b8349054d016e1ee8252806300a437c80db005a148470c805b00c21a5c076811700f22fe40988e591d9a386c15f82b90062175c11740618016017605c8b6c80b700b4290811e805b002c06c805b005a00943f7856b010a) (ReplayFast.packedGroup 6 0x3f6c1d580748063004c4a7832500621dd40098911036e08a44b540318026007c1928910803f004c0c38ae1009a36da00bc07100961b4c1d283df029e005c2368deb0daa0d4a00ec0990026144c24980b3003a025c2e582130909007603883eb0a26124c0598097089a030c02e84310b260e747c387390331005e0388d210e620a2a009c013011200fc00b401b80e210bc0704017813e004c00b800711821cfc19280e71179005e19383f90036039c0c38057143d004e00b80130215005e00988dd00aa00f2009c0130092028419280a680270074018805906e201bc00f855b00b20dc4027801700aa004c02089088063007401840558116343402a403180b2007c018804303d1011e038855b0eea328c69e8c8302f61a4c34d8046808701c43ba8ebd1a7a05ec0458d0d0086156c4ef8da119061a4c023805b810a230a023c0d10a16358c166404392aa0c9401b8917036e25c2018c059006100760238059003a010c02c851f00e6016a023c0590a3e011c03180f301c601cc43840438116010c68683250329016601f805880f30e4c4498080807f0fbc566852d072600fa02cc07f00f2027c02c4079803e01fc46e8079140a006c0bb809b05fe011c06589f90aa236ca03fc07f013e0fe203fc047036e007c052801f008e05dc0db8d0d0125011e0bb807f008e1cec3a086c680f301e446e803d0156048a03cc09f00f102ae173801b02ee04ca03cc3f900f206dc00f8093014b23444ef88c2812715fc19389df128d01e628a8493053a024c071800307f2011e0bb8078806f3ab40384031806e02aa00fc03101ca03ec0c3801f014100c602380a507f100ae0268749005600c41d840a5808e015600d80a500a901c604f8070815f01f429d860481131fbc044404d85da037c02640ad86e202a2055c7f108fa10ec0148724814f02041c98a1e814b039c0c3852d05da015c1d5407180e201de29683f901422b341c982c680e301dc0738ae1030e05dc1768057075601c2050c52d01f900860108174813f0b9c040400393fa000a04dc1850005025e0c9800280eb01d400140958842000a049c111000501ce03980028123060400140498092000a026c04d0005023e1598002811b0cdc001408b841e000a044c0bf0005021e18f8002810b025c00140438086000a041c0c10005020615d800280ff07e4001407d831a000a03dc26b000501e609f800280ef197c00140338066000a038cb3d000501ae1b1800280d33e24001406786a2000a032c33f0005018e69f800280c33344001405f9eee000a02ec30b0005015e31c800280ab0b2400140539bce000a023cd9f000500ee3008002806f199c00140358bfe000a015c5e5000500a62888002804319a4001401d8796000a00dc66b000500566df8002801f000c015820f00ce0134112890e8017000c6df80971cea30446f84003801e002c0018011872614b424e400f8016003c192839302a1003e005852d07260b8454c88708017000c00788d100160cb42a98916801f002c02e832d1ebd002e001802d0afe2a641a7852d05f60c0c1e980f3064e287a002c5530555000e250800f000a000c00d832d002a002c25085970022008200ac00509420044001800f103e006a008c01100061284002800f00360cb400281388023003c00481e8801f002c250859700520054008800f0aa6242a008c5531219003e00a8029001e002c3a880db0006141400e8037007601dc43f8fa71f76388c3198011112d007600a8305001e002c3a880db0006141432384a10b2e007402385510336034468b8ac1011a2f9c51c8735077e05cc01a8e2f0f7e0d7c14a828f052634dc38180c50be60a12023c015005234345a380df069d00d6005875101b6000c28286471a6a0d5c00e80290942165c20f8d3707fd0056007811501f2003c01a8015064e221a01ac029001e002c3a88003074e259c68b8038802b00a4007811500161d4400185050942007401a80470aa2066c068808d17ce28e40b98e2f0f7e0d340298907043a061c0bb8a7901ce0e5450f81f10029014e001800b0ea2036c2828647003a38bc3df80290942165c122835b083e34da023c029001e0c9c1ba40399e7206dc7a14035801e00140914029865a003e014800f161a003c3418028801f00a4182800b0006141400785511b32001401a887711ba09c404d80c902f2064446940358052002c2508597055200a4007800b0ea2036c0018505008e0e0c0298039007600d47d38cdf01ae225a01cc00b0ea2036c00185050c8e34d41ab80650aa202346cc83a1003a00e41e14053872614b4566896880733cbc1fd4029800a002c014803911ba041413840398052002c250859700a600dc01c887f082a3a5c0bb830880a700a4005875101b6000c2828647001e15440468d990942165c00e805306ae34d420f83c31a6e104c34c83ce80a700a41c9889303a9011e002810a8053001440f804700522372023c00b0ea2000c2828005008e00dc01c88b51f4e221c0fe8e970ed614b44f7888a808f000c282800f0aa236641c9852d159a243c029803e80430aa4138400f801e00846868b470a5a097467c402181f6003e00584a10b2e007c007890b16da09c2007c01f0016000c361809d001e036c023878106aa328c028802102c501461c980ab0a5a03aa023c01f008e1dc445e40478726))) (q (q (ReplayFast.packedGroup 4 0x400983eb12460094063800b01cd003e038801307d624444e080e70176002e294826880070004001810b00120062001c0010006257c00489608007000401684110012055a000c01f00e2000c010863f0df208fc00587750eb2004c1f58325046632f44a78887118234f42c0801712ae022c03380010086003c28980f300660e7404381950e72066468d400180e2022c009823f04660264015819d003a01941d18000803f007c05340218016007c4af87f1011600a421d8422803f0c94001c01f0016071c053877500e202840db80030042328a00fc027003e002c01189071182011c4aa81870a5a2a64079890e8047047403881b7030e14b401183551d79008e6f88042803f014400586c3003e026403880391d7a00861a68355053e242200fc00b0822028c1fc400d8026007c488400b801600346088078801700b4005400d8062002c11f800d00e21be4009808b005608cc0ee8034801b002c1c5800c80171dd400580a1007a0046170807913be0042001c0710142008c0bb80130822008403d8003007601841d580ed01220bac04a400b804e1be43ba8797007a022c040801507221d24176800b01ea01bc0178074804f1044038808b005210ec2968081002a09bc13282ed0de6009c02f8870807b0134296834f06060bec07880ef0e92) (ReplayFast.packedGroup 3 0x29e40778968800f0c940008411023a0c3416980690026052c0c34003801a304400740018002000c1928393159a14b448740038002000c0058071014205dc08a8ead0611000603880030df200040098007129e23044b0807d001608fc119808d0f621eb42a080170fdd002e0008961120e05dc07383030e92287c017806a800f000c0008325000e00dc005807d0fde02bc10187ad025e350c0db8052801f004c48881b712d5002e1928923036e00dc4be400780e2000c192809d001e1be4009800b0106150400388bd0466005e161802b011d001e03880830a820234045801301ce0874036873f0586001a005c0710006)) (q (ReplayFast.packedGroup 2 0x62a001c0010006001c460896100fa0c1c00487af025e3d5468d801b065a1cfc0738906800f00b40018327020a2372001c02d00061e5c00086c3120e06dc4a38ddd068e303c05640038002001c192800306e202a408e4003802632ec001846900161dec608803c8017002c763805a80170134296834f0606) (q (ReplayFast.packedGroup 1 0x2db2002c0010009001e2068115000700040a08f988003027c00180a7064a000c000800701520282003c00700060004183810a800f000c05081770022) (ReplayFast.packedGroup 0 0x1008a001403b40018116000419082fb000e0052000c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480397 : (runProg 6 (evenMask 217) (s2480397,get4 s2480397 0) p2480397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h58 h60 h64 h90 h94 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480397 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z901 90),Z4142,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1853,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z320 71),Z3900,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1123 u94 94),Z2056,(R u101 Z2729 101)⟩,⟨⟨Z523,Z3978,Z523,Z523⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),(R u60 Z2233 60),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z739 71),Z4065,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1600,Z2382,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,Z4163,Z935,Z935⟩,(R u101 Z1890 101),Z2636⟩,⟨⟨(R u71 Z361 71),Z3921,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1165 71),Z2117,Z2780⟩,⟨⟨Z579,Z3995,Z579,Z579⟩,(R u60 (R u28 Z1401 28) 60),Z2262,Z2909⟩,⟨⟨Z774,Z4085,Z774,Z774⟩,Z1659,Z2427,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z975 28),(R u101 Z1936 101),(R u60 Z2655 60)⟩,⟨⟨(R u65 Z421 65),Z3943,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1215,(R Z2167 u122 122),Z2800⟩,⟨⟨Z635,(R Z4013 u22 22),Z635,Z635⟩,(R Z1498 u94 94),Z2329,(R u121 Z2939 121)⟩,⟨⟨Z800,Z4106,Z800,Z800⟩,Z1734,Z2473,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z188,Z3746,Z188,Z188⟩,(R (R Z1046 u5 5) u22 22),Z2022,Z2679⟩,⟨⟨Z473,Z3960,Z473,Z473⟩,(R u57 Z1251 57),Z2214,Z2833⟩,⟨⟨Z689,Z4048,Z689,Z689⟩,Z1580,Z2358,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z849 65),Z4123,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1787,(R u121 Z2516 121),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z905 90),Z4147,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1866,Z2606⟩,⟨⟨(R u71 Z328 71),Z3906,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1127 u94 94),(R u57 Z2067 57),(R u101 Z2740 101)⟩,⟨⟨Z531,Z3983,Z531,Z531⟩,Z1353,(R u60 Z2237 60),Z2886⟩,⟨⟨(R u71 Z746 71),Z4069,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1605,Z2389,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,(R u101 Z1896 101),Z2643⟩,⟨⟨(R u71 Z365 71),Z3925,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),Z2135,Z2786⟩,⟨⟨(R Z593 u92 92),(R Z4001 u22 22),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u60 (R u28 Z1412 28) 60),(R Z2275 u124 124),(R u57 Z2920 57)⟩,⟨⟨Z779,Z4089,Z779,Z779⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2456 u64 64) u176 176),Z3198⟩⟩,⟨⟨⟨Z160,Z3635,Z160,Z160⟩,Z999,(R u101 Z1940 101),Z2659⟩,⟨⟨Z436,Z3947,Z436,Z436⟩,Z1221,Z2188,Z2804⟩,⟨⟨(R Z646 u69 69),Z4035,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1516,Z2335,(R u121 Z2943 121)⟩,⟨⟨Z804,Z4110,Z804,Z804⟩,Z1751,Z2482,Z3240⟩⟩,⟨⟨⟨Z287,Z3820,Z287,Z287⟩,Z1056,Z2028,Z2686⟩,⟨⟨(R u90 Z480 90),Z3965,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u121 (R u90 Z1268 90) 121),Z2220,Z2839⟩,⟨⟨(R Z701 u94 94),Z4052,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1584,Z2366,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z856 65),Z4129,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1813,(R u121 Z2529 121),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z4152,Z909,Z909⟩,Z1870,(R Z2619 u179 179)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3910,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),(R u57 Z2080 57),Z2754⟩,⟨⟨Z541,Z3987,Z541,Z541⟩,Z1381,(R u60 Z2243 60),Z2896⟩,⟨⟨Z754,Z4073,Z754,Z754⟩,Z1641,Z2404,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,(R u101 (R Z1904 u69 69) 101),Z2647⟩,⟨⟨(R u71 Z369 71),Z3930,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,(R (R Z2142 u58 58) u170 170),Z2792⟩,⟨⟨(R Z598 u92 92),(R Z4005 u22 22),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1448,(R u101 Z2307 101),(R u57 Z2926 57)⟩,⟨⟨Z790,Z4094,Z790,Z790⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2461 u64 64) u176 176),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z180,Z3661,Z180,Z180⟩,Z1009,(R u37 (R u7 Z1971 7) 37),Z2663⟩,⟨⟨Z453,Z3951,Z453,Z453⟩,Z1225,(R Z2195 u171 171),Z2808⟩,⟨⟨(R Z651 u69 69),Z4039,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1560,Z2342,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z811,Z4115,Z811,Z811⟩,Z1755,Z2486,Z3257⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3854,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1073 u69 69),Z2034,(R Z2697 u124 124)⟩,⟨⟨(R u90 Z485 90),Z3969,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u121 Z1276 121),Z2224,Z2850⟩,⟨⟨(R u7 Z710 7),Z4056,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1589,Z2370,(R Z3050 u124 124)⟩,⟨⟨Z880,Z4133,Z880,Z880⟩,Z1819,Z2551,Z3310⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4157,Z921,Z921⟩,(R u37 Z1880 37),Z2624⟩,⟨⟨(R u7 Z341 7),Z3916,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),(R u121 Z2102 121),Z2765⟩,⟨⟨Z573,Z3991,Z573,Z573⟩,(R Z1390 u92 92),Z2254,Z2903⟩,⟨⟨Z768,Z4078,Z768,Z768⟩,(R (R Z1655 u92 92) u94 94),Z2414,Z3167⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3546,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z964,(R u37 Z1911 37),Z2651⟩,⟨⟨(R u1 Z389 1),Z3938,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1209,Z2158,Z2796⟩,⟨⟨(R Z620 u5 5),(R Z4009 u22 22),(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1494 u94 94),(R u101 Z2316 101),(R u121 Z2935 121)⟩,⟨⟨Z796,Z4102,Z796,Z796⟩,Z1726,Z2465,Z3226⟩⟩,⟨⟨⟨Z184,Z3670,Z184,Z184⟩,Z1019,(R u101 (R u71 Z1997 71) 101),(R u60 Z2667 60)⟩,⟨⟨Z467,Z3955,Z467,Z467⟩,Z1229,Z2205,Z2817⟩,⟨⟨Z664,Z4043,Z664,Z664⟩,Z1569,Z2347,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z840 65),Z4119,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1761,(R u57 Z2493 57),Z3261⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3896,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1109,Z2051,(R u37 Z2703 37)⟩,⟨⟨Z503,Z3973,Z503,Z503⟩,(R u90 Z1322 90),Z2228,Z2859⟩,⟨⟨(R u7 Z723 7),Z4060,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1594,Z2375,(R u57 Z3111 57)⟩,⟨⟨Z894,Z4138,Z894,Z894⟩,(R Z1844 u164 164),(R (R Z2565 u58 58) u178 178),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z4143,Z902,Z902⟩,Z1854,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z321 71),(R Z3901 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1124 u94 94),Z2057,(R u101 Z2732 101)⟩,⟨⟨Z525,Z3979,Z525,Z525⟩,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z2234,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z740 71),Z4066,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1601,Z2383,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,Z4164,Z938,Z938⟩,(R u101 Z1891 101),Z2639⟩,⟨⟨(R u71 Z362 71),Z3922,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),Z2122,Z2781⟩,⟨⟨Z581,Z3997,Z581,Z581⟩,(R u28 Z1402 28),Z2264,Z2910⟩,⟨⟨Z776,Z4086,Z776,Z776⟩,(R u37 (R u1 Z1666 1) 37),Z2432,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z981 28),(R u101 Z1937 101),(R u60 Z2656 60)⟩,⟨⟨(R u65 Z422 65),Z3944,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1217,(R Z2168 u122 122),Z2801⟩,⟨⟨Z638,(R Z4015 u22 22),Z638,Z638⟩,Z1503,Z2330,(R u121 Z2940 121)⟩,⟨⟨Z801,Z4107,Z801,Z801⟩,Z1735,Z2474,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z189,Z3754,Z189,Z189⟩,Z1050,Z2023,Z2680⟩,⟨⟨(R u90 Z476 90),(R Z3961 u22 22),(R u90 Z476 90),(R u90 Z476 90)⟩,(R u57 Z1253 57),Z2217,Z2834⟩,⟨⟨Z691,Z4049,Z691,Z691⟩,Z1581,Z2359,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z851 65),Z4124,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1788,(R u121 Z2519 121),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,Z4148,Z906,Z906⟩,Z1867,(R Z2615 u179 179)⟩,⟨⟨(R u71 Z330 71),Z3907,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1128 u94 94),(R u57 Z2070 57),(R u101 Z2742 101)⟩,⟨⟨Z535,Z3984,Z535,Z535⟩,Z1358,(R u60 Z2239 60),Z2887⟩,⟨⟨(R u71 Z748 71),Z4070,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1606,Z2392,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3475,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,(R u101 Z1898 101),Z2644⟩,⟨⟨(R u71 Z366 71),Z3926,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),(R (R Z2138 u58 58) u170 170),Z2788⟩,⟨⟨(R Z595 u92 92),(R Z4002 u22 22),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u60 (R u28 Z1413 28) 60),(R u37 Z2278 37),(R u57 Z2921 57)⟩,⟨⟨Z785,Z4090,Z785,Z785⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2458 u64 64) u176 176),(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z161,Z3644,Z161,Z161⟩,Z1000,(R u101 Z1941 101),Z2660⟩,⟨⟨Z440,Z3948,Z440,Z440⟩,Z1222,(R Z2191 u171 171),Z2805⟩,⟨⟨(R Z647 u69 69),Z4036,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1521 u22 22) u26 26),Z2336,(R u121 Z2944 121)⟩,⟨⟨Z805,Z4112,Z805,Z805⟩,Z1752,Z2483,Z3245⟩⟩,⟨⟨⟨Z289,Z3823,Z289,Z289⟩,Z1058,Z2029,Z2689⟩,⟨⟨Z481,Z3966,Z481,Z481⟩,(R u121 (R u90 Z1270 90) 121),Z2221,Z2841⟩,⟨⟨(R Z702 u94 94),Z4053,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1585,Z2367,(R u121 Z3039 121)⟩,⟨⟨Z859,Z4130,Z859,Z859⟩,Z1814,Z2537,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z910 90),Z4153,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u37 Z1873 37),(R Z2620 u179 179)⟩,⟨⟨Z334,Z3913,Z334,Z334⟩,(R u7 Z1143 7),(R u121 Z2093 121),Z2755⟩,⟨⟨Z545,Z3988,Z545,Z545⟩,Z1384,Z2250,Z2897⟩,⟨⟨Z758,Z4074,Z758,Z758⟩,Z1642,Z2409,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z87,Z3506,Z87,Z87⟩,Z954,(R u37 Z1906 37),Z2648⟩,⟨⟨(R u71 Z370 71),Z3932,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1200,(R (R Z2143 u58 58) u170 170),Z2793⟩,⟨⟨Z599,(R Z4006 u22 22),Z599,Z599⟩,(R Z1470 u157 157),(R u101 Z2310 101),(R u57 Z2927 57)⟩,⟨⟨Z791,Z4096,Z791,Z791⟩,Z1712,Z2462,(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨Z181,Z3663,Z181,Z181⟩,Z1012,(R u37 (R u7 Z1973 7) 37),(R u60 Z2664 60)⟩,⟨⟨Z455,Z3952,Z455,Z455⟩,Z1226,(R Z2196 u171 171),Z2811⟩,⟨⟨Z652,Z4040,Z652,Z652⟩,Z1562,Z2344,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u1 Z817 1),Z4116,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1758,Z2487,Z3258⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3866,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1075 u69 69),Z2048,(R Z2698 u124 124)⟩,⟨⟨(R u90 Z486 90),Z3970,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u121 Z1277 121),Z2225,Z2855⟩,⟨⟨(R u7 Z713 7),Z4057,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1590,Z2371,Z3105⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4134,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,(R Z1839 u164 164),Z2560,(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3388,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z924,Z4158,Z924,Z924⟩,(R u37 Z1885 37),Z2627⟩,⟨⟨(R u7 Z342 7),Z3918,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1158 71),(R u121 Z2106 121),Z2767⟩,⟨⟨Z574,Z3992,Z574,Z574⟩,(R Z1391 u92 92),Z2256,Z2906⟩,⟨⟨Z771,Z4080,Z771,Z771⟩,(R Z1656 u94 94),Z2415,Z3178⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3551,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z966,(R u101 Z1932 101),(R u60 Z2652 60)⟩,⟨⟨(R u1 Z392 1),Z3939,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1210,Z2161,Z2797⟩,⟨⟨Z626,(R Z4010 u22 22),Z626,Z626⟩,(R Z1495 u94 94),(R u101 Z2317 101),(R u121 Z2936 121)⟩,⟨⟨Z797,Z4103,Z797,Z797⟩,Z1728,Z2467,Z3231⟩⟩,⟨⟨⟨Z185,Z3689,Z185,Z185⟩,(R Z1020 u92 92),(R u101 (R u71 Z1999 71) 101),Z2674⟩,⟨⟨(R u90 Z469 90),Z3956,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1231,Z2207,Z2824⟩,⟨⟨Z668,Z4044,Z668,Z668⟩,Z1571,Z2348,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z843 65),Z4120,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1763,(R u57 Z2497 57),Z3262⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3897,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1114,Z2053,(R u37 Z2712 37)⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R u60 Z2229 60),Z2862⟩,⟨⟨(R u7 Z725 7),Z4061,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1595,Z2376,(R u57 Z3112 57)⟩,⟨⟨(R u90 Z895 90),Z4139,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1845,(R (R Z2567 u58 58) u178 178),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3322,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z4145,Z903,Z903⟩,Z1864,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z322 71),(R Z3902 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1125,Z2060,(R u101 Z2734 101)⟩,⟨⟨Z526,(R Z3980 u22 22),Z526,Z526⟩,Z1341,(R u60 Z2235 60),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z742 71),Z4067,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1602,Z2385,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3443,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,Z4167,Z943,Z943⟩,(R u101 Z1892 101),Z2641⟩,⟨⟨(R u71 Z363 71),Z3923,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1169 71),Z2126,Z2783⟩,⟨⟨Z583,Z3998,Z583,Z583⟩,(R u60 (R u28 Z1403 28) 60),Z2267,Z2911⟩,⟨⟨Z777,Z4087,Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),Z2434,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,(R Z993 u148 148),(R u101 Z1938 101),Z2657⟩,⟨⟨(R u65 Z424 65),Z3945,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1219,(R Z2169 u122 122),Z2802⟩,⟨⟨Z641,(R Z4016 u22 22),Z641,Z641⟩,Z1504,Z2332,(R u121 Z2941 121)⟩,⟨⟨Z802,Z4108,Z802,Z802⟩,Z1749,Z2476,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z190,Z3756,Z190,Z190⟩,Z1051,Z2025,Z2683⟩,⟨⟨(R u90 Z478 90),Z3963,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u57 Z1254 57),Z2218,Z2836⟩,⟨⟨Z696,Z4050,Z696,Z696⟩,Z1582,Z2361,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z853 65),Z4125,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1791,(R u121 Z2523 121),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z907 90),Z4149,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1868,(R Z2616 u179 179)⟩,⟨⟨(R u71 Z331 71),Z3908,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1129,(R u57 Z2074 57),(R u101 Z2745 101)⟩,⟨⟨Z538,Z3985,Z538,Z538⟩,(R Z1367 u155 155),(R u60 Z2240 60),Z2888⟩,⟨⟨(R u71 Z749 71),Z4071,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1609,Z2394,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,(R u101 Z1899 101),Z2645⟩,⟨⟨(R u71 Z367 71),Z3927,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),(R (R Z2140 u58 58) u170 170),Z2790⟩,⟨⟨(R Z596 u92 92),(R Z4003 u22 22),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u60 (R u28 Z1414 28) 60),(R Z2299 u173 173),(R u57 Z2923 57)⟩,⟨⟨Z787,Z4091,Z787,Z787⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2459 u64 64) u176 176),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨Z162,Z3645,Z162,Z162⟩,Z1002,Z1958,(R u60 Z2661 60)⟩,⟨⟨Z444,Z3949,Z444,Z444⟩,Z1223,(R Z2193 u171 171),Z2806⟩,⟨⟨(R Z649 u69 69),Z4037,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1553,Z2340,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z806,Z4113,Z806,Z806⟩,Z1753,Z2484,Z3251⟩⟩,⟨⟨⟨Z290,Z3824,Z290,Z290⟩,Z1060,Z2030,Z2692⟩,⟨⟨(R u90 Z482 90),Z3967,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u121 (R u90 Z1271 90) 121),Z2222,Z2843⟩,⟨⟨(R Z703 u94 94),Z4054,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1586,Z2368,(R u121 Z3040 121)⟩,⟨⟨Z864,Z4131,Z864,Z864⟩,Z1817,Z2541,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z4154,Z913,Z913⟩,(R u37 Z1875 37),Z2621⟩,⟨⟨(R u7 Z339 7),Z3914,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),(R u121 Z2096 121),Z2758⟩,⟨⟨Z546,Z3989,Z546,Z546⟩,(R Z1388 u92 92),Z2251,Z2898⟩,⟨⟨Z762,Z4075,Z762,Z762⟩,(R (R Z1653 u92 92) u94 94),Z2411,Z3155⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3525,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z958,(R u37 Z1907 37),(R u60 Z2649 60)⟩,⟨⟨Z386,Z3935,Z386,Z386⟩,Z1201,Z2152,Z2794⟩,⟨⟨Z605,(R Z4007 u22 22),Z605,Z605⟩,(R Z1473 u157 157),(R u101 Z2311 101),(R u57 Z2928 57)⟩,⟨⟨Z794,Z4099,Z794,Z794⟩,Z1723,Z2463,Z3211⟩⟩,⟨⟨⟨Z182,Z3665,Z182,Z182⟩,(R Z1017 u92 92),(R u37 (R u7 Z1974 7) 37),(R u60 Z2665 60)⟩,⟨⟨Z458,Z3953,Z458,Z458⟩,Z1227,Z2197,Z2813⟩,⟨⟨Z653,Z4041,Z653,Z653⟩,Z1566,Z2345,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u1 Z823 1),Z4117,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1759,Z2488,Z3259⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1103,Z2049,(R Z2699 u124 124)⟩,⟨⟨Z488,Z3971,Z488,Z488⟩,(R u121 Z1279 121),(R u60 Z2226 60),Z2856⟩,⟨⟨(R u7 Z714 7),Z4058,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1591,Z2372,(R u57 Z3106 57)⟩,⟨⟨Z891,Z4135,Z891,Z891⟩,(R Z1842 u164 164),(R (R Z2562 u58 58) u178 178),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3390,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,Z4160,Z926,Z926⟩,(R u37 (R Z1888 u5 5) 37),Z2632⟩,⟨⟨(R u7 Z343 7),Z3919,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1161 71),(R u121 Z2109 121),Z2770⟩,⟨⟨Z576,Z3993,Z576,Z576⟩,(R Z1392 u92 92),Z2258,Z2907⟩,⟨⟨Z772,Z4083,Z772,Z772⟩,(R Z1657 u92 92),Z2418,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3601,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z969,(R u101 Z1933 101),Z2653⟩,⟨⟨(R u65 Z415 65),Z3940,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1212,(R Z2164 u122 122),Z2798⟩,⟨⟨Z628,(R Z4011 u22 22),Z628,Z628⟩,(R Z1496 u94 94),(R u101 Z2320 101),(R u121 Z2937 121)⟩,⟨⟨Z798,Z4104,Z798,Z798⟩,Z1729,Z2470,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z186,Z3690,Z186,Z186⟩,(R Z1021 u92 92),(R u101 (R u71 Z2000 71) 101),Z2676⟩,⟨⟨Z470,Z3958,Z470,Z470⟩,Z1235,Z2209,Z2829⟩,⟨⟨Z683,Z4045,Z683,Z683⟩,Z1572,Z2354,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z845 65),Z4121,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1765,(R u57 Z2499 57),Z3263⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3898,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1115,Z2054,(R u37 Z2716 37)⟩,⟨⟨Z514,Z3975,Z514,Z514⟩,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R u60 Z2231 60),Z2863⟩,⟨⟨(R u71 Z733 71),Z4063,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1597,Z2377,(R u57 Z3116 57)⟩,⟨⟨Z897,Z4140,Z897,Z897⟩,Z1846,(R Z2588 u122 122),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3323,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z904 90),Z4146,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1865,Z2594⟩,⟨⟨(R u71 Z327 71),Z3905,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1126 u94 94),Z2064,(R u101 Z2736 101)⟩,⟨⟨Z529,Z3982,Z529,Z529⟩,(R u28 Z1347 28),Z2236,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z745 71),Z4068,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1603,Z2388,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3469,(R u65 Z66 65),(R u65 Z66 65)⟩,Z944,(R u101 Z1895 101),Z2642⟩,⟨⟨(R u71 Z364 71),Z3924,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1171 71),Z2128,Z2784⟩,⟨⟨Z587,(R Z4000 u22 22),Z587,Z587⟩,(R u60 (R u28 Z1404 28) 60),(R Z2270 u124 124),(R u57 Z2919 57)⟩,⟨⟨Z778,Z4088,Z778,Z778⟩,(R u37 (R u1 Z1677 1) 37),Z2435,Z3186⟩⟩,⟨⟨⟨Z159,Z3633,Z159,Z159⟩,Z997,(R u101 Z1939 101),(R u60 Z2658 60)⟩,⟨⟨(R u65 Z431 65),Z3946,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1220,Z2170,Z2803⟩,⟨⟨Z644,Z4034,Z644,Z644⟩,Z1510,Z2333,(R u121 Z2942 121)⟩,⟨⟨Z803,Z4109,Z803,Z803⟩,Z1750,Z2477,Z3239⟩⟩,⟨⟨⟨Z285,Z3810,Z285,Z285⟩,Z1054,Z2026,Z2685⟩,⟨⟨Z479,Z3964,Z479,Z479⟩,(R u121 (R u90 Z1265 90) 121),Z2219,Z2837⟩,⟨⟨(R Z699 u94 94),Z4051,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1583,Z2365,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z854 65),Z4128,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1799,(R u121 Z2525 121),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z908 90),Z4151,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1869,(R Z2618 u179 179)⟩,⟨⟨(R u71 Z332 71),Z3909,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1137 7),(R u57 Z2076 57),Z2753⟩,⟨⟨Z540,Z3986,Z540,Z540⟩,Z1378,(R u60 Z2242 60),Z2889⟩,⟨⟨(R u71 Z751 71),Z4072,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1630 u64 64) u160 160),Z2401,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,(R u101 Z1901 101),Z2646⟩,⟨⟨(R u71 Z368 71),Z3928,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1177,(R (R Z2141 u58 58) u170 170),Z2791⟩,⟨⟨(R Z597 u92 92),(R Z4004 u22 22),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1447,(R u101 Z2304 101),(R u57 Z2924 57)⟩,⟨⟨Z788,Z4092,Z788,Z788⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2460 u64 64) u176 176),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨Z179,Z3651,Z179,Z179⟩,Z1006,(R u37 (R u7 Z1962 7) 37),(R u60 Z2662 60)⟩,⟨⟨Z447,Z3950,Z447,Z447⟩,Z1224,(R Z2194 u171 171),Z2807⟩,⟨⟨(R Z650 u69 69),Z4038,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1557,Z2341,Z2999⟩,⟨⟨Z808,Z4114,Z808,Z808⟩,Z1754,Z2485,Z3254⟩⟩,⟨⟨⟨Z293,Z3825,Z293,Z293⟩,(R Z1072 u69 69),Z2031,(R Z2694 u124 124)⟩,⟨⟨(R u90 Z483 90),Z3968,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u121 Z1274 121),Z2223,Z2847⟩,⟨⟨(R Z704 u94 94),Z4055,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1588,Z2369,(R u121 Z3041 121)⟩,⟨⟨Z868,Z4132,Z868,Z868⟩,Z1818,Z2547,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z4156,Z917,Z917⟩,(R u37 Z1879 37),Z2623⟩,⟨⟨(R u7 Z340 7),Z3915,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),(R u121 Z2100 121),Z2764⟩,⟨⟨(R Z568 u140 140),Z3990,(R Z568 u140 140),(R Z568 u140 140)⟩,(R Z1389 u92 92),Z2253,Z2900⟩,⟨⟨Z765,Z4077,Z765,Z765⟩,(R (R Z1654 u92 92) u94 94),Z2412,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3545,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z961,(R u37 Z1910 37),Z2650⟩,⟨⟨Z387,Z3936,Z387,Z387⟩,(R Z1203 u22 22),Z2154,Z2795⟩,⟨⟨Z611,(R Z4008 u22 22),Z611,Z611⟩,Z1487,(R u101 Z2313 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z795,Z4100,Z795,Z795⟩,Z1724,Z2464,Z3225⟩⟩,⟨⟨⟨Z183,Z3666,Z183,Z183⟩,(R Z1018 u92 92),(R u101 (R u71 Z1988 71) 101),Z2666⟩,⟨⟨(R Z461 u26 26),Z3954,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1228,Z2201,Z2815⟩,⟨⟨Z659,Z4042,Z659,Z659⟩,Z1568,Z2346,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z833 u145 145),Z4118,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1760,(R u57 Z2490 57),Z3260⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3895,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1106,Z2050,Z2700⟩,⟨⟨Z493,Z3972,Z493,Z493⟩,(R u121 Z1280 121),Z2227,Z2858⟩,⟨⟨(R u7 Z722 7),Z4059,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1592,Z2374,(R u57 Z3110 57)⟩,⟨⟨(R u90 Z892 90),Z4136,(R u90 Z892 90),(R u90 Z892 90)⟩,(R Z1843 u164 164),(R (R Z2563 u58 58) u178 178),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3417,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z4161,Z932,Z932⟩,(R u101 Z1889 101),Z2633⟩,⟨⟨(R u7 Z344 7),Z3920,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),Z2112,(R Z2777 u22 22)⟩,⟨⟨Z577,Z3994,Z577,Z577⟩,Z1393,Z2260,Z2908⟩,⟨⟨Z773,Z4084,Z773,Z773⟩,(R (R Z1658 u92 92) u94 94),Z2420,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,(R u101 Z1934 101),Z2654⟩,⟨⟨(R u65 Z418 65),(R Z3941 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1213,(R Z2166 u122 122),Z2799⟩,⟨⟨Z631,(R Z4012 u22 22),Z631,Z631⟩,(R Z1497 u94 94),Z2325,(R u121 Z2938 121)⟩,⟨⟨Z799,Z4105,Z799,Z799⟩,Z1732,Z2472,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z187,Z3696,Z187,Z187⟩,(R Z1022 u92 92),Z2011,Z2677⟩,⟨⟨(R u90 Z472 90),Z3959,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u57 Z1248 57),Z2211,Z2830⟩,⟨⟨Z685,Z4046,Z685,Z685⟩,Z1574,Z2356,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z847 65),Z4122,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1773,(R u57 Z2503 57),Z3292⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3899,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1121,Z2055,(R Z2722 u181 181)⟩,⟨⟨Z522,Z3976,Z522,Z522⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),Z2232,Z2869⟩,⟨⟨(R u71 Z736 71),Z4064,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1598,Z2380,(R u57 Z3117 57)⟩,⟨⟨(R u90 Z899 90),Z4141,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1848,(R Z2589 u122 122),Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480397 ok2480397)
