import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449468971) (lf 15772459235) (lf 3522869)) (node (lf 14161191059) (lf 1396180759362289686) (lf 7315742763) (lf 3391859)) (node (lf 7969822190145161576596) (lf 6241755205) (lf 2023635) (lf 125356540198966)) (node (lf 55528894275589) (lf 6241869851) (lf 1720442135784570974) (lf 55528894275589))) (node (node (lf 11074084997) (lf 3288670225) (lf 1062977070778040484) (lf 3506497)) (node (lf 117108257235091) (lf 101716973658265) (lf 68726792429645) (lf 3473789)) (node (lf 1279072873855746060) (lf 5839167571) (lf 974903) (lf 2064508)) (node (lf 10847144907794660253730) (lf 6510321741) (lf 3227907) (lf 10847144907794660253730))) (node (node (lf 83572548509828) (lf 3959873587) (lf 9076870068535266394310) (lf 3359063)) (node (lf 10256777031044749778962) (lf 105015911309471) (lf 7449960551) (lf 123155503644696)) (node (lf 6509830175) (lf 119311307415701) (lf 141303956185305) (lf 131956428636256)) (node (lf 10920940892388331913224) (lf 53332690001951) (lf 3326223) (lf 10920940892388331913224))) (node (node (lf 5435957261) (lf 169328347856916) (lf 66528037642281) (lf 3457381)) (node (lf 1261025489527685128) (lf 125358017388676) (lf 9445818464107210014896) (lf 138549740404776)) (node (lf 11476967587) (lf 9076770979996205891734) (lf 16980598971) (lf 11476967587)) (node (lf 1400875) (lf 141302345490653) (lf 3260711) (lf 1400875)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 1876069) (lf 3473719)) (node (lf 7748434236364146507923) (lf 7010591510958326464662) (lf 15906726059) (lf 3408249)) (node (lf 1269787) (lf 14832738501) (lf 2056371) (lf 138550679928886)) (node (lf 99517145063557) (lf 16846151899) (lf 210014640652382) (lf 99517145063557))) (node (node (lf 13221666949) (lf 3288670225) (lf 1892455) (lf 3227975)) (node (lf 117110136316053) (lf 833265998702641304) (lf 132507057873125) (lf 3383707)) (node (lf 10805829783) (lf 14295916691) (lf 16712130791) (lf 126458065109076)) (node (lf 100617059377319) (lf 8389369941) (lf 3416479) (lf 100617059377319))) (node (node (lf 106501) (lf 12282405043) (lf 9076870068535266164902) (lf 3211615)) (node (lf 100615985504407) (lf 2621488) (lf 132507192058031) (lf 138548666662936)) (node (lf 794657) (lf 990909030104334484) (lf 1121531562716496056) (lf 131956697071716)) (node (lf 128104984289447) (lf 12913153249393756520478) (lf 3375385) (lf 128104984289447))) (node (node (lf 3288604689) (lf 101716973625493) (lf 136905372803303) (lf 3457383)) (node (lf 101715094462613) (lf 1753287) (lf 1007735) (lf 116560312827956)) (node (lf 8338730055520019054755) (lf 136903762043093) (lf 1711436586065690716) (lf 8338730055520019054755)) (node (lf 10994736881380318601250) (lf 9445746397716005191888) (lf 3408169) (lf 10994736881380318601250)))) (node (node (node (lf 872488965) (lf 12819226791) (lf 107598382910851810972958756) (lf 3391803)) (node (lf 5704425491) (lf 9076653869361651826838) (lf 62129722712165) (lf 3506553)) (node (lf 102815008776339) (lf 1712209) (lf 1126035161941164210) (lf 131953878499386)) (node (lf 810740302977712260) (lf 53332555817045) (lf 141303956250849) (lf 810740302977712260))) (node (node (lf 22541129293829) (lf 132503030800529) (lf 108203214782563847118798918) (lf 3260747)) (node (lf 30238247673875) (lf 105016045559979) (lf 132507057823949) (lf 3506559)) (node (lf 12819095707) (lf 1744981) (lf 16577781943) (lf 123159664394326)) (node (lf 819750800968704162) (lf 139103053766869) (lf 3383707) (lf 819750800968704162))) (node (node (lf 385041) (lf 12550856883) (lf 66527500755045) (lf 3342687)) (node (lf 118209782210711) (lf 21475229728) (lf 62129856946281) (lf 1376296)) (node (lf 123705863954585) (lf 52232641372183) (lf 8389615723) (lf 136354877866086)) (node (lf 128104984289445) (lf 123160269373598) (lf 3195163) (lf 128104984289445))) (node (node (lf 11879456905) (lf 828761849185206420) (lf 132506789388457) (lf 3342703)) (node (lf 101715631349909) (lf 181426532859980) (lf 1007715) (lf 126455917625396)) (node (lf 55528894275619) (lf 136903762043033) (lf 141304224768221) (lf 55528894275619)) (node (lf 7315267621) (lf 9445746396616225063072) (lf 3391789) (lf 7315267621)))) (node (node (node (lf 2483200005) (lf 401455) (lf 130307766132933) (lf 3375425)) (node (lf 3556941829) (lf 136901614297269) (lf 68727060930661) (lf 3375485)) (node (lf 2214813717) (lf 1513262256791060496) (lf 8121147479) (lf 1867876)) (node (lf 56627600613411) (lf 8389369947) (lf 3162371) (lf 56627600613411))) (node (node (lf 1188972292932182020) (lf 3691421747) (lf 128108608643239) (lf 3342673)) (node (lf 47832447000599) (lf 139100906021045) (lf 1957999) (lf 100065759117336)) (node (lf 8191210140627843104918) (lf 12544200348022960848916) (lf 206716307161192) (lf 136353804124246)) (node (lf 26940786663461) (lf 139103053717709) (lf 3211535) (lf 26940786663461))) (node (node (lf 1433759) (lf 12550824083) (lf 66527500754985) (lf 3490145)) (node (lf 1253401) (lf 125908377247941) (lf 141303419363565) (lf 125355600674856)) (node (lf 2617548835) (lf 119311441649815) (lf 1007675) (lf 138555109113976)) (node (lf 8560081976655523119240) (lf 1585320401457348640) (lf 3473693) (lf 8560081976655523119240))) (node (node (lf 1812111379) (lf 30239992635415) (lf 1080992019110461608) (lf 3457393)) (node (lf 119307817394313) (lf 15705260236) (lf 679987) (lf 1490998)) (node (lf 55528894308389) (lf 136904298930329) (lf 1153060609606779068) (lf 55528894308389)) (node (lf 1351139265060569100) (lf 6778806307) (lf 3375413) (lf 1351139265060569100))))) (node (node (node (node (lf 286725) (lf 7449468967) (lf 15369789603) (lf 3359031)) (node (lf 10403111059) (lf 1396180759362191382) (lf 7449960547) (lf 3424627)) (node (lf 7969822186296669536392) (lf 7315497029) (lf 2023603) (lf 126456051843126)) (node (lf 99517145063587) (lf 6376087579) (lf 210014909153390) (lf 99517145063587))) (node (node (lf 13221568645) (lf 7583703081) (lf 1044961022799544484) (lf 3522881)) (node (lf 117110136283283) (lf 136901614280873) (lf 8389501029) (lf 3506557)) (node (lf 2214846487) (lf 6107603027) (lf 7986798679) (lf 117661971955796)) (node (lf 96218610196643) (lf 8389402717) (lf 3252619) (lf 96218610196643))) (node (node (lf 92368641532036) (lf 3691405347) (lf 9076870068535266394278) (lf 3424599)) (node (lf 87421443301523) (lf 105015844192430) (lf 7449960495) (lf 125354526933016)) (node (lf 270361) (lf 990910679573217476) (lf 1153058410315186392) (lf 136354475212896)) (node (lf 101716168335525) (lf 6510338079) (lf 3457297) (lf 101716168335525))) (node (node (lf 2214731785) (lf 169328347742228) (lf 132506789404901) (lf 3539301)) (node (lf 1261025489527668744) (lf 1630279) (lf 9445818464107209818288) (lf 100067638165556)) (node (lf 15235063971) (lf 9076798002144061472918) (lf 16846250171) (lf 15235063971)) (node (lf 3959808043) (lf 141302345490593) (lf 3309863) (lf 3959808043)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 57731139018789) (lf 3506487)) (node (lf 1220629) (lf 9076653869361651925158) (lf 16846282987) (lf 3424633)) (node (lf 3959644179) (lf 15906480325) (lf 1859795) (lf 1523770)) (node (lf 125906229469349) (lf 14698569883) (lf 141304224751857) (lf 125906229469349))) (node (node (lf 13221798021) (lf 7583703081) (lf 61029942616103) (lf 3162443)) (node (lf 117110136283269) (lf 67623924883483) (lf 139104396091627) (lf 3408255)) (node (lf 12819112095) (lf 14698602707) (lf 16712130775) (lf 131955623329876)) (node (lf 127005875314855) (lf 8389369933) (lf 3449251) (lf 127005875314855))) (node (node (lf 630797) (lf 12550840499) (lf 9076870067985174806694) (lf 3244383)) (node (lf 118208171548823) (lf 2621472) (lf 131957436268718) (lf 98967321215016)) (node (lf 2214797329) (lf 990910679573102740) (lf 1153058409375531192) (lf 136354743648356)) (node (lf 101716168335497) (lf 123710025195735) (lf 3408153) (lf 101716168335497))) (node (node (lf 5436219409) (lf 103915996881045) (lf 132506789404841) (lf 3211631)) (node (lf 119307280507029) (lf 1884359) (lf 974947) (lf 117659824472116)) (node (lf 1351717) (lf 119311441764505) (lf 208915598884972) (lf 1351717)) (node (lf 128654538793122) (lf 8302034753247350751392) (lf 3424553) (lf 128654538793122)))) (node (node (node (lf 1409359877) (lf 16040452263) (lf 13134550210374361710628) (lf 3440955)) (node (lf 3556974613) (lf 9076653868811560468630) (lf 68727060930667) (lf 3539321)) (node (lf 120407194820755) (lf 62128917192781) (lf 2023543) (lf 1736788)) (node (lf 1026913085091496068) (lf 68725987057755) (lf 141304157634784) (lf 1026913085091496068))) (node (node (lf 22541666164741) (lf 97318457376912) (lf 108203214782563847118798886) (lf 3342667)) (node (lf 47830433718291) (lf 9224227824150620029098) (lf 139104396091597) (lf 3539327)) (node (lf 12819095703) (lf 1531274456545771588) (lf 16577650871) (lf 125358687682646)) (node (lf 1035923583082487970) (lf 123709890928845) (lf 3227913) (lf 1035923583082487970))) (node (node (lf 148437157003280) (lf 12282388643) (lf 57731273498665) (lf 3375457)) (node (lf 819742003801809042) (lf 1613893) (lf 62129856946225) (lf 116559507521576)) (node (lf 123705863905425) (lf 12618104422856248672326) (lf 8389615707) (lf 138553901154406)) (node (lf 128105521225897) (lf 122610177982622) (lf 3277083) (lf 128105521225897))) (node (node (lf 14026940553) (lf 846776247694688404) (lf 136904835899561) (lf 3375473)) (node (lf 119307817394325) (lf 1794253) (lf 1007699) (lf 131953475846196)) (node (lf 3557105701) (lf 136904298930389) (lf 141304224522429) (lf 3557105701)) (node (lf 1351106279309082636) (lf 1859683) (lf 3440941) (lf 1351106279309082636)))) (node (node (node (lf 4630683653) (lf 3288719401) (lf 130307766132901) (lf 3408193)) (node (lf 5704425477) (lf 101717107875993) (lf 7584194661) (lf 3391869)) (node (lf 6241345557) (lf 1513271052884082704) (lf 8121147447) (lf 1884262)) (node (lf 30239724216359) (lf 68725987057749) (lf 3187075) (lf 30239724216359))) (node (node (lf 92918464454789) (lf 3959857203) (lf 128108608413863) (lf 3391829)) (node (lf 47832446984211) (lf 12685099188) (lf 7584211051) (lf 1245208)) (node (lf 1318945) (lf 1531274456545656852) (lf 25233924214) (lf 138552827412566)) (node (lf 10920688686960707141640) (lf 1826911) (lf 3244303) (lf 10920688686960707141640))) (node (node (lf 11678236816) (lf 1482805) (lf 66528037642341) (lf 3514795)) (node (lf 10330320810210796666888) (lf 117111747289221) (lf 141303419363505) (lf 126455112319016)) (node (lf 2885984291) (lf 9076798002144061571270) (lf 8255135803) (lf 2885984291)) (node (lf 8560118005452542083208) (lf 12986944728738600452128) (lf 3522845) (lf 8560118005452542083208))) (node (node (lf 3422724115) (lf 65424633159703) (lf 1117020816129425576) (lf 3482023)) (node (lf 119309428072601) (lf 5436448837) (lf 13651140118577370775602) (lf 116560447045686)) (node (lf 55528088969221) (lf 1117015867454570708) (lf 1139548160517701820) (lf 55528088969221)) (node (lf 3288719403) (lf 7181492323) (lf 3391797) (lf 3288719403))))) (node (node (node (node (lf 141839281831940) (lf 11879702699) (lf 15772475619) (lf 3408183)) (node (lf 14161207443) (lf 105015777091751) (lf 7449960491) (lf 3252619)) (node (lf 7969822190145161576584) (lf 7315628109) (lf 2056419) (lf 131953610063926)) (node (lf 125905424130211) (lf 104576584825608357357961242) (lf 210014909153374) (lf 125905424130211))) (node (node (lf 10000375941) (lf 401425) (lf 1062975421309026468) (lf 3547567)) (node (lf 99516071190661) (lf 136901614280857) (lf 7315693645) (lf 3539325)) (node (lf 6375596055) (lf 14430150867) (lf 7986798647) (lf 123159530176596)) (node (lf 100616656707747) (lf 68725718556749) (lf 3285391) (lf 100616656707747))) (node (node (lf 1140957189) (lf 3691405331) (lf 8781695141208057757862) (lf 3490135)) (node (lf 100615582834835) (lf 105015844126878) (lf 7449927727) (lf 126454038577176)) (node (lf 6509830169) (lf 990910679573217428) (lf 1153058410315186360) (lf 138553498501216)) (node (lf 92919941079177) (lf 6376087639) (lf 3211543) (lf 92919941079177))) (node (node (lf 3288473609) (lf 103916265447589) (lf 136904835916005) (lf 3359079)) (node (lf 88520954929301) (lf 21878194247) (lf 9445818464106941382832) (lf 102266661453876)) (node (lf 11476983971) (lf 9076798001593970114710) (lf 16846119099) (lf 11476983971)) (node (lf 3959775267) (lf 123709890896033) (lf 3326247) (lf 3959775267)))) (node (node (node (lf 10872832132) (lf 11745452199) (lf 13134568226422340206660) (lf 3522871)) (node (lf 29138736029715) (lf 9076653869361651925142) (lf 16040943787) (lf 3449251)) (node (lf 6107389979) (lf 15906611405) (lf 1859763) (lf 116560715481146)) (node (lf 125905424130181) (lf 9224371956933029675162) (lf 141304224751841) (lf 125905424130181))) (node (node (lf 1122313) (lf 7583703057) (lf 61029808365607) (lf 3195211)) (node (lf 954846693886673028) (lf 1414197357163462698) (lf 139104127639781) (lf 3441023)) (node (lf 14966595743) (lf 14430134419) (lf 16712130743) (lf 136353669906516)) (node (lf 127005875298467) (lf 123709890978005) (lf 3482023) (lf 127005875298467))) (node (node (lf 9664831620) (lf 12148170915) (lf 1908841) (lf 3293535)) (node (lf 118209782161559) (lf 21475229728) (lf 131407344877742) (lf 100066832859176)) (node (lf 6509830169) (lf 1761367) (lf 2056315) (lf 138553766936676)) (node (lf 128104447402121) (lf 123710025162911) (lf 3424537) (lf 128104447402121))) (node (node (lf 82209907429036952849055752) (lf 846777897163571364) (lf 136904835915945) (lf 3285391)) (node (lf 88520954929289) (lf 15436792007) (lf 974931) (lf 123157382692916)) (node (lf 29139809902627) (lf 136904298930391) (lf 208915598884956) (lf 29139809902627)) (node (lf 128655344124075) (lf 9445746397716005191840) (lf 3522857) (lf 128655344124075)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 13134568224772871192612) (lf 3522875)) (node (lf 5704458261) (lf 101717107974313) (lf 68726792478821) (lf 3187075)) (node (lf 102265185853586) (lf 53331750395921) (lf 991351) (lf 1753174)) (node (lf 1368103) (lf 6510321755) (lf 141304157569248) (lf 1368103))) (node (node (lf 22541666230281) (lf 131953275027600) (lf 108203214755541699262988326) (lf 3178833)) (node (lf 30238650343447) (lf 9224218816401005428890) (lf 139104127590605) (lf 92369177608216)) (node (lf 14966579351) (lf 1531274456545771540) (lf 2039929) (lf 126458199326806)) (node (lf 1035927981531652258) (lf 139103322218709) (lf 3326217) (lf 1035927981531652258))) (node (node (lf 1302673) (lf 12282388627) (lf 66528037642343) (lf 3408225)) (node (lf 963857191877664914) (lf 55531042086981) (lf 13577312605488510992432) (lf 117659019165736)) (node (lf 88521290481808) (lf 12618104422856248672278) (lf 1007723) (lf 136355548954736)) (node (lf 6789194545579406164104) (lf 1843297) (lf 3391773) (lf 6789194545579406164104))) (node (node (lf 11879587985) (lf 846777897163456660) (lf 136905372803241) (lf 3408241)) (node (lf 101715094446217) (lf 1925325) (lf 1007667) (lf 136351522422836)) (node (lf 6778331173) (lf 123709622493337) (lf 1153060609606910172) (lf 6778331173)) (node (lf 1351139265060618276) (lf 6913040483) (lf 3457325) (lf 1351139265060618276)))) (node (node (node (lf 4630814725) (lf 7583703087) (lf 128108474179749) (lf 3440961)) (node (lf 5704687637) (lf 136901614297257) (lf 68727060930637) (lf 3416479)) (node (lf 6241394709) (lf 132506252353741) (lf 974951) (lf 1966192)) (node (lf 56628540153895) (lf 6510321749) (lf 3195139) (lf 56628540153895))) (node (node (lf 92919001325701) (lf 3557187619) (lf 131407143526599) (lf 3424597)) (node (lf 47832447049751) (lf 16912982202) (lf 7584211047) (lf 116558433779736)) (node (lf 270367) (lf 119311307530437) (lf 206716307161192) (lf 125359358771296)) (node (lf 10920940892388331929636) (lf 6510338139) (lf 3260687) (lf 10920940892388331929636))) (node (node (lf 1187857) (lf 1387137825643986964) (lf 62129454227497) (lf 3391845)) (node (lf 1261025489527685140) (lf 125908377182341) (lf 141303419347121) (lf 131952670539816)) (node (lf 2886000675) (lf 8191327264458147414166) (lf 16980599019) (lf 2886000675)) (node (lf 8560118009301034123400) (lf 1585320401457250336) (lf 3211559) (lf 8560118009301034123400))) (node (node (lf 10134659219) (lf 1396146124410372118) (lf 1925227) (lf 3539313)) (node (lf 6789122479188201341064) (lf 6241787981) (lf 2056439) (lf 117659958689846)) (node (lf 3557072901) (lf 1008925627905638552) (lf 1153060608667254972) (lf 3557072901)) (node (lf 3288719399) (lf 6913024035) (lf 3424565) (lf 3288719399))))) (node (node (node (node (lf 1204357) (lf 11879702695) (lf 15504007331) (lf 3424567)) (node (lf 14161240211) (lf 105015642742935) (lf 16040960235) (lf 3375481)) (node (lf 7969822190145161560200) (lf 14027432133) (lf 2056403) (lf 136351656640566)) (node (lf 125906229436579) (lf 14967087323) (lf 210014909087838) (lf 125906229436579))) (node (node (lf 11074183301) (lf 925745) (lf 1062977070777794724) (lf 3178821)) (node (lf 117108257235077) (lf 136901614182553) (lf 8389501005) (lf 3359103)) (node (lf 10805829787) (lf 14698586323) (lf 7986667575) (lf 125358553464916)) (node (lf 127004935774371) (lf 6241820749) (lf 3350935) (lf 127004935774371))) (node (node (lf 139277) (lf 3959840803) (lf 9076843046387410583718) (lf 3359067)) (node (lf 118207768879251) (lf 21475229728) (lf 13503521126143666995246) (lf 131951596797976)) (node (lf 270353) (lf 972894631594852500) (lf 1153058410315055288) (lf 126459138850916)) (node (lf 97318121824393) (lf 6376054815) (lf 3277079) (lf 97318121824393))) (node (node (lf 5435957257) (lf 103916265447573) (lf 128108608659625) (lf 3424615)) (node (lf 84122774184073) (lf 21878325319) (lf 9445818463007429755056) (lf 1474612)) (node (lf 15235080355) (lf 123709622509781) (lf 2072701) (lf 15235080355)) (node (lf 7181131819) (lf 141302345474209) (lf 3375401) (lf 7181131819)))) (node (node (node (lf 1089541) (lf 12819226795) (lf 13134568226422340206628) (lf 3359035)) (node (lf 3556941843) (lf 9076626847213796245654) (lf 1941613) (lf 3473785)) (node (lf 10404369013426501148690) (lf 8707854109071898083468) (lf 1728691) (lf 123157785346106)) (node (lf 125906229436549) (lf 1810525) (lf 141304224686305) (lf 125906229436549))) (node (node (lf 13745036271621) (lf 132503030849705) (lf 61029808136231) (lf 3244363)) (node (lf 1237015) (lf 1414197357163462682) (lf 139104396091621) (lf 3473791)) (node (lf 10671579287) (lf 981902380739747986) (lf 16577781975) (lf 138552693194836)) (node (lf 127005875364007) (lf 139103322218715) (lf 3547567) (lf 127005875364007))) (node (node (lf 253969) (lf 12148170899) (lf 62129454243941) (lf 3318163)) (node (lf 118209782145171) (lf 21475229728) (lf 1974385) (lf 102265856147496)) (node (lf 6509830161) (lf 52232641470487) (lf 1024123) (lf 131956831289446)) (node (lf 101716705222821) (lf 123160269373654) (lf 3490073) (lf 101716705222821))) (node (node (lf 10805715081) (lf 846777897163571348) (lf 136905372803301) (lf 3309935)) (node (lf 119307280507017) (lf 876635) (lf 974899) (lf 125356405981236)) (node (lf 3557072931) (lf 123709622509721) (lf 208915598770268) (lf 3557072931)) (node (lf 3288686629) (lf 9445746397716005126304) (lf 3195179) (lf 3288686629)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 13134568226422339960868) (lf 3350935)) (node (lf 46732801155093) (lf 101717107974297) (lf 8389501035) (lf 3219847)) (node (lf 119857371898002) (lf 62128917192721) (lf 8121147495) (lf 1835104)) (node (lf 30239321546787) (lf 68725718605909) (lf 141303889133792) (lf 30239321546787))) (node (node (lf 1188963496839159812) (lf 1466419) (lf 128108608643271) (lf 3211601)) (node (lf 47830836387863) (lf 9224227823600260169882) (lf 1080994218402152652) (lf 98966247473176)) (node (lf 14966841503) (lf 1531270608053633044) (lf 206716307161192) (lf 131955757547606)) (node (lf 1384489) (lf 139103322218701) (lf 3162383) (lf 1384489))) (node (node (lf 1433745) (lf 12550824099) (lf 62129454243881) (lf 3440993)) (node (lf 963870386419859607) (lf 1459212463857246212) (lf 13577312604388730732592) (lf 123156577386536)) (node (lf 123156108132496) (lf 12618104419007622332438) (lf 1007707) (lf 138554572243056)) (node (lf 8560118009301034123428) (lf 1585320401457348688) (lf 3440925) (lf 8560118009301034123428))) (node (node (lf 1543675923) (lf 1499191) (lf 1117024664621465828) (lf 3441009)) (node (lf 119309428007061) (lf 1925339) (lf 811059) (lf 138550545711156)) (node (lf 29139809902597) (lf 136903762026649) (lf 1153060609606910140) (lf 29139809902597)) (node (lf 1351139265060618252) (lf 7181475939) (lf 3522861) (lf 1351139265060618252)))) (node (node (node (lf 10000343173) (lf 401449) (lf 1062977070778040516) (lf 3473729)) (node (lf 99516071190675) (lf 136901614297241) (lf 8389533805) (lf 3441021)) (node (lf 1279039888104259596) (lf 1728595) (lf 974935) (lf 2031736)) (node (lf 10846928735012546469922) (lf 68725987057741) (lf 3219847) (lf 10846928735012546469922))) (node (node (lf 92919001391241) (lf 3557187603) (lf 127008828350631) (lf 3539285)) (node (lf 10256632915856673923090) (lf 105015911309487) (lf 7584210991) (lf 117657945423896)) (node (lf 2214846489) (lf 121510599237781) (lf 25233924200) (lf 126458870415456)) (node (lf 10920940892388331929608) (lf 6510338135) (lf 3293455) (lf 10920940892388331929608))) (node (node (lf 2214731789) (lf 169328347856932) (lf 66527500738601) (lf 3424613)) (node (lf 1261021641035644936) (lf 116561924366468) (lf 9445818464107210014928) (lf 136350717116456)) (node (lf 11208532131) (lf 9076798002144061571222) (lf 16980599003) (lf 11208532131)) (node (lf 8560118009301034107016) (lf 1585320401323032608) (lf 3227943) (lf 8560118009301034107016))) (node (node (lf 10403094675) (lf 1396180759362289702) (lf 7449976939) (lf 3359091)) (node (lf 7969714099905612644488) (lf 5436448781) (lf 2023651) (lf 123157516910646)) (node (lf 6778429477) (lf 6376104027) (lf 8255299679) (lf 6778429477)) (node (lf 7449485359) (lf 15504023779) (lf 3473717) (lf 7449485359))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe228cc7e70d3111de0ee815f03bd105e0d4805a882314b42a440018062000436842ed87fe107a161c69d0ba900be0288262800300bc00086ba855712bc210425d8a3214ea0d1c12d02a9043e18583090ae903ce0d581da802f005c131405d86f220e200bc7f90bf5003e08785488003000437382ab01e614d408480af00ce018c02e8013002e00b400787d705da1c4c12e871705861f5c15081050206054404f805b001a1d9c0d181d5045e08140b48403080e11da1e7c6610a7216b434742ab821202bc033806300ba004c00b802d001e1b9c3eb82ab05da0b0c38942ed854202a43f185b104e10b0e033806500c6004c00b825d0e2e0dbc38a8321066e1fe431d42ab85420414081809f015200343b3871303b609740d181f383e61c5a135c54f094615aa0f4c1e9082d02fe2d580bf108107ce0a8805a8273174416840f380ca005400b801101e6104438f410f8a5214ac17640f3801e00b40088017002601740188063015e04240f9883f00ca0054373871f0bc21f5c311810f05561c84079876704d603f4081808906f214040ab879500b2162c11a40f38fae188c15c81db04e2081c04f823500b600342c581a5034e1e542a5871b09fa14ac1bc80f307ea0b0c41a8139091e0f3c1c38574821f043c37345d789fe10820f9c83f03ba077c0af86e70e3e178400687d7013e040c0448379063e1c5c1ce81f3066d067e0fc819f0ad5174e33d86a08b631d9c13588328b5f0694129828e8b570fd422884128b4b1e0c20942918a060a42208c47308ea11b438c871d08221c6a2cfc1a504a60a22240c209070304ac02d41f38c7e04842d785da833f1a8433d85f4821f1c6441d87c104e102fe3b6865c809f19d4001c69d0cb900060cf806500c600bc02780150026004400082630bf217f42d885ab0c06175c2f9812103f207cc1c0830509020bc400186310b3e16942e285d3017e030408785270bdd188e150875c8be3060c13645ef848209fa155c4a307520aac0fc45a9864e0d1212ec5a9073a09722ecc3df0b56195a155c1210bea19ec2ec419f833e0194031801500220aaa2eec787059d174631187b10a7116a61ce833a85570b1c0f9861b04f71a742f84279849e027c137425d87be1fec31d41e98f461972028c7690c35000e02880030bde07a42e8419f815e06540278051005e00c40cf8279000220c4060882b04f601940318015002600440168003058e186430d861d0b6216a42d5867f0baa17c42fd868b024207e412e838109021744178859f0c6217742d281a10ba6043c155882907ea20f442085e10d75210e2c5854a9083114429c483d864213ea2f0c6e70bc21c4a414c53b0d761b4441f8829107920fe15382a10de920f60ed883b8dce062c38c48398b1a152a41bc4550a7120ce194808888230fd424d844f03f220cc208483583f21054419c5f30cbf1a3432f483180a2000c2e2859f0bde07a42e8882b80ca018c009801110560484417c7f90ba920b6368871908e21c72415c06500c60054008830503f217c43fcc5a90ff117862f083770e3d20a638c84730e3d17862f080a90205178615282a10dbd07a6177810d03d1174631685d1009e000408781e705e1067e0018001017e067c2e3866d0bc1209e3f782c8904b14a4232854290470a8c239854a90431f9c32945e78f1a179a40fc4030845207630185b1103718643fa48198a560da42a3481781ba180c35485c8902b014c17885b910271a5c316481185160a3c09980d48fcb1f94301480f8efa0b42303c6070f0a0b1a406c46f0a85202e1b98809876a0d12403c52908ca1512402c79f05a11e463c882c890070f6431086598cb619622a0c541083a0d1a400c2a50fff0ddc2a447fd87b21a6c3fdc69d0ca91fe630d82d08fef0c941b047f582860b2a3f9c79d0ce919ce3f386728fe3093c051826e8fdf160c3e4c7c90d4d199e34686668c1b16bc30647ed844e0b323f5c39d02920f623f4c14905991f9e35486a68fcb16c430c82ca8fc709b413787e181461d9a3efc6670d1a1ab23eec5610a211f6e346868a8fb30ffc23384428faf093c3eac24d00191f4e25e84d48fa3050c16847cf8d5a1f3634686068f9709240d5828b088e112420282150995190e1aa86ad0d1a190a3e4c6a90c3118062d786008f8f0c941ad47c58bf61a742e547c381420ca41a247c18152029404f800d08061efe21187bb08411ef61d4856c8f770c2c16f47b982a6016a2e0c67f09f5169e02985a70b811ede1d183d88f6b05cc12f47b382fe097a3d8c5af0d251ebe0bc825e8f5b053416547ab8ee61a7a3d4c4750f291e9e11d82608f4b1e7c16547a38d3a186a3d0c2cb0ada1e7e30d879d8d3a1a6a3cdc29f0f330ddc2a34797853215123cac2a30a89199635486648f27149410f819d058e1e4613f878f8c321e3635486028f1711d42a2478985961e1e34587858d1a18722d1c00500a6167434b85b88b4300142d185a08f0717fc3c0c67b0cc11dfe11c82608efb16bc311477b8d3a18ea3bcc3af076e0be23bbc00505e21684342862e8eeb0ed42ba47738b5617f23b8c56b0a721dbe34d876d8d3a1a223b5c6890ed31a742fd476783060624006476588d606ac0ee4763833a10cc27b827e878302f41e0835509f20a023b0c31307420f7a3afc22705911d76136826f013e02943adc1830019) (ReplayFast.packedGroup 6 0x243e23088d98a7206fe46c8692802b06f400a81be87230e441ec433b85fa0bec19d490d88c208ac29f4301866a0c0419b432386460f22324c0050c920f22485c515121314ec34989078efa1fd2191c32306fe0cd21c2c32307220ef41c248bd8ab20f0c2c2431389ae135418988bc920b1564481c4bf0b0521a62958868920312e422148ff89f61ab247ec8cd11f71acc3be87ec91f30eec2c248f788060032248c4bb0922135247ac51f0e7119ce33984d483ef00b407141e183c207da479c05104bd23c615d857c91df1e9c476c05105950346068836091d705cc00b48e985a2239e30c88e58fce234a2cdc31b0b3618d2471c22b0fa1238646986ea91bf08ac16448dd82ea103a06fc249038206fc0b5819504e20a3c04580af01bd236e145828f026601f406a48d98efa229a41fc1bd032a20fa46bc6410b91013e02784d481a303441e8835a91ab02541ce8334836708440d948d38ab2004a468c3ff08ca1082467c2990a9123362ac88ba91971c6c464c51d097a15642c187c9114d231e14c824904d9231600986fc909b1104426844691871564460c2c90f9222ea45fc3f5093605d420787d3800619d43e948bd89760192009c51f002522ee28e84bd0b0522e62dd862505cd0886110804703f122de3e78582916b1da430d82c89167229c458c61b115f1da43da48ad812e0982455c36d0d3919be029866f098d22a61898814914f087c164486f8a4209042ea827f10c7066c0cb886e8f9714a429587348d5311941ff87be8d3b14a42c5869788d2150a34ac0af0ba91a36290827e83b3141c1a240f583b203d40eb4685843a124c40a40c38142031406180fd002200fc02d46838472196c13086818ed2181233dc35d06be14bc175467988021442334c23d047e1682088c6d909321b72061c2590652030c08880888cb708e4140464f847209fa222c44509fe1122326c5310f95185e12087928b7b149c2de45e58c2e17922dac6170b69014e32780528c53193c32645df8d0a177a312c6850c51019634b8064800b1a5c00245b78d2a16da2f6c6250bd917de31285f689f71a3427d45bf8d3a16fa308c69d0c21191632d864480db19ec03646478cf619e22e1c67b0cd10e16354838489f71a0c27d45bf8d0213ea1c2c647070901b62e1806c80a716fc02945b78b6e014a2ddc5bb00a51f2e14a87ca8783149c1e048418766218a409c517108118c622886308023094400845d5848217522dec32101720d522cec5bd00a50f361d483cc85e30bc44098648800b167400248a5897210ca30ac6250c29228e2fc860f8d52183a240c0750901228620181688cd7033c14645c18d521702316c2f1098e18b434b866a913f1f9c343489d8a660344146486b90d615b244dc6b502f21b0a41bc517106d22661e383c51029220e25c844a879b0274441436381960f341aec35d0a020d8a336c54f0ad916f633685bc912f0d4421a4895847220c2449c02d02052246063835e911f03341af488d86420cd22fec54f0bf9222e0bf81730db1222636884590e35221e1908356910b128c24f8748910717f413048818a9e145434d856c8c0702bc1af45fd8bfa180c2b6487f815e0eec1af487d831a1082143c28703b921ee2a785848b331a542cc80048b671a142d9487989fa12cc2ba487786c20d8c19583d090db0a8c13a484388ea210a31dc53b0d121a7431d809d10da1daa3b6c3a30ad918ce31982f08bd30fd422988290bd2103a0e5c28d03960a4a1c0c28f051a08441c0469b8d361db429d468b84e2143c1a345d98bb21a2a1fec5d3081d0fee1fd83fd0eed21d612082c70f1e1982439c4f3066921c611c825e90df02d405885a290db13e419a486b8bc20cd2434c36d0a8d219e2b587f309ad21960d288108cc302e429382808ba7174c33045cd8d1a17322dcc5b900a51f163e280e28fc70fd42184799854e1e6229ec7e30a79218e283886281ef141c1a180f70691218e1f883070685218630e87cd1061217e10281ec90bb06ac41f485b83560a2a2eec1490a7f177429f45eb8d1a17aa42cc46308411ea62c587a88f0b1e142f54857819e0a3a317c62f05e117a600185e890ab03341b04853819a0a32428c29f109f0de42a3484d8426132a425c4670841212604b83368ed71dac29d4847834a0a2a422c76b0a7d173e32d85ce8ef3141420087790ae920fe14780af107b0374163883b8f0a17323c1c3ff08ce1e0a41cc7b1031a076c21084230616008c16f47b982a21ee241ac0cd051d20c6292819d04fd1dae3b58260905f15ac3cf82c89057103c278856a9053114c0ce81bc904f13d427788268ff716ac2bb83090b591fe6402856a8fc71dac12f47c1812e098a320c6a90c811ec60c682dd08451e8e28a853a8f2b0f2c195835a8f07061421046a78d4e1aa42fc475d89161442347c22f00b519fe05383468c57145429c459b8b3618ac178465d897a0efc2c3463d8476097a318c3f5081d188e2a7856a8c071a3434f45ab8afa15e425584b30b5517ee29084bd08ae1d8a2c4c09704c213e419b45878b1213a42c345f58ab20ab22f9c4ef09ea16122f7c213041607722f0c69f0bb71a3431e45d58a420a022e8c4f50ad9019631682f080c7177429d4013877e1612008c1a9057e0a22000c00100ca018c0098011105e047a2d8c50b068916b62ae85ab8abe)) (q (ReplayFast.packedGroup 6 0xa3c04289fd0eba132a01dc1ab007608d612a8856807711b42a487b712f606ac01d81dd0bde136c0d589fd088e0d64147828904a2268c02a823493fb101426547b7835611b4224844306b21434147403b88da15244bd81ab091a0d6414782890a1a094c221800d042a008401d81d709b608d2246c1ab08da1124223850d080e0a3c145800d0266085401d805a81e711b42a481ab04920a3c1458133091a03cc1ac8449088e0854203864d00b60034347803b0ec903ce0d58249051e11b42a4881101de1d9c079448d83560924145828f0266033c1748449134611b40d58249051e25ec06280cf00fa24dc137818b05720ba4224864d09721644390854f091a160c39ec51f0e29123635586b10f3a196413586c30e7a1ccc0a283bf0f6d021e128852907fe1194223884d088206b42b18487091a1444468841f056e021c4fdc02b00190a46294846d0a910a261488288848f145412387a292970c941b383b5129527e625984ab05f1189e0b986cc8a3708e428d853c872b0e541de83d88b330334299836b0fed0ff61fe826a8aa70e642a942d78b32189c16b49f78ba2097a4fac39d0c7503ce14d80f293e70a6c064810493e3041c09481028b4b0d141a1808b05a6169413149ef857615e24f6c171030219a400289eb811e09824f4c25f09ee104a4f3c51708b214e24f2c5190b05278e1b48548905f153c41749e185be0bd44c4492b864a0da41a245518aa224aa4efc44f1391277629080b901261a0a4edc2eb13a526d613089b50ad92766169834293af034c1f0834486ab004c35986b10c1a19141aa49d58b0a20841ec49d3864a0da429581eb0fee034c09a834513a30e1c1e849cf8b2224e24e6c0af0cf519ce339858293970e5c40a49c9917612f433948af833a148411c864f115e18124dec2390efa180430689bd059122de29084470882065425c88b70c9d271e3f388ba938b15ac4e1c5191175270623985488aa7154c2b649bf8ada15ac18283930c5d26f613f81b904bd1a5e2948696937714a4232854893731644237854a936f0fd4350486190c212f411588268f8b024c0a187c504c51e6e296879a8f1714b414e878a936b022c1c78344936716e42dd80050cd2023413049b18a5a0a744d7c4730a8926b614e897a935711bc2a249a98116098a19ec33d016e14424d3c493134d1a1610e8685102a269e2a8856a907712fc25d88148ffb1ff42b640e1859620ec07049a5803e009c0ed444988da11224d1c215058926863f3887a8d47173430e87ac892b125431145cf8b9e1a8a4b7c96f0ca9267e24f856e933b1e74311499b88d215223f1c44f0a3a12f43f149838ba615ba4bac3a30cd9207e237881e916b0af413646778f4a188a069c36106b604d403e80d28caf25d43d643d78c3a0b22189c61d0cae19dc35682cf0b0e004c0a0814f097e12ec2ab8815062622a418283d68c17182c3e686450d5a260a44ec8b50f6921de1ae836110ee143c09b889c8c870a3c05786430b0d2666468897d92fa107a4cbc7e70025264e2aa8992932b0c941a149938aae20524b6c96d0d6526462028510931f029c1a38023020526361d8834491530c5c454498b81720d5633084f906a92626237841f060e261e27384df041613324c2c6410fce260e1aa84f3002526063e4896a92ff13f420f8421021e25f601582de92f714a4236854492f31f2432e497782920274168897580a209824b9c49b09a91ebe11c87ae92e302a415d496f8ef60cd24b6c77d0fd125ae0a682ce8f67025c34146638cc618043d94969825a0f4a4b3c5c10bf121861158861059125961b9854691af0d5446b80dc92c7163449c495187622542213c421084e13fc1a0854892c312bc2bb87fb0a0a107a303c6071061257e151818b08e609c42818544909f0a94427495d8af215dc1d787f892b70ed42c6857892b314b4124829904de15cc2a349578546210a3fcc4ad12351a2e138868b049e09343fc495587fe111a4a9c0af077619ea4a8c3b905f10aae23882aa8ff30b7400647c782820b2a106c227093e1fe20f5c52b06d21f1a0b2c20d02ca07aa347c2310d1d16263b4877b0b11253e1dd813b07d9173e2e7865901ba21fc1ec494d8252034a4a5c34312930d144a3c02905c125161d9831d07e1250e27a85829283092414b828e816f094c12a800c816702dc05985a2927f090c12280048bd305d42f4493d8a160d1a3f9c6230fe6135249dc7690c36237a350c93b09461e04350856a8f5712640bc856b0f56097a49dc4a311b9084e2948447088206c610981b0927314ac1b685428f2f14b43cb4867893e088c43348cf8a5a233a49bc299049209c23e7c24111a61f3c3304385821a0e123e8c89f0a7516fe352877d0fa10fe61dd887a848f227c2c241ff848e0fe42df41bd840607fc0de493583fe18b2499c241016a0a02481c903102924c61d488808437086c16442e58c5e189440a83c705c924be3ce87bc925b0904418492b892e15aa261c4c30b050e961d2849d0ad124a6127800c924f157c48d49258f0e0b22491c5150ed5218e13f8863050105ee019817b0381245648a8442924305343c4491f8a2a236248ec4af0ae914fe10f853e9233246448dc4b505f124663a484b305f1245e37984af0ddd14fe0a1853e922b0654489c16b03790c4e26b8313062e16e2488c1490595) (ReplayFast.packedGroup 6 0x20d2038c58b155a293c2898ab9137611940388aaf1577293c35d4ab98a262ade5588ab306e22ad606682eb10ed2ace28e851f0e692ac628e86c4955f288419e407193760ddc0384a918d7a0e6c549816b11362344277848f1522188a556ca4f053e1aea479c14911e519ae05b866b001927fe0d589ff016d116e38e845b0e312aae16c842295530d9c16c8994954f117c38c42d985b20be2552c4030a2120ae415825e954706b44084aa188c21c7254fc2170622139a142c285088d2a761da894695371b44229871a953310642ba4a978a16123c210476d89d21db2014c34300520d124c5c2510ac214441ff8405080e25441a183450052003417080cf05e60d7c4c58292928f0d0c1a2810f128d2a5623686d0952713bc2fec5fd04bd01c623289bb13c601c2275c4eb0936117446e4a4f812613bc1308773149d2a4635286010f69273e23789ce951f11a449c47458eb21d141b6873a951b1a7438e48f389de23cc1684a8b89d213bc3d542fd87b20bf41ee4a898e7624ac3974a8784a20a3a542c75108ea1d3a541c46d0a520a9c3ff460b877e182a208c29d08212a061bc8a7f8b1a151a53ec09d0f4d1ece05c87b294f71a4c53cc77d0ebd29de0ca868c94eb12f43f9c2270fe51dc628b877094e705642d14a71893a29be1d5856e813302641314a6d8286243244ec22b1139150605482a506ee20043458541030e063c535c329001929a619083bf0ff9299e24c882e92d712f422b82230fe5149e4b586190f1a1904293489d897a209c44e47f3893e1fca532c3f508a61a82531c45307ea153c3504a6180a221c252fc3710a91293628a8a4c94bb092414b82708ccf14ec333868894b705cc1314a5984920a5c13748538a66214a492c9250a71295e10f85dc94ab0ae41374a53833a09f2528c3a311011a36120868c949f18743fa4a4d8286018a525c2390d192926247862290eb050c43a43cf8a3a11441e78630904712f4373804f844e013a331c2390cc6208a027c49b009d1e460ca8790809f208c227804e92bf281c4af805a948f0db41744a4585921e7c1354809854617c23e9c7d3101120a6028877e8bcf179c4144a4389ea09fa141c78d04fb0a0c277827c94831df44b5482b8bfe1dcc3c0869f10551fbe2a787ef11bd28fe28f86ea947b1a7c27b865f081d0fae1bc83ea947713dc275827e94731e343f3899710fe161251bc20b099520d6296829f106928d631b831894671d3c518c8af0e0928be2a78012945b0ba42254a2b8de622ec37848c5918a1bfa514c6ef0e0222bc3a34a27944e28a43a384570e9128a6229845d0e9d289e36c86dd089e1b6a512c71d08ba1c62511c0930286005a510c37105d1287e16480510f5d25ee151897a861b15dc1868578943b1da43ce85d104c1026604c8668833f128c0ba819e895312a42104891865a22424d0c7ad13421862107ca07051605a410782c482db05dc0b685a0941b17cc41849978a42196a480c1951201262e09b83d093130de41538a0c92071484481433d8a520cf23ddc4b11311156e151855a8f430c943d0403b8a6200ea3b1c39b0a9e15b44cb869886270efc1894685845a1a12042c5310109149e293898a8a4b14943b146838a421a0a061c29b0185034629980d08ab726c43dd43858ab60e1250dc29d052100ee14e803a90ab14cc42a485987fe2162224c529089108d6299823486cb14cc1b24a1989fe1efa4f0c18f13c2107a50bc0a5142b06241384a13820201bc0214a118a060a8c13847e58fca193a507c19304e5283623a85910a9526be15c857893330ecc17c49558e5a0c9439c448b835614c41bec46712a90cf61ff8441109a0bd4243899880e30ffc1be82e9088221342458487083e0b7419e404180e201040ed495f84a206a415f828a86b7143c1ad482382fe126c40447bb88e6208c4d7818b12be13fc103842308420d043dd42078012007c4d2802903be108c10383ff0369278e29589e290cb002c4324a0b82620b12504c08b0ff90d9619680cf06c9281e1478133051528162a7858094070ca43b3850f04e128063ce838f0add260e1a3834505a60e3c4c1840c86130d1c1a2830905c127fe0eb802103b921961298864908f094c42349fd83560a3a06ac49f0c45020e04180d493bf14742628582934706340ef47fd82920e743fe496f8a9e12644ef45f1849a17c247fc4990fe5190e04a864291db0ae4474870a90db06244364857848223fa333c79d0ed9190e1d4886a8a471cbc2c5872a82b70c8429183bf02b612f40ca864282b712f428f815b0cce1ab432e480987ea113c20747fd92de0f623e2c6990ad91ede2ac89d483f70e744ea415b87ea113c219412f829e0ab40ad81fb0b45035609780d48f430d9c404475d84a606b414746a38202007c082448d88760baa079c3a30a9e05243d040db91da098a038c1d700e2076a01dc1ab08da00ec06d80f30516143424644db813a024c35e40f388da03cc0d58215087a12361748446887b25ec0d5846d087a27f424684db03b903ce0d580f281b700ec0d580db01e70ba422440db83560954145828f018a04cc057803b01e611b44bd80850b22162c3478765005a036c36086ed03ae05ac3e240db81b61bac2f786f681b7036c35f86c90bdf0efc1acc149028b153c1d187fc81b7051404986a301b5021612a828b042a))) (q (q (ReplayFast.packedGroup 6 0x1c2a075c29b0a5a03aa577c377126e062c38982490a5a0a6c56b87a90e32056e0ad871c81d7027c05280eb0b5e00324c7c6f10e522b2439a412b8256263c162412f8b3e0ddc57486e70e260efc097459f923e1c5a008c29b002200f401f800d00b60b042cf4aed8cb21a42570cae10d212bae19087fc95cb0efc38a4ae18cb21faa48fc70d0e3d15fe20b8288886713c42bf8432825f0e740a489d509e604ba0fdc1fb0e2d1b3e22c891e83f71b443678ae10a6a0dc4296837703f6227c57283bf15ba0d643974add829220120fdcadd0a5a2b1c385855915d20efc0a481fa95d30dc438a4ae78152295c3944ae5852e0924137826d013e0294075800d02be250252bc45914ad2b8652c871e958f0a5c12482b904de09b4075894102be1e12367c6cf0e2d21ae1d4886a92cf259c31e46cf8d9e1b9a0d9c251150e06cc1464a5d8bde1ce2476cacd0e291b3e36886cf002e23b41b88acd113d23b6396836b159a1ce244fc73906ee1c8a367ca5911d9118636a86cf08c2234a3c3c7890f45166e37589f50e45118644f87a285fb0b3c17e83dd0452166a189c22b08c20c4a0a2cac70d2503be29880ef028a06ac4a080c50ece14c40d5894101d6297210ac215145905160a287870dae29f60df87a289df0ea42774a5982ee1e8a51bcae104e11e1615c8adf14b107be3c286e081df28dc14d81ab028a14c43c386ed0a761a1c349860f0efa180453e82e9159e1d0407781ef0e1d03be14d8a8701de0b2c1648217043a07543b5816b013129f6066836b150e1c9453e870e95c71a1c29b4a37828a1e1c476c6ed0dae14ec349877d0c02086c047816d11d30b2c3b5c13d028e16ea0b6c16d0131023e11f808f0ed51e9e52887208f0f0514386c1770a75026604c825e82ef1e1c48840798da61c3411d8559059618f43d382af059205dc03c41ef8476156431e82ad03de0b223aec5310eb905060a083d8828b14c451b8249052e05140d58941018a03ac1bdc76704e1051651b88ed0e86052436f829704920dec396836b015209bc39c83bf100a05143ac480585721c2c10f88e886f71d0c0a486df052e09242988331073a0dec0668941051a06bc0d68adf04de09c457082c505721d642a7856d043e2012570c055025603f4010804295bf027c052800c91db23b438b8abb06ee0dc456e87230bde1cba56ec37115b71c5456bc7630e412b1e0a4880f843e203a476c71706ee0dc414b82490e2a1c4c368871d077e0c840a4839d04561ff41ec808b0caa09bc3ce88ed0cda1c8251bca37158d2b3e14d81ab0a6211ac223850d051e281c0778764946f10f438f4a21888e11142028a36887b0a6c0d58531144211b421e4ac7958e2b3c3738ad70e2d2b6639d8ac90e5d2b5e1bb8ad58e261c54564c3bf15911e1636a87630da506f6316821b0f0a06f2569c8df00a3014431e433d88ca0cf23dac7b5114d2b462c58544959f1d0c56387390dea2b3436f48e791ce2442566c3bf0292087c16887b58c32186c3f387690be61ed2565c6f50e5a2b26190812e91d7087c475486b813a153c1e684f910d52b1e1b886df06e21bd41b8874306d61cb400bc21f02e6052404e8016958b09c40c4830895870a64467854708d21652560c295035609242038183041d2afe2f8826f157209b24c8c55d1321293e2038a4e957b147c3914aa380162a8a55dc4690b161e5a055c0a30156003251fc071147d04be04e87fc80f301e409740718a2a01c233fc2dd0cfd2ae6013800c956f02dc00681ad05152abe2908708955b147c39b4a938a3a1d4a548c51f0e612a2e28f873a94bf087416447658d1e1d92527c1ad088d263e02b8156825f0504097407180e2215249dc51d0a421c0a42ac5210df11b06290851f0df90f8e29086b880e301c41f1871e8d7f0dc450d43e38a261afc360893b039b0de450d80cd053a10442a382eb10aa0d7428783e3106a0734082493b80762aca35fc29d149e144c35f86c106e224d606688770822226e23682ea8d83293c01d8ab08d7f0a742898ab308da06ac3608a1b144210f622384450a1a0a3c14580c5042a10f235ac47f126913be3ce866c80e31c7c0388aad11361ad41bc84ef0a26151a277c07111362ab435a859106f213a4277851d0a3e1afc49d875305d616641e6872892771b44038889b0b221c8449d8a8b0e3924ee038889b155a1ad41bc89bb0b22147c35f872111e613a427783cd0e4d23ce066898f13c51afe55987370e761b544dd8a8b0e651ad652786b515621b2428f86bf06da26ec3618a8b0d8e1644234854a913701c452785130b1a2ab44348a7f06f21b0628f86be87370dc42a340718a2601c455685450a8e2aec1b88ab308d2201c49d4071949e144c5568ab70a262ab4038859508d21b0452f851f0a2611a43ff873b0daa1cc4391839b11362a4c0bc87329137147c234851313760ffc1bb8a2108821c8c26c839b10b205ac54946c188d2293c35a86c10d92147c35f89e3152101c65568a4f0a26162c038889b15622acc1b884790a91226e038858b155a144c44d88f306e203342a4813790ee10ec41a8289150e143c05b835f026e0b1402b81570d4523ce2c5807111e524ee277851f0daa1cdc3998179127523ce28f86d50e621cdc399822b02f223ca44dca4f09de1ad4363889b127724ec12f498f864a16644c7843b016e) (ReplayFast.packedGroup 6 0x60c0c58a6b0611004600b820f007e10d4124829b01d60b442808011013e03140448101024e055a008c53300221c5c07385230e71039e38c87150e36114417140118a6613fc124829b0316100c138808b01ce0dec3a1873f0e82004441b870f0d0e1f9c466437b8e2a0efc2308aeb0e510b4600b820f007e10d4124829b01d60b4404f80c507020402168c017041e10d401e8249053600342d780e706f5083e21a8249002e0a6c07581030b26083c38b829b049214c40d58a070eca0e54174864d089a250405781030b260e7c38a82d115c5164e0548271142e1d6a291c3bf04920a6c3b3872d04e20c8450442b1877e1faa107c017086a083c38b853305621c5438d84618e3e1c7422a82e2856313fc124829b0562100c38d871905c6114438f4403831611c413880a50f7d0ac62998714841f1c5c075801705360bac230843502060924291820f0e321c5438d815b0e25083e124829b031609c413680a5001a06944238403041e0ac40b445238536040c12485230b261d9c0ef4103813e0314081459385361a3c11880c9070227ca291c44d0e2a0b8e1df871f0e260b8c3f5443581d6005c2cf8a1b0e2e1b9c00b829b0b3e14b407589c1086a1ffc23a87190e36208c38e4435802e167c0758ad5053614b449a439b82fe098a1acc4b914590b8e576853685a30efc4c2404f897a013a10dc7890a7104de2cd854680d708ec4b340178e2e01ac296829f01d6005c4678547026e2b0c2ca846f05d613ec467844d04360efc1ac872084371cec2a7873b0daa1cd44db8732826f01ac0758017026e04ae296829f049202a44ac8a5504e20d2c1a2802b065200340af8a0705160b1409580570086041a09bc06b01d6005c09b870b0ab214b414f85470b16086c1ca82d10e29086e2ac82eb09f61b4410d82d1877e004c35886590fd61c4a10dc7350e6e2334115896c826f0924296829f04361e1415c8561086a002c463816302c20b8a00bc6d10dce01ac00b80eb026e23b20f7c2cb0c32186c3f387690be6097a09bc29f11e60b4200bc017026e07bc00b8523026e005c2c9413781d601ac14f8137002e14b41cd859b933616522c9c5930dee1d8c37545938b261d8c56c459387261cea291c6e907261cba09bc0eb00d6005c2c98adb0e25005e36880eb00d60a7c00b852d0a9204dc56a86e6826f14b414f80eb019a04da00bc593131e14b414f85470dce159c00b8ac90a4601e4359865c802f005c391459385d613ee296829f08c3033443b406b80d610fe36b8a7d0e85026e3ed87a280d701ac075870d0ea21b7c04d8249052e0e5439c839f015209bc56e8593072a1ce414b8249015209bc56e8759077e05241d1821f059a186430d86210fce1e7432c8a050ade09ac1ed84b9091e127c3a583110eaa118c26f439f872a1ce41df872d02920e741ec86530fce234c385821b145e1d621cac29704920e2e066832f87f61d7456f421b852e0924298878505721584136800b0012101c0b0821b05c7144415a838b065d026e035870d0ea214c436f80eb0dea026c198814907261d64171870b0ab20b2c30c87e711a6161439c89550776223a1c9c23f12e90b8e12883310a620b8c39c8955019a1fdc3ee843f13150b8e1df87b50de908fe03c86a481371c3404d86de805f05cc01788a68137026c396421b819a1d74006419984ba1c520b6c8e10dc9059e407869280d701ac3a186cf0dad01e63be860100f202460b6823f13d501e610d88e880d701e4035809101d610a4198839e812301ac03c842901d60b441c9406b80f21184054806b072a1b7a035c079012210a4075819902ce0b8c52b806a85c71b5427d876f13cd059e1288533019a0c94543828d03660d7c0b382c107a21594288419980f2118405480a1014e022c048859b05c61b540cc86ea8b37094429980cd064a2a1c00681670fb91186230871e80d701ac37044fb92ea1cea230c0eb012209441fd8a5705c61b52218c7a512e901e603c808b012210a4075843508621ce4534872c886303ac2148091086a01e423086d308622b9c374446181d610a4048843500f2022c2308a690da9118622c81450a7110d62998ab483f70ae41364079812203ac0fd80790e1a1bd4396875904920fec3b1873883f7024407580790e1a1b7c37a824907f609bc56e873880f310d403c81fb0e5901e64fa86d300f2279a21ac25b012203ac12883fb08621ce41df8aca8863096c171859a87f714cc066810300df04040378380873f1c2c39689110c321f9c46982d10e710e560a486f5011623aa048c0910e3d0e4e52b846080f31a4c300877d0d0e183c03c42fb8d121e744ba40918122295c369842901d60b8c36a82d1819a0b42171c1490f120972168c53305d61fda035c54f077e097444086870d261a441cf83930fce1df432c89df140a1f1c2608815029e0b4403583dc83330524475409b802e1bd2048c091077e0a5c1988acb077e2b8429d4091852e0cc4048859b0e71024614b80eb0a66033427d86cb0dea116429d86870d121a44332877b0cb205241ce87eb072a0f7c1dd835f06ba0c7c17183350666024404d82fb07f610d4218819909821dda1c8c3bd072113ee4fa81fb802e1b7a097c4fb0c25014602882ca81df11d456840eb8e2e167c0fd80ef025e2ba41df83770a5a03ac577872915ae2b1c0a4839d0f6e)) (q (ReplayFast.packedGroup 6 0xe4e150837b8be22b7c13a826f049e1d9a136c2a1031609b21b0c63d0d4e234a1a9c1490edd0c4e30e891085fb069c22342e3854200f450b81df03aa12341ad42d1865a031c33d42b3813e00320b7c66902de097a12ec22b14cd091e45384ef0c35005600a8716833310cc2fd41618a5624ac17581eb06c204d44e8415b81d609c209bc2590a2103fe17484448087254c2c240318a1e0ca4011c24504e1005600a802308090056011801502c20bf4008803101fe010c453861901e61cec3c383bf05a1010e00880ff064a14ac4538619008603cc3c340ff81e61c2205dc529026d00c60088023072608e445889108047004401886cd02c2005417e80230daa02ec3658199017b239c38540bb877e1b340a489110fca186430d86210f1a1f9c3b48659132e004e0098587017602f42aa8557040621c43bf8159003216842d1862f07420c541ed4023829e008c365403181fe00540b082fd0022056c018870b11ce1c52022c24110621e340f7403183321bac37183bf1222186430f862102921e343f382d10cb217cc00985870d5e09fc14085550aae12fc1158197017602f445483db074220ec31785a1008a00c20ccc0a90dc9056e21f815a822f0acc08b82b482b703fc0088acd0df903fe00a816105fa03fc0a7c52b064a02a4152878912560d1c2b982750fe209bc01587d481ff10c437340438f1a0b4443f8a52804714ac19281490596186430d878d0ed2265c3bf80af01160d7c4958347070e0f4402a812d01fe008c0214145880e095c3ee40158022056c0a2837b002a29743ac40158c0e036400a814f01e61cea0a7c3bf04ba091c34387db09ea1e3432087e704fe0f040cd81770626053a0a2c1450da105de1df825d048e1a1c34884f509e615542ab878d0c821f9c32c827f07820d4c2c383dd040610bc0cc4145828a056c248816105fa05dc39c86f5077e239c38588a705c6052440280a9077e158445386190c421e3432c84350fce0e3c4a880130b0e17cc1ed847d0aae0a0413f80bd0336066221ac3450af215ec1938596833322a4263862d0ce20c542d3417782b605dc0cc414582b6004436680110dfa1c1c0a2825c880b03cc370415b82b6101220dc78d0fce0a044a9887a880b1e9c079875882b7184c0b082fd0922004420d83250e0e1bd40548149068a254421a874b02b61d44297840513220e043858559122218643c687e711f2180a0adc14901521c1c229815a886b0c94054834512a2157433f87d70cf214bc3a8843502b7087c30b815b0a4b0ae4385441b8022058424882fd083606fc553853888371be406c8015064a19fc0df85390dce02a41a2834707620b643fc871b154214bc42c8991030e24a200ac01513ce106c343439387261c22291c38f11011246218870d0dbd10c6008843f0df10f6623283ff0a5206c442684ad11a10ef6305865a82c30584368432b92221f244664317873a05244ea84f30d5106e62c385850aae20ea0b0c91f05fa052426281610bda10c439741618e2606e40a48765065605843738523073a052411582cf0c42196430f86470c321f9c3c683bf0f960a942a4844d0e3626ec38c849107860ef43b083df062e22a4481819b148505861df83bb033a10cc3798737054a14ac44881610e161c8c488432b82921d94373858b0f1214ac2cd41b98e2606e419583d90a472a343a743d9873a05241158803059d0cae16881ef8c32229a0dcc1b9073a05242c5869d03de14ac29141ef8f121bc4168865307b106e60a4823912ee07bc0dc87e482c3158412582b90e7e09b40b181610a220acc15a832b022f04c408b44338866149427a88308a4b12f422b88bb08661f7c2924789854a151a3c3c7530a521bdc3a982a5026d1e164de85c38d6621ea219c7cd0d5a18242e1819d08ae10cc45d46af8de21a74379421385d2084a2fdc4bd0b0e1acc357860d0b8617ea387c58b0e1d00c6018806c8edf1cb437a8765813a1d8e41482ca8eb703cc397416782ce14e22cbc9f90b2d1d0e11282ce8c0708dc28786030501167e101827e802b00544f3443f847222ca033c06707bd0d6e281835a85fb167c1bb843f0da2167c1bb836b02921c7c38a83bf05f9167e2cf87168e7f092c56f8a548e471e3c346470f88de2582372c2a508c11aa62ac87fd0e16022c230461382921e1c36f459f8b3e247a303c7090bde1bf22f6c149073a13ec390459f86e2166e38985239222188432c8ae50fd513ee3d2866c85fb243429d82470d261a442aa85570efa196417e44c580221be21bdc6df0daa1b841df837a842714a4232821288c3092c52a437b8a9e091a0a7c14f06f510d6444871e8363111c220815f0361106e332878d033a11641688a531476225a1cfc41b0aed0e0612587dc84270ffc10984470012057c354437b848e161c2aa866e85c71864168c78d0fce283200ac459002909160c781870019005634985ed0d0e1f9c332878d033a20c45298525048a17cc26283c3018217142e3893f0b3a08a400a415b833a0b3c303861d046e17ac489827281d70c240158346802f089c031401181d6005c14d8435041e004429689c11436233c17584fb0e321c5c23a87150e3614b4389824902b5083e124829b01ce040c2c94011886a092400b829b01d6083c01e803f01ce004429881ab1282257c0628ac10019039e01e80a904e2) (q (ReplayFast.packedGroup 6 0x66603282430b1a0cc40cc82d104b6064435d8379048e1a7437c87190e36084e44a86810f5d06462c6846f095e273c3bc82e90842107c01582df05ea0edc3dd88790426293c0c842d183320194121858d06621aec1bc82d108de12bc2a1877912fd0b46121806506f21a7438d80650b1a152c3738719109e13f410f81750bd20b4424782410a4a15da2a5c58d048e1be21eec46f095e273c3cb87790426278421043a18ac20f720ccc199013a00ba114c5b5104904963d785f90f1a292c0cd8a1f0b0a160c11481250cdd066603282430b1a0cc42e281990b8e0e842a585df8e3a218438d454b86f2163438287030dc62324152884f0e16152c27e839f83f60ae41cf43a18d8e0e8435c45c784260db441241998b8a0194121858d0d760664294884f0dcd066623c805d054a1bcc37181990de1171603282430b83163412386ba8487090c39045bb85ea1eea2dcc591048d16de51c85f8848f14b44284243848e1b420d0c5bb0f1a177c330827d048606821ebc3210a9e190a156c379054a26e206fc3d70b9a17ac06f415d855a05740d045b5948e0cf22d7c227105d16ae294846507fe245446845a39176167653c86b28b37007433445978a9e0e941648a5f059615b44d3822d027e272a2c9c6ab0f3a03522b9c123049915a624f882e815b289c05644fb89f61c8228cc457117d13ee2a784ef91c613963cf87bc851f11343f9420992d61b420eac22b118102b64db8748803f0924145828f140e01f43b381fb058a02b4104801f03a913160fd870a89871c541908642898326940204491867a291c4dd448d83160aaa0d6c36f05d22b3a010c1af035a1ee40c98021020d0aae2c782aa88fb191c21f43bd86f20ef2217c379085e140c50b871506421be4390871904f20fd42ac885711990ef60c5847313820ef41038a10877b062c23983bc887f089c4b941cd8a5a0732087c4fd09fe163c23884af0876043c076443b8b1e11c42578779083d10d62a485470b2211e2219c379137510c61bc842f94fe1c82216c6df152a0de42a4438b84920dbc1c544078a5a0de44e044058a5a0de453f89bb0ea509e638582b904f217c400643338e321c5422883210a6e1a1c34986890fce1df43bd858313be1614260814711320e9c16a833287bb0ae42d58577075e27e21edc24906de14cc06683fb0b5e2b7a0a3c1470e850f4645d892f0d550aae2578779055502160d5846d0a5a286c1b68a470892288404289ff10210f0e2368a1b148e1932040c38103f611840408ab8878316442348796877b28644e0439d8a62216a1c8c78d0fce1a34480858283f7092c0fd433b948218fa196c54f09ca139c25c848f0b0614642b4406580ca1c5a11ac0b9107905061e486290bc5019e12482710312060c3b3866b019e0cb411a80890422282a032c317029a02541ce891100ce188432c814d02820192033c61d0c42173432c806701c505061e1814113aa19543bd887280cb0f7c1c886190c361f9c3bd8873067601921a7c93f10c501961a780648637062c3a54065863618dc31a80650b6e155426143a183321b121c9c249053209ba1c2ca7b0a750dee2da8638869f160c1a7858486b7050c1d484fa86a702e41de434f878620ea18bc0010d750c5629881ab0fb1093600c865b00ee093217ec46d080e0bf2168c5e71061093616482cb049a193a0fec1fd14e5093e2a7878d0fce093c32d834f10f50ac62fc86190d3221c416481f10c4509d6286827080db153c036424f84721e343f385c1149610b42c141e585920b2c52f8069027a0792126c1fd00d229ca0abc24f013e09c209ac189007a077c0ed82170f2103b643e82de81cf089c461400180021c5a063c327131902f60c5868a8003000407987208027278c0ab88188003000400a8013017a0ddc15386e701520304281850f0f3227041a280eb0ae609d2060c0a90b260ca407340bd8562000405480150542118409a80c114b202f439c40c1854202a419283450762031c18a82d1062e140c126835b06be0034076818901820754175843b03bd0c5e1508592862b04b41e840e784e2062c56240c7854202a40838101007a039c06387d48563004c1d041358026000400a801106d61be438a8149026a0a8447381778a4a0dea09ac1770de9004e00080150022247c1bb82a7001e1be40a489110fca186430d86210f1a1f9c3b48659132e1c541df8012801f003c192852b03d61fdc4e0813507a20bcc1d881e7929226520f2c5b90b7627b404c41e3854e0dc429581e280030794000875a83cb00042f641e38f1215240abc4750b29030608389f100ea055a036c239079900060008712801f226c0074005844e126c339400180da131400a8001054e05243b280c110860a440f18005062e0ae41df870b0e6e23f439a40058dd61bcc00286f083c70a9c42181490eca14ac373854913820ae4226870b0ab21c7438d8719044e042e24d89c8818305243b282a706e21b9c572831680db000400a82a700da202413c800d014a21b2036c4c502921d9437340058cba2084158400180021c343964001898a0d4c00a80d907260ae438581490ab2090447389110c32187c3c6860f0fce0e142ea82af0bea22f408581e303ca079c06085c50b8e0194002859d00960c54000822500d90d4e1a983a194b21bd21a9c4c513ea0d4a0a0c3c30281) (ReplayFast.packedGroup 6 0x1ae42948807104a291c1be81950386193c15588d10c0a0e7c364406d82960204002847300ca0cc4036858d12c60d5c4d88097022e08a41bd411783ca163411486f0812f163411486c480db07e4032808100da03640a58753010a1c243ab8181012e045a0fcc06d0302025c0a580050102153c0fc82c70efe1ecc2fc87730f961e343f3861d0d3e292c2c18597032a12e43ec874e858f11cc381870507fe127c31186a50c0222b43e084f902d60a420fcc06d01b2052c040831900c90606036814b01020014032834f066212441ad875280db052c002808100ca0cc403686c9058e1d4a036c33100ca0204002814b070601b40fc813f05a20ef40c0438383f21c0c35c82c7854e12420fcc29d080e060624886c4829700140408065066210a40c0859102960aac257843b031a1de4163414b80ca00140c089cf010216443c58989029607e41c183970f661cea1cbc14b00ca060404089890b221e2c1ad81f8870702040a58065030226242c8878b03f21c24040806503021644002878b139e0f5c37e42918842108c24782d30c461784424418180ca02040028473030216340a589b106ae0e0c4b1829087070cc436386b909b6045a1abc2a700b9060638e81810e410b962a788bb0d4e1dfa0fcc1f90d9109d638284070d8d052e2148081000a11cc20480650662052c2678591038209d448b843b0ef221f4163c5bb05bd09d60328081000a052c0e086f713120d6c35b41c18b22156a0a5c081000a01940e0814a83cb16342ad41c18b1a26c423989630ab61bcc37586e3058e0b4402e86b682970204002847300ca052c295836d0a920a8c13a82d082970194040800507060e840f281c10df21c8405c83210a9e22ec35986ab0d621df43ce86450596297c1d2866d134e16f41ab814b072e0b921d0c42907060b441d086f70de6153c2c98a2a87430cc41de86ba873f123c4ce438388e60a7420884070e421aec1b6854f09850d3e151827586b61bda020c4730546062c02084c104ea20e20f2c73b0e6e153c45d86b30d561df43ce859683830d6c3ab40d58a560db42a440058e32019406a8081038211d44b1858d0f1626241c180048383001406a808100ca07941a781c112c611b438d41c180ca02040e0838385221aea1bdc7350f661c0a0e0c379054e07021a7c58d048e0c66042871a83cb00140f2871c800b019406a8081000a1b9c2c6897b0e350b1e05c82270333050c04a883c800b019406a80810332001423a89630e2a1b9c2c6878b0f5213f437c80b90286025406e85c90b961e343bd85d5111a1c2c1c789ae800b01942c68081000a21a415186e6800b0b1c38a86f90e3a12f4227800509ea198423e8608858f01942c680810a5a0a742a2844d0dce1c74113849b0fa627240b585590989066603280d50b1a0204168886903320b1a168c2a705a10b1e032808101aa17042b382c685a30a8c35b42c78d761b9c38e82a7085d035606a872085231be43d98714846b16dc3bf41ff8f1a1f9c13e8583032a12e422440d581aa0d6c0ff42218b2226b20ffc065010206664c486ba832312640b8c62303321a9206ac0d50e3904fe35b86f106f20a9c14840d581aa0204032813f0e9a1bbc0b880d9012e06043a380850e021dfc3b9861d0d3e165a0c0c54f0b4505c62a7808100ca1b0c1bc82a705220f443a3413f827e1c82042c29d010904fe0c884990a9e188c34c86a50fce1df4300858305920b2c25f822d027e1b9c3e0818102e226ca0c8c08103220a9c14e86c90d6e07e603686b88323020403281910d921bdc1bc8291009e1d4a0f2c09d033218fc35988bb09ea13cc2aa855704c21dcc30e82c9059608b410e813d102a0b541d3833883331df430081e4832305ec04080650e360a441bc886b0d6d05ee25e84990a9e279431140d58e3a05ec040806503221d3411385bf01a906460cc82a30a6a0f540c88753044e0f0c1488143012a1c2411a874482f702040bd806483830a4438d417b854605ec148871d03321d4c3a382270932064a0ccc7210e32065e113896e832720bc3a94191893216ba0bdc3790d7502c60588190822f20a43af408181021b42003c58d0ac20ae42bc8577061a0ebc003407f8a5a0a6453f40378b1a1b0c3a48747048e2184380400b82ea087c22e849b114e186c30e861f04f617ac323822103f2070426b804905fe00dc1bd8318800f12dc244824b056a045c003800b00fe283a040c19902860664040809711d50206032824301021b9c06fc58d066202c4114871b0e3a218411588c30df21c2c3cb82990ac20e7a058c58d07b902060cc806504860204373858d07421c2c05887188167236c013815f032502c62c68143012a087c0ba82c70c3218743c685eb01621be4120887510621c54455871a816314b43cb82990492113441f40818dce1c741158719144a066403282430b1a0f5404086f90592186430d861d0c3e1e3430787e7058617ac323817b01661c2c2ac824112661a342ea85850cc20abc0cb80b107061922059c22b07aa158415c85790aee0e3c2478143012a135c090806105fe0d3c51a40818e3a08ac38c8a250332036403282430b1a14b43cb829908f221a421487150642037c1648033006a186430d86410fce02043858559120a07fc2c280b3078e22e4443408184922a8c23080810872236a06fc22b01bd))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac054837511fe09c43a5818f021b09140628a13020502b635d84290ace06dc124825b00920434056826f04e2061c15e81b3018a0912056c4290a9e06dc4b580ac821b02a44b5872a81bb16444b240cd814a063c13840b588be236204fc9310d91025602486bb0d9e02542a78720812b145409f82490662025449886e10316025e1148271013e23dc201409592621b84033c51500ca0c54199404b88a2128c3b840498e3e0484290851d0a26005c02586b70de61b8c51f86f1053e0122025c1210a42012c15282990d71012e09085210a3e147400b804b00ce020423488cf0d760dc439e40818a262ac455983710f12164455a406784921b1c39b874f019a0dc4197405380ce18640a382cb059204f410c85a700a6194433885e301021acc306861502b902062c18585098e0bbc2428483079217d4190812e80cf09043c6860f0fce1a342fa8583040612140ae84c70bca19c2025c51307c61c1c49d86c10e0a01261b8899a803f14c40d58292802f020400f81430a2a005a00fc04b0102025400f806700e20014024861b0ed21dfc08b870680cf1bd4002851d0a421b8c01d86f080930124040404b8102050c00f804b06ae2434365404b8102007c04a81430096001403886e680971bd447586de8093050c3f64047852a0e7201cc2950a6227f200fc227010229340d0842901ba0d3400f80670e0e148403283d5010204cc01c870b048215643fa86190f1a183c3f38933055e24142c2810d0282057201cc0810286089c16786190fce020400f80670e0e050c04a82cf0c3a1734071861b0ef609ec1618199016a025c15c824b01ba0d34290806507aa04cc08f8047009601240dc83230c9616cc01c41a1803e019c06e834d0e0e1d441138081012a050c25e852100ca0f540cc82cf016a186430d87e70ef622ec2c384f30aaa155c191830105e1037600f80670e0e04cc39c81cd0852020405c83210a42050c04a819901ba235c116821d0b920f1c0d041cd803e019c39c801f00ce1c1c04080b90ea212f40e685c901b90736290878d0fce250c330406790aa001200fc081039a025c09986df052a050c11380d90662078416787390c3214cc3f381ff0356007c230806683ff0a541248751097a23342c3870b07760ae455f82eb06c907860408097039a04cc36f8227052a09240a1809503320b3c30c86650fce07843a8853110b9078625e88cd0b0e1c2c1a881fb0fc60c6a0e6c133000a147438d803b0da104ce040822b149a04cc42a812082670204536871f010208ac04b852d000a0a6427681cd056604cc38b41cd8e7a0012099c33b11a9025e267813f00e21474290851502661bd437186f1012e00ec3654133899e04fc28a8521026624ec3608707039a1b34236897b054603542ca41cd8102133c09f84e90a4204cc27787088267133c09f85150e3e133c04b813305561b42099c4cf027e147438d409789f602060f080710dce078429086f903c2145438f81e10d760a5c040851f05a1020635d81e10a2a148428f851d00e2144c04088f50dea1d4438380cd052e25040d586df066a04ca040c6bb03c21454290851d00e213a404b86f7039a08ac040409783c2148437c86bb03c2147c28e80970d760a940f0851f099e08ac15a81fe85a3144c5408715019a0dc4168839505d50ace1b68a7e83c710f450d41cd80e21bd437186cb0de21afc51f40978a26073401d86d5012e0dc456141cd95661b6c0e681e2826708ac0db8513099e09240ff88f50ea2214c06689410eba06bc56f8133058907fe15981fe8423201c219859483ff09242898ab310a620d41b882110f120b142ca82eb03fd0cd638f82b584560ad4159c4e905660b3430d879d0f7a1c82159c13b0e2a03341b8875d02021a8c15942b5849613b42748a9315660ea43de83710d3e0fec2ed808b06690aae155859512f50576120855902ba1a320f0c75f0c3a1f6c29d8121800a1c7a08fc5610242047c1c781090af60ad424781e08447088c28c437b8a421e121b1c0710fdd0a4614f8290826b0a8409a42e380e228e20c4c18905c504ce0998a3686af01c4484406b80e201aa1a7c0710fc90c6603889bc844301c431d40858442021218ac29707b5003e1b4800e849f147c12740c185420302047c071011d0bf62988ac085bf14c455b4207831a081a168c53310ed0b1e038853c85570f041e1429186e223ca130c29f080d040e14b810284530a8450b41ff86de0d8a0fcc52905f9045e3af82270c32186c3f3876904c609840bf84f5104e1d2c45d8116839f14c43a841c394f614e20c0c0990b36098206ec143012a03720a5c6870d261e343be8601132e0b2c3bf857310e104fe09f8757000a0e143ac413f8a9e1ef4002810f0d361d5208bc75109720c52087c2270ad1025e14b838a81031394164406d944e29d2002c06506620204002847300da164404b82ab095e10ec0c6810f05be03bc18e81cf09cd025e04b80650102001403685910f16273c2398117027e14a440383ff104a291c1be81950386108c16985890c0a292c38486fd06420a4209fc117012e0204032806d0b2200143c589cf02960dea08bc09700ca0204002806d038216443c589cf02961bdc37586f10dc6153c05c8529100e2094523837d03fe070c34c8a4911a1025e0328081000a01b40e085910f1626240a5813f0d8a) (ReplayFast.packedGroup 6 0x1042036c00b0d7600ac3738071000200444c48a8300da06443a7406d80e200044c4817b0e39004600586bb00561b9c03880010102004436c806d0e8e02b406e8748815b08ac056870106f6017c164882f06c61ccc30d847f093a0f14048c769012102b603882910e660d8c46f84bb0c32186c3f387690f3a21ec31183c5093a0246048862e80db1b642148a290f36164403687488023002c35d802b0dce01c40008081020600442c886970f361b6c056870280231b9c00886dd022205c2008c6e7144a05e4008854f00e201e435286b30c46154c2c184a1092a06f2081c00b0d7600ac37380710002020408185910f36298c083c6cd00be1b5412782b08063153c01841038dce153c038817b14ca1b7207fc50109fa251a06ec5910d2d00ae060802a81a71e7452485d6818301c405ec0050e2502b62a780710f5e097418c85f90d4a1acc3c68495024a265a040c37106f228fc000407f864a1e8429589631136034a039c2390a9e17e434c8871136a188c0b58a9680bf14ac2a7832500be0b8c1c787c480bf153c03883251256022c11a40498b222032018c38f047e15b2008c54f08ba1eac24c84f707f9002e00580110e3d0056169845d02ea126c0f488a680230a9435d400b84b6012400886bb002a1cb438380a90a4200041ea837500621d641da80c70f860d140ec850f140609c436f82450e96002c04040318d76096c02480150e5a0044383852100020dd405480310dbe02f4000837501521b7c5018345071e153c3a5810b020e15b409d83e707ca1a6435287e70efa160c16684b9042e017c3aa832d09c611342358a85091e0fd44c1405f8a9e0832018c6bb04b6012400a872d0152153c00887070a4200041ba80ad0e961a2c12283290f86229c1a3838f0c32186c20e878d0fce1e742c185d1097220c413f841b0ea2065407f40158d76004402f8015006201cc000852112762a0c366407386ee02a408180730dc100c61bb856700620374000403186ee02a403f80310dba01ce08680c0806301fc054854f0ace0ddc0398211021a1b6c4e18030821b27040c58a10806302a40188345071e267a039c07306ee02a4060ca03068a042c08383e7109e140c060410b807a0c22039c0730db614a4216407380fe02a42a78377032e22ec36c86ab14061e741a2838f110a15ba00ac6bb00be0ddc00881b700e6042c00a86c1029e2aba085c0a900fe040c384875710c21d4c294843082072a04280880a80e706dc35d805f06ee00442b38073002a037605d893a80e71aec02f80a90ace0ddc03f807301ba08443a7868b0456063c0c382c9001a127c30d8a010f85037603f810f0e9202b610f8a4480ff0ddc05482ad01ba140c280815a80e71aec02f80a906ee00444b58705033a087c02282c90e22186430e824b0f1a17ac1388a5302d602bc44981ba80bf096c015c0490e2500860fd87e108c1004612d804900561aec010872d0dbe083c1b5837511ea0042010c6bb0056096c024802100be0ddc10786e100c204aa02fc52d0da61cbc0f18a810e5214740084021849214b412d80490d7600ac2b3854f00be02a43cd8377100209c41fd8541041e11340b586d900e6044436e85950ad6065c34f86db0cbe103c17483f30042220c3f9405f8da6078c394851d00022624130872b032e1c9a015c24904b601240db805f0d7601fc3968759015209c4230870b0ab202b4081875102160e5447a8001076a1f0c1a585b1048a00ac01082df140e0854162410b86d60dd447a8014815b087c054851d00020dd41da80c703b21f0c122874b08a6042c040c7550b1e27e42ba407f8d76017c0db825b009214b403f8081150200540568377025502b63948abd06e20e52040c25b0092017c35d807f049214b40db872f00e61d4c054879b10020ddc2a08757052209c42ca844d0e9a08ac54582e901d60084285849b089612e421f86730cea13c400188dc80ff14b428e80010b72091c540872f0eae1504111874c80df058c055406186e601fa02fc1b704b601242b380ad0d76040c03084cf00e61cb43a8805f021a005202fc249015209c43a8810306ea0e5439c88f500de087c0b5854f0e96128c135819f0d321a943f3877d0bee160c43d82cd03ea080424283c700be19ba039c5b9002a147c04080731585040e29681ce80c31aec0568567036e096c0248061002a165428f81030e5a1d44086c8f506d60e52081c54700e70dc444f40618d7602b42b3824904b6012403080730e5a02a41ba806f04e101ce12382110a821ca2030c2490d7602b42a7825b009201cc3aa872d0e9608ac054837508ba0fec350826b033e1fcc433873911ea0fdc34c82ff00c212fc3f3889910f501ce124854f036e0de4467844d0e2602a413883fb00e61d243a387330456147c07582e90a16008424f844b097219ca039c24906f202a41fd827104de153c2b381b7020603ac174850b064e008415e828b140e112c15f805b07a612e43dc810700e60fac1c7856d0d321a7c3f3865f0b0613ac556410386f206dc21a40ad8a9e06dc124825b0092147435d8001015a16e439680a906ea09c40b581030a020d1c1a282d300560e3c08b810d0e95045e22983f50826174c2b64103849202a4138837514ca1d2c037c245018a01bc08140ad8a3a1aec00081b70492096c02480ad0a5a1d543968457097a)) (q (ReplayFast.packedGroup 6 0xbac49d810f02821c0c3a7824104560b2430c878d0baa198405780c70f961fda0a0c8c90e39043e4e7810e826702141b9810d01d314b40248140810f0214086800b010e03a406e89cf0da2043e37c871b043e0b2430c878d14a602e438a40e981d204cc08786dc82670dcc294846507fe153c08787050a42087c16486190f1a1f9c43d8583077612e4220844305d2065419289cd04f9013e290804e81d3153c49d80e90dba1b6c25e859d0b0503a638e822b093e25ac0c94087810a04341b9852d0092094407486cb0de6053c081813308ca0ffc288832505d20a1404341038ac615944cc8102829f0dcc29680490de626ec099c96b0de103a61b9852d00920a6446789bb089a04cc0744141821e1c72074c0e90db904ce38d896b0e3903a653a86da81ab18740ef85cd03ed0216042800b06b603a2042c10d0016030406c8141010a03540e089cf026503560a78712810b11cc14e808501aa2acc05e41418282056c36986cb000a02040a7415b82b6273c0aec6c10179056e0a786fb0e5608ac2908861009e1ca20a7c017000a1484382414182820d6c0a786d28283164423789cf0281053e1ad854f0dd21cac14c81d509221ca20a0c79702671ba451f8004825f024c477412b80e20d4a092ca610f5904860a180930ec501ae1fa806a823f024c1d185cf12e904660bc80da822f188c51e882a820f01c408340db8286024c06d40438fce1e342ac80430ba90436390810d0e31044636086d7020e1b52086c00b04d6241c35240dd86e60372085c369064a07ac06882f3070e079a083c3bf134103a6079872481031644040893b151e1b02040c59105320f044348ab280f31c7400b871280e72af400b8aac80db1004254405d8ac20aea017c58f1239004616e801080570a6c16082bf0d1e1ee402d803f050e0412008c0a70695002e38f800b0d7602040158011005e0a9c54184731382144c000898900ba01b43a7810f0ea501b623989e30dce01b413a873702221d5a036c72108e61044018c54f0df2271c039402f802200ac00586bb01021b9c0388001006201b401786cd0db614a4412846507fe163403c86e0805f1b9c0388001010200bc267859108de273c34b87350e0603a43a98037876a00da074c0710a9e0dec0398319078a1e343f386a51496160c311856d033611fc1d5862c805f1b9c0388001010200bc2c688250e3500be3738081005e1d3c3ab87050a5211941ff80798a9e017c17488b6805f1b9c040822b00e2000401780790ea61c24294882508ca0ffc16483e10c321e345258997032a02bc22382e9064a19ea03cc38f05921e7c336402f80f21d4c294846507fe00bc1a682e901d100be1988a89011600ba03cc079069a0ba4048852908ca0ffc074c84d088206c424388d0812308ac381819306f60b24249849d078a024430d407980e200043e580c7064a017c4958703086603a403c835f0d660fe2063c22b009e1cd2036c6e700e20004040852d053e01242028433021e1d3a018c00b0d7600ac00886e700e2000404080310b1a0ed43cd80370da201b451840378b1a00da036c4bd0456218422b88c90e1615843138775091e12d425684d505f219f40638601135100c600586bb00221b9c04080310dc201b4457870880db01c4000852d009222743ab403180161aec01580110dce0204018810700e20004296829f00921ffc03686dc8063002c35d802b00221b9c040810b00620432088c24f00e50436038800112d628c402485010b2226e41a280f107da0eec03c85c282171b9c0388001010214b414f80490ffe01b438e41038a0e158c2b280ff85b20d0a036c44d14e9013e2a782c90c3218743f385eb0b0612e4417848f09a216aa01bc04909fa2472008c02b00161aec04086e700e20004008804f0e9a00dc36c82a7015900de027800b0d7600ac3738071000200443a6858d0f361c041da8081006e1d1c294869d15021d24512822b11be186430f878d0c8e292c0ca806d0aba157c0ec82f901e22102036c3b50eea251c247850b064a0d6426a403780161aec01586e7009e01c400080110e9a16343cd8701047202042148861112a00dc30287690c2201b43858559055e22543028769047205cc3c9811904c501b62b08775095605cc48c82630116031a027c01100161aec01586e700e20004040806d054e2a0c0568753009e1c2403880011312198c3ab40ad8b1a0ed407f8a7e809f01c4000898915060a9c2968a81009e1d4a036c00b0d7600ac3738011010201b405681030dc21b3436d869d0dba222c530875e82070204081807100021c742c886970e35040e1158a1f0df102b603880010f361634390406d8022002c35d802b0dce01c4000808107ea01b405681030dba1b843668591076a042c4f783b50b2213f42ae855f03b2259417c80f1128901ae035831f0b49042e1da856111161dd4438848f096612ac2ff82f90f020c9c4ec8414820701c4000808102161644229817907ea084c3848103076a1c2c2d28559063e01aa081c709076a1584081410b84261c12081c7750b4a12cc255832705f102b6005882280db01c4000879b0b1a1644027c04f0ead004600586bb00561b9c03880010102153c0088a83131201b43a38749015a1c0417288bb0d661df4300860d059621c42b98996815b2a0c3a38071000226243a484bd051e) (ReplayFast.packedGroup 6 0x1c5c0bc8050802b01e41b483250e2e1c7419589110e36186400a86f90a42010a00ac3690e3214ac19282990492042c4678819086e14442b8801513290126049852b01b201e41b483250702012403780ea809314ac192824b0572231c13989d30156051417540078066004c005858d06da001c024807900d70c944a583b506860c2c478404986da14ac159858d00f200d619287a112960ed41a18267061615f2003c58d01b2001c02480788067004c005806b010e1c2c36880330e2e1eb430c88e50e2900ce019808d0b1a00d41b98825119616341b983b500c21dd4256882508121bcc3a7891914620c9c29683430832150a030c5070aba157c07f4035947e0014039403380c202ec237858b095e1e5c06a87ad01a6186401a80330f1a21bc37c40d58e621bfc10f887481a7050c36085590596038430c861d0c42183c3f385cd0cb2160c46280e30972090405c84df055e1cc4188811b07bd02ee03080b30162035438a40b18e6e239c3a0406180c20236058803786e600da030c0df05d201cc03083d90bbe1be2039c2e900e60cf44648728810f1b4404380bb0dcd021e2b080d90572092c38780870e2a02cc38e8717077e023411585270df1021e2c6895c80d7004c00580870e1615640698a3f000a1b4437387190e2a1c4c0bc836115a61c5c38e8373076a037438d8a9b00d501460a6805081a702cc368871501a6239c38b40d3843e034a06ac22b01a61c5c4c088d281a7018443a86f881671cf405e407380e600143954087810e02ca05dc17301b502ce36880938dce046438c40918ac216341b9877500820c9c4fc80910dce013c38c40918dba1bcc08c8748810f021c2b082b90122162c18685770af212ac1d882f88123158415c808712b60364125808d0df21b4438a871d0e2e08ac1df8526811b14b414c88c70726236c0af80aa810f021c51f80bc810f03640ae824b057214b414c88c701660e4a042c9bb13b5020e19283690a56158412887dd07fe0bac07483b5010d013e113817f144501262b08369064a010429588190a860aa4128810b0fba10dc17540418b1a2a72018c6230cda0c141bf86b48027004c38f402d894e125c31940138e420434005808500620124016870b009e010400982a300bf031c373404181b21b0402f87ad1342023430c83bf01761e3437e8a770081017e39886ff0482043a027c02d01b214b414e801310ca013c02f87ad0c32031c3f3816c80bf031c376402d810600b41b483250a56004c151805f029a047c373405f86d21bfc02f86ec805b020c2398091029a023405d855b03160a8c04985950d16022c213848f09ba077c01680e30b961e74068c3a30add02360a686c10a9e041c3d686fd0c32186c11c81250cee0d3c3f3879d0cae00640ac8583011a168423f89be81771b042a786e30dd602e41df8354812711cc2ad818b0546092c2ca82710682081c051881f0019024606c87310dfe02e44ee86ed00821fd40ca82830c31020e4d8829d0b2a004c07980d908e614b414e886504a2013c37680910a0a100404182c10d1e050c04980db059605ac06a408384a20a34145808302ca0ada048c7b1001a0ca428885630aca0b6417c84b1083d013e0c580ab126d012601880850a9e043400580d9009e01243858091017614ac067c9d305d611941ff80cf0f5a18640a086f8819f1bfc0a786d681770ba4088812f01a502462968091016e0bac56180c701e61bb205bc52d064a1fdc0f580d1019e0e1c1c48029001a02dc552404981b2040c02483250a56274c175846507fe02ec154824b0a22158c2b282d9068e09a4211412f8a5211941ff8825088206c42ca84d911a1040e296825100920c94074846507fe209428885950ac6159416c82ed09620be2074c52d064a094417581610fee07ac068807d070e159401488f70a21013e0188085009e002a069c6c10e2e1eb44d08619077e1e3437e892d0e69024629682e901222acc38b8ae51341024623283ff088212e42a781430596186430d87e70f3a160c3b68a90809f0da4024c1430596186438b87e7145e1c52018c085021a002c0278091006203a423983ff0f620dcc06e852900920ba4081825904ae0032024c52903f221340068563026500c6086808506e602442398411009e002c06c82eb025e00c41b984730822050c06d8121059605ac382861b01a60122018c00b00621c0c4ee8734825f0dcc192852b03d6275c49c40e98e16031e0a1812e8123013c12d808506e6043400580d901d20aa44dc89bb012228cc36e4091810a0dcc086800b01b2013c12d80e9055226ec03882090db61c0c048805f018d040e19281030a2103a61b980e8810f0c943ca86791551013e04283730a9e0434005804f08e61044043870b026e1b8c0ad852902c5056e1b982eb103a09042ea8661015e1bac29587f6826f0dcc0c582a31382140c45a4087810e1b9a099c329026d021e1b984730822036402081c103160a8c125819504e227044dd89e30116109c24780870e0a1cdc05c8143102e09f2043c0870e06089c3e580b901cf050c41e40878a9e2712027c085021a002c043870b0266153c02786cd02b61b7407386db0a5211940b1c3ff0282206a0adc241139e1b54087c81d0cc1013e2a7810f0a5211941ff80dd009e1c140a7c1ef028314841c8404f8456013c37c410f86e6))) (q (q (ReplayFast.packedGroup 6 0xb642128507030e0be437383b904760d2404589230009009e2af855d0a0e009c17c83b9069103b62ae892681d7157c2ae85051236107a074c18b02ad033606780cd01c9039e1f7871681cb0fa438b40e387e21c5a070c1530e2d037e0a8871681bb0f2c38b40db875e1c5a06ac3ad0e2d034e1b38716819f0c7438b40cd87661c5a063c3b70e2d03061ba8716817b0ed438b40bb8b1e1c5a019c58f000a1c5c05d8071006502ee038831680df08e403885390a36211434386930f1a1df40378280817302a4138404b8a9e012a05bc4a302fe114408b40b580e2153c43d85830aa219b4311837f060a18b2059c2970492033203cc0790b3100d60388451006901be037824c80a702a402940b1864a02442884081812a0202057c51500090146028871a803f007c38d40ad8852261a04fc429111102763c1871a812f06bc38d4095834e1c6a049c4c90e350246297871a811b11ac38d408788ce1c6a042c42908f5020e21481b48103111438d407f87fe1c6a03ec429099901e621482ea80e7118c38d406f82460b2a035c3310029019e11c884480cb11543b8403180621e8a030c327128d017e01e89a2805f06940174053864a0dac1a2401580560052028c3ff1095013e072807d129900c62a780050a2a1a1c34986890fce1df43ce887b0b060b2431184d30061012629a8004808f154c16482cb027a1a12022c61d0fb6010e3d1800480832964002403b8c3618743ce87db0eda14ea003c21f000d00e61248295142900060a98000806f08641644033924214ea017c18503ad00ae4858004802b001428a853b037e0052010c97d0841005603c8021000a002c00a802b0da2163c257848d08760aec3fd402b8b1e12bc2b0802f0aee0e3c1db82b900560884365402b895e163c3bc843b08e203b2010c243000a145409f800b08e21aec010802b0a761a4c344877d0c021dec16482cb04321dac01982bd0dee09b40c580430a1a08dc38481350f7d00ae01080050a2a04fc35d800b00561c2429d814b0dee0a840c5824b012d00ae01080050a2a1aec00a853b0d261a243be86010ef60b2416582190ed600cc01586f6806702740c08032802f05bc2d0400b8e261c64020800b00721aec00a83d50da200dc002801700761b9c11c809d124500ee1508176802f001400b85150ab209040294037800a145422885390d261df4300803705920b2c0a38217043204f4002851508a214e434387e70f1a1a2400184290dce0bac150803b0b0a0ccc1dd836f03120d7434a827880830084390403b89e2264c16a84a50819002e00586f88073001428a80b480171c6435d800b000a145400a853b0d26180401b81bf0d261df434386410dce0b2416582970492001428a86d1062a08a410c871504f21dac2ac862500ce0b9c38d8887015e00e2007c8a509c1002e0058005002a003c498874c801f010400780050076010e0028249052e004c04a89310ea61b8401c82fd018a08a400640418082003e007872080830014015803b92621bda015c251000a145409f82970026025449886e10ea611ac0d6802b008d00d629c80350d2500de04e839a806b18041cd4033866e13e449140219262001200ac0050a2a000403286bc802729f4002400f8a9e001428a87bd075202741e686a50d3e13e430085db0fb6098c19c840b0a71002e04f8004800f089c36e40058e3e002c06c8013000a001c00a8033001e0a7401086e702421be2019c3690b1a21a414e807e802b00840028013001600cc00a804105d214b414e848b01de00d200ac00500660084003801300160dcc2c684730a861404405808b136200dc01d8043002a1c52021c58d13621be201dc6eb0de61b8c05c822701cd00ce01080050026002c019803b0b161e2c020403b806a00ec020c6f90dce1c540958716806b1c7438a87170e3625e448840338042001c002801300160dcc056829d006600d4385403386e616342b08033008211d42808542806b0ed41b986f9147e163402182410cc200d2021c5590f1a1f3430c86ad0b0a253c1654035818e1baa019c6e70e32013c38e4021800e001400982a30066003c0058013000a001c01982a30042255c2c5878b0f5213f4021870b0e2a00d438b40438572118419f85788043004c00280070066010c01080b10e15010e0098005000e00cc00580210e161c5438b88d3029a23ea01ac7cf0df10086151802080670a8c0f283730159001e0038034802b02e43414007800a004c059852b0f5201e2002c6d1000e00cc009800b01b2001400a8043008a020c02f870a808b0da4154808480870da42c68963076a26540308a98802b00cc29580070026001400580d9002a010c3858559019e0da414c80b713760baa021c015064a14ac041838113a60ffc175401586d214ac2c682b30f420ed413380610af1001601a8007006614ac009807908de162c257870f13561e5c15c82650e16234449d80050df6011439440078da200cc009800b01b2001c2c58015008601241b488190d3a0aa4175810a809300d4021c0150026001c2c5803300160364021836910321a7414c89da8087001c0098713000a1474290871b15761be200ac013000e162c019800b06da005401a809100d500d606086e6802b004c019800706da14ac159858b010200d405e4007801600cc009800700921c2c00a86e70e32) (ReplayFast.packedGroup 6 0xc94058805300b6095c15d803d007203741c6835f0196045202ec4cb041603d2021c071038500e601c804305f100c6018871c80b32a84368400b80c2002a011c023001500be017800a804f009c00540098012002a00ec01d0015015e076800a80ab03a40054051810e002a027c0510015013603f800a8093027400540118022002a022c2d90015010e256800a80830614005403f831a002a01cc4b5001500d620f800a806311c4005402d895e002a00bc72100620012007c00f0e39002e00280350016128c04d400b805a1d3400586ef000a010c440808f0d261a241d583990c021e742a8862f002e026200cc21f00e214e409c86930d1218043ce8a5b023a27da009c005003201ba005c005020e00d401c801312161b0c054805305421ccc501800b0689004e00986d8807300e405e85230e9900e652880358e420104001871d000a1454001845b038500b602289110592000c113871c8057176429d402981aa16a2004c4710011009628b845902cd006600c86a50d6600b42a780050a2a160c11c8a4b0b3e10ac05a40198efa180430682c905961dfc4388997149601a403b8019024607f200dc4550035008619380c101aa0d12007c721000702ec00780db01e6041c00180c1003f00ac35d40038176003c06d80f3000602ec00780db01e6041a007c0bb005227e401080bd007203fc06785050a0e158401f804900ea003c00f8035009e01d42be82f500f2055402c8127004a0d2441982db001a0aec42f8233030602540b4402586820c3c012804c809f068c072401f93f202ec01080ff0ac202f42be80c112e20762007c03f009201d424089f9004202f405d803910f201e4014800f003e013c07d8066803f12043478129003d003e145828d012e003a027c075046601640aa4049807e27e405d802101fe153405e8039019e00a407180e701a60eec1e9805900aa012426f808d04650126002851509721f442c040358252013c01a80d6807f02ec4fc8021017a00a401c80cf09ce0234368800509c6024c01f86bb089a14fa01fc0c1007d00860838029017603cc257807f00e6031c05e8020805300a405d80f3017a0052014c0bb00f60be407784b30afa01ac38980ff00ba01ec17c84b301760124035871301fe15842838505019e02b404280ef00f20224271807d00ae0164014805301a6020a014c0bb005203040aa80b28113074c0e881c910be09c40b480aa8107033c25980ef0176028c072812d0d1e03ac0aa407b81760bd42558039020d01e6284857480db027c10d402d8c0a1e343ce8619005901ae198810680cf02f407f803903b203dc1838066808f29c40234029868600a417082f3019e03344b480e280cf03c4071406188e201b202fc23d0215016e1b583250f8600a4006404b8116019a01fc0e1014500de34986890efa1e74016c037059604f4016403d817a15ea016c2c9044a15442d38553005a29bc31940398b5a03fa01ac32501a60d12017c03301e5003e094805a801717bc06040038762157c0304001801e000428b80d9005e000c37380e9001601e4107871501f2030429b80c30d0e23943854003805e00040db80030e32006c38e882d011100be00780010a2e031414d806b0e26028407e813b0435003e007871d0002006e53d862a801f006c373800f099e06dc41680010005006e3b3800f08e2036400d80a90015006e124829b04e1003e14d80d9001e1b9c124801b007a022400681830172002a00dc29b003600340528038803706940c181da801f000414d800f006a00bc00d803f0d1e032406f81050182005201fc1df08ee2ae200dc0010112006a007c517007e08c40ef847703ba05ac0068195031a1c641fa8813079e02dc343848f0e421994019800e806b0a6c06c802f006a032406f80fd02020224060800a806b00bc28b829b01b21a3c02d81a903ae07740b580890e32002c02580bf01821c841698082805f000428b85390d261df4017801b8e32000e28b85390d12000c349860102fe00d4081825f0c62006c11e807b060601ac16b402f853600bc006805f042e1fa2000c5170536113422a84510e3a1c6401780890002003402f82170d1e032405380fd0276018a053c0a70029000600a84510e32031412a844d08aa1c7404485170536028441980fd024e1a3c0ee81a900010226017829b007a00fc00680e904aa0314373808902d607141448015014220cc084813100b60afc385823b0ab20abc451863c811300f4017800d002a031412a803f053602844198089039615fc27f811301d9022601f829b011204c420b81d68113031412a803d05361a3c0e38a070262140450c80a1011100be14d8253034a0614450802f040a1a3c0648289058201b40f6410b8c021e74131855102fa1dda070c0e103e5041e015800a81670f4c0734083817a0d2a040c0c1017a1f0a00ec07f010e1ec4040800c8003000402d400983160a84004803d00be02cc0ed822f0105006e00e801b04c503a615080e8802f05f400b410382fe27a207fc0bd0ae9026e311809b0d3d03ce013891c81df036c06382f881db01b455540eb80ae01f42714027804e005600a87128147033c07140278aba157c16c80eb0aba157c16c85610a0e141422680ed084a05ac013870b01de003417c83b90692028c373823b058e0012077c56101da1c2c282855d0abe)) (q (ReplayFast.packedGroup 4 0x1bda006c0070016022c28b86e7001a027c37085390d121e7450e85530756005a006c023001e004c000400b800e002c28b890f0046002c373800f000e05cc22c80188007001c011800300361c72005c0070016115400680430d950036000800b000e09dc22a800c80171b4400f80230182002c0b58041007e1b9c5358345071e000401182390bfa003a005c71d0062007c01180210182002c02b80451279008e00280070046089c22a85dc8047001c0a48025003e008c05480090da1008e00280070a2e008c22a8149004d008e00385170e3a0524011802d0dce00bc019838f00da052401880070a2e018c54f802a80471c840028023006a001a011c01f000e145c01480a900120c4c3ed809f0a710026003801f0e3a015400482a10faa008a01ac2fb106d000600f800700021be2014c6e7000a01c429d803b0cce1fa4349868909ea18043ce825f03e20342008c00708aa127c0088844804f089c09c401d8e3a000c3704017800e145c29d808f12461a4c02f8688802313d40324007802a001c002400d8dce01bc37c4007802e2964001802705d2003402c80af000e2492006c01f017a0304008800301020134028800d0072013c02489fb00690036028801f01820bdc014800d003a0254020805c804f007c00b8081018202f4013804d0122) (q (ReplayFast.packedGroup 1 0x14e2000c0070d9e000c003800b001a115441b86930d121df43ce800f0096004400086e08023001c005808b001a20dc349877d0d121e74008800f808e) (ReplayFast.packedGroup 0 0x5400280070036001c3678007003e000405485170046002400e809f006e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h36 h44 h58 h63 h64 h100 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1145 7),(R u121 Z2519 121),Z3570⟩,⟨(R u65 Z422 65),(R (R Z1364 u28 28) u31 31),(R u37 Z2710 37),Z3835⟩,⟨Z595,(R u37 Z1910 37),(R u121 Z2937 121),Z4044⟩,⟨Z884,(R u37 Z2285 37),(R (R u63 Z3232 63) u64 64),Z884⟩⟩,⟨⟨(R u65 Z64 65),(R u22 Z1194 22),(R Z2589 u122 122),Z3618⟩,⟨Z470,Z1434,Z2770,Z3877⟩,⟨(R (R u14 Z678 14) u30 30),(R u57 Z2067 57),(R u63 (R u57 Z3012 57) 63),(R (R Z4112 u36 36) u100 100)⟩,⟨(R Z940 u3 3),(R u14 Z2344 14),Z3321,(R Z940 u3 3)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u57 Z1248 57),Z2641,Z3716⟩,⟨(R Z515 u3 3),Z1591,(R u63 Z2817 63),Z3953⟩,⟨(R u32 Z768 32),Z2158,Z3095,Z4149⟩,⟨(R Z996 u28 28),Z2389,Z3390,(R Z996 u28 28)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2665,Z3780⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1761 u97 97) u100 100),Z2907,Z3997⟩,⟨(R u65 Z843 65),Z2220,(R u121 Z3138 121),(R u65 Z843 65)⟩,⟨Z1023,Z2464,Z3503,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1163 71),Z2541,Z3577⟩,⟨Z436,Z1388,(R u101 Z2736 101),Z3859⟩,⟨Z599,(R u101 Z1936 101),(R u121 Z2941 121),Z4048⟩,⟨Z904,(R u101 Z2316 101),(R (R u63 (R Z3236 u31 31) 63) u64 64),Z904⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1199 32),Z2594,Z3645⟩,⟨Z482,(R Z1441 u96 96),Z2780,Z3881⟩,⟨(R u71 Z736 71),(R u121 Z2100 121),(R u121 Z3027 121),Z4135⟩,⟨Z948,(R u14 Z2348 14),Z3331,Z948⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u121 Z1265 121),Z2645,Z3752⟩,⟨Z525,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z2839,Z3958⟩,⟨(R u32 (R u14 Z774 14) 32),(R Z2168 u122 122),(R Z3102 u122 122),Z4154⟩,⟨Z1003,(R Z2404 u39 39),Z3432,Z1003⟩⟩,⟨⟨(R u7 Z342 7),Z1328,Z2678,Z3789⟩,⟨Z575,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u57 Z2919 57),Z4025⟩,⟨Z859,Z2252,(R (R Z3179 u58 58) u64 64),Z859⟩,⟨(R Z1049 u5 5),Z2482,Z3509,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1172 71),Z2564,Z3591⟩,⟨(R u14 Z447 14),Z1392,Z2754,Z3863⟩,⟨Z637,Z2011,(R (R u121 Z2945 121) u122 122),Z4061⟩,⟨(R Z911 u86 86),Z2330,Z3307,(R Z911 u86 86)⟩⟩,⟨⟨Z153,Z1227,Z2615,Z3666⟩,⟨Z496,Z1475,Z2791,Z3885⟩,⟨(R u71 Z745 71),Z2117,(R u121 Z3040 121),Z4140⟩,⟨(R Z964 u67 67),Z2361,Z3341,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1274 121),Z2649,Z3757⟩,⟨Z538,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2860,(R (R Z3987 u36 36) u100 100)⟩,⟨Z791,Z2188,(R u57 Z3110 57),Z4159⟩,⟨Z1009,(R (R Z2432 u103 103) u127 127),Z3443,Z1009⟩⟩,⟨⟨(R u71 Z366 71),(R Z1338 u122 122),Z2686,Z3825⟩,⟨Z584,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2923 57),Z4029⟩,⟨Z873,Z2259,Z3187,Z873⟩,⟨(R u22 Z1089 22),Z2487,Z3528,(R u22 Z1089 22)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 (R u22 Z1184 22) 32),Z2579,Z3614⟩,⟨(R u14 Z457 14),Z1424,Z2764,Z3873⟩,⟨(R u14 Z653 14),(R (R Z2033 u36 36) u39 39),(R u57 Z3002 57),(R (R Z4108 u36 36) u100 100)⟩,⟨Z921,(R u14 Z2339 14),Z3317,Z921⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u57 Z1239 57),Z2624,Z3696⟩,⟨Z503,Z1533,Z2806,Z3943⟩,⟨Z754,(R Z2142 u58 58),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4144⟩,⟨Z971,Z2372,Z3384,Z971⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1280 121),Z2656,Z3762⟩,⟨Z546,Z1755,Z2887,Z3993⟩,⟨(R u1 Z814 1),Z2205,(R u63 (R u57 Z3118 57) 63),Z4165⟩,⟨Z1019,(R (R Z2458 u44 44) u64 64),Z3455,Z1019⟩⟩,⟨⟨(R u1 Z392 1),Z1355,(R Z2696 u100 100),Z3829⟩,⟨Z590,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2928 57),(R (R Z4038 u36 36) u100 100)⟩,⟨Z879,Z2268,(R Z3207 u122 122),Z879⟩,⟨(R (R u22 Z1102 22) u30 30),(R u57 Z2497 57),Z3563,(R (R u22 Z1102 22) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1148 7),(R u121 Z2523 121),Z3572⟩,⟨(R u65 Z424 65),(R (R Z1366 u28 28) u31 31),(R u37 Z2712 37),Z3837⟩,⟨Z596,(R u37 Z1911 37),(R u121 Z2938 121),Z4045⟩,⟨Z892,(R u37 Z2291 37),(R (R u63 (R Z3233 u31 31) 63) u64 64),Z892⟩⟩,⟨⟨(R u65 Z65 65),(R u22 Z1195 22),(R Z2591 u122 122),Z3619⟩,⟨Z476,Z1435,(R u22 Z2771 22),Z3878⟩,⟨(R u7 Z710 7),(R u57 Z2070 57),(R u57 Z3013 57),Z4132⟩,⟨Z944,(R u14 Z2345 14),Z3322,Z944⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u57 Z1250 57),Z2642,Z3719⟩,⟨Z520,(R (R Z1601 u96 96) u127 127),(R u63 Z2821 63),Z3954⟩,⟨(R u32 (R u14 Z770 14) 32),(R Z2164 u122 122),(R Z3099 u122 122),Z4150⟩,⟨Z998,(R u63 Z2392 63),Z3395,Z998⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2674,Z3783⟩,⟨(R (R Z572 u28 28) u44 44),Z1765,Z2909,Z4017⟩,⟨(R u65 Z847 65),Z2221,(R u121 Z3149 121),(R u65 Z847 65)⟩,⟨(R u22 Z1025 22),Z2471,Z3505,(R u22 Z1025 22)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1165 71),Z2557,Z3578⟩,⟨Z440,Z1389,(R u101 Z2740 101),Z3860⟩,⟨(R u14 Z605 14),(R u101 Z1937 101),(R u121 Z2942 121),(R (R Z4053 u36 36) u100 100)⟩,⟨Z905,(R u101 Z2320 101),Z3301,Z905⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1200 32),Z2601,Z3661⟩,⟨Z486,Z1467,Z2781,Z3882⟩,⟨(R u71 Z739 71),(R u121 Z2102 121),(R u121 Z3028 121),Z4136⟩,⟨Z952,(R u14 Z2349 14),Z3333,Z952⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u121 Z1268 121),Z2646,Z3753⟩,⟨Z526,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R Z2856 u103 103) u127 127),Z3981⟩,⟨(R u32 Z775 32),(R Z2169 u122 122),(R Z3104 u122 122),Z4155⟩,⟨Z1004,Z2409,Z3433,Z1004⟩⟩,⟨⟨(R u7 Z344 7),Z1331,Z2680,Z3820⟩,⟨Z576,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u57 Z2920 57),Z4026⟩,⟨Z864,Z2253,(R (R (R Z3180 u30 30) u58 58) u64 64),Z864⟩,⟨(R (R Z1072 u69 69) u86 86),Z2483,Z3510,(R (R Z1072 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1174 71),(R Z2565 u58 58),Z3593⟩,⟨(R u14 Z452 14),Z1393,Z2755,Z3864⟩,⟨Z638,Z2025,Z2999,(R (R Z4105 u36 36) u100 100)⟩,⟨(R Z913 u86 86),Z2332,(R (R Z3313 u96 96) u127 127),(R Z913 u86 86)⟩⟩,⟨⟨Z155,(R (R Z1229 u86 86) u96 96),Z2616,Z3670⟩,⟨Z497,Z1495,Z2793,Z3886⟩,⟨(R u71 Z748 71),(R (R Z2138 u44 44) u58 58),(R u121 Z3041 121),Z4141⟩,⟨(R Z966 u67 67),Z2366,Z3353,(R Z966 u67 67)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1276 121),Z2651,Z3758⟩,⟨(R Z540 u67 67),Z1712,Z2863,Z3990⟩,⟨Z802,(R Z2191 u44 44),(R u57 Z3111 57),Z4160⟩,⟨Z1014,(R (R Z2434 u103 103) u127 127),Z3446,Z1014⟩⟩,⟨⟨(R u71 Z367 71),(R Z1339 u122 122),Z2688,Z3826⟩,⟨Z585,(R u101 Z1891 101),(R u57 Z2924 57),Z4030⟩,⟨(R u22 Z875 22),Z2261,Z3200,(R u22 Z875 22)⟩,⟨(R (R u22 Z1097 22) u30 30),Z2488,Z3530,(R (R u22 Z1097 22) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1187 32),Z2580,Z3615⟩,⟨(R u14 Z458 14),Z1428,(R u22 Z2766 22),Z3874⟩,⟨(R u14 Z659 14),(R (R Z2034 u36 36) u39 39),(R u57 Z3003 57),(R (R Z4109 u36 36) u100 100)⟩,⟨Z922,Z2341,Z3318,Z922⟩⟩,⟨⟨Z179,(R u57 Z1242 57),Z2630,Z3708⟩,⟨Z509,(R (R (R Z1547 u78 78) u86 86) u96 96),(R u63 Z2808 63),(R (R Z3948 u36 36) u100 100)⟩,⟨Z758,(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4145⟩,⟨(R Z991 u28 28),Z2382,Z3385,(R Z991 u28 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1288,Z2658,Z3763⟩,⟨(R Z568 u44 44),Z1756,Z2894,Z3994⟩,⟨(R u1 Z817 1),Z2217,(R u57 Z3124 57),(R u1 Z817 1)⟩,⟨Z1020,(R Z2459 u64 64),Z3458,Z1020⟩⟩,⟨⟨(R u1 Z395 1),Z1361,(R Z2697 u100 100),Z3830⟩,⟨Z591,(R u37 Z1906 37),(R (R u57 Z2929 57) u58 58),Z4041⟩,⟨Z880,(R Z2270 u100 100),(R Z3209 u122 122),Z880⟩,⟨(R u7 Z1132 7),(R u57 Z2499 57),Z3564,(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1158 71),(R u121 Z2525 121),Z3574⟩,⟨(R u65 Z428 65),Z1372,(R u37 Z2716 37),Z3854⟩,⟨Z597,(R u37 Z1913 37),(R u121 Z2939 121),Z4046⟩,⟨Z894,Z2299,(R (R u63 (R Z3234 u31 31) 63) u64 64),Z894⟩⟩,⟨⟨(R u65 Z66 65),(R u32 (R u22 Z1196 22) 32),(R Z2592 u122 122),Z3620⟩,⟨Z480,Z1436,(R u22 Z2772 22),Z3879⟩,⟨(R u7 Z723 7),(R u121 Z2093 121),(R u57 Z3014 57),Z4133⟩,⟨Z945,Z2346,Z3324,Z945⟩⟩,⟨⟨(R u14 Z258 14),(R u57 Z1251 57),Z2643,Z3722⟩,⟨Z522,(R (R Z1603 u96 96) u127 127),(R u63 Z2824 63),Z3955⟩,⟨(R u14 Z771 14),(R Z2166 u122 122),(R Z3100 u122 122),Z4151⟩,⟨Z999,(R u63 Z2394 63),Z3424,Z999⟩⟩,⟨⟨(R u7 Z340 7),Z1325,Z2675,Z3784⟩,⟨Z573,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2910,Z4018⟩,⟨(R u65 Z849 65),Z2222,(R u121 Z3150 121),(R u65 Z849 65)⟩,⟨(R u22 Z1028 22),Z2476,Z3506,(R u22 Z1028 22)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1167 71),(R Z2562 u58 58),Z3579⟩,⟨Z443,Z1390,(R u101 Z2742 101),Z3861⟩,⟨(R u14 Z609 14),(R u101 Z1939 101),(R u121 Z2943 121),Z4056⟩,⟨Z906,Z2325,Z3302,Z906⟩⟩,⟨⟨Z141,(R u32 Z1202 32),Z2607,Z3663⟩,⟨(R Z488 u78 78),(R (R Z1469 u30 30) u31 31),Z2784,Z3883⟩,⟨(R u71 Z740 71),(R u121 Z2106 121),(R u121 Z3029 121),Z4137⟩,⟨Z958,Z2356,Z3335,Z958⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R u121 Z1270 121),Z2647,Z3755⟩,⟨Z529,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z2858 u103 103) u127 127),Z3982⟩,⟨(R u32 Z777 32),Z2170,Z3105,Z4156⟩,⟨Z1006,Z2415,Z3434,Z1006⟩⟩,⟨⟨Z360,(R Z1336 u122 122),Z2682,Z3823⟩,⟨Z577,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2921 57),Z4027⟩,⟨Z866,Z2255,(R (R (R Z3181 u30 30) u58 58) u64 64),Z866⟩,⟨(R (R Z1073 u69 69) u86 86),Z2484,Z3515,(R (R Z1073 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1175 71),(R Z2566 u58 58),Z3596⟩,⟨(R u14 Z453 14),Z1422,Z2758,Z3866⟩,⟨(R (R Z646 u69 69) u78 78),Z2026,(R u63 (R u57 Z3000 57) 63),(R (R Z4106 u36 36) u100 100)⟩,⟨Z917,(R u14 Z2333 14),(R (R Z3314 u96 96) u127 127),Z917⟩⟩,⟨⟨Z158,(R (R Z1232 u86 86) u96 96),Z2618,Z3689⟩,⟨Z499,Z1498,Z2796,Z3940⟩,⟨(R u71 Z749 71),(R (R Z2140 u44 44) u58 58),Z3052,Z4142⟩,⟨(R Z969 u67 67),Z2367,Z3359,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1277 121),Z2652,Z3759⟩,⟨(R Z541 u67 67),Z1729,(R Z2881 u64 64),Z3991⟩,⟨(R (R Z805 u78 78) u96 96),(R Z2193 u44 44),(R u63 (R u57 Z3116 57) 63),Z4162⟩,⟨Z1017,Z2435,Z3452,Z1017⟩⟩,⟨⟨(R u71 Z368 71),(R Z1340 u122 122),Z2691,Z3827⟩,⟨Z586,(R u101 Z1892 101),(R u57 Z2925 57),Z4031⟩,⟨(R u22 Z877 22),Z2262,(R Z3205 u122 122),(R u22 Z877 22)⟩,⟨(R (R u22 Z1098 22) u30 30),(R u57 Z2490 57),Z3531,(R (R u22 Z1098 22) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1191 32),Z2583,Z3616⟩,⟨(R u14 Z459 14),Z1429,Z2767,Z3875⟩,⟨(R u14 Z665 14),Z2051,(R u63 (R u57 Z3010 57) 63),(R (R Z4110 u36 36) u100 100)⟩,⟨Z926,(R u14 Z2342 14),Z3319,Z926⟩⟩,⟨⟨Z181,(R u57 Z1244 57),Z2632,Z3710⟩,⟨Z512,(R (R (R Z1550 u78 78) u86 86) u96 96),(R u63 Z2811 63),Z3951⟩,⟨(R u32 (R u14 Z761 14) 32),Z2145,(R (R (R Z3076 u28 28) u44 44) u58 58),Z4147⟩,⟨(R Z992 u28 28),(R u63 Z2385 63),Z3386,(R Z992 u28 28)⟩⟩,⟨⟨Z334,(R (R Z1309 u28 28) u30 30),Z2660,Z3776⟩,⟨(R (R Z569 u28 28) u44 44),Z1758,Z2900,Z3995⟩,⟨(R u1 Z823 1),Z2218,(R u121 Z3136 121),(R u1 Z823 1)⟩,⟨Z1021,(R (R Z2460 u44 44) u64 64),Z3500,Z1021⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1362 u28 28) u31 31),Z2700,Z3832⟩,⟨Z593,(R u37 Z1907 37),(R u121 Z2935 121),Z4042⟩,⟨(R u22 Z881 22),(R Z2271 u100 100),(R Z3210 u122 122),(R u22 Z881 22)⟩,⟨(R u7 Z1135 7),(R u57 Z2503 57),Z3566,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1161 71),(R u121 Z2529 121),Z3575⟩,⟨(R u65 Z431 65),Z1384,(R u101 Z2729 101),Z3858⟩,⟨Z598,(R u101 Z1932 101),(R u121 Z2940 121),Z4047⟩,⟨Z899,(R u101 Z2304 101),(R (R u63 (R Z3235 u31 31) 63) u64 64),Z899⟩⟩,⟨⟨(R u65 Z69 65),(R u32 (R u22 Z1197 22) 32),(R Z2593 u122 122),Z3632⟩,⟨Z481,Z1440,(R u22 Z2773 22),Z3880⟩,⟨(R u71 Z733 71),(R u121 Z2096 121),(R u57 Z3015 57),Z4134⟩,⟨Z947,(R u14 Z2347 14),Z3328,Z947⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u57 Z1253 57),Z2644,Z3733⟩,⟨Z523,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R Z2829 u39 39),Z3956⟩,⟨(R u32 (R u14 Z772 14) 32),(R Z2167 u122 122),(R Z3101 u122 122),Z4153⟩,⟨Z1002,(R u63 Z2401 63),Z3427,Z1002⟩⟩,⟨⟨(R u7 Z341 7),Z1326,Z2677,Z3787⟩,⟨Z574,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2911,(R (R Z4022 u36 36) u100 100)⟩,⟨(R u65 Z853 65),Z2250,Z3158,(R u65 Z853 65)⟩,⟨(R u22 Z1032 22),Z2477,Z3508,(R u22 Z1032 22)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1169 71),(R Z2563 u58 58),Z3589⟩,⟨(R u14 Z446 14),Z1391,Z2753,Z3862⟩,⟨(R Z625 u5 5),Z1957,(R u121 Z2944 121),Z4058⟩,⟨Z910,Z2329,Z3304,Z910⟩⟩,⟨⟨Z152,Z1215,Z2613,Z3665⟩,⟨Z493,(R (R Z1470 u30 30) u31 31),Z2790,Z3884⟩,⟨(R u71 Z742 71),(R Z2112 u97 97),(R u121 Z3039 121),Z4138⟩,⟨Z961,Z2358,Z3339,Z961⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1271 121),Z2648,Z3756⟩,⟨Z535,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2859,Z3983⟩,⟨(R u32 Z778 32),Z2183,(R u63 (R u57 Z3106 57) 63),Z4158⟩,⟨Z1007,(R (R Z2429 u103 103) u127 127),Z3437,Z1007⟩⟩,⟨⟨(R u71 Z365 71),(R Z1337 u122 122),Z2684,Z3824⟩,⟨Z581,(R u37 Z1885 37),(R u57 Z2922 57),Z4028⟩,⟨(R u22 Z869 22),Z2256,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u22 Z869 22)⟩,⟨(R u22 Z1077 22),Z2485,Z3519,(R u22 Z1077 22)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,(R Z2567 u58 58),Z3613⟩,⟨Z456,Z1423,(R u22 Z2762 22),Z3868⟩,⟨(R (R Z647 u69 69) u78 78),Z2031,(R u57 Z3001 57),(R (R Z4107 u36 36) u100 100)⟩,⟨Z919,Z2335,(R (R Z3315 u96 96) u127 127),Z919⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z1235,Z2623,Z3690⟩,⟨Z500,Z1499,(R Z2802 u86 86),Z3942⟩,⟨(R u71 Z751 71),(R (R Z2141 u44 44) u58 58),(R (R (R Z3073 u44 44) u58 58) u64 64),Z4143⟩,⟨Z970,Z2369,Z3382,Z970⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1279 121),Z2654,Z3760⟩,⟨(R Z544 u67 67),(R (R Z1734 u33 33) u36 36),(R Z2885 u64 64),Z3992⟩,⟨(R (R Z808 u78 78) u96 96),(R Z2194 u44 44),(R u63 (R u57 Z3117 57) 63),Z4163⟩,⟨Z1018,(R (R Z2456 u44 44) u64 64),Z3454,Z1018⟩⟩,⟨⟨(R u1 Z389 1),Z1341,(R Z2694 u100 100),Z3828⟩,⟨Z588,(R u101 Z1901 101),(R u57 Z2927 57),Z4032⟩,⟨Z878,Z2265,(R Z3206 u122 122),Z878⟩,⟨(R (R u22 Z1100 22) u30 30),(R u57 Z2493 57),Z3534,(R (R u22 Z1100 22) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 (R u22 Z1193 22) 32),(R Z2588 u122 122),Z3617⟩,⟨Z469,Z1430,(R u22 Z2768 22),Z3876⟩,⟨(R (R u14 Z673 14) u30 30),Z2064,(R u63 (R u57 Z3011 57) 63),(R (R Z4111 u36 36) u100 100)⟩,⟨(R Z938 u3 3),Z2343,Z3320,(R Z938 u3 3)⟩⟩,⟨⟨Z184,(R u57 Z1245 57),Z2636,Z3715⟩,⟨(R Z514 u3 3),Z1590,(R u63 Z2815 63),Z3952⟩,⟨(R u32 Z764 32),Z2156,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4148⟩,⟨(R Z995 u28 28),(R u63 Z2388 63),Z3388,(R Z995 u28 28)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2662,Z3778⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1760 u97 97) u100 100),Z2906,Z3996⟩,⟨(R u65 Z840 65),Z2219,(R u121 Z3137 121),(R u65 Z840 65)⟩,⟨Z1022,(R (R Z2461 u44 44) u64 64),Z3501,Z1022⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z1363 u28 28) u31 31),(R u37 Z2703 37),Z3833⟩,⟨Z594,(R u37 Z1909 37),(R u121 Z2936 121),Z4043⟩,⟨(R u22 Z882 22),(R u37 Z2278 37),(R u63 Z3225 63),(R u22 Z882 22)⟩,⟨(R u7 Z1139 7),(R u121 Z2516 121),Z3568,(R u7 Z1139 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
