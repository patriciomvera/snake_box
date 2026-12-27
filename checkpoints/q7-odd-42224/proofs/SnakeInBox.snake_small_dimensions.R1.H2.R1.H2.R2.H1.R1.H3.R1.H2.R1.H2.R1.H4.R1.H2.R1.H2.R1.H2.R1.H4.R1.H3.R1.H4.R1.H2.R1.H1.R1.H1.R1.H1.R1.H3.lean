import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1717922 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214255656) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 1925327) (lf 8389615707)) (node (node (lf 5435957261) (lf 116560715481146) (lf 5435957261) (lf 5435957261)) (lf 35737416622125) (lf 12618104422856248672326) (lf 3211535)) (node (node (lf 100615582834835) (lf 139652204838996) (lf 100615582834835) (lf 100615582834835)) (lf 94905178124557991190806554) (lf 53332690034775) (lf 3408215)) (node (lf 12819095703) (lf 106115691372719) (lf 15772442795) (lf 12214255623))) (node (node (node (lf 10000343173) (lf 100067101294636) (lf 10000343173) (lf 10000343173)) (lf 102816082665643) (lf 15906480325) (lf 14020102025499227553852)) (node (node (lf 10403094675) (lf 12885737536) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 6241869851) (lf 3473695)) (node (lf 88520954929301) (lf 68723570860085) (lf 1843297) (lf 3391845)) (node (lf 106113677910169) (lf 1581121) (lf 15906480301) (lf 14362402902))) (node (node (node (lf 40133852209157) (lf 12080144436) (lf 40133852209157) (lf 40133852209157)) (lf 97318390292645) (lf 53331750395977) (lf 115457138711704186634747998)) (node (node (lf 46731190542357) (lf 1597542) (lf 46731190542357) (lf 46731190542357)) (lf 99517816152213) (lf 51133398294557) (lf 3473719)) (node (lf 120409073885339) (lf 103916399665325) (lf 15101304993) (lf 3482023)) (node (lf 87650737709102135901454371) (lf 1614019) (lf 1958065) (lf 105563317338136))) (node (node (node (lf 918828891648401540) (lf 12214403126) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 14698602707) (lf 70926889394241)) (node (node (lf 117110136316053) (lf 14362001487) (lf 117110136316053) (lf 117110136316053)) (lf 104465886920854) (lf 139103322218709) (lf 3424585)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 13134568224772871192612) (lf 3539325)) (node (lf 55528088969221) (lf 113263053914246) (lf 2056419) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 1597480) (lf 1335429) (lf 1335429)) (lf 2751782949) (lf 1053962173398220994) (lf 8255135803)) (node (node (lf 9731940489) (lf 12483084346) (lf 9731940489) (lf 9731940489)) (lf 35737416572945) (lf 14967038163) (lf 3326223)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (lf 9224227824150620029098) (lf 53332690001951) (lf 3539287)) (node (lf 18144022470681) (lf 140200686117023) (lf 68726792478821) (lf 12885426183))) (node (node (node (lf 13221601413) (lf 11543314476) (lf 13221601413) (lf 13221601413)) (lf 129205167055019) (lf 15906480269) (lf 139105067180253)) (node (node (lf 12013723795) (lf 1597512) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 16846135515) (lf 3457315)) (node (lf 10805780629) (lf 68723839311925) (lf 70925010214945) (lf 3539301)) (node (lf 106113677893777) (lf 96718788228421268288176160) (lf 69826438324327) (lf 1106020))) (node (node (node (lf 40134926082057) (lf 13893009460) (lf 40134926082057) (lf 40134926082057)) (lf 103915728511141) (lf 14027432081) (lf 140204578824415)) (node (node (lf 46731190509573) (lf 17047249022) (lf 46731190509573) (lf 46731190509573)) (lf 99517749035156) (lf 53332555767837) (lf 3440955)) (node (lf 981886983952621714) (lf 139100906021037) (lf 6913040483) (lf 3473779)) (node (lf 15235063971) (lf 1613893) (lf 130857723101360) (lf 10201194520))) (node (node (node (lf 9961593105864873607174) (lf 117659958689846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 46734814781461) (lf 3260675)) (node (node (lf 117110136283269) (lf 819279) (lf 117110136283269) (lf 117110136283269)) (lf 3691421721) (lf 139103322218653) (lf 3244363)) (node (lf 1302559) (lf 69823350956091) (lf 13208400242012121219142) (lf 3441023)) (node (lf 99517413499043) (lf 1477220814650114056) (lf 1859763) (lf 13087506460)))) (node (node (node (node (lf 1335443) (lf 14227767336) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 7315529805) (lf 16980598971)) (node (node (lf 14026940553) (lf 13087801408) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 1761493) (lf 3490073)) (node (node (lf 7896026205551422750854) (lf 138553498501216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9224227823600260169882) (lf 140202833862871) (lf 3318163)) (node (lf 53328528777241) (lf 140200551866543) (lf 68726792429613) (lf 589831))) (node (node (node (lf 73735) (lf 123156845821996) (lf 73735) (lf 73735)) (lf 1053944579064430763) (lf 647239) (lf 139105000063196)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 14967070875) (lf 3440941)) (node (lf 32437673631771) (lf 33538661785629) (lf 12987084341976450596896) (lf 3457383)) (node (lf 123708011454617) (lf 106115624304800) (lf 13503584176538449985582) (lf 17046683655))) (node (node (node (lf 1155085) (lf 12080414772) (lf 1155085) (lf 1155085)) (lf 130304812884133) (lf 5839167571) (lf 140204511707358)) (node (node (lf 99516339626131) (lf 14362001480) (lf 99516339626131) (lf 99516339626131)) (lf 4228309015) (lf 51132995575837) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 139101174472885) (lf 6913024035) (lf 3187075)) (node (lf 8338730055520019054755) (lf 46734143692805) (lf 974899) (lf 123155503644696))) (node (node (node (lf 1695889) (lf 138550679928886) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 1531270608053633044) (lf 3449251)) (node (node (lf 47830433718291) (lf 16912449615) (lf 47830433718291) (lf 47830433718291)) (lf 4362510377) (lf 139103053652125) (lf 3342673)) (node (lf 4228112407) (lf 34638576148511) (lf 1925227) (lf 10200743943)) (node (lf 98967120789636) (lf 745551) (lf 8523800663) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 835624) (lf 1089541) (lf 1089541)) (lf 58827831877675) (lf 14027432133) (lf 16846250171)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (lf 864788446912544912) (lf 1745049) (lf 3375389)) (node (node (lf 2214797335) (lf 17046683748) (lf 2214797335) (lf 2214797335)) (lf 35738222026781) (lf 140202699579551) (lf 3473761)) (node (lf 53330676293649) (lf 7084410014100092207262) (lf 15906726061) (lf 1695879))) (node (node (node (lf 1122439) (lf 139649520484396) (lf 1122439) (lf 1122439)) (lf 59926403915789) (lf 1695943) (lf 139104060407996)) (node (node (lf 46731190509587) (lf 15033983072) (lf 46731190509587) (lf 46731190509587)) (lf 6863008549520194945170) (lf 53332555817045) (lf 3424565)) (node (lf 10404368998033204142098) (lf 106115557187765) (lf 123710025212065) (lf 3539307)) (node (lf 8265006124671624773784) (lf 1597507) (lf 1144045712696787118) (lf 94568200896536))) (node (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (lf 8707655931444491223180) (lf 5839151123) (lf 1148555359906676926)) (node (node (lf 99516339658901) (lf 16912449608) (lf 99516339658901) (lf 99516339658901)) (lf 105015642841239) (lf 123709890977949) (lf 3522881)) (node (lf 121506840682645) (lf 103915996946589) (lf 59930162274341) (lf 3416479)) (node (lf 55528894275619) (lf 116561924366530) (lf 811091) (lf 139648178307096))) (node (node (node (lf 1695903) (lf 13087752250) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 14832803989) (lf 3547567)) (node (node (lf 47832446984211) (lf 123159530176596) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 9298167940976811278492) (lf 3473749)) (node (lf 14966595743) (lf 106115691405495) (lf 15906726115) (lf 1105960)) (node (lf 56627600613411) (lf 1679555) (lf 7986667575) (lf 138548935098396))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723880) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 1794243) (lf 8389615675)) (node (node (lf 5435957257) (lf 117660227125306) (lf 5435957257) (lf 5435957257)) (lf 35737416622121) (lf 12618104422856248672278) (lf 3244303)) (node (node (lf 100615985504407) (lf 123159664394326) (lf 100615985504407) (lf 100615985504407)) (lf 138001528627387) (lf 69825498701915) (lf 3424599)) (node (lf 14966579351) (lf 106115691372703) (lf 16846250155) (lf 12214919222))) (node (node (node (lf 11074084997) (lf 102266124582956) (lf 11074084997) (lf 11074084997)) (lf 129204361732267) (lf 13758931085) (lf 14020102025499227422780)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 3959840803) (lf 104576584825608357357961242) (lf 3178785)) (node (lf 10268893333) (lf 33539064438813) (lf 53332690051153) (lf 3424613)) (node (lf 123708011454623) (lf 4362592317) (lf 139104127393965) (lf 15033171975))) (node (node (node (lf 40134925950981) (lf 13087703092) (lf 40134925950981) (lf 40134925950981)) (lf 130304007577771) (lf 53331750363153) (lf 115457138711704186634747966)) (node (node (lf 46730922074117) (lf 16912449603) (lf 46730922074117) (lf 46730922074117)) (lf 103915996881045) (lf 68725718605853) (lf 3506487)) (node (lf 120409073868947) (lf 103916399665309) (lf 15101206689) (lf 3359091)) (node (lf 11208532131) (lf 1630403) (lf 1941713) (lf 10201096216))) (node (node (node (lf 647185) (lf 12214460470) (lf 647185) (lf 647185)) (lf 7449468971) (lf 14698569875) (lf 3195139)) (node (node (lf 99516339626117) (lf 14362992726) (lf 99516339626117) (lf 99516339626117)) (lf 855784546461073558) (lf 123709890928797) (lf 3457353)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 1603340847750348836) (lf 3359103)) (node (lf 55528894341157) (lf 44535120453701) (lf 2056403) (lf 102265050841116)))) (node (node (node (node (lf 1597573) (lf 589864) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 1679437) (lf 17114833147)) (node (node (lf 10805715085) (lf 138550948364346) (lf 10805715085) (lf 10805715085)) (lf 106114751783085) (lf 14430134423) (lf 3522835)) (node (node (lf 118209782210711) (lf 139652339056726) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150620029082) (lf 69825498701855) (lf 3359067)) (node (lf 53328528793629) (lf 105015911309487) (lf 59930565189677) (lf 12886007872))) (node (node (node (lf 11074183301) (lf 13892943916) (lf 11074183301) (lf 11074183301)) (lf 129205167022243) (lf 8707854109071898083468) (lf 139105067180221)) (node (node (lf 14161207443) (lf 1695811) (lf 14161207443) (lf 14161207443)) (lf 12148170915) (lf 14832853147) (lf 3522851)) (node (lf 10268876937) (lf 35738221912093) (lf 12987084341976450695248) (lf 3359079)) (node (lf 123708011454621) (lf 106115691421873) (lf 61030076833839) (lf 835591))) (node (node (node (lf 84122371432581) (lf 116560312827956) (lf 84122371432581) (lf 84122371432581)) (lf 130304007577765) (lf 15101206673) (lf 140204578824383)) (node (node (lf 46732801187861) (lf 647240) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 68725987057741) (lf 3473723)) (node (lf 1286173) (lf 139100906021021) (lf 7181475939) (lf 3506547)) (node (lf 11476983971) (lf 46734412161093) (lf 1007735) (lf 13892780056))) (node (node (node (lf 1187975) (lf 123157516910646) (lf 1187975) (lf 1187975)) (lf 11879702695) (lf 51132995510293) (lf 3326211)) (node (node (lf 7822122132367603810436) (lf 1695844) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362526761) (lf 139103053717709) (lf 3342667)) (node (lf 4228128799) (lf 69823350956087) (lf 13208400242012121219110) (lf 3473791)) (node (lf 99517413499013) (lf 1477224663142154248) (lf 1728691) (lf 10469572636)))) (node (node (node (node (lf 1597587) (lf 14362001448) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 7315497029) (lf 17114816747)) (node (node (lf 11879587985) (lf 12885491776) (lf 11879587985) (lf 11879587985)) (lf 12953460909) (lf 1843415) (lf 3522841)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 140202833862815) (lf 3375457)) (node (lf 35736342732817) (lf 140200551866527) (lf 59930162339885) (lf 1105992))) (node (node (node (lf 188423) (lf 11543543852) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 778319) (lf 139105000063164)) (node (node (lf 15944596496403) (lf 14362001475) (lf 15944596496403) (lf 15944596496403)) (lf 12282388627) (lf 14698569883) (lf 3457325)) (node (lf 32437539397651) (lf 68723570810925) (lf 12987084341976316379168) (lf 3506535)) (node (lf 123708011454609) (lf 869299194305052832) (lf 17114718443) (lf 17046757502))) (node (node (node (lf 24740957921293) (lf 12080431156) (lf 24740957921293) (lf 24740957921293)) (lf 130303739076749) (lf 6107603027) (lf 140204511707326)) (node (node (lf 117108525670547) (lf 15033172040) (lf 117108525670547) (lf 117108525670547)) (lf 3691307031) (lf 68725718556701) (lf 3375425)) (node (lf 103914654638235) (lf 106115557073053) (lf 15772442787) (lf 3219847)) (node (lf 1351717) (lf 55530236715013) (lf 1007715) (lf 10201366552))) (node (node (node (lf 1302663) (lf 139650191573046) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 1531274456545656852) (lf 3482023)) (node (node (lf 47830836387863) (lf 16913129596) (lf 47830836387863) (lf 47830836387863)) (lf 4362510361) (lf 9298167940976811344076) (lf 3375445)) (node (lf 86441664369572614550798358) (lf 69823216705591) (lf 7315742763) (lf 10201653272)) (node (lf 98967590576260) (lf 876623) (lf 8523800631) (lf 123155772080156)))) (node (node (node (node (lf 4630618117) (lf 16912449576) (lf 4630618117) (lf 4630618117)) (lf 32438747488291) (lf 14832771277) (lf 16846119099)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 1843353) (lf 3440925)) (node (node (lf 2214797333) (lf 16912449638) (lf 2214797333) (lf 2214797333)) (lf 68723839311931) (lf 8265145767599913156766) (lf 3490145)) (node (lf 87045020344130017658339344) (lf 9371810785588751483038) (lf 139104127639725) (lf 14227767303))) (node (node (node (lf 1237127) (lf 100067638165556) (lf 1237127) (lf 1237127)) (lf 90673421238059478307651620) (lf 1827023) (lf 2089087)) (node (node (lf 46732801122323) (lf 819267) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 68725987057755) (lf 3473717)) (node (lf 10404369013426501148690) (lf 106115557187757) (lf 15101321425) (lf 3211631)) (node (lf 8265006124671624741008) (lf 565315) (lf 1958125) (lf 98966247473176))) (node (node (node (lf 112711552868493) (lf 105565330604086) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488486540) (lf 14430150867) (lf 70927023841377)) (node (node (lf 117108525703317) (lf 17046683720) (lf 117108525703317) (lf 117108525703317)) (lf 104465887019174) (lf 139103053766869) (lf 3547567)) (node (lf 121508719763613) (lf 139100905971885) (lf 1603340847750594628) (lf 3441021)) (node (lf 29140078370853) (lf 112163408068740) (lf 811059) (lf 10469310492))) (node (node (node (lf 1695919) (lf 12482838586) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 14295802005) (lf 3383707)) (node (node (lf 47832447049751) (lf 14227898452) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124558541550665770) (lf 9298154428528259072156) (lf 3490133)) (node (lf 10671579287) (lf 106115691405487) (lf 15906726059) (lf 11543830572)) (node (lf 56628003282983) (lf 1794253) (lf 2056315) (lf 139648446742556))))) (node (node (node (node (node (lf 1106053) (lf 12885426216) (lf 1106053) (lf 1106053)) (lf 95668720124038) (lf 1925315) (lf 8523833403)) (node (node (lf 5436088337) (lf 123157785346106) (lf 5436088337) (lf 5436088337)) (lf 35737416605737) (lf 12618104419007622332438) (lf 3260687)) (node (node (lf 118209782161559) (lf 14362116182) (lf 118209782161559) (lf 118209782161559)) (lf 105015911211163) (lf 53332690034719) (lf 3473751)) (node (lf 14966841503) (lf 140200686117047) (lf 9224444023324234498218) (lf 12482723847))) (node (node (node (lf 10000375941) (lf 105564659515436) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 15906611405) (lf 14020088513050138345532)) (node (node (lf 14161191059) (lf 139650862661696) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 14967087323) (lf 3359011)) (node (lf 10805780631) (lf 68723570860077) (lf 70925010329681) (lf 3457381)) (node (lf 88521223381137) (lf 4362592289) (lf 1135037413930401964) (lf 15033491552))) (node (node (node (lf 40133852274697) (lf 12080185396) (lf 40133852274697) (lf 40133852274697)) (lf 130303739125925) (lf 12396576851988690042896) (lf 115457138711704186634616894)) (node (node (lf 46732801155093) (lf 16913031292) (lf 46732801155093) (lf 46732801155093)) (lf 103366241173668) (lf 53332555767885) (lf 3359035)) (node (lf 837756402579759250) (lf 139100906021045) (lf 1013431976714698912) (lf 3391859)) (node (lf 11476967587) (lf 1728707) (lf 1941681) (lf 13087473688))) (node (node (node (lf 647199) (lf 13893025846) (lf 647199) (lf 647199)) (lf 7449468967) (lf 8043744303020015894674) (lf 3227907)) (node (node (lf 117108525670533) (lf 15033172047) (lf 117108525670533) (lf 117108525670533)) (lf 4362526773) (lf 139103322218701) (lf 3490121)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 61029808136231) (lf 3383707)) (node (lf 55528357404677) (lf 44535120437257) (lf 2056371) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 647208) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 5436448837) (lf 16980599019)) (node (node (lf 11879456909) (lf 139650460008506) (lf 11879456909) (lf 11879456909)) (lf 11879702701) (lf 14967038103) (lf 3277079)) (node (node (lf 6715326495144419672198) (lf 15033204832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224227824150619963546) (lf 69825364418591) (lf 3391835)) (node (lf 53330676293663) (lf 105015911309471) (lf 68726792478765) (lf 1105987))) (node (node (node (lf 13221798021) (lf 116559775957036) (lf 13221798021) (lf 13221798021)) (lf 837765199746654370) (lf 1695823) (lf 139105067049149)) (node (node (lf 14161240211) (lf 1695939) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 14967070931) (lf 3211559)) (node (lf 720660063086346376) (lf 68723839311917) (lf 12986944728738600452128) (lf 3408231)) (node (lf 106113677861009) (lf 106115691421857) (lf 69826438291503) (lf 1106022))) (node (node (node (lf 79174032212100) (lf 117659824472116) (lf 79174032212100) (lf 79174032212100)) (lf 103915728511117) (lf 1008921229322190992) (lf 140204578693311)) (node (node (lf 46732801122309) (lf 1695816) (lf 46732801122309) (lf 46732801122309)) (lf 103366241058964) (lf 68725987057693) (lf 3522875)) (node (lf 51129237069837) (lf 106115557138605) (lf 6778806307) (lf 3252619)) (node (lf 15235080355) (lf 55530505183301) (lf 974947) (lf 116558433779736))) (node (node (node (lf 1302673) (lf 12214632502) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 1531274456545771588) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 835663) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362526745) (lf 121510330736797) (lf 3178833)) (node (lf 6375612447) (lf 69823350956079) (lf 13208400238163494748198) (lf 3506559)) (node (lf 98967590576290) (lf 1477224663142137864) (lf 137454121795762) (lf 13892812828)))) (node (node (node (node (lf 1597603) (lf 15033172008) (lf 1597603) (lf 1597603)) (lf 32438747504683) (lf 5167947789) (lf 17114816731)) (node (node (lf 14027071633) (lf 12885549120) (lf 14027071633) (lf 14027071633)) (lf 11879686289) (lf 1761433) (lf 3277083)) (node (node (lf 13745439023113) (lf 835684) (lf 13745439023113) (lf 13745439023113)) (lf 35738222026805) (lf 140202699612375) (lf 3408225)) (node (lf 53330676293661) (lf 140200551833775) (lf 68726792233005) (lf 1695751))) (node (node (node (lf 319495) (lf 11543560236) (lf 319495) (lf 319495)) (lf 1417261) (lf 909391) (lf 139104999932092)) (node (node (lf 46730922074131) (lf 14362894422) (lf 46730922074131) (lf 46730922074131)) (lf 12550824099) (lf 9224371956933029675162) (lf 3522861)) (node (lf 50031738724379) (lf 68723570810909) (lf 15101321437) (lf 3539303)) (node (lf 7084274890716363292816) (lf 106115624206496) (lf 16040943791) (lf 85772107743256))) (node (node (node (lf 24740957888517) (lf 138550545711156) (lf 24740957888517) (lf 24740957888517)) (lf 6936768500368374268044) (lf 5704933395) (lf 140204511576254)) (node (node (lf 117110136283283) (lf 819272) (lf 117110136283283) (lf 117110136283283)) (lf 30239992635415) (lf 68725718491165) (lf 3408193)) (node (lf 121506840682651) (lf 139101174472877) (lf 128658095751330) (lf 3375485)) (node (lf 55528088969251) (lf 55531042086981) (lf 1007699) (lf 10201382936))) (node (node (node (lf 1433735) (lf 105565599039546) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 14832804051) (lf 3514795)) (node (node (lf 47832447000599) (lf 17047347326) (lf 47832447000599) (lf 47832447000599)) (lf 3557105689) (lf 8265136760400524181660) (lf 3391829)) (node (lf 10805829783) (lf 69823216705583) (lf 109412288176133265261609002) (lf 10470088732)) (node (lf 1368103) (lf 12175328519692063703106) (lf 7986798679) (lf 10469802012)))) (node (node (node (node (lf 4630683653) (lf 17046683688) (lf 4630683653) (lf 4630683653)) (lf 58827831894059) (lf 15906513101) (lf 2072701)) (node (node (lf 82814444134824463330082835) (lf 123158187999296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691421747) (lf 123159665344664) (lf 3522845)) (node (node (lf 1677893641) (lf 17046683750) (lf 1677893641) (lf 1677893641)) (lf 33539064504365) (lf 9371954918371161129118) (lf 3514795)) (node (lf 88521357631641) (lf 9371810785588483047582) (lf 16980484301) (lf 14228185172))) (node (node (node (lf 1368199) (lf 102266661453876) (lf 1368199) (lf 1368199)) (lf 90673421238057828838834188) (lf 1958095) (lf 70927023726687)) (node (node (lf 15944596496389) (lf 1597540) (lf 15944596496389) (lf 15944596496389)) (lf 3557072917) (lf 53332555816989) (lf 3506485)) (node (lf 102815008792731) (lf 106115557187741) (lf 15101321377) (lf 3285391)) (node (lf 8265006124671490523280) (lf 680003) (lf 16040960209) (lf 100065759117336))) (node (node (node (lf 95118293049477) (lf 12214362166) (lf 95118293049477) (lf 95118293049477)) (lf 8707709974640019669132) (lf 14698586323) (lf 70927023841345)) (node (node (lf 99516071190661) (lf 14227767375) (lf 99516071190661) (lf 99516071190661)) (lf 104465887019158) (lf 121510733455517) (lf 3375433)) (node (lf 103914386137229) (lf 139100905971869) (lf 1603340847750594596) (lf 3473789)) (node (lf 55528357437477) (lf 116561454579844) (lf 679987) (lf 94568469331996))) (node (node (node (lf 927837191354318982) (lf 12482895930) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 990909030104334484) (lf 3244301)) (node (node (lf 84022336846697872777953286) (lf 14227914836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 94905178124558541550665754) (lf 9298167940976408625308) (lf 3539285)) (node (lf 12819095707) (lf 106115691405471) (lf 16040943843) (lf 12080021511)) (node (lf 56628540153895) (lf 1925325) (lf 8523849851) (lf 11543085096))))) (node (node (node (node (node (lf 1204357) (lf 548904) (lf 1204357) (lf 1204357)) (lf 100067236438150) (lf 1925339) (lf 8255266875)) (node (node (lf 5436219409) (lf 12483067962) (lf 5436219409) (lf 5436219409)) (lf 26941055115281) (lf 12618104422856248573974) (lf 3293455)) (node (node (lf 100615985488019) (lf 14362132566) (lf 100615985488019) (lf 100615985488019)) (lf 7010609527555859234970) (lf 69825498701911) (lf 3490135)) (node (lf 1318945) (lf 140200686117039) (lf 1941613) (lf 12483354682))) (node (node (node (lf 11074117765) (lf 13087637548) (lf 11074117765) (lf 11074117765)) (lf 129205167038635) (lf 14832738445) (lf 14020102025498287898684)) (node (node (lf 10403111059) (lf 589891) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 14832853203) (lf 3391779)) (node (lf 10268893321) (lf 68723570860061) (lf 70925010313249) (lf 3506533)) (node (lf 106113677893785) (lf 4362575905) (lf 1957999) (lf 819207))) (node (node (node (lf 40134926016521) (lf 12080242740) (lf 40134926016521) (lf 40134926016521)) (lf 130304812884139) (lf 15101206733) (lf 115457101795695841518534718)) (node (node (lf 29139004465157) (lf 17046683715) (lf 29139004465157) (lf 29139004465157)) (lf 103366241173652) (lf 68725987057749) (lf 3391803)) (node (lf 981871590655615122) (lf 103916399599773) (lf 1859683) (lf 3424627)) (node (lf 12013838499) (lf 1859779) (lf 1712305) (lf 10201137176))) (node (node (node (lf 647215) (lf 116560447045686) (lf 647215) (lf 647215)) (lf 7449600047) (lf 1744981) (lf 3252619)) (node (node (lf 117110136348821) (lf 15034081376) (lf 117110136348821) (lf 117110136348821)) (lf 3691421737) (lf 123709890863261) (lf 3195211)) (node (lf 8117414157133615890572) (lf 1564735) (lf 65427854647335) (lf 3408255)) (node (lf 55528894275589) (lf 1477224663142154308) (lf 1859795) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 1695784) (lf 1335431) (lf 1335431)) (lf 2751782921) (lf 6241787981) (lf 16980599003)) (node (node (lf 14026940557) (lf 12885450816) (lf 14026940557) (lf 14026940557)) (lf 12953460911) (lf 999917328870719638) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 15033221216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9224218816401005428890) (lf 140202833862875) (lf 3440987)) (node (lf 35736342732825) (lf 140200551866551) (lf 68726792429645) (lf 1597575))) (node (node (node (lf 7231862348606289805445) (lf 117659287601196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053937981860438178) (lf 663631) (lf 139104127525053)) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 16846151899) (lf 3522857)) (node (lf 1269787) (lf 68723839311901) (lf 12987084341976450695200) (lf 3424615)) (node (lf 123705863905425) (lf 106115624304816) (lf 13503516619794991923246) (lf 16912539772))) (node (node (node (lf 83572078723204) (lf 123157382692916) (lf 83572078723204) (lf 83572078723204)) (lf 103915460010125) (lf 1728595) (lf 140203773386943)) (node (node (lf 99516071190675) (lf 14227767368) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 68725718556749) (lf 3277119)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 7181492323) (lf 3449251)) (node (lf 12013887651) (lf 55531042054213) (lf 974931) (lf 117657945423896))) (node (node (node (lf 1433745) (lf 12214648886) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 1531274456545771540) (lf 3416479)) (node (node (lf 1237015) (lf 1695846) (lf 1237015) (lf 1237015)) (lf 3691323417) (lf 139103053717661) (lf 3260753)) (node (lf 2080595991) (lf 34638576148527) (lf 13208400242012120989734) (lf 3539327)) (node (lf 94569074278532) (lf 647245) (lf 8523800679) (lf 116558702215196)))) (node (node (node (node (lf 873787397950718084) (lf 819240) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438613270563) (lf 7315628109) (lf 17114816699)) (node (node (lf 7674638256168252833928) (lf 13893107776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 1843413) (lf 3326235)) (node (node (lf 1677910037) (lf 16912449636) (lf 1677910037) (lf 1677910037)) (lf 35738222026797) (lf 140202699612319) (lf 3440993)) (node (lf 53330676293657) (lf 140200551833759) (lf 16980484331) (lf 1105999))) (node (node (node (lf 581639) (lf 138550008840236) (lf 581639) (lf 581639)) (lf 59926403964941) (lf 1712335) (lf 1139548160517701820)) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 1810525) (lf 3375413)) (node (lf 50031738707987) (lf 68723570745373) (lf 123710025212113) (lf 3391851)) (node (lf 8264866511433774596240) (lf 106115489988768) (lf 17114718383) (lf 10200875032))) (node (node (node (lf 9887797121270329483268) (lf 139650057355316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488486564) (lf 6107619411) (lf 140203706269886)) (node (node (lf 86321931657349) (lf 835656) (lf 86321931657349) (lf 86321931657349)) (lf 93696104730988573316399126) (lf 139103322218715) (lf 3506497)) (node (lf 121506572230805) (lf 139101174472861) (lf 59930162520101) (lf 3391869)) (node (lf 55528357404707) (lf 55531042021381) (lf 1007667) (lf 138548666662936))) (node (node (node (lf 1433759) (lf 12482797626) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 14295916693) (lf 3522821)) (node (node (lf 47830836371475) (lf 117661971955796) (lf 47830836371475) (lf 47830836371475)) (lf 4362412057) (lf 9298167940976811344028) (lf 3424597)) (node (lf 12819112095) (lf 96111964126363120197550110) (lf 16040960235) (lf 327687)) (node (lf 30239321546787) (lf 1695949) (lf 7986798647) (lf 10469818396)))) (node (node (node (node (lf 78582687194285503361908741) (lf 98967589650476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 58827831861283) (lf 14027432077) (lf 14020102025499227553884)) (node (node (lf 10134659219) (lf 12885721152) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 1794139) (lf 3440927)) (node (node (lf 10330320810210796666888) (lf 139654889193596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33539064504349) (lf 9371950412022486253726) (lf 3375461)) (node (lf 106113677910173) (lf 9371806279240076607646) (lf 16980484269) (lf 14362001415))) (node (node (node (lf 1630343) (lf 105565196386356) (lf 1630343) (lf 1630343)) (lf 90673421238059478307602444) (lf 1712209) (lf 70927023726655)) (node (node (lf 29139004497941) (lf 835651) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 68725718605909) (lf 3522869)) (node (lf 102814874558611) (lf 139101174472891) (lf 123710025113761) (lf 3309935)) (node (lf 1335331) (lf 811075) (lf 1958097) (lf 102264782405656))) (node (node (node (lf 112711552966797) (lf 13087719478) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 14295916691) (lf 70927023611969)) (node (node (lf 117108257235077) (lf 14228774996) (lf 117108257235077) (lf 117108257235077)) (lf 100617260679318) (lf 139103053766813) (lf 3408201)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 1603336999258325028) (lf 3506557)) (node (lf 55528894308389) (lf 56630687899719) (lf 13651140118577370775602) (lf 98966515908636))) (node (node (node (lf 1187857) (lf 13893058618) (lf 1187857) (lf 1187857)) (lf 26941189365801) (lf 1761367) (lf 3162383)) (node (node (lf 84023517546408279781031942) (lf 138552693194836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 94905178115550791936065562) (lf 1826911) (lf 3359063)) (node (lf 14966579355) (lf 140200686117051) (lf 16040943787) (lf 12080701492)) (node (lf 56628540137507) (lf 1794255) (lf 8389615723) (lf 12080021544))))))
set_option maxRecDepth 524288 in
private def p1717922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb72337c60b11b6182c33789188213042416f46738dd20fd2337c60b119223d44d6859d079e19bc30585e512e21c9433986f913b602c4163835d0ff603043ec849b092a244c48584c908a211b24edc47313b612dc489863909920d743fd49718cde182c2f2897103a6266c41c81dd103927762a4855a92e3182c1e789dc8cdf182c42b866f0fb21d0e17a881c8cf7152422885f508e225c44f286f28cdf182c48e860b10ae236c24a890b0936244c308888d053e17ec48c85f507be11441e7854912e21d0c3a2867b0cde1b74379870107ce11b4291848093cb1d943a146b9814e1ae24f1c0cb13c313244eb49df8abe176423849dd8abe152448e49db8926236c48589d9879e25da4ebc3cf08e527561aa863893a7031423846b982f60522338c6b90d7619c4339875b0e4a18942e9855c93a3156c2b1854903c620d2106c353075e0edc1c4820c8dff1d9437f41f3855e0de418541ed83da00240f949cf81422736255814693970ce44e4c2a905891b3e342873d0d9d271e1a88964938b0d4431a49c3852e0a3c03e49c1812609bc03e41bd8bfa18820a2c17d028906e60dc806d037926fe228848281070fa404183e6937b181417d49bb8eb61bde3a786f687170e2c03e813d071a0c2a1c5c221071526e637383f487170e2c18449b7862e222a1c9c859063a20821c8c391072601f24dac225061d26261bd89889367141c32249b1871e0b724d7c60b0c6926b6306860f081126ae27783570c6926a61c3838900f9269e1bc82dc934b251415f49a386b626860f482ca933f07a44cd499d872e0b724cdc35b058926663058630932f185c18849958bfa16443104993925e15b24c8c6030c451ace11f86b30c41263e3a0875c931b0e14329498b926e157a4c4c37d00f9261e39287410df1261638e875e930709b44c0c17700f91a7633c869c8d671d743a086b28e431d64390497f86fe0c2a4bec37f0ca925ee2cf863292f319c438b49338c6618e4306893292ef11442384975866a134c3124961855a033c16346f58a66258437a494192821c824abc779101220141a682cd058a033c4ab49738c220aa418748b19162005a4b8c4510bbd25be3ce88df00f902be22f80ae8d631ac4391c74f0e4521e643c8787002d1d8e3b183a892db2574389496b82fe051a4b4c06907ea1a043a986e692cf0b6c16f8181021d259630586328e371c7438d49638a5e1d5e3ab89618eb21c524a6c2ad01aa0b1a3b1c94d0ec51cbe3a7872e92bf13240ca852e92bb1d943b1495b854e0b724acc6110bd9255e155801692ab141c29749538ed225463a78702929f11742f6494d8eca1b4a35fc6790d7d252e1c286549293177c31187430eca1d524a2c6750d791b1e26986228d131d0c2ef466d80d219b43444361899a14ba106c1a900f904161068861020a236432888d70f26233445483e10b4e19541b386c711260dfc43d860305420d82395c2e710150d862fb880b03fa23542a4856b0e5a1cc433786730e8a1b042ef82d7089e0bbc077848f0f8e234424c8451119d083608288d90ca2235c3c988cd0b6e169c32a8367070a0e3c1cb889310f601f4301831b06c2251446986610c461d543ab875b0cf619bc338872b0daa1c8c46a85491016198449d87c7041a0bc41d48845032a0a9c3f580d9058e0b241ac81d3105216442ae420d91aa202c2a4820d0ad617d44a3c49511a12516449849b12791bee495875a8ceb19d437d494384be096c0e2823292831d6436a493f8eb21d5a1b0c361127b1f1c49dc2f710150d8625b8499119e131c46981af08961512082c6510caa0d8408289238b7618c2082c5b3119a22a449187eb020a0c4c319859f10520cac191889306fe21ea082c5bb020924e62fb854903ba07f42ae856b125f1c7c492c7650e55041631983511126041443086c785d6202a082c633119a16cc1b385b70f260e5c03e810511a919f600b8205013e0b7a333c5c1012d041615388a9119a248c3f5892f11a60d44449834510f60d6c4148933119e12dc46b8105016203043e382c9092a049c2f68925046f001c00881ee824f07242aa4105901606540ee854900fe0a9c2d385bf0b82049c08282370ad617d4468849505ee1f1a11bc72b0e5a19ec33786990de61c7c363815108de157411b85d505f5041646588a70f2207d40fd81f905be174434d86710dee11bc17b84510f8e041446845d182a2053c02a81330262104e00180690cc61d4c34041278a9217442ee846f0de61bdc33d86710e561a6c2b5815103ea0bdc02882df0f8e049c092809686c3195432888d70b6616dc2d388cd115221142dd86330c6223544058313096e248c497893303be1fac46988cf01960d8415f829f053a21ec1c7886086c31fac42280cb03be152435b86b90d761af433d86710ce619d4395869b0e4a1bec2ae855f08260f5c1b0856b0b9e11ba1b0c7eb06261e4c46688a70f2207f40fc8861070a0e3c1cb8361112621ec03e8235032a01fc02bc151029e015c099867d0ccb000c3338664926f1aec49ac7410e491186230848e8db319e436c493389b613ac2044361870a0e3c1b049318eb21bd2497c4d709ca10223a6c00307ea19943a686e8925b101c27d492b8ce21ae2494c87b110e2204493c3cf08d910162028016924b129c20484eb08c9248e26f84f10811248625e85010a5d) (q (ReplayFast.packedGroup 6 0x3aa538c2a7058929be05d80cd0e9929b63208a6b92a61202534c5490f8e299e1e7855e94cb12e426286ea94c7148424e4a618886110452c49b38be226ca52fc2ef0fad29762a4856c94b70f3c4ef48bd801622f252cc5030a1625a252bc2170aa21a2a143c28700a608fa45ac8df06aa232445a4a5590561674462c00b1189294e2cf89d494a3004c38e4a4f88aa11ba526c8490c7218d42cb859d0c1e292e00a801300161d02509c0150026002c3a249b98556268e0f482c486bf0d7c4bf4997855a0344163497f8b3e18e2464c6350c72183430785a30015231600980150e19230600a80130e9122f600a801310f122e600a80130e6122d631a86390c1a183c2d18759802a1d62458c3670ca922b610a841291530bac17687b686570cac3ee83170fc50cae18c832b104522461a882c690bf20344038412908708942d78014904f0abc1c7899690130adc15a84028fd31094210847c871b04f41c683068f8b185c184479d8c2e25fa145c33b05160a443c7c98900fa04f418341438956186c0a1877b856a0c3a3bac5eb08f91d963ed81df0fe9050e30d840302860adc18741438286100a3acc0130e791d4e1b3837f11ea141c505474f878211f233ec00d0cf90e2e1a3838a802f1e9400b474b8f5e1d2a3a4c7730e911d1e3c187468e8b1e2c3a247418efe1d0239ec79d11611ce63d0873c8e6f1eb439c47318eea1cda38ec7a90e611c463d9871c8e1f1de4388470d8ef61c3a21cc7930e1910263cc840887731e341dc43c388720f0a368c7990da110263c78408802b0054204400b80161022009c0130811005e45c80168e97231400b47498f8a005a3a3c85f002d1d1644880168e83210c00b473d916a005a39cc8c1002d1cde3f480168e6322f400b471d9192005a388c809002d1c3e41380168e1b22a400b46d1915a005a201c403002d0ee61dc8016878b0f1400b43f987f2005a1e0c3c1002d0f1e1e380168cd71b4433546978da21a5a034c71100d1000e39e80028ddf1cf437746db8ea626e2331c7530cc5070636d81c0813b1b6c04e401f8db6007a357c6db0d5d1ad636d86b48d531d3c35446e18e9e1b82353c7590d4d1a963ac86a48d3f1d6434f46838eb21a0a383c71d0e0d1b9638e86e48d0f1d04343470b8e821cc2371c7410dc51a863b286a08d171d9434545df8e92177a355c74b0bbd1aa63a385de8d4f1d142ef45758e7215d2352c7370ae9128e38784a28d431c2c251469f8e1a128a0e0c6ab03811a2e35281c08d0f1aa40e046838d4e07020b9c69f02e519de3508172813b1a2c04e40698d0e01a2334c68300d1007e33b801e800719a4001466b8cd6000a2e8c3230ba119fe4d1867e8cfb004c33e438b855e0e2a1fac43507e927be1df89ee93830abc16e49a3852628aa4cfc2ab1345080e01a820281fb00cc07e45b1886a16c2222c42f088903fe01980fe8cb30e3c32c45b9887a2702026c2ab133d00e601c804c889b10dc226410f8076043a088c03b0221043601d810c840f00f41034205807a081228ec43b0a3911961e2846487b30f041ec43db87820f6a1eec3c107b9049e1e381268aab0f1c2aa451f8876147a28dc43b0a350f8621e85b887870f0c1f0404f8072013a4e7c2751425055e0ab89ce94930e141da4a478a9215aa342c9eb0c450c3618680688cb3185c32c43778d0a0dda331c66300052916119825494870f3c1f446cd8db61b32362c7650d89260e04989828d131d94344428d852a0a3403e46e7844a0c222d7c61906110fd61fa85af0dce1d4c39d410b82160b72520c5e50ca912a625484a50ca928fe212842704b528f601d803d05c527964f28622942b21fc50a4a3b8f6e077c3e94a39883610942e44a29852e112c2e4467f867a19fc5144751866a0c843f146a388d211b233fc61706fe0cf414789c3027a0c1c18582b51426194a1f1c52b07c612020cdc069033619fc3a886a2946f01bc036839e8d9f17f431144fb87ee0ffc27d46858d9e01a2186c73d0d090c1e18685e5060d28d60ef8832946712a4255830a946322144468507110528be2d085c8945b17f43224a2b867628a61bf83b2944f16cc2cc85c888d31764234855e944b11442374a23805603b2510c0ef0905287e1c1838100f928760f181db102d286e1ca839700f92866228889a925b0ff44964a178c46175423644fd88a2121227bc4fd07f613da50ac78700f9284e2bf822e94230a7c19082be941f115c2808480941b1d6c30f4a0b8bfa196c3224a0981de12124bcc3e709021bfc36e47038a5e25e43814a078b3a18c2502c91d0bee21ca501c90b0bf221ca500c023059927fe30189fd899a188a375c6eb07e927ee1548341059527e622183ea93030b7c16e8277130126ee4f689bb0c4527de1a782cc93eb175c2ed862513e71a4c2ae49f188a20f3c23889870ab527be2a785510e9927b6263846e93d7175423749e983ea0b7a4eec3cf13b9279e31289e5937611ba4d6c3df0ad9263e148828b00f926160c885328e4b187c349c98f0e491a464c286908cf319e434949338c1624cc40e46818d0201a2499c60b11ea23244d6859d0c16232447a866f120224cc4f287d905ea215c1a882f711492796305866f13b712644804971926e0afa376c0e7058d1ba622280690dda1d4433f426984d208c233ec5e50022027c33e82df04ee) (ReplayFast.packedGroup 6 0x263c1d74b7786ba0b1a4f4c29b13d12dd61e7888096e711442404b7187ce15a449286dc96b7120455ac5d90ad1045655a8875022a2d6a5b3c5d90ac12d464928568969f077c54f411590f604544444a6f897213145374115822a12644404115910e0f3c2a48115092a200c44185f507be11445a6848109fe28c430586510b4e16ec2b48631124a12dc3798b54969b15245b84b43926211ba55acb67156a04545a8849d10fe2d342cb859d16862d3c45e4b6796a22d9c3df4b51910e222424c888110f60f3c4018ab5110611442fa83df0a922d442408b718e021c1439086e30e16157c1f4820b0ad92d4655a888310f60f7c2fa84991102114408a84ff1462182c32885a70b7615a4318872d096e24c4494472f8ad21ccc39787070ed212042ea8abc956b2ad424a87be956b124455a85870226200c17782f510b220f41a88a71158e18cc5a8802b0cfa03aa55ac87b09222204443887f10060bbc17a8859107a2dc41a88a7103a62ccc25b8ab496a321fc31c863309be13c45a84b718162031441e8b6f86a22b1a5b6c60d0c652dae0ef855e96d313245aec45108de12045a9c9310e01045644384931106125c440887b16a604544444b5389361efc5ae858716a62d9e1a8883d16cb0bd44014b638b3a18e25b0c55b16bf261c236411587be17d42288549079e27c42ad871f0e4e1bfc372848507d2045424d87be96bb21d424d8b5b8f7e2d6617b880296af1a2435b4b5588a2119c4944b5390fe18cc31c860f0c1a139445e4b518c1a22f243cc0d501d221e25a7c60f0c692d3631986390c1a2d0e43f84db16852d2e30585ec96931c1c3994b4794ee256a38cc6e30e312c9e5938650968b24942b64b41910a12445a04b4389d622f25a0ca310a5d2cfe42c860310e12cf6194831b10792b3e18d8ace955b2ab418a8854967721d41938af1064a2ce63f28a7b10492cde13b82790ca52cd652582f115612cce1e789d7130e158a138c27116651b9e15a86e6827f0adc09f830a9667072c1174b2d805603aa4d3c2af134d2aae596891b1036236448b854915560bbc4384aab879e030417a82f710aa228c2498aab1212157c4c38976965b2cb44884a819502256a598c2a716222cbe4ad82df03860e041024b2d8992030440d891b11b2245c2a489d7079e1be417782f505ee24d4438885511462aac2af410d82ea0432595c70b0d8102a6054811096530a9c16f4a2f88ae11643a64301842e0c02339c0f301e2104a07bc9690ce6142433280f7137d0a5614a8449145d2b461a983b6959f0c4c194832d065e20f441187e3159e07ac0f4887915a20ab41634b278b4e15a258fc2a706b20b1c53881e915f52c76149835307651d765918591126a1d743104abd8be2141c3204469898e188c3ad87230dee1d541e789d7163e2c74236858f0b1217742e7845508d21bac55e81e10cd52c96149834d076d2c8e2c88a8a96430d3c1634b1f879e1a5e2ad85d908d915ce17e809b05f60bf42b981390d2e1baa58ec453097e2c0c3114afd869a2bf258dc83106a61fca58cc7df06a6207a58bc7dd132e1c32580c7f701c62c0258ac7e101c61d1a589c0e308712c162638b050c3d2c4615382c8961f1b8c37c4a7b86b229ea586c2ef05ee216a585c1310312053a53dc2a714e20b1c01581e914f52c261c283b086e31bdc39185630ab6074c2ec82cd016211c21b7c37106de19a2583c93f0c4505b609a816c960b1d6c37b847296071d6c37b846c96031fdc068873695ff11542384afd87620edc14889a895f7038c068873c95f3180c19386c695ef17642b64af58b66184c3284af38ce615343324acf858a0b3415682ab159d277e390893107ae07844ef4af186360c8441f4aef88a611b2576c7f306b220c2575c38505b92ba61a7834d0fb92b9e0b782fc95cb1fcc06880e3002d2b8e156874695c30ef41dd846c860305c40b7830095770d444e28abb0c712b7e3078ab095bb1bfc2424aaf876e2abc1d84adb854e0e1416d4ad991e6005400580130e951d6646f87589183183c30687cb0016230256bc59d14252b5607789e894a323ac2ce801500162942569c60d0c1e292a568c0d1159f038c43c48c18f96183430788c0959b03440718748959712e42974ac986a20d743f24ac7854e0b1a562c35b06ba1f72561c3c5078e17b2560c42f086614c20b6c4530972140c350416b82d605b43224abf877a0efc3444abd83aa1534234868895771834307859d1563203c5584ab98ed61c2c2b44ab783d60b3255ac2a70c7229c431a82c70b3e165c2ce860f005600540f74ab381620304163835d0fb52ac6005801500261c3a557c38313852ab61538313062e0c6453882c7106e1fe40f581e901a21d2a555c1d303ba29c41a6883695531bac079866c8eb3002c3ac4aa786ba18d2552c3b707620e0c4c74a13912e284a45cc00b117128d60ed8a3495472134550c493109d2a7e2a4855c953b0f3c54dc3e90abe2a6639086de952f124c44e88930992275c54ac3cf15271be449a855e95231ca42af4a558b3e2952547c59d0c1e2a0a546c60506d226ca525c849149529ce53982c8951707742ae4a8983ea2a1e16d82df03022a1604f810e9507219400a800b00261d1a540c2df14ff09dc53ec1c3040929ee068874494f30304264846e94ef09dc1024a758c0a26ca539c0110012))) (q (ReplayFast.packedGroup 6 0x45e1ef83cf0a92045c2b6497785be060416d41178e5a1ccc498870712ee045c27e4be7925e15a25dcc7f501c62ee2341c617071e194a0ffc2a10a9217dc0ff821703ae15b4341872c97cb1214355c7070d552f8e1db83af070e2c9a5f0c45109a603044f34bc387fa2f0a5efc4650bd90b5e3838726822b17dc08a82d697bb17dc1ef80f516fa15a25edc25906c91a5e312875b0dee1c8c34b4bd98fc20d4c4104bd78666078c15f4bd5898e2e144ee4757899a06543ab4a17926224fc50b4bd389221f3a5e8c03b007a0b7a3abc5330eae189a413c17b104d2f3e2a483cf0dee1c8c4eb855f0162074c1644bcd8afa17b257bcaf70909046632d811897970c84192881e82f7029c0bd436d8bde0db42d68642820f041c4ce4b43832a13245a14bc9862627245674bc78c0603da08cc5f10a0e04625e2c37314e92f0e20384f497830d0c1634bbb8182134c4f2476386260d1407b8a8d06d21d8a5dcc71d01a21fd208dc61105520d14185411988a22eec08d8119177227b21d2c3a512c52efe1968994977b13343da4bbb898e14bc38987150dfe24c44df811714492ee65a989be976f0de41d74bb5870e16dc3294a2189fe28825a1cb430a5d0b462f885070dfe25744df82d113652ece264896c97530acc50f8ba897630d641664ba9975201f25d7c43d08761942348c691023d2eb649f899497570a841b982d69753041c16e46078cbe26ca09cc30d0d2a25a409c860705f905ee0bd810e974f2e9440282f30f6d2e961788ba385ea1f02172cb9f100a0b944004b9f85e20b9c42d4b9790160bc44494b9589a628925c5c007002207c2536c0cb017e1f324fec4cd12c522e62fe89fc82130acc08447ed8fda22e2397c3df0be2141c39785d30bb229b2446c88d064e1fea5c1c27304ee07425c0c07900f60e7a5bac32305f9118e23180a109692d9641081db10012d661c283ae96ab17fc2c48620968312f4281852e95e7152c57949f393e62652595c1df0ac518de278859d0c6d2c9e0d4819f00f916e61c283b1075e29042dc4b0f95ee120254cc1ab076d200e4118591110d03de07b8802822b2cac2b640f7822a03dc17788589463131c297496d8c8a25b429749798b1207543a6487b8bee03d41ef84fc822b21ec08a88029107156c54c83e690f3180450788790c4521f6396893108d904563df8115092a220a08ac11511111e161e78978822b126c44284991102045444580f710b217e40fe83df098e1e144434879927e1c0243bc5090a0225a23c2c54916aa15b43a8c70b0df103de07b883d100621ec44388890f0a21d43a887bf0932125424d8b751102220c22883df0bea2d3427e848101de28c41c2895a8ea31e1443a8889110e21ec40180490ea222142498497110622041ef83cf172a0fa45878b968ea31e1443a80f7107a221c444854910f6200c08a888b0ea2220c2488881079e2e5426389d70df224d4591855f1046074c5bf47518a42044c2a4887b054e11fc1ef85f510ee12742b6872d0e422c8c3a8478590061e14440849905ee1efa43bc1f5170203bc16f4785822a222c56788871112152443d88030f0a21dc43e83cf16b21efc24a849b1106221422883df0bea19842638b83169a11a45c586f3090217ec49287e389fe2c9a3c3c1d316211d46411834d158e29c40f4887881ef1d4443a80f71102126417987be8ea31d4407b8881022a222c43f87870932125c3df888516ca2e7c4118aa506a61f8c266819116820e1414983b4973f2d9443f8787173e22341c283b517430e144e185c116f3263432b85e5030626725b2cb6510462e7c446838516f12e7e07b8881092e22143a88115111617f432d8803110e22242a4875c96f303dc440849709221e1c5208b79075e16e44c68b998cae185428d4b7994822d9407b8881092e124415d811510fe1e1c1b281a900fa2de42f2861505b6146c13c865696f3125c24884990caa2cdc28d8b9905c12d960c380f71102125c442849109321d4408a888b16ca0eb41a987e3099a2d0452081b700de2de432a851b17322e7616e8b9b85c20ac41024b99880e043c00882b30aaa253a5bcc5e505ba0b6c087801104092d960c380f71102125c4428751022a222c43f878712521f8c2668b41070a0ebc4c78a4182ea05e45204b41892e221408a888b111a196c5a049298352067c50f8b7881ef119c08a888b0f0a21dc43e8b650f7e125424d887b1106221422884c7110e24a437986f90dfe2494371893511120f3c2a485f507be27742af8a0f010615a42b6858f0b12079c0ec826501ed1d4608a888b10fe1e1c1898acf0ea20ccc43a882305262a941d781a9143d2e5e08a888b12ee11cc44184c70926221254ac54915292e5605880c5018220f43f18b93854e2c824ddc451098e26ea4b1c9630c452d0608a888b111a17f45a08b918eae188a5c7c25f04aa15ec119436183220d821f2c0b1162104761f2811d08e52e3658783ec96872d0c38a4b8b9106114444284c7111a28c42fe85f10c461d543ad875f0dfe1bdc5c4c71b07c611b25c3c2a716220b1c0e983130aba2e163498626970712644944b75910e12645ba4b8183fa21640fa83df0bea148423f82f710ea0bd441e82a7022a0b6c4458367070a2234518865b145a254c2434b7f869a29c2520ca4105b92df65a4848696f72c241c2819f16f3) (q (ReplayFast.packedGroup 6 0x168412d4141827a0d1c11280590282168412e414183d2017a09ec347001e00240a0822500b200543bd813d0b5e003c00481410b3200522c2c65d03790e76132826104210e2e2f8884c80bf2e7c41f82eb10750166007800902820d1c02f80591085094e2fe89b280b30894007800902820d1c15a805f00b200544c483910aa61dec30c817d07160e745c1827b04a616122d7c28d04b5160e305857f8c66109431a44e7808e27e2271c2a9058d09a626d84eb150505061a381410c3620244da422d8186277a0b2c0b5149d034e1bf87c480bb13a4337863480a31e0c4328051030e06ac0d4886b02ca0d9c4c489a910b221cc30284e709c621c432d886f132e17bc0698867098e25b42838869045a0c9402e88210e8e08a44d140d389ce034c073826913ed08b6431878110ba1244433886d045a2002273c051034e2fe43de44e381a618e40728a8f183109a61638beb0451099e30b8bb482cb01443c18865033e270c1d74051963a0ecc0284163898e11ca028c78310ca014442c89890761014602883b680c30a7c5eb405190ca1e0c13388730c0a058c41080d304fa270c40083b102fa06140b28051004a0184214841f17fe1514438886b064a196c436859103ba1aca0b1c0d302c609a40be83b084d31e0c43289c3076d03962cb863881a71e0c43280d304d220ec07284e70356138c4e18293052e15fc1d844e3953203963c1886501ca21cc133cbe30726067c4e140e5900221ac61185fd0cb6039443382691076308c06988630f02217416382a904520174436822d88d22182114c2ab15c5055632282670c8101a6034873e81cb138c4358c1f04d220ec611861d01a61e0c432822d033e2c9c0d48155138616d411480e5167e0ebc163894d04e617a4155874700ba160c2f285848b0716644368ba910dd0e4e1db83b1052e26a2116cc1f04d220ec0698393164a0edc16385e90bca0aa4155822d0b8a17042c2457f82fa0b340af802700c10e4e14783b684d308ac1348c23096e219c30e878310ca218443683cf076e0ec44e1829306fa208459f83930b221a5a26cc591079e1a5a115c49904550ece14b83b684532624114830684d3069c115cbf50f79039632d8873070e16dc5da84a90c2628e454140d38f0621940ac8b150b5e034c33f82690af6160c072863310e103960ac8b1501a621943c1867f07661bea069c3b310762c545f4887110e602c426c840707fa21c41d9883b0b5e2c5441080b1096e15fc27980e501a61d1c1158c208aff16bc2bf857b14520ecc58a81590f0621941d889890df71bec42c44d9896e307c433878f10d613642738a828f1f2084199865b0d9e1d843ad86bf0dee2d9415f85dd08dd0ece58a8821016212dc3c74269846209a413983b28b5f2c5441080b1096e16bc3c7c0e301ce03443a3878f10e20aac43382c510da074c2c88b3310c11e3e26f84f11832183454145af962a1e0c43285af051e0a5c3c788590df6308e5f488708df720ec41080b1096e1bea610c8590df721b4199859103c61bea3bdc6190ef52fa626f84f117d22db45414c1f89da13745414be9884a2fa237dc60314221bec3124c1d86ce0bea58ec293076d2c5614985af82b20eda111c57b0b5d017602e887106260024003814b10b20c941908821107607ac58a82cc80bb0c4c60e805d0b3e16742cb8393150620ec30784df138901761898c1d000e1e0c432863917fe137c541860d183220ec1c9829300ba096c12f822300562c9c0af8b1d02fa052260ec6110c6618442ce85971506306e26f863498332714319863717d3137c5d5c59715050c362cb863281ff0c3434680fe97531524400875d10412dee269845113c92b6606c8bc0957b07a40f5874a8eaf2aac3fc46e98b42166456c440d9266136c31841178bea045a1f1c6610ead05c6263865b0bfa188c3aa895d157a1bfc22885f10a0e1d6c37b846d0ebe1c6c1f189b304ce26fc0b88435006614bc2958085081a1ba23b1c65f0ec50eee1dd8be894c310cc530492986a624a243bc43310ed19ce019867294b310cc52c4ab58bea2ad23abc32f0ead2cee0068ba8945f0d4c5bd43bd877a28ba3c7c33d0f1d217e3bb885e90870ad4421498197a226024ffc32713fd29061cb8a4086030a8c180416d8c1205b252bc2a314ad19f6003867c963317cc5d54afb959e2cea546c65f15192ab618d8aac95d32ba458c4acd81ce2bea462c0d9159922f641588c4878721fc45e403f807e0f0a605c8f50016302a60bc1cb04091d461ad897a88e3152422883df079e15b43a88470982b0f9c291846c857b11c415e855e9827249452e4c11844e0c3a607c59b0c651a4e34986248827010c2094c0d87a6079c2af4c0b91ea0054009871098130dec18781c5045d301e1538351058e0b7c0588c00956b1bfc4928ab5090930161bc82af05b5300e25b89d6980303bc08f41f386f218440f9496797a2259a085ca1f021601f25c6cb8d08d907ce19f82af03e605ec16e4bff86ae13c431c4bfd90160bd44224bfb84be096419d823297f32fd45fbc83b05de1ffa5fac2e905ea20025f9c81710a22fc6173886c8deb064426486f517df03044f04bad975a1d9a5f6c6ff0901066622181990a652fae0168774935b15244d646078a9217cc1b585070c0e0f7c3b6876b0e0e1c2c24382d30ad92fa61e683d30e99) (ReplayFast.packedGroup 6 0x23222dac071131d005603880148b5f01c450f458580e2260a2b3c07114350e4603883908acb01c44d4452780e219fa146c071051913ee0388980891701c44e1420d80e2083221ec071131101f6038807c887703dc18a8af1114510de0af816709560522216c5f30bde21ba207c5ef08030bd440c43ff866a0fde42d80510fc10f0e297840f0a610e76308863486ef0abc16f425d879e274a123c33f0c6508c61ae80a6845f0f7c24041cf98120c2a053c0d9158d01e606c89f680e3029c473825d087a10dc03c8071112e233447780a711ce124c47183df101e23ac2e48293105607742a48049092e2a7446f40a7887a10dc03c8071112e203c47585c9052620ac0ee88ef0a92233413e83ff08020fdc05387cb009208bc471849111be0f3c17a855f10921c7c394872712ba19e435786e50cea08441f48bef03ea07f42b385650fda21940e782a71726301447a82db05be02c443f836701de275c30286430a4e047a117c0a70f9601c444b843700f210f42e4829310562334477880f11d60bbc43281cf11ea08bc11888f2845f141c177886507be17d402481dd0a922c8c123865b0e3e1ca4393875d0e5e1bfc4ae86af0dca0c941ce84871366139c079822e846311fc053807900e2225c290880f0f9612741bb86330c72179423c889104610dde1a8823185ea2122053c8ef014e23cc11888f50bde233440788eb0932237c24a8376837b11440de40a7887a10dc03c8071112e203c47585c9052620ac4778549119a2c8c38f8925014e21942fb81fd0ada0f7c24a88e2814f23ac21e843700f201c444b88ef0a921724149882b101e029c0e782470eba196c47a437791c60a661e784510a0e0f7c0decb4d090101ee077848680e30e8447588ab0f2a10b41ff840108760fdc21e880f166a233417b82eb0f96219403888f3048e0ddc47a849b0cb212644738afb11be1984234407180f201ec0388437087a172414c835b037a18ca1bbc40107fe0fdc59a880f05d6219415382f70f9623341d083c315f60cbc1bb43c38cba203c12388eb11561e5421684990936237c23488e6871b0cb43ae437795b21fb2188c345058d0a2e23e802d07b508be3ca842d06ed073e21d843d048506d60738b9282830d445388b2d158d029e1ff840107ee0c4c19b83250fda0f0c0d38379076101e6475880f0282161c1ff807b00f210041fb81b50b4a171447788cd046223d40e780a7054e08bc14583510c560e6c4ad82db040a00440e681c30bda0b24245847708c90a2e153807b00f229c4163802b03de070c16d82df0736048c1db87cb150a061c0248491180e237c347872113b908be30883450c6a08bc18740a791de17bc2a483ff08020fdc4248b4f0e3e0a2c07b80a706f22cd444b40a7855e18441ff807b00f20c24188834b028e029c008820505c50a2e302829f0d120bd43e58499092a237c22888e2839f21940e782e71091073e43281cf05d6225a0e7c86507fe01e41a883b7075e0bbc3e58961034e051c1188973170106d640783ff0b3e1ba40da88ef0b0e073a128c54907be264c4ee41cf919a094414588970cba073c42485fd071a237c24888e3092e239c27d860710c913ee3cc840114e20a9c0de812703d607a44a683c50bd90e364ee83cf071a1c9c47386e509361f2c02483e909260f7c471428b839e21242a4825107fe10041fb8293164a233414588e71532126c24984970fda1f2c47188df018227c2145c5fd00f201c4290865b071a237c24c87cb051606da1c6c4c7068f1c944ee428b81ce2b1c1778864839f09442f785fd07fe10041fb8b4f0e3e1c8c4ae875b0516225c14981cf06420cd407b87ed1532239c32d861f098e237c24888e30ea60eba0e7cb4f0e461d6c2fe81cf0c42196c473428b86521612128c43b087a23d432b825105162122128c8f5175e185c2f2843b087a195c03d8079037a21941cc8b25058e04a417787ca837b179453881eb03d20b1c33e86d0836b0ffc3748587087610f41898251037a23d432b8baf0c2e23bc46681b511ce0a2c424834d112e19845ea88df09320bdc3e5428b85e20b9c44b838510c906d60da884905ea097624d87ca836b01ec03c8071086e10ec1ac834d09360e640da8b110a8a11e427d41bd8626097447388ef119a073c424834d112e19740de875b0e46277424b88de85130a241d441cf8bfa10dc21d8b4f0e461d6c31086250cba12dc44b8545039e0bd43e5425d8626196c0de87550eb6257439188ef119a2d3c4ee884911be0d041a6849110fe225c54688e2848f0ffc200843b07ee10f430185fd0786196447a4243870a195a118c60b175d08be0ab82c682830ffc03d8401042605042cf8a5514a208c411781c5101e161c2e288ef04ba0c4c19f8345112e21245a786b10485050620083f702821692121c28503b608ea0a0c141048e090c122825d901e097443282eb05ce225c4e5884884bb0ffc20083f7176e097444b41cf87fe10041fb81b1034e239c26687ec8283084c03d840110fe08cc11881cf038a072c12388ef028223cc190829f11d6180c2c3880f05ce2d3c432871f0d8a307416d425d94e22cd20a0c2c5109104f627884df002901661a3800f044a016409e8141071a16d20a0c13d068e003c112805902820a2c2d74141868e0164112813d0282168412e81e905ca1ffa2dac28d0b5f)))) (q (q (ReplayFast.packedGroup 6 0x10dc26987f315da069401180ef09fa1c0449f8995121910de0e98451086e243a260c16b014e055424a8903093223e4228890f11a60f7c40a835b106213044868549079e07745a6855f09021c7c31e8b508983029c40a816b02aa0d6c4188285153203dc11887f3121e125448188d3093223e426584c109a214343818b108a1b243c1ef81d30a1a1db438384fd01de25064ad8a7f1651143618c83690c0a1e8c45b88e506da1914321850d0b5225a448681930a920f3c1d489410abd132e0b580a7092a240c24c88f908a2243c46984cb0e0702c40918b2903ea11c448644cb91a62c440e98437921a06362a483cf16be157a0aaca71158e033c06e812315e2005a053c16b014e206424a84991026202c408850708a20f7c24089510ed22a3407b8a99057a2a3a053c65f02d6125424c80a702aa2bec46788fd0a0e0c4c39783df0b5216b421b88ff0bfa063426587ee831b22bc3cd88dd0cbe0a9c56c8b1f01ee0634416443784620d6c3f7882d032a0a143b140a78cbe10dc5308507014e0af40b8891b11b21fe41ef819509921c0c53742bd854e0c4c55682c7058a03dc0918af10579029e1538ad9014e03dc1898a8d02e21db448d88d90e0e0f7c5374a61886e125432f89090f3e238445988d115fa17f418984691209008e4ad8b2904ee008a21bc65f04622a6407b860506d229842838a8d0eda1c1c5378437032a2eca530ca9901ee0da43028231092a197c573879f1166241c46887f1032a13244b68afd06b620bc14283a90da61b5c4ae871b06da190c29985a914c12bf624a82a7058e0b1406780dd02462bc439c44cb832a27f20c6c369151a0a143b787670eda1b6449f86e50e0e0ea42738a0f031a25a426586ce95f70a9c16382c5019e037407081230e7a2bc60e18b2895330a9c1a282c7058a048c54c4ae7854e0c4c540c2c7058a048c5404a999652070c54c416b82d620fc44a888f0f122294402889d1142125424c889b11262264283845107be120438086a3113d05ae0b5884f15c70bc440a4349869225ea0b5c16b10ae214c3ff849509322134422884b0a0e11441ef848110962144346c3cf16990af6157837714ee0b720cdc499102105ae178881d1032125424c881310162044283845107be120440b87010a920f3c49887210579055624c88f6810b0554297852b02d602140cd40fd8d1a03f256bc4f1181510de3fb83df0fd5057e21b817d02bd2abe016847c954b07ac00b4a9d832a0cbc4fe4a99854e2f441a28611158e033c06e8ac2951f293c40d402381b20a9c16e8023025929d626480cb144929be2838b728d470f3c390893103be157c21d8a5b0a961534537443b879e1c8449886a313ad01b659e843b10a9008e06c8ad905920e6c011806c92a7141c53a8953137d01b60368038950705c446c49b58cbe204c40887db0a0e26d2527c81302e2204251ac4510ece1db449887071711069609281a4945f17f44fe49b588a226d20d2c1a509f515ce57385729453236c2f888d0943f03540748ac29437226c17b881294071c442f887388717042c1c588568df71bec32a49b581962d0a421c4eb0f97002c00a8a028f8b184c30a80148f1f0ed424585198a32195a37dc51900f9173630b813e881f06b40d0807c821726d4085849b136a042c24c85cd092a1e3c42187c5081e1bec2638753079e249c37c893516d61e62207c10b092a1e3c207898f0932210c3e285cd0c161f2c3a983cf124e1be449a855b0abe161c0f1896506aa1cfa3e5c4b709921f2c31a4a058d620ed2085c40f136228144c782bb0215263e4c78986941b247c2f988708a2b185428a8650940b1ef42fb87d49407004c3a449f1834a01f24efc00b0026005438e49d3898e28324e1c60b0ca526d64da8495174d26d63cc82f1101126c63e785f50fa9249e2e78926885b10b450249a9940617cc2f8886893471f642f887ce932722942f8889a931f1254424498996061b3a424c8490bde17c448349878fb217bc3ea443b857610ea49bc9370ac1260e275892893030e3c15782e292e7002c00980150e7124a6009800b002a005a47ac43f0b9123ce009801500161cda477c2af136123ae00a84388e87165c56b410b8b72239c305810a881f0bcc15d840f05ea1e643a1880517ea237e2dc810b870a239c2f2861717a20b7416d848d0cae09e40858205182e0a5c0e185bb149206a40458bda919b00ec466440f8e86103c49988df05ea2fd43cc88e7870a195424682dd05c20ac4471cb3704091f2e1ab87ca91bf044c5d34743881e1d0a2dcc38516120ebc04985b90bca2f4416d826b021516e61c2898d0caa16e424688cd807a0b82464c275182d19663598658915727744c3825c912f16ec4c6487f91a6124c3e2484990922472432c1f506ce0b82424c5f51215118628a8460908723f4415c5f511ed203e2fb886c9013226c2fa88a08f971fc42fa87f68f8b235c2fa88d08f3320643cac5f510251e3e487877b8bea240a3a9c9050bea2452392c5f70e491bee37d89088e7f20bc2fa88348e4b17d443446fb8bea246a09eca1d146a1ff2038c0710279016603880588dd301c45f1439380e20e4a368c0711675042e038810a8d6701c449446b180e22e82347c071145d19fe0388b268cb301c4552464180e22bf2303c071155d002e038800a802701c400945e980e2) (q (ReplayFast.packedGroup 6 0xa9c07b86050cbe201c40c880b102e2f3c37a8769088611040aa43a584c20e8431d8afb0f6d0e8e59e87f884c3021c03881d3074218ec57d82f705d61f5c3de82a713361ee40ee87d28273021c03881d3074218ec57d811d0185046604380710c760e8457d8118823b0aa4322411986d203dc15481d3058a0d1406140718c760e842338071010e2bec061c7d705ee206a043c63b07422c245a38afb010e1edc32f85fd156e1f1c3e487c30ee211a43e94087898e17f431d83a116122d1c32f82ed05ee065c08c8801074a0a9c219850b0a060e8c56786230eaa1d843ad875f0d8a257436c86790dee1c6c32183a915c205942998261010e202c08e844101fe047c5b380c1018603dc3bb885f054604e207fc03301fd2b3e196832f15ba2cec56743a385da0bdc40082a7032e131c2fe865f06ce0da41d182dd01ee188c07787610eb61d7c33c86f70e3614cc5b3c80b023a047c05880c1058e2d961a187da956f0cbc3da832d159e2b7455b87b8968f2bec5a2c7bb05ee1ffa59ec0e30e952ade02c88c4884f0f3c55b861e823703dc1538611068a046c59e8308844728fc2138a3904ea250a038c07104461b5617b881480e31b541118071165a0bdc06088191016205c54a89e0965b0d7417b87da80e3088c36a8afb05da0bdc40082a7158e29c4015807102962cb2038c2ed05ee20045638a7100561f6c56580d10c1e1834387807116872d8c00a4b358ffa20043ed804d166a2b1a59ecac701422cf2565cacb0fb52cf65388377005607145614b3b8fb61ff402c8b3581a22956071870e930712dc31a860f0c1a295431c48598fb61ff44bd859f0c72183c30684f115611b5658486d50ffd1b5e13a83e08dab0bdc11144ab93062162111cafb04461eda084c09f168e0422111cafb16121eec36b80b104461f4432f84ab06260d741ad87b50f72065414283a90daa24c43e389e10fa512ae57d8b090f760bac3de82a70dae0b1401584ab165b03ac008809f14ef256c53b82de8daf1edc18880f70c0a088c3e8865f0ee21f0c17587bd158e0c4c1ae835b0f6a1ee40ca84c9050a0ea436986d705ca257438d85330f8e066422081550fa92c9e08480ea963b0d74255c637118213c45b1436b850a1ee20a1c611001a18cc31a857f048a166c0a1801284470d9c1b583690f7a1efc1578611068a046c31986350afe12ac11187ca962b168c5094b0f87aa11ca584cafb174d2c1e27884df0f9518de31b86350c66137c57fc5970f952bf606c8bb095f7008c02f887315e32294175881c95cf07740c64ad3855a033c16444c18a92130255bc75b0e461bdc5b3846c951f02c416640bb81762bfa3b5c76d0ed61c1c3858a7f87be2c3a0a3c309028e0c3a4acc2b512b1291e41b831b104528d606e82d085cb13240ca865f12da1754172417d8de611b20a3c17d028d26d606e8ab6869318441a4498395a629324a9c0d916ed218e06c82c690b318dc31a863309be165c52543a78b2e29521d2c5fd0cbe0e9c1d183a4874f17f432f8a2d12da1d9c1d38b0686e303641548bc086db07f452341e183c229fa1a5c1eb0595017e24c805e814f136c4c1408583fa26b202fc023010a017c4028899092a226c44980a711410b460f4874480bf017c011865f05a2200440887db06d613240ca8495136a204c40587ff0a0e1144547896d10360b963028b4301ee02c418842d180be008c24a865f05d6219c3f0886910c2141c4af87130dfe29bc1ef886e80bf126402f402980520f6a02fc02300be0216435881505d6227202fc14b0046044c24a82e500be22543c4885b1132226c449883f0a0e036457388a30cb617f426382d1146a1c4c042405f804612541a5865f00be0bac06c886710d22184283837110e2131c51a836c86e3141c430886710c6217432f814b06ba0b1c166829b055208a407b885903d621b43028a8d12a620841e7876f0ed228d418b86cd06e2131425c857286972004408836b0cbe202c4098a8f0696206a573c35d058e1794553863309be1d0a56ec31309c62b3a188c2a906212b4e2788ad295b3074c2af434b9016204c32f881907be29bc4a88769151a26cc07b85fb06962b2e31a857f0c66137c2cb8ab0951f141c2638a3504a529fe1eb855e94c320cc1e7882890b30dac1b48858941703bc56e49f18a460f9a490c9bf090e0f7c4674377807600f40398075119a0ddc1cd4865854e256c16d80ef03ea1d3a0d2c75500f71bfc03d81a48e9f26b41ef8b7c8e070f0c49089688d5b15245914645868a0b12286c50712d913462818aca8997116404c848489831c2c2ef443781962da2101c6630d5a080a0d2c95d03490db650583a302e10af606e82c8834b1bfc49284810baa176432288650ad906761e2874e82d706744f841558cbe190c1b685a914b1008e0b580231226229448e84950932242c46d890108a20f7c0aa82bd123e198426381a50162048c4f289ed1652174c37981f51689069648e8b1103a6063448c4155903a236c24c8901092a242c22882a704621fec2648919031a074c0ee899b1071008e0118805113a228424a84991136224c44c80a78a0e11441ef84810d1a227a011c16b014e125424c890311f205542608313122219742fe8023162202c406c8b7b0fe5008e05384c1122219740b581550626243c24a890311a60f7c24c88f9054e) (ReplayFast.packedGroup 6 0x27ce264814e9117182c30b888a936f07d4238493b886624ea4bfc9d916a6191234ac8e10d2925e617a881292d720542638623102e1d6c40c8bcf10151e66409880b0f3220645478816927710c45b988e08e07256c24686548ddf12c44b5434b81c60d2a34ac8b30f3e25a2300c6ef0d2909c61548a3d0c022d94185830909c60b6c05081cb04e210140158a70810f021c43546018c2e2072281c50316aa25a4267858f0c4d046e08d87db103a173406189fa8a071804281465f877e157a151c2a3042e26f22edc60f002501c630c807086d70dac1df855f12f2156a2bdc61918211586523832d136d14c600980ea878718344ef436b897e2bba03dc07b0c710a0600680050e9109de0e18a86834b176c2b04197854e265c4b34109802204220a1c2a7150e01dc13b8a8512b5046e1a183410fb901c62bd830e80bf27cc02f807109222042038c0710bde206202fc11b034a017c0a180f715b224ec302836b05ee20343bb8807102620542f881970cbe141c546896d0ede1db425b86d90e0e1c6c1c5853107861ff4221831707520a0440c83df0e5e283c24385a915510dae24b836a87170d6c4bf437785de1f821b5c113093a18ec381836a85e7183430786390b3a1d620a1cad902861844089863b07420d14154871914e22b1c1bb8a870386287a0a1c63b02860e2c03882f31095050e089863b0742050c4d480711022263e177886682870aa41a2861114e22b1c1bb8a870056070c561814303dd046e0d2805f0e32046c56c495983c625624c4c0e901aa005a3c3c2ef10d51c661d082ed1565069602f82f3034919760fa874e88472af441b41a5834a27cc40d41a5834a27cc40b41a5834a27cc56787fe871b14c438c83ea834b06944f9838d00bd0f0615483430dd90e361768800834b27cc1e08491101627cc1e0881900be125c4c787ff0a92197421185ef0cba0e8450d87db07be141c0d2838c884726243f9895901ce1e1a0d2c1a50845263e40a898f102527ce17b805e931f17f42838a9c9313213c3f98aed0ec70a9c37643c18ec6017c1e08ad9131e17bc48d805f0cba173c17b88171016205456783cf098e26224cdc2cd058a0aac566498f8326017a4acc59113e51d8e31d83c10e07124c42443c180be0dae038819385ee204207ec02d0781000e00180fc80bf0e8431d805f0336064a1b4c59d1755066e24a849b07162bea0c9c05f02ab1edc17887ba80f71674460405f80f61264584807b00be219c31d83a10be6064a03dc99b00bf2c2403d805f033501ee3db805f80f60e8402f407b961205543e687d700f61f52172c0e901aa1d2203dc4970fa2197c3e18771054e18ec1d085ef163a1f1c24887b50fa61f3c0ca850707be1cbc432807b0b5216b436e871309ce1c0c0b482e5058e0d6c1b5876285cb0a9c07480d508ee2a1c3a481cd04ee25641cd41558742055402fc63b0936263c02f41558faa18ec1d085ef02aa064e24d8afa82ab17f432e82a716121f340aa87b50dda0d643dc82e50fa5055655b87c30ee217bc2fe865d092e1f442668b35158e1f4c2a48b8705ca188c2c781190eaa1d841b4895d0db228b40c98154966b17f432e80e901aa1d243e982e50c462cd43aa836912ba26cc5e94b358f7204640f48a70965b00dc01a856c961301c431d898e95e7163c2ad4ad985ee0bcc3ff411b8c760e841b3836902352b060058015158528be06182cc851302f414448798cb628ba21bc10b086d09462fa825086db17dc1b6470395821c0a144c3d3051112ee25d887894ff17d453f4a2f866a28ba130c5f504c12b165628b348ed717d43b549218bea24821dfc3bf15e51d3e2fa874e953b198454e4087854e021a45cc65b117129be2f88a6e810b17e404244718bea11c2559cb0d100119162fa8644935b17d44d644238cba2efa028c34f00a1094e32d825280db0e8403640a789c2029a123c611048d00a6211802884530a9c1144a918af21552547c451079e152452a876901621c7c56c8b1095170a7c07b4a5588a22764379876987be1bfc504876891d7004c00588ea94170bbc43643a38ff203441d149fb8ffa2cec4fd46f590a20dc43fa438d8ffa0d644cb80c3058a0b341558a5485cb15241c6428980aa0794020801f1521045e099874c80e30b9417b82f30ffe01c41d082e505ee0bb4400828909260a9c5598a1b1016114440c881707be045c4ec81f50de6282c16f428985ca01c417b881b0bfa19741d082f705da200415381131032124c405881714361bd41e781170ffa0a240fa87db12ce0d644cb428988a20a2237acbbf0b221d6c39189dc85cb0b9437a899a93d321bc1758818933722a43de4769924a152452e89e90d110b9617286f5893601c2363c14709660c3a144c4d316061b1a0c9c19305111b1e19786c68c8b114411743e583a62a3a172c3a107ca0b92281c4bf0c450f963ea80710f8e124c3e787b7054e140c07787d312b60b7c13b81f5040a11c40e183e48a07124c3e387cf0fa60f7c1d2c68d09f90b965d387ba84c30f7c27e8b490add04e62a48a8a82331efc1a087b881871ff40f581e90e1d01c6038881500e20e8431d8afb05ee1f42043ca7112b62b1c16d802b013e070c00b4071874218ec57d8b09168a098409c8119010e01c40e983a10c762bec1d280c30eee0bb44008a71165a0b9426482ed1002))) (q (ReplayFast.packedGroup 6 0x131c44f8029112616445994117822e20fc281885b05ce2012281c89f022e20fc0858521001202c440281df09da226c22889ed0dfa1afc5088875055e04e457d861711c62ada276c4951745045e26384670a4200ac00c80b10f12225444782d101c61f043f28191113e1374538849d054e201418983411142224c43a8bcf0a920f3c301869b152e1a5c4f981d50b1e162409a811689bb0b4422e87c089670aac4d0445d961a20121b8c19110f10b4e16988b9132a2ce2169c5070eaa2574129836710ca2282168c2d109322262168c89f11260dc424d8893113a0b4c45188a105a2117424a889a88bb131c1e78789112a223c22883df08da063437986f90dee074c37f89250dc61d6c5888645135a0f9c041885b0a120804292850285a71174449889d079e182c24a889b08a22024259885b09ba11b416986f289bb12dc2648aa70fc90b4e49286ff11420f7c4d682d309f912ce24a889b08a2224c44e823116221f940e984c9031a228222ecafb092a264a1b8c89f0162036406780dd0fca1d1424d889d13c21bcc37c89250dc624d41b888a3009a20941e78789111e125444d88a11012152423889dd07be25fc2c585930ad2020c132887686e30dc42c8882508ba07a44ab849510ea2284404889b0c062a3c042885a86e3126c25942d186260dc44b0845d10ea0c9c3f28afd03d60b42259c89d0932125444c88931136131c44f88a113ba0f3c2288b5e86e3209430e833708ea0dc43f2445d85520d0416382c512c228d2213c5ff0b12187a1e3c931127e1a12052c6170552071456180a50bda160409341c98392185c154849b10c6258416282c703a600ac1e381c515861cc400b84c9092a1ce43c98451031a1c721e3c2a9058a25844318617061e051c20384b30687049c2f641c98c2e0aa40c987cd10c6258416282c700561cf40e481c50d8e17b213fc507090d05ee26d884282d716442134143854e050c543415b80be240402e87d882732e9c41f409b8136201441f8499174904be1ba82fb04c6190a051c0a1014615ea04dc02b03a60b0c16080d50e8a07a40e28825113e03543a281bf100a039c3f280e10f8202c43c48895111e125c44e819108f2026c43a8149114613340b3409b8f822274402809b0292228a04dc7e50322164426683370136186c187812f029e1a6c39181391141026e3f28337099a16440c88789112a051c0ad85fb0c2e284c31288a508161d843ad875f0cb619e434e87230e36053c0a88055112601245918b41023e026c1df41678646164430186250ec21a7435a82870ba2085413f823a82c3165c5b6415b8c32051a0a9c3fb080e16920a4c6390c6a183c3a140af8cb611a2014c89f104a0774402402781ce0a9c1e382c9005211f422d845f004e070c24c8966804f039c15382c9078e00a423e845f058e0d640f7802708ba116c1a184970932056c0b0817b133a0522014c0e7054e0b2401682c706b20d0c5e883c7092200a41ed83fb02ce054c0f780af00222b140ba810f072a05aa23ac561114620941928874878f11d43b1835909da137415380e7078e001c00881ef05910f1e15386b90c2617b42a983c7000a124424c84a8878f0a9c5e883c68d73002c00a81ef162113ee31186270c06200a0ddc175021d056e0ad845f036a0a9c4b386b9037605d427d46b980de08120adc2a701ce0b1c164835902b62abc0f744b58c2a12d2257c51b095e101c2aa40af97a202bc16f81c307f1059e153816102ce1ae41ac82df038607ba562c1c3038e0b6a0d7c1af081e2bea523c2a705b501a621a80690b6127ee26d8ab091171c2439a8b5a8e33304c36e465f854e00444b381c3039a2c4423b8b4a89530a9c50f8b1103de001c4718966863323e4248890284e3194c138865485db078c54f427189fe169c5ee405d80be0174554411b81c60344388405d80ba0c4c02f82ed05ee1c6456c82a702360c6419780f71036222c1c784a88237046c07b831b062e2b1440d411b871e046c13844c581c62c5a25cc4ff15e911ae26284b908d6197a3ccc5bb0ca1017602f805d1551156e257851e847316445ea418f83f21a2a02ec11300ba052c06082f70e322b640c7881308ce1e6440b880b0b96206424783df13b203bc5a984fc831f2b6438c82f700ba03040c78493102a132415387031016206440b80f70a9227841e78bcf0df21d6c34d893502a2157c2ad81d3047229c43fe835b103619844ff496b81822e522bcc2371621123e153895b05be0e5410280110012070c0758b10891300fc247405d8e320bdc02f896b103619bc56c87db054e01745538a4706ba13c426f83970c6610244fd85790ca217b4244851a92d71c6417b8aed15b21f6c40a82a7027e198407b860312d52bb638c82f715b2124c3ed813f01ee180c3cc4acf85ea2052566c4c5161d29462cb8a50947b05dc1cc4a21871e185c1578a208a2f145c32a4a218caa288451e413f854e2f4430b838f06860c2409f8a71158e07140718ac28e07185c1c7870295831ca42b141438286081255bc38f05b5046e11a811a95530bdc40e4a8d83c624322aac5550bd928f632a8a3d05c512a63298635095227ee2bf89fb0c65291e1ae8653154e15fc31984df13f715dc204c40913f528f659b8205145b00440e684ad8bda12b4232405d86ba017250dc1cd00222f7a4fdc0131581) (q (ReplayFast.packedGroup 6 0xeee24c87d482cf0644266860311da22fc3d5849111ae2454483859103ba0e6c31285d90a9a152c3aa875b02ce1c8c05985630776140409a86a087b3206424c82f70fa90ece450805f123a0c4c47688bf0f56119c02e87d50766246c33084c7122a206424a88d7120e0f3c2348451142e172c3018701144222221d9c2a7114201743ea805f123a1254483845112a61fdc26488d706b620d41a28467122a0f3c23686f9126a20640ee855f0a8e0ecc11b8ad28767052c264836308da182c5a586f908ca129c49a86310b0e158a1d2c2a715010e0e16680dd0e6d0cc60f581e90e6d0bce2f280d916410b66085829f0c0a1a22116c3310d5908461db83af035a10f20f6c22d0c8e1764535418f8c0a0bf44de8131026622b2017c49911f6233c408802f1096063c48088fd03da126c24a88f911ee141c10888ff04a61d9c3b5872103fa0b644338129024a2cc2108c8cf11fa125447b8351075e0edc17981a1035a04a4224896f158e0b3413d886703a617240fe8587047d07b6149882d102200bc425818f120215240f6831306a223fc2fe875d0cb60e920f6c297051e25bc0d0816900e60a4c416827d102200bc425818f1202233c30383b110ce10f4440860503fa15242f781dd0f3622bc46e849b092a23e447b82d30a0e0f7c0428b19045a07fc39a873301f216b435786e50422139c209418f919e126c24a88f711fa063c43380850e5a1c840f68b2505b220b414b828f0b821ab44b788ff0712270a0f6c1a1035a25bc1c381ec85b30edc5928351105a1ab447f418f870a256c4668125140900be0178901031e083e1c28495119a126c3588a490342103c0f6cbb50b6e2e620c7c0b7102100be408802f016f0b9c433402f892a23dc40888cf07b6126c47e88f907be141c0f685a7005e294c1aa8293070606b41db402f91fa16a447c85070a92233c40881df02161e6c45788dd105a00bc16c82f3067e0d5c44087ef0c0a0a7c0c780c7016e083c318860f0c1a1d6420583b30546085c0fc86870d950ece3a683bd097a04d435484a2841f0f7c2a481df0f3623742c385970b3a08fc3ac81f9041e127c1dd8a9a85e70bcc31a42d986260c741ce8880805f169c0178383062606b41d941ed8a92042c02b822d0b0e18141238880805f0aec0f6882d11f2141c46788fd07be042c408879b11ba169c2d4838300d606b414b83b7076a28e419f862f06ae18b41ec88810b921fbc27a8091011e127c0c780b1016e04b401780ef05b20404561827f037e0eec5a6418f853e0f7c2a481df02160afc0b986b7042e063a1c1c44907060a3c1c085c90c5e0eba1c1c96f02060e0c5ce4449883611321edc49511ee23fc1ed882d06660e9420ac65b175a094a1edc8ff05260f6c0d38ad087b7125447b87ef06060e9624d88f887372c8c198c5910d250c0e12983350ece24fc45c42d38a0e1b04361870b0e0e29fa168c45908ae0ef41dd8af2847f26b44978a9e845b2ae4323421d86aa25ea0b9c1e3066204e415f83cd07a61adc1de8bec8243184c5e68652821b048404f810c8293169c5a841178b2608fc20a8562821f178c307860d08fa1fa400583da81e317ac2278a0905bd00a61ef8a9a800f224c4508805113e03c416887c1000e1244249889d161a224c44c83cf05a21f042a4802916222b1c0e981170abe228c3938ac90cea2fba003c89301e20b443e0889f11422014014889b10120f7c177885b162225040778007092e0e9444c4007912603c440288a105a21f0444d82ef10b600a45888941158e0a9c404889f113a12740038ac510ca0b6c10284ff0a0e09e432b88a4800f2274189880505a21f04449889b05de216c1538809113e06040878007002208dc22f804f14f60d6c124824f068212bc0dc88a302920e54452865b05a505263c5807d0736025c2248af50b7e284c30a8650823f1424098848712a205ca078c89f1142201441f80f111362e9c1ef81df02161e2444a888f0932126c44c889d08a20f3c34686a3031a120436f89f0822f226426382d10f82224c2a483cf0052157c0c687270baa19d45f787e5022e2b1c53d831309b2209208bc2d1161a1f02078c80509da20fa06fc59b162902d61168721126210ec52d80b508d5035e49f86250d4e16544f74057821615245f38b4e8053224c06b80b101be227444f805711320f3c40288a10a9203c43e08ba7093a117441f810901d6052c01440f1879e0b4424a883f1136077c04dca9313b1015e04d889f01be2274248889b01ae02c43c48895111e11dc24c87c1174e117441f880514e20a9c07380d500920c4c54387e50e8a228440481f5039a06440df854907be26b42f687350e5a1ccc2fd86790d9a1a743728707023e0fa427383eb141e03bc07883d3079a0eec16e86730b560d9c1818875043a0bec35285dd0b1612042918056805329ec01485030abe228c3938ac90cea300c0a440df8936227c05887c1092e22645d3845d107e0a9c4508493113626dc54340d781ae227406f8117107d04e64c582be822f126c5d340df81ae227400482d109ba124c0a140d7805602c429081171146227c06b82d101d2038c3e087e508ba22641688a71093a0d6c45080290a922a5a06bc89f107e04e406f80d711321f9426488051142224c0ef818d092a286208bc117113203a406f8138822f02c408b8503904a) (ReplayFast.packedGroup 6 0x3341df44658fe627dc16282ab15c90dd61ef85f509fa0b5c4ee41ed8c0a0dd42d681ec88bb1a7c3804045808a27e21b8c3351171089637f892515ed024e1d8826b02ea024c03e4147800a08440d083f480b300441128059028d05b62838370800b00140b64449800a1962198c0050661073e00281ce82af00140ab41af800a06ba052c005014903f600280fc84230014108419d800a0672207c005081d10f6002878e8877001450f442d800a1ba21c9c0050725105e00286b2882700143584405800a19fa201c0050c8110060028ac287f3001430343f5800a16d21f0c00508050f6e0028404878b00141e243d9800a0fe21ddc0050b5d0e460028584868b00142b34303800a0e4217ec0050ac90a36002852685030014146420d800a122a0c7c005041904f6002843c80fb001403e40758646063a039c2f70e1d01ae1a2839c807716dc1c38656801f134c0658335001e0afc35e892b0cea1d6c4f58624801f175c2ee89e6801b0bbc3a44005801a003c002806b0e1e00ec17784990e9101ae007800d000a04f43a4806b00ea01cc4b784390502125439c4281801e00340028281002e1c3c01d85f908a200e41ef871d079e0214346872d0e66191449886e518290b8e0428038827b04f401d42b786fe185c32942818076003c24d8281027b0bbc3bc40af85520ce43ce403d8b4e195a01dc783007a003c002803b001a02bc1ed8744815f003c002800d0f0602bc3888385119902be007800d000a0bf439e82b70efe0c0c17180af043a1de43d4813d00721e4c2a483cf05ea157c3b9871f092a0b6422887a086071e0c2f28bd085fb003c24c83bb05010b8e3c187af07c21e2c15b877f05fa0b8c01e803b05c20e143d9865b07e90b8e00782e285fb02bc3d783e10f160adc3bf832102160f643d086030f0600f400780050076003417083850f660bf439e81710f4a126c14080c50f2600e452a87a885fb1e2c3c1803b007a0b841c287b306ce02bc190829f0216180c3c68797001e00140068497002e0c0c4d985070ede1d9c3b686cd127e1c1c17e86210c46128420b8573090e1e4c1ef87ac85c70b8c14043f589361e921f0c783007a00ec1edcb290efe0bc43bc43d9877612543b943bb856e1dfc171c2f50ef10ade3c1800504522f42057c78300ea01cc035803d001e001401d800d142a0abc4c087b305c60de402f8744807300e4057849b121d0ad630b86530caa0ad44e78309060e0adc37742b580220ad4377830a870709ec1f040398faa00e42008852867b182c4a5423b86aa303a0c0c4c7132105b61db83b1052210f208bc611067e18d2057c181111200e442980af0fee0c7c14f89151032077c17a87d511ae126447e80cb134a278a070c945142102be07088a1015e246c1ab827d022e05b431a40af847623f426381811112180c01c88530642206448a80e1114223b445f87ad0f560b9c43788d7015e136448e868f106908ee40c803910a60bd41dd418190320384450823b03010cc619e81cf035219fc21e83da839f0ec40e783b684770cf401c88530f5a0bd43ea81a7047509f62ce8bfe847708441d881cf852e10f20c0c0e111421fdc0c08313067e0cec48d8835122a1644266803910a620640ef89f50ce20afc17a80cb0faa126447e4181839e00e442980e111421eb4245837d10320ec40ba89c10301073e01c8853103203844508bb703030b9c437416d8c66137c1ec41578aca1bea095c2190475038601c885305e2206201cc039114203844f4411d80de01dc0db40d38552034a01cc039121e047424d87d4807304743ea8039067222241a8891b0c060d3441a834f0fee0c4c26688d7093223f426c8914807300e408ec0e110de0bbc40c41178c1e1834479407185520c4408e837d02ae01c40e740398f5a104c3ea83310936243c48a8835103207741b38499005e235c01c8585034e06b410887f70aca22242648323123a181421d84d90e021c5448d87ad082606b42b2891d0b0a0844444860501c221bc150842d12c2126c48781a70fee13240c38915079e23b43d58129092a0b1c48385e50556141c22889c50afe1cdc4df852d08da13d400c80f908821bcc24f83bf0d1100e648a88d70f5a038420983310936243c41a881903ba0d9c43788bf076e0e4c13e848b052e2474216837d030222241508605092a241c2838451007204b405880d913b21fdc37986fd0df20c8c0b686c512ba1a2435a893505f6045c323854b042a0fd201cc03902562802198c96113720cc41c144139032104c3ea80e105de21ba209c3b10f5a103c1edc28f075d07de2a681f7042e1a2a1ecc59711e50e9607482cc82cf13244c24101854e00440808a7681c3059c07088fd07b2228402e83a50fa90f6607082a702ce0b14163802b074a0f640a580eb013e25021ecc167054e0b1c16287ad0fee2c0456285af0352181a070c2a702ce0b14163802b129a038439b83b3838612444b3416782ce243c1d9849711f90ece0b3890f09361f541d9805d0fee0d3c45043b382ce243c189849b0faa0174450833906a20d34444891b106a180c26983d882cf0c4c0b388fd07660ce41a78351069a22243fb891b106a180c26483d9922a136446b41678f5a059c1ad83511142017c48e860b0932124432f84a882cf246c189881907b2228419c834f069a22243fb883502ce))))) (q (q (q (ReplayFast.packedGroup 6 0x502068c4bd07f1019e00380d900ca036402e80e301a21d241ac89b880cb1ee402e882480c7051c46e80e111e20fcc1f883ef00ce01940318431085e23a446583cf051a0f9c34a86df063224c42638927033e00e2146c14711ba0a342fa8038828f12643e488cb0922238424b880d028e00e224bc3f307e20fbc033806500c600e42fa84910d29111e2238af488670efc31c42678b761452070c03904ce211c07088cb086210bc24a849111d21f2446e8549079e01740cf8883112a17bc2c38351126618ca070c03911c217d4474854901c21ccc383843311ba232c406814709321f22219c43308622dca157c2af0c6a156c0bc84ec855f135c24b84ed0a3d0a362198431085e0a320b9c2af02e513e62fa8768831717d452a411f8316047a0f6c5f503d904be302812e83ef126432f41d783ae07da101c035040513de2fa888a86670ccc4ac411d86fe0472117c5f5045d09fe2f8827e848305dc12041af80de06ba0dbc521036d13d629084f889e7148427a44f18a4213ca226c521089906e629081b889d3148428e44e58a42146a270c52109ed005e2a28016836706cc00b41a38346005a26bc4d7002d13762a08016836306c400b44c18a7a005a25fc53b002d12762a180168897112c00b449b8a7e005a24bc539002d124e29b801688d7144c00b44658a1e005a223c511002d10d62238016877f139400b439f89d2005a1c1c535002d0dee270801686eb126c00b43198926005a15ac497002d06ae0d58016855f099c01c428d88a21e12133c26711d2152408580e10e661c1c24a849912762372133c7c905ea20320cfc435086210bc2a483cf16e1051e2198431085e01241f586dd0dfe249424085d901c310c421a8568814f0cec0a34023867600140cf840507ea0dec1d74017902a008c11a80a7002e213c17382f505e221ac3e8889d04ce243424c83bf092a077c47c88d316360cec48180cb110a03844ec4267902a005c42782f1113a0a4c01142458c2a11aa120c1751381008e0118017109d0476133811d0569045e10282da82130d3c37640cd87260ebc0d682fc81770ce41084023819a042443580a7021620c424c8495151a243447c890311a616442288023122600e454f83750e3e03bc3b488ef022d008e546849911f2029c4868591092a240c469800f0fe611441e78333021623943d1863b0bfa008c1988885102a2cac26c871f0e521c9c25f84cf05b21afc33a80bb00c106a61578ab6823b101414641178c062212084c2e71029028e1e7867a802f00e440a80170fa2029c24a88d312061dec1ef849911f2028c435890d0d1a2a3c27e85fd0c0603bc48988ef01ed028e00b87d1092a1dec48188d3014e1e8c45b88e5121a07f41ef8549010a1a341288471079e1cb42c784cb12621c840f0836a810f11442608084802f243418c88f900ba227440a8039014e09042fe84dd0226021c41889b90352005c4e582c5059a045c0128b25052604745c74017863223e402e889d102a00e405382410bfa1374043883103d6045c16389b9002e02840d4863b02262c94149811d075e05dc03e809502120e7c0518383052a172449482450c360c3a084c109093906a64dc814b132e2a942324087863223e402e889d102a00e405382410bfa137427884d30fe60bbc43583f903520eec04344f1814e08b419b83250fe60cc407b44dd89ba029a120c039102a0c6447c805d113a029c48984a904821376189834f069a1fcc41884d30459090618c88f900ba2274489881504820e143c3424185de021a069c9c906fe034c30b8240895317ec30180f7067227241bf80d304830ebc32981c50482273a251c4d309b10c6640a8467063200e4469890d0922044c3c3804909460bdc44e44a389460c4c15383df0ef615240538339069a03dc41886030b220774356822d047e2a6c38f84b703ea0f2437f80f1150e11f2251c2a7129a0b1c16289670386262208bc2ab055a005a053c0a7113a017c48889331226045c427890d0ea2205441881dd09461f4424a84990072240c47c88d30ef60f7c228818d0d1a2dcc25b84ff0f322662251c0a7113a017447c80a7113a126436a87d0814f00e44888117109e029c24a8903121a205425484b709ba126447c84a311a61144573883082c3161c0e986330bca0b12053c911022e213c3e88351102a029c5388786814f1f440538911022e213c40a816109ba12a401580eb094608da276c1850761058608b884f12220d445638786814f12a408b884f12220d440b080a68953045c427891106a212a21d9c351058a2244015823703de0ecc0a044dd822e213c488835109ba2a9c307860d16c624a226ec117109e24441a884f109be058449444bd877e12be0d0820c89472f0c1a8859f0526271c319860f09ea28fc36b8a3888d70bf428b807c877f0fe41d78381081d045e57183bf11f2244444e84a3122624cc066821d121a20c446983cf03c611ac25b8117135e266407b831306ae161c14f87f313a2032c4b844a3913a23e4066890d092a240c251811701ee0a7c46984a906260d541ab88310fe6078c06589a513b112a631c86350c1e18342ce89288947234c48684b708d620c41aa814701ee12544818451079e11b437982d90943152401c448b863e0afa235c495120611440f188d3031a00e21dfc499019b2b3c3e840bb8176) (q (ReplayFast.packedGroup 6 0xfe45db82410419027e19c811c804702dc44c8811013e02dc44c805f1202057c46788fb007215241ba849511ee008c416881103ba0a9c07888ff065a1644330875d047e180c0fa8ab7110103c615380b71132017c480815f119e00e424a882b11ee008c4168811050a23ec3cd8933153208c444087ef065603c459b8205145a286c0e68651169616ec253863081e30a9c01c83df0a920dd40ee82df05b603bc0918367068a047c588807f01e21c2438286b50e1626b42b481fb00d2162c09540f185be03bc0788b4b124212e4093415f816e22640a4c227102104d61a7842c811b04cc09a849680f3069c06c8079085a0ec417e808d046e057a052c5b700f9008e05b88991022008c04fc2eb10cd008e05b88990046220404f858700be24040d78811163e1fbc01c88cf11f6152411388ff0c0602dc44c805f120212541ba88f71056198454e83df13fe13fc3aa81490529027e15d809f014902b60d181b307ea0bf41d7409f80be027c0568901035e23fc408866106ea089e17b87cc813f02b40118881013e226402f8901035e23fc18d881105ee0bac3e68867092a0dd458f88f7119e1fbc26686270eaa1d6c01c89250e4623ec4d6815384122a7a04fc09f102102860c483b6813f0d344dc80a10f9a054c1778867054e2dfc0f5873d013e2cba0a9c9b9059a054c1634221870a29041fa83ae835f0d6c4b2418984be095c04581770a3502b6056859f11fd054e0f582ad0e7902be201838707222912050c34d136a0282056c0231102180c29080ad10ce02dc58f88990fde16ec02f8901052a13fc54e8464815b204405b82eb1131008e15d8023014b02ec44c400586f20d0400283af04820fd2011c0ad0046185c32a838f10ce0d040698899102200e40e483aa8143258439e405985021722011c02300b2028430b834105520c3c16382c500560292050c0ad1131008e02c82a9068202bc05080230616186c0a984e902f200120a9c0590682028401183070442054c0bfc1a3036601f20a9c3410009028647f80a1094a22d2011c059015e24041bc88670be606141fa836709fe0d042fe80050a2e008c0c3865b0fde13344b64059896205fc02c84e9015a22641fa8516815b017c48040a1868223fc30880ac80b30d0430b84b1055201640bf80a10606193c182852105021724047825a815b23fc319857f0b361d62050c3410c2e0aa4184830b044e02841a585cd0e79028632a86ef014202b41a182ca816f00e405d8811016e0624017836702a6083414781031739054e05d8189102223ec0ef849511ee233c01783670216054c48083b5030e06c40d7840f034e141c3f7887911fe049416e82e10bca07d413c823f0b0e17243188a390899062629380ba82eb0d4c22440bb82a624043cd88af109600e42f78811119e23ec2a480bb110218140ba8313069a0d441a7882d11fe1fbc0ee875d164616441cd865b0e3e1ca449a84c309aa0c6449286b511ee0a1c1ef89ad0ad207ec31f85a90c7a00bc1f987cd026203cc0c4867682eb20444258175075e0edc1b3802f0f9a263c1c0c381077629c45638405036600ac53e8b2714c505d6408884b041a05d41d883f906ce219c01783ab85de1f320bac391034205d43e6895b131d02ee408884b067227241548331039e0b1c01580bb0526083411b81a101d502ee19c80bb176e124a0a9c3ab105a054c189811d0726220419187ef080a0a3c216415391f620441d5882d03ba233c01c842502a6103c0178367076a1704209843d1386219c47b88ff03fa164411f415382a61f345318811131e10940a98039102223ec1d5882d11ce17ec30588ff045a13343f782ef080a219c28ec41314911096408815300ee00ec5da85e50c2a1394246849515d6124a1d5c81102a60a4c28e8353069a1094425806f00ee00ec5da83ab036e185424a84e48a3b0a4c0668b590927263c3e64425869a212c1d5840f05ea1f321d5ca49016d00b602d842b07ba00b40048bfa82a7054c30a86130eb210d41d58493105a0a4c28e85c90366192c1da43ab82a618541d54153976a10940a984650757148429a4153976a109432a83ab05fa054c0d9852c884b109432a8367070a00bc43387cd05de2042212c46b041a01f40d9844b0b92193c1da43ab8caa2bd432882fd0eb216f40d98425002d054e1d581528a6b20b4249c49311fe0eae30583ab0b7616742cb865108ca1d62249c8fb119e204401c86ad0e3e14d4492884b063223dc4d6808503ea2b6c43343ab8c1618cc4cc83bf09ae1d642d98af50ca6124c1d585c88a6b0b9c17a88670f9a104c0d88a488a5b0a4c1da8b2506ce212c01785278f9a0bd4408451d85fa0a4c28e83b48a4316842cc87588a3b0a4c0d1807d0b6e00ec232849b144e17242d08758852b195c1a2865115ea0a5430a87588a3709cc03e4517867600141d781b30279144e1a781ab07f11446059814e8a1f0d3c4cb45038c162712276c1fb10ed12f6332816e85a30b9c3de406380c60b4206bc06301ad01d60318074816b018c05a436b80c60daa24bc0630e9903fe03180fe88d3018c53243bd80c60ef2218c0630ce510be031846886df018c1b743f380c625a21f8c0630db50fbe03186ea851b018c336419f80c61a020b7c0630cd1051e03189ee8283018c2e8403386a229c2001c03302de000a070cac70cfa) (ReplayFast.packedGroup 6 0x130c189806f00ee2ed40db85fb029608b45744519841a170428c44c38ffe0ed425c840510761f7c47385e50985149e3ff8467041611fc531884500da20fc01c83df0bea21441e787bb05de2d3441d86450a3a13fc01d817e8417211401c8851093212541ba884b109a131c1e784510bea0f7c0c6846d0de61be43ff89250dc6082c52e4505908a01b441f803910a20d9c1c2837f107620f430182a10a0a1eec24a802f109a021c3ff450580da20fc1c28bf680db21143ff8b4510a221043be851b09320dd4282861d0cc2212c2fd861700da10ba276c54f09d914861e984308a3f0a4c032451b8ffe215430588510a0b0dd424c8495108a212c426803909ab11441e7854907be17d426a440d90aa182c3ff840d1096017441f821d00ca077401c84ab873a1c9c33a8bef0fbe0d5c255440d90aa182c56c883f081a1414286c4eb140d1036305863b081a0bbc44b883a8a0b292c24882a289df0cec03240878bee021a274c5c50421137e32d85fd098e07740b544c58cb617f437986f712ba1d6c38b86430c3e14cc2d3858711e9130e024819101822fbc5fc86fd15d619e460044b9859e2fe2243c35500c9114e1ef822f090e115c07983f287e3162c2c983f0855f1154229849680d315245968a5d0ad2099452c85b100d21cec28283f0854716cc1578af4821f0c8c3028b750546023206dc0db016e226206dc00709720d5c08780db1356183c30684ef0c72167446082f5156112e61ab80e789de2934073810f89de18e408789aa88eb184444344338ca2194c1c484e4883b13344c243a78ca20abe329818509c906b60d68297012d08f60d583b683470ec40d183ae8127024c1d741a3834608320cbc03b02fe005a071c64908d608342e440658ffa08f427487fd047a044c0cb806500720abc0718837098e119c41488330092130c41082a701e22f3c411875b074e052c0c880c1064e2fbc45c86fd107219e4600848e874f065c11e811300ca1ff42618821054e0aec23384c515d20b14112c3f903870e0456241978ffa20b411e819705ee20920cbc8290922107440f80390e7e0abc11e882f01c620dc02483df05de20840788197104613340c883271066180c0e1895b148e03bc0fa874f044a1b743aa83eb0a4a188a0e1c2af01c620dc1b383851072196c2864197903e2ba43ee823d022629c426281c3032d071e073850f0dda266c0e380fd0ee9038e11e80e3104a0bdc3fe40e381c61ff20b0c35117de1be449a839d02c22772071c0e3083a207c11e811307660bbc41040e3883a207c1a888330a1e20a41d380b101ce038c416870d05560b140e98039073a1c9c33a898313ad0e9e20e881f06a20b1c2f2863302560e9a20ec4b90ff90abe15784df106e11d43fe823d02260bd440f89c505de0e7c41083b3854e0eca157c2b5063210cc23a84df106e1ff411e81130bca182c306862b0c1e18a445e82f5083a207c16382c5055e00ac11b8017035603aa219c47509be20dc3fe823d0a3e183430788bd0a3610ca28fc4df106e11d43fe823d0c66146e1a884e985ea207a262c81f0fba2ba42628b9289bf137c18c882e89bf1ff44198475047a12e440f8039098620a4410851301e20ad43ee8823105a180c060818a89870bbc11e44b985ea08f223ac23d0226019415a882c847b11d425c823d105a1ee43fe8039092a20bc22888290e7e0f7c26188390cde20cc530854909ab1a3432284ff0ca2169c5b885690a4621f2261c829105e0f7c39f8a6f0d1a20ca23ac3750f71072618981c908e912e611e882d106e1ee43fe8375092a131c417882908a220cc530846d0de61be449286e300720f7c4d6818d0417082c521437d8bf21bfc4928225141e15b407c814685ff0f7c0fe85f908a211b437986f90dfe249411286e3141e15b407c83e707d215442a784410086125a11ec4990f7101e61a78078829b0c94301855d0e3e1ca439186c50d6a1d6c17f823d029a1892029c05500a60a841be42198b5208642ba86cd1379129e41388ee894b0e144c6865709271854272448b82fe0ed218ec31d03c604e2241c3cf0271113626e83b4889316445f0443d83221a4445c42ed94ea032c4d242bf935a1ccc383872d0e421cd435f83df0a92078c14f82ed181a0afc2c9858b09960fbc3358217038110961ad8abc85af246424c890111b61254485842503a62504077803910920b5a212c2a7059202c409182df136e00e21fdc661160606021fac5910cc22f521e3c64f02090f161df84d700250f061e6859311050eae304845717c90e9614f848a85af0f7c27e82d7073b1524533439182e2245a1bec2a300e90d2e25284e48687134c1e3430f88be0f12181c6510caa0d14181827b14790c2e1fd8435002e061428f430988b203e424143078f9a1efc1e087b4860b0cfc1ce82471466294214ac59713f50a462cb817a850306c41da426b937209aa13cc293171e095413983ae84d7253439881eb0749096e41d80510fc1095e18983b707620bf41bf8291179603da120c309061e0df44e6423f92c226d44dc87108337090411f89330c6218cc2778357114a066c0ad42418b2e090211fc933154e0d74186823e8483207411f8933154e215c17a86350fb20d5c0cd423f89be2b5a113ca37036d057e32a8a3d002d04ae26f8aa6823b0e1413582791492130432b40f18672))) (q (ReplayFast.packedGroup 6 0x102c30685fb0bca028c0ed89870fb215243e387b70ee21f0c248817b0f9e294c1ef850700ca086c22b82bf03ea07e416d800106ce162c10c40e1918216745ff835116de01ec23c80e080af04c43e087c7042a1f4c051821d00ae12443e682170e4e19d40b987b50766278c3dd417386ae18da02bc1310f82087403280a303b6261c3ec87d30a921f1c3db87710f861f3c53181f307be141c4d587bf0f6a0ecc30283230f760a7c10d8457057e07e406380010b1616a402b400180020ef2063c4410781000600080c702e5086e355848083b7182c19e898d11ce086c1a589228263028c02f87d912660db43dd81db0ea21f1c0c1839503ee1244247848d0ca216ec09841f7854e298c0fb8205028615e44b34183938619544ad85bb091a060c1a58630835306a434188c9094d09de16282c704ee050a117c35b00c908560e98a3b00661eea0edc60b06ba0c320aac5490429028e0aa87d900be1f040ed822f0f8e01ec3dd833f0f7e0a7c30283570f6a00e418c82b50f9e1f3453680a30fa508be0ed86390b3a230431a407b938a0d4403d41db8676165c1bd87cd073e1ed41df88c102aa1f6402f87c10c66091c10e83510f7e01943dd8a6d00721edc0ed83a50d7624d410bca690fa508564ee81bd880a1c7a0aac1550c1626642ce85970b761f2c232865082ab0dec19d87cd088e1f3c3e3803915ea1f4c3db89b107be13fc1e781bc826316cc1c287c1068a01fc1c787bf06ce1dc43e187d30f6e08bc0aa806513320c5c0ee84b7160e05ec3da87cd079e0e7438f8727031a1b1433a85dd0baa115417d8b7508e6085410b8131019212f2117c7d30a921edc32583850f820e3c3df83970ee21f0c3eb8aad0c062e9c3dd822f0f9a0ea4356839d00ca074c5388b1106b2123c54283190cc210ba1d4c7230eb60e2c38f8319080a1f3a1c5c661030108be1c287c1068a01fc15a8027045e1ed219dc4d70675055630583850f821d440aa436d85e21eda18ec29f06390cee1df87ca861b26bc1868b06809b0134032430587160192117c7b700be1f6424887cf00720664141858f08820f8a0ccc661099a06541174047865e133433087710f86011c0cc87cc808f011c221842f079e17545c641998cc213340cc871709221b843e783df09cd0a0e2a48661099a065419787c308fe17d41ef82830ada021403481f50f7a16241788019054e2a1c5c3428389fe19843b887c30e6a1cb436c893f084e188c43b85fb05060b8645883a8856315bc2768568845f2a7429785d50e261bfc117428f8de611ba10fc91710a20aa4182420986ce0dcc1d7833b01ed07561b98325082907062fe865b0322141c4fe41698c2e25f20a9c05d0fa504de46784c711b102d640e849905ee1f62050cb25016a028427084dc81430d344dc81ab0a1e056416681eb014102d6592834d137208d42338499129a02d420b80511336030c0f5800c816b11e41a6894d13720b340f583d907c213d415a40a187b20f8427840198072006405082b5109502863ff8851016a077405040b5908a21441e782b10f7600643ff80490a922a6c1ef8aa28143018c42b805f107e019414982b10f76211400c87ff10a202840608aa10a2e213441e82ef0c0a062c41d40a180c6215c02f883f00ca0a4c00c87df15d208f200cc019109a0ac43dd87ff10a21524422806310ae17bc02f883f0efa124442580a10e5a04dc03280b50b4e0db42b5883b02ea1f7c5f78209152904de15887bb0ffe2144422806310ae017c41f84df03ba12ac42a40b5908a214400c884d0922212c1e787ff05621eec024877d00c6215c02f883f01421b7c1f6843f052617242c3859f13ba215439185fd0cb6274a050c9310e4202d45f789dd03a607742c3806515d20a4c05083ae81e71c64521401985621eec42287ff009221442a4806310ae17bc02f883f10821df428382ef07be20ec09b822f141e09fc2ee845901de03cc00c89a7135a20f439a873303da1b9402283e9051a067c1e983cd07de198c10f81d5038104de158884508fe018c42b805f107e1eec3ff82ef1076298c23383df009221442a485ef10821df438487010e0a1a7439086e30e1601141f489ad0ad20f4c1e681f503f209942d48c05107a054c1498297041a0a3c2e2806507761b440b489770d5a0b840dd819f07e6179442a80db0762198c31887df062604dc25b81910a21054e0318857108a0ac43dd87ff10a21c1438589ad0bde0f7c2a485690b4e012437183eb087e1c0439085c90b0e054a16fc1870a520ed41b389b285631ffc03188570bde21444228375092a1264426829910950066077884103ea07e40fd82df05c20acc15883bb0e8201fc00c8430881b2e4429544058bea0f7c37f89250fc6191210dc38500ee060c105cb9b15d506de32b84930ca501b61c4865702f20ed2031c85100da20fc422806310aa146c30587bb176a1ffc206817f05de147441d406380da20fc01c8851108a1524420877d0a0a082c3dd81b710960ad424887ff109a0bbc02485f507be20ec20983b5075e290418984a50b4e16dc2b4840500fa1cd439687330fbe01fc390893f0dca1c1c26686ad07d20fac03283d3079a0cec41e860313fe189429285890ab208bc22985dd00c607ec10d81c0836f082c3dd8505108a01b441f803910a2149c4268319098e1ffc28c83b5075e) (q (ReplayFast.packedGroup 6 0x1022090c17d024206bc18f8a90824305f42f380170242088c0c28b11024e0ff420384f50515061624c80ac824305f42f385e1002e0b2c0938407024215f43288185092213920bec5e10876073424c8491150e02b20afca9d0f69030e52f8870815b0e844548234810b0ddc3da407380e61d22037c2ad03d60b040ce4017856a02b400380c300460dd400b8223045e017403787d70f6a17ec26983190f9e1f1c01c89b10fa601f61ef8451079e152423686f30dfe249427c868909fa26b416a87bc80df008c02e87d70f6a134c18c87cf0f8e00e43e9806588a215241e7840502f900f62fa86a704361cb427f803d0ad1010e0f5830e80430f3c0fe808507be0944238872d01e61a342c784cb12621c84021836a802f02b415a836d00460c641ba801703a607ac0a9827b0e920ab416380b1055d005e0618375056a008c05682c50bca005c051805d00c9005e06182c50bca0b341ba82b5015a008c03382ad01d600940af8021055229c4037836d00fa194400b892d0466170410f407d897e11ac1cc807d0cce194a0afc15f0ca609bc13a821e82bf09cc136821e802f19442df801680df030c1ba8319056a02b426e84c1093a057c1718a71058a1794154806e82bf127426084dd158e0b1c27185e500df0c0c037815e85c702b4011815303a602c413d82af8f9e1f1c250809a84f70174003415382a6227a056c0c303ce02b41ac41b18fae2aac1d1415b8f8e0bbc40540c3856a0dd40d8815b0632030c13d83c10f9e0bbc409427b82b606c41ba80c304f6079c1b688d906760abc21c835309ae0efc00542af82b60cec1ba82b50a1e0f1415740c383ce0db416682c703d60ab400680c284f70ea42fe82b50046056c0f3831905c6147c1aa81a3071e08f40bf849d01ee09ec2e48587077623443f883cf09a60c9c34b43bb8362056c28f838f01ee0a840f3823d05c600e42a483a90bfa0ad4011837506320b3c4d4845107821a243e387eb0de625aa0d8c15b056a008c18c82e3057600e41aa81b107761ef4434825b01820ef443043bb82b6079c18c83bb158d056e0ad800685c7056c00381e706da0b8c16382cd055a07ac38e42e38632241440b88d5079a0ad417143cd83620d521e0c15b000e0b8c40b80b107810cee306823a855f079c1a9833b138a03ac15783170bb50f0601c83bd8046276437c893503ce27741ce858703a6147c1aa818903450b8e0f3836d0632008c05883bb077a028c3eb87bd118a1ed42698a250de6249417187d2877b0c641dd81e706da0ef415482c105de08a40128278877b079c16281d3004602c401c82ef10da152404dc3cf01350eee0f3836d02850ea60ad88a5103a0c640f3837506da1f641dd814307510eee1b682c7059a0ab40f5871082b70ad41ba815a87671f641d4c2ef10e508d655987bc81bf07a407e406581be019202bc05700c907de11a81f68413082403240a1814201921cbc42500c9072611a81c880f308d403c402d805a0192056c0ad00c90886110806480b3016403241af835e0192057c0af00c90e3e28b806484d709ac032423f847e01920bac17500c900160028064813f08d404f427984f201920c4c18900c9029e053806486f726d4032436f846a0eca1b6c9b900c901c611a8070847708ec0324237846a08da1b2c23509f50d8e2598064843b08740324349869201921afc35f00c90d764bd806486b71b9c0324359880601921aacb2500c90d4e2f48064869b294c032432b846a0caa1a0ca2b00c90cf65138064831f063c032433b93aa019218fc99f00c9093612680648497092c03243178b360192186c2350b4907be11a81ee85b7250c032425984b2019202dc05b00c90abe2d1806484bf097c03242a5846a0d8a149c23506c90a462d0806484fb0d0403241e983d201920f5c1eb00c9093e127806484930924032425586a60192111c35900c9079e1a6806481ff196c024841d087a110c07f40d78b1a035c2b68551028e0234280845d141d035e396873301ae1c1c507408387be1bfc49286450c7a15ba034c3df08a2131c1e7846d0de61be437b86ff124a1b8c49a875b0c8a020c1f389dd084e104403441d98c06134c23986fd0dee1afc3ad81d9074902ce3078c1a813b0a9409980b308b20274384848482df0dbc08f816e83b307642ab897483b31bdc3ad86f303b2079c0858603053e25d434485890b1e0aba10fc25500c9037e1ad81af0c6a135c06f41a186a206841c942198046212a10bc89f043e221a0d0c40f034200ec1a589ae842b103c1da41db851a1bc2071c17f176a00ec24d80e282f705ec02989c509b604c20bdc35100a615fc57f86328263000402983510c662714051897b163a17142dd810f075e0edc531817700e21454113410f938a15fc279407b86a201ec148863280a700043de860d00a61f340bd807b0f76038617387b680a7028c09887b50992038403286110f7e0c8c00087bd0542182c3ec83731182102c3e985e50ee21f0c3db81dd0f8e0f3c0ed8b3308e6162c37986fd0d8a014c0878043003d076e05880cb11221eea098c27d1181038630888c10c1a015e2d183550526088c5294001807204c43e087d3042a1f1c2a480570c2223043df859d17fe1ed407087bb053e0c7c00087cd14da120a000c0570c221efc09887c1118216745ff87b501c21eec18f829f0fa6) (ReplayFast.packedGroup 6 0xb3c15d861d0b6616dc2e085bb0b7e103c0668257076a0dfc1c482fd0c9e192c07b81050c06025400981ad0156012c2f5805907ba063c00884e1028a0ae421584b50029004e2078089025a057401284e1052600b400940ab8072126405b84c7081e0ed41bf82fd020a180c1b382cf040e0a7415d861d035a012c1ee8059031e138421584090022051420084b50bce113c05486c905f6084c0e881d3031a241417687f481530a7408586a905ce152440b401180222e2c050c23304b1004e07684630025025616780a902220044055855480b30b9c26c881680870aec003861d0086016446f801700ce16dc207851c811712341214067870a005c2db8067011606ec28e408b870a082a033c0110566045a02cc81d123200e446d81df05ea1f6424c8495016e242c26384510319010e4368007008608ac05b40439002077c02c84c7007221841ce818d0e4e175433a84d913c6010a02cc31307fd010e5ec83f6807f184c1514017870a2de4252400d88aa02e4237400b957e1bcc5704005801a001409483550085001601f800d0086079c1b68005118a002c01180b1002e1ed40338749055a01640e987c713c21be449a839d0071019e006804303ce0db40f58025139609e201fc0050fa6010c006812906a9001601f80170226002c0218a63004600140f3836d001a02c401c851f06aa0ebc0c383670702043404581b1026e019a045c33b06920d341ae805702b2183c27940678bde196c2fe84c512da27b427f844f091100fe021803f0226079c1b6800b00460034058801700ce01642f2808b13ae1be401c851f06aa24d44ee83af0b0e0622045c4b7098e18d40d8406783a600fc0058023079e010c00b811303ce0db400680b100720e74393867513ae058c25b8305036100fe00581130086079c28f8355102e0ebc1c08a0a800b019c00b800d0016010c0f3836d0226001428f8355007e0ebc1c0810d014210b4230838705fa0254045833d015e0b6c0f582910a6102860bb811b044d019e00580170226298a026c50f1625001602181e7000a034c43982ef1039010e003805f008608bc499835c8087002c011805d001a019c02680170f6a13243eb8661065e1edc3e187710016008c00b80390fa61f1c21785d50c06063407b81d30085013602f800b00460034058801701ba033c24a804d007202d433080a1065e0d0c38a895f09fe035446d8105128e17ec4dd40d58016008c00b80d507721ce438e80698bea01a206ac00b0046005c263800d01620aac0f4804301ee180c57c89bb0eb62f3c48240b580be002c011800d0162005c3fc891f1212236440d8917099211444f082eb00ca1bcc43880a58bf613e2026c22f047e003406780dd0016005c117804d0b0626bc1f084f28143002c0118017098e017400680b10f6a037406784950e621fc40f484511792010c5e389e4810f216c433805d0f79016e02f82d710e5010e154827d0589003602181e7059a07ac16382ad06c61c3c114800d0086079c1b182cd03d60b1c156871d07c208a438785e50536138c07b800b002e016c0878633034e092c1db405b8e7a1d2c3018039092a10e4043873880870284003804300b60bac4368b1103d607a4080871c8143010c005807382a623ea02dc8170087002c01180070142016c03980a500860d8c4b0837b0e8d010e039804315ba005c330861d014a21743c0827d167e10bc430404380e60294438822f0085029600b8ac7162209f40f581e901ee02940808396814b2c440e98ac706260e2c3ad872300720e74080843880e7017400b87710f861ef40008ac70fae0c4c08c86610c0610bc3e3405b800e01743db800700ba016c13e80f7045e005c039881a8143001c02e82eb00b609f4117881b01ee001c175805d002e1edc039c31b098e202c1e783fb092a01be228881280b71edc4b08a2e80870d8c4b0837b058e1d2c2f2835c8017002c02181e7000d010e02180a500de0282021c05b0086253406f82cc80871dd4021847c80b7002c00380d501d2126402d835906da1c3c11082e505de1d1a02dc00b000e016c037c22f06ba0d342f28479058d016e00b805b03d607a405281e7014212644a6806f08461c441f083d907b61d2437684910bfa196c3f6873914060644266850712da0d9c28f83ae80b7002c03982a900b501ce233801701ee01cc05281e700b2266c4a68499059a09ac07482e503221c443a582290922181432d84cd0be60dcc4b685070e710296005800680e7002c155805b800e01660f382c48017017c05a800b054e0612023cbbd0fad002e24c800b015a116c22f85e30932259c23b8b3714fa0b22005c00b093204840be80390bda17ec30b80f7035e016407480d500e612443e2847908f602b41618223150e072c023824d0b8e10aa023c40b002e096402d841f068a172416e85a701de011c40d881310161f6c33083df156a1d544ff404785ee1f5c3da87d30f9e1f1c0af8047050501660c28017074212640d78223037204842f686130016067458881eb03d209241278073009e041c00980590836106423e405980b2025c05241af893206bc56380ac835f126407480d506da01ca005c4990242067400b82910015010e1b180430595002e0d786130f8a004c0058072835f17b4204845b0aee0e9a0cec615129d05f6117860b035e26bc2c184db062e)))) (q (q (ReplayFast.packedGroup 6 0x56004837502b50036004880b131a0034031800905ce2182006c653071208341b382b701ee19444c68009026a00e40068861101601641a589c511b2022c037802e8013002403180150c2a2ed41228297003e194428a8465002e0684034401f802a18542dd804a802f005c0048063002a18545da8245052e04d40068005013e03dc01c806714c6022c26d8502802f00240318039002a18545da8245052e00342a4813500fe127c002809f01ee201c40987770f6e1f6c3ca83df002e019c40081ff054203d4138809d06ce047c08a820110be067c05e83d303ca010402a83f1003e2b0200bc00900c6005430a8bb5048a0a5c09a800d056a05fc05b803f072500560048063000a00b42fd860b002e00541ba82b501c602dc1c9851d06260d3c012803f102d009602780850946030a00ac02d0c1600240318005013e03dc01c803b007a005424880b700de003440b80250a31005601e800900c6001404f80f7005a182c01d83250c2617ec2f2803900ce298c3928109002a205c40388130eee20043db8ab10fb615242c8809107be07fc15080f5081613341448625075602743ad84970cca1b842d5804502dd005600a804f94161f4a01ec02d0c1600ec30985fb0012018c002809f01ee00e424c849500f202dc03784c711761e9c006881713be24143a987f5052e104c2e0840b07be114417e886d0cae0a8417f84ff007a0f445ae8b730aa2153c05c8701092e023434f403b8012018c01c8005122e206c0ee803b0932125405b808f121100ee40d87d70076019c061403b8012018c40d8491016e0bbc3ab8871069e16e200bc02d0c26182c0048063000a027c07b80390b7617142e1830d001a04d451c8095002e124424a80b700de01da00bc00900c600b42e285c30b7600143058613061a28e404a8039001a152403681350b0e179404f80f7002e13940db872500760d9c17e807f009e103c1d6809101160b1440988010f6e206c3ed81d307be03d408f81ff05420a240a6809d04c6217a027c00900c616ec2e2806d0b8600143058613061a28e404a81b705fa0d9c2108429026a00342f1809f01ee00e41c98097009e119c037803f14c62424050c1dd011d013e05b802f08fa03a40274095832e193426083b4805b00240318005013e03dc5da80950b7617144c68651001a04d4050843306ea0ad40bf8383016e0e4c4e2802c8143002403180950b8a00342dd898d000a027c07b80390922125418c8059016e096c3de836900de2aaa04ac00900c6001404f80f70072271c025898d0ca60e2417e820d001a172422584330922016404a404b8012018c4e38bb5000a027c07b80390b4e170400680690096124418c805911ce025605b806f10e1012e0048063026a00344e38005013e03dc04882b50916038c05b8385072600b6025803f06261d5c0168376812300240318005013e03dc01c80670116204c40087b710361f6c1ef80f50952164419284cd156a1d54312408b800a030c192801480d300240318135001a001404f80f7007212641ba8495019a02dc037803f09aa242200ac0050186021425484cd04590026004800d102e104c5f84009802a00240ef803900d2022c24c80b7011e083c434408f873a1c9c372871f0dfe0f3c1ef84510c8a0dd41f385230319022e0458069002a002401c854903be1f3c3de80670a3a0ad40d580b70f6a032c04d408b802a0bd40044069802a0b9c00440158576022c305849511be01a400a408b976a055c14b805911ce005640082f5092a1ef2004c8130072005440080090f6e019c15a851d016e038c22885871155002600a88010826002200ac0390a92204c1ef829d002a1edc24c8009016e0a5c28f845105fa078c01e839d0bf606f2004c8130072126400980b7019a0dd4004881b0c160d5c03284c90fb5016624a80588113032c0ec4059801a0164034c0630972038202cc491016e001418c8039013e03dc037813500b201a403bc757009501be00284a9098e0c9411684d9101501a630589c704ce043a025c0050f6a1f1c098832300950166002831306a200fc17787b50f8e012e01687d6807f0d4418980051036202c3ed802d8952128a006c00d0fa600b440b803f00c6282c1d7834f12b62b6c0258067023a122a025cadb054e124404585b7040a29f4539403f801a205c17a87d2805b205c00680258fa60e14505400d8f4e22ec24c803911aa02dc066831300260dfc07b8385102e21b40fe82e70542203c0318351000a0dd41a78917092a1fd42638603120a0bfc1ef845107960f441be86f30eaa003406b86248027085414080770b6e12540db40098c760e8402182e7102e202c403881300720e1c1b3863b0742010c00a87b7002600bc2c38591001201a2009c2bb093200e420780b7076a095c263837f01ee180c312875b01520b9c03740098cc2001c28f865b00860024012840f076a0bf40478012804b198432d804301c2198432d8043002b0aec25c40098a3e0aec004861706fe05a42778341007205e41ad825f081e13941a58b8b03e203f400a84b100561e743ba80b7098e1cac032802c80130024012402d92f21f3a012c2e705d21eda00ac2e90fa50026008851f05b6095416782bb0932103c1da838905fa0024048801380261722008c407007d00260088111025a03b451180090141004e24c80b7098e) (q (ReplayFast.packedGroup 6 0x1c41234011801602dc24a803906ea0024001801100320b9c409881d1016141c1ef808f086e28743ed825510b1004601c80b7092a000c1a8801110262074405850712fe0f94047401186a2001405b80390a9212542fb8003006207f40ee801111b6229c468850708a2004c4e286330afe12dc2c3859711d6157449c8b61093e1c7c39385a907ae0f5437f8675061211bc24b80b114ae0c4407b40138bca17ec30882f3112203dc3f580b105421324344828e802300140ee84950072000c1ce80a10e4e242c33a80110bca0bcc44887f101622782008c1dd073a1c9c33a87290d6a1c7c36288b306a22714319857f096e161c2cb818d13ae25cc2ee80b102560c443f880f70192075c1918373050e01d2005c0090006001c02f8af080130dd401c80090016200400180d10932125400e881d102e202c1898813149e206c0478351090e287400c400b8012000c003805f1039002600480f70016017c0038011048e0cfc27440118016017c003801d001203dc053801106f2004a008c01110d9004e4d38103041a04941da401190c2137c438400d876212bc108400b8016003400c400b8006005400f801311b5002617c800d0032007c008801b0012002c00a802700be18343078007092a241443489730a920f3c068801700ad007e001801d000e017c4ed401d893202da00dc0110012002c013801500be001c10e8495120a21a42a483cf01a2005e18e835701961fc200ac003092a242a005c011053e042c19084c70c06002c00a86610cb6010a00ac495120a1e7c21740098216000c1ef801300be29bc00a80070d1a21b4004831301a1004e0098918802b0f7c085805f0a0e29bc00384370d1a1fd4436835701a1004614f800311b62354430805f03be125400388d101a20044189835705da1faa008c8db11b20c840b8400d8006126402d84950046001c00688db128e2184068831306a22a0a006c00300b6001c002800d1216241443484df01a20d44013400d8006016c0038005014221b4068831306a200261c8891880070024003800d002a005c00f8063000a125401c8011004a1d4c46a87a71176205c48283df003a182c01686990dba1bcc27382eb10da08c454c81830fea03dc1b38395032a0cac26483df000607d40fc81fb1652050407780c90172047c25e400382020a9c2338003006a29f43288b290b4e03bc1304003854e044c58882bd01621004239814f02a206fc00d83cb0266000c04681410b560982016c4510dfe249424084fd09fe03bc32885a70ade07d40fe8b2910d900760318495120a0f7c2288005050a22ec3d3875308ce245c0e48661098e12ec01687550eb61bfc49286e10dee12042738a2508da1424265801d0796051c158856d04ca07e425e402d898e19840318495120a00141b286230c2e1bd42e981950332101427f86d305c1009600f8063002a003424a80110072001400b84670012001c012802d006e072409b88d90cc21ab42c88b84806f00443058105006e0a9c1758860806f00d456982bd059210040918a2d05d62ca44304035846e049c256402d800a07741ce808f05d61c9c4348675054e00b411887f1099227840c680b1089e2c440938b4a805b0014233890903920fd2012c01f00c6005401c8495000a005c00680091026202c04781d3004a17943058617058a0b2406c82a4804b01940aa84b7098e161c4cc881a803f005c006803b004a202c00f80390c160054016881300ca023c25b84c903c60d7c3b24031806e00c401a80f30f2100ee00a803b0012001c24a82f1102500ee01c8017001a00ec07b8617003e002402084c700ca2e5a020c8d909aa206a01ec2e7103500ee0048007001a005c01d8451003e128401e88d9002a00e4009881a807b0c5414f810b0cc2180c26389488077002400382f1102600b624a8014804f1254484402580120bc4003401f8012001c1788816802f005424c82190012001c1788810802b0024003801f029200240038025003e005c0138039001a198400a802d047201ca016c0090075009e194832d000a018a00fc01f007a0094004802d000a009c1538491054a09da016c009005900fe37f8452807b0024003801f007a2b6438181a8807b007c01c8025001a002400387b70fae19843e9803b065a1ab42c887230eb60bc43138063027e011a01dc005005b2e9c03140258012001c00f8001004a01740c94025803e182c0068491004a00140c1839503ed009600f8009000e2b64000401f801202b400340178fae017447f40158f8e0174467401383be023a006c00d00c600241ba8ba6801b0024003800506ea00340098039056a01cc18c80230b2201744ee87b70f9e1c7c175845102aa02940434013802a0dd4004800700261f5a00ac3750012001c051801380ba0ad4011400d86ea002449e80068013002400685e50bf6182c30b80f70026001401c88d5101623642a486ad064a24d4116801710fe005418c82b50542234405b84510bbd005e46c8137099a04243f54013801a182c00483a10c76018c00980150086236200ac00d0c2a184c00488eb10c210d41c28413089a0252009c06300121caa006c00d0b8200244058009002a005c00f886100260bbc3e34013801a00241e38012803f0e140098066802f002402c88e710c100560048bb502fe147400a8860801b00244c68861001a) (ReplayFast.packedGroup 6 0x243e3800b000e00e415a80b711aa00044b586f308a21524344800d066e1122006c00b000e001428f838f15160062000c001001a2184004815a801b0044006800111b200e42a4800311b600243e3800b000e0ad418c880b016e23440f9845101ee004c00d87eb003a00640ef82d90d6e0e9200dc1ab06ae0e7c05981a301ca0c2c47540138016001c00682b5016e000446c880b00121f1c06080c500590006008800d0016001c00482b5063202dc00980010036206c05180390182204c40089d916a621ea00dc00110360004009800b000e003415a80b7063200440048003014600e40f980c1103a204c07b860503150006009800b000e003415a80b70012006c01580010fad006e00880130016001c00682b5016e0c64004801b014600e417a80c10a92006400281dd05de026c434401b8012030a009c00b000e00340048013004a030c0058007001a009400480a305ea006a012c009004a028c17a8019000a144c1b7402580121f5c3fc82f50a260062009c0391036004c0058007001a0ad405b83190022002400180a303e6207440987db01ee144c3028019018a062a009c00b000e0034004881b01461f6c400839f00610046006800b000e245c01287f5102e00243e982b5016e00ac027400d801a205c00680110026002c00380b700121f4c01287f505de21b4015c01d001d00961ab80b314a218cc5ff83c28027003448b4011801a245c00688170016001c0048011002629443e9860f138a003a009c0070c7218c41a8800f00a5004600688170016001c00484eb09b629443e989df0c1a18cc1a8800e801b00340088013004a00ac0058007016e124440985070eee201c01c85ef0a92002440583df005e20040f980db01ee1f6c30281ed006600d426d847915622dbc2b8860d0476006405f81e3018e0e9435b86bd0dfe1b940228452806b0f7c28381ed0c0a1ddc40385ef0a920d3455d8323003202fc0f1829f018e086c14483a508b2115c35b86bd0d7e0afc36286ff0dca13dc101827f008a16a418083f28067002c0038491001207cc07b803910260f7c3bb88070a920ff4275850d00ae2aec2f285e30646006405f829f04360c7422b83c9057e2a2423e402f805e13ac018cabb097100be017860d15bd00be174801906a2271414a86328057004440d40258022206c00580070022004c012801906a200e42338009157600ac5658161101500ae1a880050bca1834307862911220b14558823700562ffc07540258016001c0128349043a0cec30780571561009606280390a92002c00381e310160f3c1ce831d0e4e03dc33a833117de1f6a009c01100121eda008c00b000e002400887d700a605cc01c821d0f6a07743e380130f9a009400c800105a10096029807a80270e74393867502f6278c00c40118022004c24888d9004a0bd4016c00b000e1fac1ab800900320bbc12d803316de0fe40e1804c804b002c003800902960bd400c80250009004e009800e804f119c53140138022002c0038009000a004c0a588d9004b0bbc1b78860803b052c002800906de2aaa009c0110012298c15d800b000e004c00dc2ef04b5004e0058007036a1faa008c00b000e002417a8019000a0044009801b06a20074073836f010900760048a628037030c3fc81b514c5004e00c800503ba002c00380390092002424880bb05de0e7412d87290cf2004c3fc8b93069e0e8c00bc22514e1004e005800700120d441fc81870702301c049895a8023002c00382f5007200640a58011092202ec0b087568023052c005800705ea00e400c8005001a002400880f700260dbc15388c31212141c1ef81ed002a2c44598823701de19744b3401587be0a9c0248143150e06fc0fa89ad0e9e1ccc37283e909ce1482009c00b000e0bd401c8019000a0024061835102c202dc00985e50c1a183c44882c501d211e45a181ee802718cc31a859705de09a2008c0f106720aa44e584e3018608dc015806b0c2207bc0e28240801b002c003800900061f6448f881d001a003e17a8018801b000c0cd8933043a2074004836f0765002e001805f00122aa43ec400980120b3c00183750016004400680f7003600740078a0d11b2009c40d891f06e600bc14c8038801f000c011800f0032004c28f83b7075e069c1b38015005e1ec446388db002e1fea007c023000a12540078038803b246448b8373005e0074011c321064a007e00280188037003407b801100160dd400480030626006c48c891706e600bc00ec171092a241200dc313001a03dc008800b06ea0024001801b0032001424a8039001e2364013881b123e02841b9802e801f180c2c8800f06e6196c0ea802f17aa234200dc313001a03dc008800b06ea0024001803d0026095400a87b1118e236c3fd801d002f0f3c044401586e6196c01781810eb61bdc173880b13c61f6a009c1e30b22180c00783730cb600bc17384c702d6202a007c00311b600741e784c70d2d0036008800b00120cc40538499016e003c0068211052e04f2007c2cf0672006450e8bf305ce206c3ed8591001d004624c8009001600e42fb849506ea000c05b8011123223543d388bb102e24140fe850707be0b4c32287050dc61c2c273856d0ade15442a785ad05ce004c58c80fb01f2067c146866308d20f4417f401380320d44002861d074203dc23a821700d6))) (q (ReplayFast.packedGroup 5 0x131c0098019000a16441a34013879e131c32d85fd018a00744eb8b050a3e1be437b8587126a1d6c1ce86cf03a60c4c1db8189075d003e01c800d0022006c000800b000e00242f7801f059e205c0078905092202dc17a801901e2004c07b850b004600943fa8b93069e005c5dc4025898e196c0c0875b0dee05943af871b0eaa257436285fd01822eec07f85dd025d004e00880010016001c00f800f120a124405b84c70036196c2fe80f101ee008c4b1818703220fe41a787f4801f003400f88170092002c00388bb0f4e006c2f780010022196c283872f0b5a16a400987f5066203dc0078023036a05c405b401387be06441b080130719007e40b8009009d004e2208443007e1c4a008c00b000e0044009401d8b220f3c06281e3003a09742ee85d9126e2f5a00ec1e30b221bf437c86bf126a06945eb4011801a000400f801b0bfa002c0038009007217bc008881705ea006418c804f120a144c153845107be1fd45dd84d3018225ac5ae86f30c7a020c56a8ab4802300e4006801f0002002c00383cf003a0bd406288070eee009428f8011071e1f6c0ec80f6804b03142a483cf03c6164409c85dd1155007600683cf0072000400d85fd0016001c00c8005063216444ee871f0e4e1bfc372801d004a204c3ed887b0a260142012c04905de0fa412d83df0a261fc200fc0010016001c1898023034603dc09e81b3039d007619b84a28037003400580070012000c3ec891900360ad405b83cf007220742a4804905ea0064002831903ba00a4485401b8002002c003801b092202dc2638003123200243ec800d103a0bd400c800505de16440ee8873166602c40608b930ff5006e001800b000e246400487d90002006c05b80390a92207417783b30086006400281b501e21fec07b888d099a180c1cd401b8012009a006c8d5001a00245fe87c6801b0004005800700121f1c00188db001a006c3f5833101ee008c32d8005007226543ad87230d5a202a00dc01b066e0cd400f401b803613340c8865b0bfa070431188d10ec21d6c3af84910d3a1bdc38d80b701822b340b28a3102ce13444f981510a16020422286010275006e26681910cb61e4401189ff03821d543b0875b0ebe2344362895d0d3a1bdc38d8491016e29e40608acd02ce17742e78b0b02a20204222812f03b5003618c88d50016001c468800d08a2004a006c00b000e0034009c2b5016d003601c8549001a00440058007066203dc0018a290002236c2fe80090f8e006c00980188037002c003800d029600241a7851302b60fda009c0c5053e2d5c03040118016001c28f8255047900363f588d1000628a400088db0bfa) (q (ReplayFast.packedGroup 4 0x400d85fd001a196c3db842f09be008c00280f700320cc419a87b48007002400180270012003c3e780030036141c000865b0f6e17f430e800b000e00e400887bd0fa6152400980050a3e05d400c87b5008e0dc419a88790eaa10344ae82de802717f4199875d0032008c19b83068023006c004800f0f9e0004001865b001a1edc28385fd0c3a002c00381fd0ed6094c5e280f706621ed40238011066e08b43e940118a3e0822001c00f0012000c15a87cc8007003c00487b70006268c3e78001003617f400680390fa60f7c22887c30ee20f3c2a480210d1a1ef427e818b09f201f404c86f30e3e133c0f0836a801f005400c82f5001e005400c800b000e004c05b84910022006c00087db02da204a007c00b000e00e4000801b001e1524008865b002a0064199817517f100560058007002602dc00b84b7002a0d3c0e340158002004400b84cd0016001c00980b70922003400780390036196c2fe80090fe2141c39785ad0fb61f9c3f880050a921d740428313002a2b1a00bc001001e00142c8800b000e004c05b84910072006c008865b0bfa187c3ad875f0e461c6c54f86ad03a6272c07b80170322204c3ed81d5036a014200bc00b000e004c05b849100360004008865b12aa204a009c0390002003c00d80110cb617f4006800b000e) (ReplayFast.packedGroup 0 0xc18c800f0012002c00380030fa6124405b87c30ee2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717922 : (runProg 6 (evenMask 217) (s1717922,get4 s1717922 0) p1717922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h28 h58 h120 h122 h123 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have good : Claims4 f s1717922 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3982 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,(R u101 Z1896 101),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z338 7),Z4056,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1184,(R Z2191 u44 44),Z3384⟩,⟨⟨Z522,Z4139,Z522,Z522⟩,Z1473,Z2383,Z3718⟩,⟨(R u71 Z748 71),Z1584,(R u101 Z2745 101),Z3905⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1051,(R u101 Z1937 101),(R Z3180 u58 58)⟩,⟨⟨(R u65 Z418 65),(R Z4074 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1248 57),(R u37 Z2285 37),Z3464⟩,⟨Z573,Z1507,Z2435,Z3776⟩,⟨Z790,Z1606,(R u120 Z2795 120),Z3924⟩⟩,⟨⟨⟨Z156,Z4020,Z156,Z156⟩,Z1103,Z2022,Z3232⟩,⟨⟨Z453,(R Z4094 u115 115),Z453,Z453⟩,Z1322,Z2336,Z3577⟩,⟨Z635,Z1531,(R u108 Z2474 108),Z3830⟩,⟨Z833,(R u101 (R u65 Z1692 65) 101),(R u120 (R u116 Z2892 116) 120),Z3945⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4038 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1139 7),(R u121 Z2102 121),Z3280⟩,⟨⟨Z482,Z4116,Z482,Z482⟩,(R (R Z1392 u92 92) u123 123),Z2367,Z3654⟩,⟨Z700,Z1547,(R Z2566 u58 58),Z3879⟩,⟨Z880,(R (R Z1814 u100 100) u115 115),(R u121 Z2939 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3986 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u28 Z972 28),(R u101 (R Z1904 u69 69) 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z361 71),(R Z4060 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1199,(R u108 Z2197 108),Z3390⟩,⟨⟨Z535,Z4145,Z535,Z535⟩,Z1495,Z2389,Z3724⟩,⟨Z759,Z1589,Z2758,Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4005 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1064,(R u101 Z1941 101),Z3192⟩,⟨⟨(R u65 Z427 65),(R Z4080 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3483⟩,⟨(R u108 Z585 108),Z1513,Z2455,Z3783⟩,⟨Z798,Z1630,Z2817,(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,Z1113,(R u120 Z2053 120),Z3251⟩,⟨⟨Z458,Z4102,Z458,Z458⟩,(R (R Z1338 u92 92) u122 122),Z2342,Z3593⟩,⟨(R Z651 u69 69),Z1535,(R u57 Z2490 57),Z3839⟩,⟨(R u65 Z847 65),Z1712,(R (R u120 Z2909 120) u128 128),Z3949⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4042,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1158 71),Z2126,Z3323⟩,⟨⟨Z486,(R Z4120 u114 114),Z486,Z486⟩,(R u28 Z1397 28),Z2371,Z3665⟩,⟨Z705,Z1557,(R Z2615 u52 52),Z3883⟩,⟨Z895,(R (R Z1842 u44 44) u52 52),(R u121 Z2943 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3990 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z993 u52 52),(R u37 Z1908 37),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z367 71),Z4066,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,(R u124 (R u108 Z2252 108) 124),Z3437⟩,⟨⟨Z545,Z4151,Z545,Z545⟩,Z1499,Z2414,Z3756⟩,⟨Z771,Z1594,Z2771,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1971 7) 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z440,Z4086,Z440,Z440⟩,(R u121 Z1276 121),(R u101 Z2317 101),Z3530⟩,⟨Z602,Z1517,(R Z2460 u44 44),Z3789⟩,⟨Z803,(R (R Z1655 u92 92) u128 128),(R Z2830 u56 56),Z3937⟩⟩,⟨⟨⟨Z247,(R Z4028 u114 114),Z247,Z247⟩,Z1120,(R u57 Z2067 57),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z472,(R Z4106 u100 100),Z472,Z472⟩,(R u28 Z1347 28),Z2347,Z3613⟩,⟨Z678,Z1539,(R u57 Z2503 57),Z3866⟩,⟨Z859,Z1727,(R u57 Z2922 57),Z3953⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4048,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1167 71),(R (R Z2141 u44 44) u58 58),Z3333⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R u28 Z1405 28),Z2375,Z3696⟩,⟨(R u7 Z722 7),Z1565,Z2700,Z3895⟩,⟨(R (R Z914 u84 84) u114 114),(R u37 Z1879 37),(R u57 Z3011 57),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3994 u84 84) u115 115),Z35,Z35⟩,Z1032,(R u101 Z1932 101),(R u121 Z3149 121)⟩,⟨⟨(R u1 Z389 1),Z4070,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1229 u84 84),(R u124 (R u108 Z2265 108) 124),Z3451⟩,⟨⟨(R u28 Z552 28),(R Z4157 u114 114),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1503,Z2427,Z3761⟩,⟨Z778,Z1600,(R u120 Z2783 120),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1095,(R u101 (R u71 Z1997 71) 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z447,Z4090,Z447,Z447⟩,Z1282,Z2330,Z3566⟩,⟨(R Z621 u5 5),Z1527,Z2465,Z3809⟩,⟨Z807,Z1659,(R Z2858 u115 115),Z3941⟩⟩,⟨⟨⟨Z287,Z4034,Z287,Z287⟩,Z1125,(R u57 Z2080 57),(R Z3263 u123 123)⟩,⟨⟨Z478,(R Z4112 u100 100),Z478,Z478⟩,Z1379,Z2359,Z3619⟩,⟨Z691,Z1543,Z2560,Z3875⟩,⟨Z873,(R (R Z1759 u100 100) u114 114),(R u57 Z2926 57),Z3959⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4052,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1174 71),(R u108 Z2156 108),Z3339⟩,⟨⟨Z509,Z4133,Z509,Z509⟩,Z1447,Z2379,Z3712⟩,⟨(R u71 Z740 71),Z1580,(R u101 Z2732 101),(R Z3900 u84 84)⟩,⟨Z921,(R u101 Z1890 101),(R u57 Z3015 57),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3983 u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z938,(R u101 Z1898 101),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z341 7),Z4057,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1187,(R Z2193 u44 44),Z3385⟩,⟨⟨Z525,Z4140,Z525,Z525⟩,Z1477,Z2385,Z3719⟩,⟨(R u71 Z749 71),Z1585,(R u101 Z2746 101),Z3906⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1053,(R u101 Z1938 101),(R Z3181 u58 58)⟩,⟨⟨(R u65 Z421 65),Z4077,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1253 57),Z2299,Z3469⟩,⟨(R u108 Z576 108),Z1508,Z2437,Z3778⟩,⟨Z794,(R u28 Z1607 28),Z2799,Z3925⟩⟩,⟨⟨⟨Z157,Z4021,Z157,Z157⟩,Z1106,Z2029,Z3233⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,Z1331,Z2339,Z3578⟩,⟨Z644,Z1532,(R u108 Z2479 108),Z3833⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),(R u120 (R u116 Z2897 116) 120),Z3946⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4039,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1145 7),(R u121 Z2109 121),Z3319⟩,⟨⟨Z483,Z4117,Z483,Z483⟩,(R Z1393 u123 123),Z2368,Z3656⟩,⟨Z701,Z1550,(R (R Z2567 u52 52) u58 58),Z3880⟩,⟨Z882,Z1819,(R u121 Z2940 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3987 u84 84) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z973,Z1905,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z362 71),Z4063,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1210,(R u108 Z2200 108),Z3410⟩,⟨⟨Z538,Z4146,Z538,Z538⟩,Z1496,Z2392,Z3733⟩,⟨Z762,Z1590,Z2760,Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4007,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1067,Z1957,Z3193⟩,⟨⟨(R u65 Z428 65),Z4082,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1270 121),(R u101 Z2311 101),Z3486⟩,⟨(R u108 Z587 108),Z1514,(R Z2456 u44 44),Z3784⟩,⟨Z800,Z1634,Z2819,(R Z3929 u115 115)⟩⟩,⟨⟨⟨Z178,Z4025,Z178,Z178⟩,Z1115,(R u120 Z2057 120),Z3252⟩,⟨⟨Z459,(R Z4103 u100 100),Z459,Z459⟩,(R Z1339 u122 122),Z2343,Z3594⟩,⟨Z652,Z1536,(R u57 Z2493 57),Z3840⟩,⟨(R u65 Z849 65),Z1723,(R u57 Z2919 57),Z3950⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4043,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1161 71),Z2135,Z3327⟩,⟨⟨Z488,(R Z4121 u114 114),Z488,Z488⟩,(R u28 Z1399 28),Z2372,Z3670⟩,⟨(R u7 Z713 7),Z1560,(R Z2616 u52 52),Z3884⟩,⟨Z907,(R (R Z1843 u44 44) u52 52),(R u121 Z2944 121),(R Z3968 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3991 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u37 Z1911 37),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z368 71),(R Z4067 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1223 120),(R u124 (R u108 Z2255 108) 124),Z3439⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,Z1500,Z2418,Z3758⟩,⟨Z772,Z1595,Z2772,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4011 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z441,Z4087,Z441,Z441⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3531⟩,⟨Z605,Z1518,(R Z2461 u44 44),Z3791⟩,⟨Z804,(R Z1656 u128 128),(R u120 Z2834 120),Z3938⟩⟩,⟨⟨⟨Z261,(R Z4029 u115 115),Z261,Z261⟩,Z1121,(R u57 Z2070 57),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z473,(R Z4107 u100 100),Z473,Z473⟩,(R u28 Z1349 28),Z2348,Z3614⟩,⟨Z681,Z1540,(R u121 Z2532 121),Z3868⟩,⟨Z864,Z1728,(R u57 Z2923 57),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4049,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1169 71),(R (R Z2143 u44 44) u58 58),Z3335⟩,⟨⟨Z500,Z4129,Z500,Z500⟩,(R u28 Z1406 28),Z2376,Z3707⟩,⟨Z728,Z1566,(R u37 Z2710 37),Z3896⟩,⟨(R (R Z916 u84 84) u114 114),(R u37 Z1880 37),(R u57 Z3012 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3997 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1034,(R u101 Z1933 101),(R u121 Z3150 121)⟩,⟨⟨(R u1 Z398 1),Z4071,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,(R u124 (R u108 Z2268 108) 124),Z3454⟩,⟨⟨(R u28 Z558 28),(R Z4160 u115 115),(R u28 Z558 28),(R u28 Z558 28)⟩,Z1504,Z2430,Z3762⟩,⟨Z779,Z1603,Z2788,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4017,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1098,(R u101 (R u71 Z1999 71) 101),Z3211⟩,⟨⟨Z450,(R Z4091 u114 114),Z450,Z450⟩,Z1288,Z2332,Z3568⟩,⟨(R Z625 u5 5),Z1528,(R u108 Z2466 108),Z3820⟩,⟨Z809,(R u37 (R u1 Z1666 1) 37),(R u120 (R u116 Z2886 116) 120),Z3942⟩⟩,⟨⟨⟨Z289,Z4035,Z289,Z289⟩,Z1126,(R u121 Z2093 121),Z3267⟩,⟨⟨Z479,(R Z4113 u100 100),Z479,Z479⟩,(R (R Z1389 u92 92) u123 123),Z2361,Z3620⟩,⟨Z694,Z1544,(R (R Z2562 u52 52) u58 58),Z3876⟩,⟨Z875,(R (R Z1761 u100 100) u114 114),(R u57 Z2927 57),(R Z3960 u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4053 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1175 71),(R u108 Z2158 108),Z3341⟩,⟨⟨Z512,(R Z4134 u114 114),Z512,Z512⟩,Z1469,Z2380,Z3713⟩,⟨(R u71 Z742 71),Z1581,(R u101 Z2736 101),Z3902⟩,⟨Z924,(R u101 Z1891 101),Z3105,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3984 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z966 u84 84) u115 115),(R u101 Z1899 101),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z343 7),Z4058,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1193,(R Z2194 u44 44),Z3386⟩,⟨⟨Z529,(R Z4141 u114 114),Z529,Z529⟩,Z1487,Z2386,Z3721⟩,⟨(R u71 Z751 71),Z1586,Z2748,Z3907⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,(R u101 Z1939 101),(R Z3183 u58 58)⟩,⟨⟨(R u65 Z422 65),Z4078,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1254 57),(R u101 Z2304 101),Z3477⟩,⟨(R u108 Z579 108),Z1509,Z2443,Z3780⟩,⟨Z795,(R u28 Z1612 28),(R Z2804 u114 114),Z3926⟩⟩,⟨⟨⟨Z159,(R Z4022 u100 100),Z159,Z159⟩,Z1109,(R Z2034 u56 56),Z3234⟩,⟨⟨Z456,Z4100,Z456,Z456⟩,(R (R Z1336 u92 92) u122 122),Z2340,Z3589⟩,⟨(R Z646 u69 69),Z1533,(R Z2485 u128 128),Z3835⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),(R u120 (R u116 Z2898 116) 120),Z3947⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4040,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1148 7),Z2112,Z3321⟩,⟨⟨Z484,Z4118,Z484,Z484⟩,(R u28 Z1395 28),Z2369,Z3658⟩,⟨Z702,Z1551,Z2613,Z3881⟩,⟨Z883,Z1831,(R u121 Z2941 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3988 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z975 28),(R u37 Z1906 37),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z363 71),Z4064,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u120 Z1212 120),(R u108 Z2203 108),Z3427⟩,⟨⟨Z540,(R Z4147 u114 114),Z540,Z540⟩,Z1497,Z2401,Z3735⟩,⟨Z768,Z1591,Z2762,Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4008,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1070 u69 69),Z1958,Z3194⟩,⟨⟨(R u65 Z431 65),Z4084,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1271 121),(R u101 Z2313 101),Z3500⟩,⟨(R Z593 u92 92),Z1515,(R Z2457 u44 44),Z3786⟩,⟨Z801,Z1635,Z2824,(R Z3930 u115 115)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4026,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1116,(R Z2059 u100 100),Z3253⟩,⟨⟨Z460,(R Z4104 u100 100),Z460,Z460⟩,(R (R Z1340 u92 92) u122 122),Z2345,Z3596⟩,⟨Z661,Z1537,(R u57 Z2497 57),Z3854⟩,⟨(R u65 Z853 65),Z1724,(R u57 Z2920 57),Z3951⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4044 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1163 71),(R (R Z2138 u44 44) u58 58),Z3328⟩,⟨⟨Z491,(R Z4122 u115 115),Z491,Z491⟩,(R u28 Z1400 28),Z2373,Z3689⟩,⟨(R u7 Z714 7),Z1562,(R Z2618 u52 52),Z3885⟩,⟨(R (R Z912 u84 84) u114 114),(R (R Z1844 u44 44) u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3992 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1025,(R u37 Z1912 37),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z369 71),Z4068,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1224 120),(R u124 (R u108 Z2259 108) 124),Z3446⟩,⟨⟨Z548,(R (R Z4153 u114 114) u115 115),Z548,Z548⟩,Z1501,Z2420,Z3759⟩,⟨Z774,Z1597,Z2773,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4012 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z444,Z4088,Z444,Z444⟩,(R u121 Z1279 121),Z2325,Z3534⟩,⟨Z609,Z1519,(R u108 Z2462 108),Z3792⟩,⟨Z805,(R (R Z1657 u92 92) u128 128),(R u120 Z2836 120),Z3939⟩⟩,⟨⟨⟨Z264,Z4032,Z264,Z264⟩,Z1123,(R u57 Z2074 57),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z476,(R (R Z4108 u100 100) u114 114),Z476,Z476⟩,Z1355,Z2349,Z3615⟩,⟨Z682,Z1541,(R (R Z2537 u114 114) u115 115),Z3873⟩,⟨Z868,Z1729,(R u57 Z2924 57),(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4050,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1171 71),(R u108 Z2144 108),Z3337⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R u28 Z1408 28),Z2377,Z3708⟩,⟨(R u71 Z736 71),Z1568,Z2722,Z3898⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),(R u57 Z3013 57),(R Z3974 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3998 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u101 Z1934 101),Z3158⟩,⟨⟨Z410,Z4072,Z410,Z410⟩,(R u57 Z1239 57),(R u108 (R Z2271 u100 100) 108),Z3458⟩,⟨⟨(R u28 Z560 28),(R Z4161 u115 115),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1505,Z2432,Z3763⟩,⟨Z785,Z1604,(R u120 Z2793 120),Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1101,(R u101 (R u71 Z2000 71) 101),Z3219⟩,⟨⟨Z451,(R Z4092 u114 114),Z451,Z451⟩,(R u28 Z1302 28),Z2333,Z3569⟩,⟨Z628,Z1529,(R u108 Z2468 108),Z3823⟩,⟨Z810,(R u37 (R u1 Z1677 1) 37),(R u120 Z2888 120),Z3943⟩⟩,⟨⟨⟨Z290,Z4036,Z290,Z290⟩,Z1127,(R u121 Z2096 121),Z3268⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,(R (R Z1390 u92 92) u123 123),Z2362,Z3652⟩,⟨Z695,Z1545,(R (R Z2563 u52 52) u58 58),Z3877⟩,⟨Z877,(R (R Z1762 u100 100) u114 114),(R u57 Z2928 57),Z3961⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4054,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,(R Z2168 u122 122),Z3375⟩,⟨⟨Z514,(R Z4135 u115 115),Z514,Z514⟩,Z1470,Z2381,Z3715⟩,⟨(R u71 Z745 71),Z1582,(R u101 Z2738 101),Z3903⟩,⟨Z926,(R u101 Z1892 101),(R u57 Z3106 57),(R Z3980 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3985 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z968 u84 84) u115 115),(R u101 Z1901 101),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z344 7),(R Z4059 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1194,(R Z2195 u44 44),Z3388⟩,⟨⟨Z531,(R Z4142 u115 115),Z531,Z531⟩,Z1494,Z2388,Z3722⟩,⟨Z758,Z1588,Z2753,Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4004,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1058,(R u101 Z1940 101),(R Z3184 u58 58)⟩,⟨⟨(R u65 Z424 65),(R Z4079 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1265 121),(R u101 Z2307 101),Z3479⟩,⟨(R u108 Z581 108),Z1510,Z2451,Z3782⟩,⟨Z796,(R u28 Z1618 28),Z2806,(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z160,Z4023,Z160,Z160⟩,Z1111,(R u120 Z2051 120),Z3237⟩,⟨⟨Z457,Z4101,Z457,Z457⟩,(R (R Z1337 u92 92) u122 122),Z2341,Z3591⟩,⟨(R Z647 u69 69),Z1534,Z2488,Z3837⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1704 65) 101),(R u120 (R u116 Z2904 116) 120),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4041,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1149 7),Z2117,Z3322⟩,⟨⟨Z485,Z4119,Z485,Z485⟩,(R u28 Z1396 28),Z2370,Z3663⟩,⟨Z704,Z1553,Z2614,Z3882⟩,⟨Z884,(R (R Z1839 u44 44) u52 52),(R u121 Z2942 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3989 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z978 28),(R u37 Z1907 37),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z364 71),Z4065,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1217 120),(R Z2222 u123 123),Z3433⟩,⟨⟨Z541,(R Z4148 u115 115),Z541,Z541⟩,Z1498,Z2411,Z3737⟩,⟨Z770,Z1592,Z2770,Z3914⟩⟩,⟨⟨⟨Z87,Z4009,Z87,Z87⟩,(R Z1072 u69 69),(R u37 (R u7 Z1962 7) 37),Z3204⟩,⟨⟨Z436,Z4085,Z436,Z436⟩,(R u121 Z1274 121),(R u101 Z2316 101),Z3515⟩,⟨Z599,Z1516,(R Z2458 u44 44),Z3787⟩,⟨Z802,(R (R Z1654 u92 92) u128 128),(R Z2829 u56 56),Z3936⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4027,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1119,Z2064,Z3257⟩,⟨⟨Z469,(R Z4105 u100 100),Z469,Z469⟩,Z1341,Z2346,Z3610⟩,⟨Z675,Z1538,(R u57 Z2499 57),Z3861⟩,⟨(R u65 Z854 65),Z1726,(R u57 Z2921 57),Z3952⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4045 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1165 71),(R (R Z2140 u44 44) u58 58),Z3331⟩,⟨⟨Z493,(R Z4123 u115 115),Z493,Z493⟩,(R u28 Z1402 28),Z2374,Z3692⟩,⟨(R u7 Z716 7),Z1564,(R Z2619 u52 52),Z3886⟩,⟨(R (R Z913 u84 84) u114 114),(R u37 Z1873 37),(R u57 Z3010 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3993 u84 84) u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1028,(R u37 Z1913 37),(R u121 Z3144 121)⟩,⟨⟨Z386,Z4069,Z386,Z386⟩,(R u120 Z1228 120),(R u124 (R u108 Z2261 108) 124),Z3449⟩,⟨⟨(R u28 Z549 28),(R Z4156 u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,Z1502,Z2424,Z3760⟩,⟨Z777,Z1598,(R u120 Z2781 120),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1086,(R u101 (R u71 Z1988 71) 101),(R Z3209 u122 122)⟩,⟨⟨Z446,Z4089,Z446,Z446⟩,(R u121 Z1280 121),Z2329,Z3563⟩,⟨Z618,Z1520,Z2463,Z3803⟩,⟨Z806,(R (R Z1658 u92 92) u128 128),(R u120 Z2841 120),(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4033,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1124,(R u57 Z2076 57),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z477,(R (R Z4109 u100 100) u115 115),Z477,Z477⟩,Z1367,Z2358,Z3618⟩,⟨Z685,Z1542,Z2548,Z3874⟩,⟨Z871,Z1732,(R u57 Z2925 57),Z3958⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4051,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1172 71),(R u108 Z2147 108),Z3338⟩,⟨⟨Z506,Z4132,Z506,Z506⟩,(R u28 Z1411 28),Z2378,Z3710⟩,⟨(R u71 Z739 71),Z1574,(R u101 Z2729 101),(R Z3899 u84 84)⟩,⟨Z919,(R u101 Z1889 101),(R u57 Z3014 57),(R Z3975 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3999,Z61,Z61⟩,Z1041,(R u101 Z1935 101),(R Z3179 u58 58)⟩,⟨⟨(R u65 Z415 65),(R Z4073 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1242 57),Z2276,Z3463⟩,⟨⟨(R Z568 u44 44),Z4167,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1506,Z2434,Z3775⟩,⟨Z787,Z1605,(R u120 Z2794 120),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4019,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1102,Z2011,Z3220⟩,⟨⟨Z452,(R Z4093 u115 115),Z452,Z452⟩,(R Z1313 u58 58),Z2335,Z3570⟩,⟨Z631,Z1530,Z2470,Z3824⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),(R u120 (R u116 Z2891 116) 120),Z3944⟩⟩,⟨⟨⟨Z293,Z4037,Z293,Z293⟩,Z1128,(R u121 Z2100 121),Z3274⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,(R (R Z1391 u92 92) u123 123),Z2365,Z3653⟩,⟨Z699,Z1546,(R (R Z2565 u52 52) u58 58),Z3878⟩,⟨Z879,Z1773,(R (R u57 Z2929 57) u58 58),Z3962⟩⟩,⟨⟨⟨Z334,Z4055,Z334,Z334⟩,Z1183,Z2170,Z3382⟩,⟨⟨Z519,Z4138,Z519,Z519⟩,Z1472,Z2382,Z3716⟩,⟨(R u71 Z746 71),Z1583,(R u101 Z2742 101),Z3904⟩,⟨Z932,(R u101 Z1895 101),(R u57 Z3110 57),(R Z3981 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717922 ok1717922)
