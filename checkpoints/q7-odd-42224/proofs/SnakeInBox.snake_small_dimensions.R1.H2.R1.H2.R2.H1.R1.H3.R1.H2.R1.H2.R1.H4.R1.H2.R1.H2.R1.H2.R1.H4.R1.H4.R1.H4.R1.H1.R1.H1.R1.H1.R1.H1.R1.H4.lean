import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2482594 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 11879686285) (lf 9003002018649834406036) (lf 1007667)) (node (node (lf 99516339658901) (lf 139650862661696) (lf 99516339658901) (lf 99516339658901)) (lf 12148056213) (lf 139103322218715) (lf 208915598884956)) (node (lf 981886983952621714) (lf 1135012671294636188) (lf 6913040483) (lf 3522857)) (node (lf 125905692565667) (lf 119311039013063) (lf 68726792478765) (lf 3219847))) (node (node (node (lf 110510650499205) (lf 117659287601196) (lf 110510650499205) (lf 110510650499205)) (lf 35737416605737) (lf 8191327264458147414166) (lf 1859795)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925142) (lf 9298167940976811344028) (lf 14093884496544902398014)) (node (lf 10671579287) (lf 140200551866551) (lf 134705543946405) (lf 3350935)) (node (lf 100617059377319) (lf 7315497029) (lf 139104396091565) (lf 1409068))) (node (node (node (lf 1302673) (lf 131953475846196) (lf 1302673) (lf 1302673)) (lf 106114751733905) (lf 1008925627905638552) (lf 8523800663)) (node (node (lf 84122774184073) (lf 138553901154406) (lf 84122774184073) (lf 84122774184073)) (lf 833265998702641304) (lf 140202699612319) (lf 9408965512754617893054)) (node (lf 123705863954589) (lf 12953575585) (lf 1108012517094375590) (lf 3424597)) (node (lf 101716705222823) (lf 114912724066449) (lf 132507192058031) (lf 94568200896536))) (node (node (node (lf 12013723795) (lf 116560715481146) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 1810525) (lf 8523833451)) (node (lf 7969822186296669536392) (lf 12550774941) (lf 123710025179345) (lf 3285391)) (node (lf 11208532131) (lf 117111478853765) (lf 925737) (lf 3457381)) (node (lf 102816082649251) (lf 14698602707) (lf 132507192107185) (lf 100066027552796)))) (node (node (node (node (lf 9463472261) (lf 123156577386536) (lf 9463472261) (lf 9463472261)) (lf 11879702699) (lf 1761367) (lf 2023669)) (node (node (lf 117110136316053) (lf 125357748158536) (lf 117110136316053) (lf 117110136316053)) (lf 1396180759832092722) (lf 123709890928845) (lf 16980599021)) (node (lf 10478164982626875768844) (lf 69823350956087) (lf 15772475619) (lf 3391797)) (node (lf 125905692598437) (lf 119310502109321) (lf 68726792233005) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 131952938975276) (lf 92919001391241) (lf 92919001391241)) (lf 97318524526761) (lf 9076798001593970114710) (lf 16980549861)) (node (node (lf 819742003801809042) (lf 138552827412566) (lf 819742003801809042) (lf 819742003801809042)) (lf 106115288719541) (lf 1826911) (lf 141304358985919)) (node (lf 14966579351) (lf 140200551833759) (lf 1099004218327990436) (lf 3473729)) (node (lf 127005338427555) (lf 15906513101) (lf 139104127393965) (lf 1572928))) (node (node (node (lf 10805715081) (lf 105565330604086) (lf 10805715081) (lf 10805715081)) (lf 7084346957107568115856) (lf 6241869907) (lf 17114783975)) (node (node (lf 101715631349911) (lf 139654889193596) (lf 101715631349911) (lf 101715631349911)) (lf 11585104751532957909018) (lf 1144037465621446814) (lf 141304358904033)) (node (lf 88521223381137) (lf 12953526433) (lf 843877) (lf 3408215)) (node (lf 97318121808009) (lf 123709085524113) (lf 140203773452463) (lf 105563317338136))) (node (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 68725718605853) (lf 17114833147)) (node (lf 87421711769747) (lf 12953493661) (lf 141302345474265) (lf 3514795)) (node (lf 11476983971) (lf 125907840311429) (lf 7315742763) (lf 3457393)) (node (lf 1053944579064430763) (lf 1744981) (lf 1153054011731837136) (lf 116558702215196)))) (node (node (node (node (lf 10000375941) (lf 138549740404776) (lf 10000375941) (lf 10000375941)) (lf 11745452199) (lf 188024407965783) (lf 2007219)) (node (node (lf 6641530511650192507012) (lf 139651399532616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015777091763) (lf 123709890863261) (lf 17249050845)) (node (lf 14832378013) (lf 140200686117051) (lf 1876069) (lf 3522869)) (node (lf 99517413499013) (lf 972891882211819656) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 756688309946753156) (lf 102266661453876) (lf 756688309946753156) (lf 756688309946753156)) (lf 132503030849705) (lf 123709622509769) (lf 16443547829)) (node (node (lf 963870386419851410) (lf 131956428636256) (lf 963870386419851410) (lf 963870386419851410)) (lf 106115288719513) (lf 123710025195735) (lf 140204578824383)) (node (lf 35736342732825) (lf 9371810785588751483038) (lf 131407143526599) (lf 3227973)) (node (lf 1035923583082487970) (lf 15906611405) (lf 9298226494919463764140) (lf 1835104))) (node (node (node (lf 14027071633) (lf 123157516910646) (lf 14027071633) (lf 14027071633)) (lf 3691421747) (lf 16846135515) (lf 16577781943)) (node (lf 101715631349909) (lf 9224227823600260169882) (lf 1585320401457348688) (lf 141304224686273)) (node (lf 123705863938193) (lf 9445602264933327044768) (lf 843849) (lf 3211615)) (node (lf 828755251310133384) (lf 1008921229187940496) (lf 1974385) (lf 125354526933016))) (node (node (node (lf 46732801187861) (lf 109964048269376) (lf 46732801187861) (lf 46732801187861)) (lf 169328347856932) (lf 68725987057741) (lf 17114816747)) (node (lf 120407060603027) (lf 16980123805) (lf 141302345441489) (lf 3408153)) (node (lf 15235113123) (lf 1026937276964839556) (lf 15906726115) (lf 3252619)) (node (lf 26941055131685) (lf 1531270608053633044) (lf 1153054011731607728) (lf 126454307012636)))) (node (node (node (node (lf 13221666949) (lf 102266124582956) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 122609976631495) (lf 2023603)) (node (node (lf 100615582834835) (lf 126458065109076) (lf 100615582834835) (lf 100615582834835)) (lf 135802505322663) (lf 139103053717661) (lf 9445872513900345131228)) (node (lf 10805829787) (lf 140200686117039) (lf 6778560549) (lf 3506487)) (node (lf 6641602578041397330052) (lf 1925325) (lf 139104396091621) (lf 3539327))) (node (node (node (lf 112711552966797) (lf 117659824472116) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833321) (lf 123709622493337) (lf 974951)) (node (node (lf 18790686740) (lf 131956697071716) (lf 18790686740) (lf 18790686740)) (lf 101716973658265) (lf 123710025162911) (lf 9445881521099734106302)) (node (lf 1297089471455658008) (lf 1441187619047604256) (lf 131407143297191) (lf 3342667)) (node (lf 3288670245) (lf 62128917192777) (lf 132507192090855) (lf 2064508))) (node (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 14967070875) (lf 8523849851)) (node (lf 119309428072601) (lf 16980123835) (lf 123710025212121) (lf 1157564759124345024)) (node (lf 123708011454617) (lf 117111747322053) (lf 827465) (lf 3440993)) (node (lf 58827831877675) (lf 5839167571) (lf 7584194609) (lf 139648178307096))) (node (node (node (lf 99516339626131) (lf 125357211287616) (lf 99516339626131) (lf 99516339626131)) (lf 169328347742228) (lf 68725718491165) (lf 16846119099)) (node (lf 120409073901723) (lf 16979959965) (lf 9445746397716005191840) (lf 3522845)) (node (lf 55528894308389) (lf 15436792007) (lf 15772442795) (lf 3449251)) (node (lf 11879686315) (lf 119311307415701) (lf 974931) (lf 94569274638376))))) (node (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 9002984002601856041108) (lf 811091)) (node (node (lf 117108525703317) (lf 116561655005256) (lf 117108525703317) (lf 117108525703317)) (lf 9002839869819446395028) (lf 123709890977949) (lf 1711436586065690716)) (node (lf 1286173) (lf 1564735) (lf 15504023779) (lf 3260721)) (node (lf 125906229436579) (lf 119310502125705) (lf 68727060930661) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 123156845821996) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446957) (lf 9076798002144061571222) (lf 1859763)) (node (node (lf 100615985488019) (lf 125358687682646) (lf 100615985488019) (lf 100615985488019)) (lf 9076626847213796245654) (lf 9298167940976811278492) (lf 14093884496544365527102)) (node (lf 12819095707) (lf 140200551866543) (lf 1099008066820260036) (lf 3375425)) (node (lf 127005338443943) (lf 7315628109) (lf 139104127590605) (lf 1474612))) (node (node (node (lf 1433745) (lf 138550545711156) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 977398781112287384) (lf 8523800631)) (node (node (lf 101715094462613) (lf 139653412798566) (lf 101715094462613) (lf 101715094462613)) (lf 864792845361676440) (lf 140202699579551) (lf 141304359002353)) (node (lf 106113677910169) (lf 17248559295) (lf 1108016365720617126) (lf 3490133)) (node (lf 97318121824393) (lf 132506252353741) (lf 140203907735727) (lf 98966247473176))) (node (node (node (lf 14161207443) (lf 117660227125306) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 53332555817045) (lf 8523833403)) (node (lf 7969822190145161576584) (lf 16980074669) (lf 123710025179297) (lf 3350935)) (node (lf 11476967587) (lf 125907571875973) (lf 598057) (lf 3309933)) (node (lf 129205167022243) (lf 14430134419) (lf 132507191877809) (lf 102265050841116)))) (node (node (node (node (lf 10000343173) (lf 125355600674856) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 1540295950055694418) (lf 2056437)) (node (node (lf 117108525670533) (lf 126457259802696) (lf 117108525670533) (lf 117108525670533)) (lf 1396180759832092722) (lf 139103322218709) (lf 16980599005)) (node (lf 10805813403) (lf 69823216705591) (lf 15504007331) (lf 3424565)) (node (lf 99517145063557) (lf 972891882211819716) (lf 110016382146554406048989228) (lf 3506557))) (node (node (node (lf 110511187435657) (lf 138550008840236) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783085) (lf 123709622509781) (lf 16980549845)) (node (node (lf 963857191877664914) (lf 139652339056726) (lf 963857191877664914) (lf 963857191877664914)) (lf 101717107974313) (lf 69825498701915) (lf 141304358887615)) (node (lf 14966841503) (lf 7084410014100092207262) (lf 9003074083391570215076) (lf 3506497)) (node (lf 127005875298467) (lf 14832738501) (lf 9298240007368016167084) (lf 1638472))) (node (node (node (lf 11879456905) (lf 109963377180726) (lf 11879456905) (lf 11879456905)) (lf 8855234388183685070992) (lf 6241869851) (lf 17114783959)) (node (lf 119307817394327) (lf 12819325107) (lf 1144036915530088606) (lf 141304358904001)) (node (lf 106113677893785) (lf 12953460897) (lf 6913040457) (lf 3424599)) (node (lf 6789194545579406164104) (lf 132505178546321) (lf 1080995317913796782) (lf 109961363914776))) (node (node (node (lf 29139004497941) (lf 131953878499386) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 53332555767885) (lf 16980599019)) (node (lf 102815008792731) (lf 16980123829) (lf 123709890961569) (lf 3547567)) (node (lf 12013854883) (lf 125908377182341) (lf 7449960547) (lf 3482023)) (node (lf 1053944578930204834) (lf 51132995624981) (lf 1153054011731837104) (lf 117658213859356)))) (node (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 12819226795) (lf 122610110881991) (lf 2056439)) (node (node (lf 7822122132367603810436) (lf 117661971955796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717107859607) (lf 139103322218653) (lf 16980549869)) (node (lf 14832345237) (lf 106115691372719) (lf 59930162520101) (lf 3359031)) (node (lf 125906229502117) (lf 972891882211803272) (lf 139104127639781) (lf 3408255))) (node (node (node (lf 900803498022609028) (lf 105565196386356) (lf 900803498022609028) (lf 900803498022609028)) (lf 132504104607919) (lf 123709622509721) (lf 16443416757)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 140202833862875) (lf 140204578693311)) (node (lf 53328528777241) (lf 1581121) (lf 131407143526567) (lf 3195211)) (node (lf 1035927981531660455) (lf 14832738445) (lf 9298240007367613317292) (lf 1867876))) (node (node (node (lf 14027202705) (lf 125356540198966) (lf 14027202705) (lf 14027202705)) (lf 3959857203) (lf 14832853147) (lf 16577650871)) (node (lf 101715094446217) (lf 12953542837) (lf 1585320401457348640) (lf 141304224555201)) (node (lf 123708011454621) (lf 1613893) (lf 843817) (lf 3318163)) (node (lf 828759099802173576) (lf 1080978823225868432) (lf 7584211053) (lf 126454038577176))) (node (node (node (lf 86321931657363) (lf 116561118134336) (lf 86321931657363) (lf 86321931657363)) (lf 169328347856916) (lf 68725987057693) (lf 17114816731)) (node (lf 120409073885339) (lf 12148121757) (lf 123709622460577) (lf 3424537)) (node (lf 8338730055520019054755) (lf 127008023060679) (lf 16846266603) (lf 3375481)) (node (lf 59926403964965) (lf 12544200348022960848916) (lf 1153054011597390000) (lf 131951865233436)))) (node (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 135804653068487) (lf 2056419)) (node (node (lf 118207768879251) (lf 131955623329876) (lf 118207768879251) (lf 118207768879251)) (lf 135801968320663) (lf 139103053652125) (lf 2089087)) (node (lf 10805829783) (lf 140200686117023) (lf 13134568224772871192612) (lf 3522871)) (node (lf 8412526040113556504708) (lf 1925339) (lf 132507057823949) (lf 1245208))) (node (node (node (lf 774704907479523460) (lf 123157382692916) (lf 774704907479523460) (lf 774704907479523460)) (lf 106114751766673) (lf 119311307448473) (lf 974935)) (node (node (lf 18790744089) (lf 138553766936676) (lf 18790744089) (lf 18790744089)) (lf 106115288604825) (lf 140202833862815) (lf 9445881521099733975230)) (node (lf 1297089473536073756) (lf 175926222913568) (lf 1108016365720846534) (lf 3244369)) (node (lf 162730942472228) (lf 1513271052884082760) (lf 140203907735787) (lf 2080894))) (node (node (node (lf 12013707411) (lf 139650191573046) (lf 12013707411) (lf 12013707411)) (lf 12148170915) (lf 14698569883) (lf 8389615723)) (node (lf 6789122479188201341064) (lf 12550840493) (lf 123710025212113) (lf 1157564759124213952)) (node (lf 123708011454609) (lf 125907840344261) (lf 827433) (lf 3490145)) (node (lf 96218878664867) (lf 14430150867) (lf 13577312605488510795824) (lf 92369446043676))) (node (node (node (lf 117108525670547) (lf 126456722931776) (lf 117108525670547) (lf 117108525670547)) (lf 99517816152213) (lf 105180088500219139439820828) (lf 2072701)) (node (lf 837756402579759250) (lf 864793395117523100) (lf 9445746397716005126304) (lf 3211553)) (node (lf 55528894341157) (lf 1646665) (lf 9224444023324234498218) (lf 3473785)) (node (lf 11611234469) (lf 121510330671253) (lf 974899) (lf 98967321215016))))) (node (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 9003002017000365523092) (lf 679987)) (node (node (lf 99516071190661) (lf 117661166649416) (lf 99516071190661) (lf 99516071190661)) (lf 1499191) (lf 139103053766869) (lf 208915598770268)) (node (lf 18143888236565) (lf 35738356244535) (lf 15772459235) (lf 3326257)) (node (lf 99517413531813) (lf 119311039013061) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 110511187370117) (lf 125355869110316) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446953) (lf 9076770979996205891734) (lf 1728691)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651826838) (lf 9298154428528259072156) (lf 14093884494345342271550)) (node (lf 14966579355) (lf 140200551866527) (lf 1099008066820260004) (lf 3408193)) (node (lf 127005875314855) (lf 14027432133) (lf 139104127590573) (lf 1490998))) (node (node (node (lf 1433759) (lf 139650057355316) (lf 1433759) (lf 1433759)) (lf 132503030800529) (lf 1008925627905540248) (lf 7986798679)) (node (node (lf 119307280507029) (lf 138554572243056) (lf 119307280507029) (lf 119307280507029)) (lf 1531963) (lf 1008928926708973726) (lf 141304359002337)) (node (lf 123705863954585) (lf 141300197744817) (lf 9076870067985174806694) (lf 3539285)) (node (lf 101716168335497) (lf 123709085556881) (lf 140203773485287) (lf 100065759117336))) (node (node (node (lf 12013756563) (lf 123157785346106) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 68725987057755) (lf 8255266875)) (node (lf 7969822190145161560200) (lf 16980074653) (lf 123710025113761) (lf 3416479)) (node (lf 12013838499) (lf 125908377247941) (lf 1925227) (lf 3211631)) (node (lf 837765199746654370) (lf 14698569875) (lf 141303419347121) (lf 105563585773596)))) (node (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 1540295950055694418) (lf 2007267)) (node (node (lf 117110136348821) (lf 131954818023496) (lf 117110136348821) (lf 117110136348821)) (lf 170432221601842) (lf 123709890928797) (lf 141304224653533)) (node (lf 14832345243) (lf 1432213954964701238) (lf 15772442787) (lf 3473717)) (node (lf 125906229469349) (lf 936859236700815496) (lf 132507057873125) (lf 3539325))) (node (node (node (lf 110512261177481) (lf 139649520484396) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849709) (lf 119311441764553) (lf 16980549813)) (node (node (lf 963870386017198226) (lf 125359358771296) (lf 963870386017198226) (lf 963870386017198226)) (lf 101717107974297) (lf 69825498701911) (lf 141304358756543)) (node (lf 8191210140627843104918) (lf 9371810785588751548590) (lf 1099008066820014244) (lf 3522881)) (node (lf 127005875364007) (lf 15906480325) (lf 8855504637150434525356) (lf 1736788))) (node (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (lf 8855301943827497320592) (lf 14967087323) (lf 17114783927)) (node (lf 119307280507017) (lf 12819325099) (lf 1843297) (lf 141304358772929)) (node (lf 123705863938201) (lf 17248559281) (lf 925799) (lf 3490135)) (node (lf 828759099802173604) (lf 132506252353681) (lf 1144046262788374702) (lf 116558433779736))) (node (node (node (lf 46731190542357) (lf 138550948364346) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 68725987057749) (lf 16980599003)) (node (lf 120407194837147) (lf 12953428125) (lf 141302345474257) (lf 3383707)) (node (lf 15235080355) (lf 954875284611965060) (lf 7181459499) (lf 3359091)) (node (lf 1053944579064422562) (lf 1531274456545771588) (lf 1085498367919390896) (lf 123155772080156)))) (node (node (node (node (lf 13221601413) (lf 98967589650476) (lf 13221601413) (lf 13221601413)) (lf 16040452267) (lf 122610110881943) (lf 2023651)) (node (node (lf 7822230220957683957892) (lf 123159530176596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642841255) (lf 139103053717709) (lf 16980549853)) (node (lf 14832345229) (lf 106115691372703) (lf 7315693637) (lf 3408183)) (node (lf 125905692565637) (lf 181426532859980) (lf 130307900350637) (lf 3441023))) (node (node (node (lf 900812294115631236) (lf 109963242962996) (lf 900812294115631236) (lf 900812294115631236)) (lf 106114751766697) (lf 119311441666201) (lf 2023543)) (node (node (lf 153933775577108) (lf 139653010145376) (lf 153933775577108) (lf 153933775577108)) (lf 106115288703145) (lf 123710025195679) (lf 140203773386943)) (node (lf 53330676293661) (lf 175926223028272) (lf 127008828350631) (lf 3260747)) (node (lf 1035927981531652258) (lf 8707854109071898083468) (lf 1957999) (lf 1884262))) (node (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 14967070931) (lf 3080310)) (node (lf 119307280490633) (lf 12953542829) (lf 1585320401457250336) (lf 141303419248833)) (node (lf 106113677861009) (lf 55531042054213) (lf 925797) (lf 3375457)) (node (lf 828759099802157192) (lf 1080987069898653840) (lf 62129856946225) (lf 131951596797976))) (node (node (node (lf 99516071190675) (lf 117660629778496) (lf 99516071190675) (lf 99516071190675)) (lf 1387137825643986964) (lf 68725718556749) (lf 17114816699)) (node (lf 102815008776339) (lf 16980025517) (lf 9445746397716005191888) (lf 3490073)) (node (lf 1351717) (lf 14362935495) (lf 16846282987) (lf 3408249)) (node (lf 26941055082509) (lf 1531274456545656852) (lf 1007735) (lf 138548935098396)))) (node (node (node (node (lf 7231862348606289805445) (lf 109962706092076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715651750) (lf 122609976533143) (lf 2056403)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 7010591510958326464662) (lf 9298167940976811344076) (lf 14093884496544902529118)) (node (lf 12819112095) (lf 105015911309487) (lf 130307497681093) (lf 3359035)) (node (lf 100616656707747) (lf 15705260236) (lf 132507057823917) (lf 1277980))) (node (node (node (lf 918820095555379332) (lf 125356405981236) (lf 918820095555379332) (lf 918820095555379332)) (lf 132504104607917) (lf 123709622395033) (lf 974903)) (node (node (lf 153933775577108) (lf 139653278580836) (lf 153933775577108) (lf 153933775577108)) (lf 864792845495992488) (lf 140202699612375) (lf 9445881521099197104318)) (node (lf 88521357631641) (lf 12953575609) (lf 1108016365720846502) (lf 3375445)) (node (lf 97318121824421) (lf 123709085556937) (lf 132507192090799) (lf 85772107743256))) (node (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 16846119067) (lf 8389615707)) (node (lf 7969714099905612644488) (lf 12550840477) (lf 141302345490653) (lf 1157564758318907584)) (node (lf 7084274890716363292816) (lf 112713432342661) (lf 6778593321) (lf 3514795)) (node (lf 129204227498147) (lf 14698586323) (lf 141303419363565) (lf 94568469331996))) (node (node (node (lf 117110136283283) (lf 131954281152576) (lf 117110136283283) (lf 117110136283283)) (lf 12416622757) (lf 105181121531399715726917660) (lf 1711436586065690716)) (node (lf 981871590655615122) (lf 1135012671697289372) (lf 9445746397715736690848) (lf 3277089)) (node (lf 99517145063587) (lf 114912455614661) (lf 1941613) (lf 3506553)) (node (lf 15906218155) (lf 9003002018649834406084) (lf 1007715) (lf 100066832859176))))) (node (node (node (node (node (lf 10872832132) (lf 117659019165736) (lf 10872832132) (lf 10872832132)) (lf 8707655931444491223180) (lf 9003002018649834291348) (lf 13651140118577370775602)) (node (node (lf 117108257235077) (lf 123158724870216) (lf 117108257235077) (lf 117108257235077)) (lf 170428463505458) (lf 121510733455517) (lf 17249050875)) (node (lf 51129505521685) (lf 69823350956091) (lf 15369789603) (lf 3375413)) (node (lf 95119098552453) (lf 114912455598217) (lf 68726792429613) (lf 3416479))) (node (node (node (lf 110512261111941) (lf 126455380754476) (lf 110512261111941) (lf 110512261111941)) (lf 1369155862660481064) (lf 9076798002144061472918) (lf 9224480056518695862450)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 9076653868811560468630) (lf 9298167940976408625308) (lf 141304358985951)) (node (lf 12819095703) (lf 140200551833775) (lf 1062975421309026468) (lf 3440961)) (node (lf 100617059360931) (lf 14832771277) (lf 130307497500845) (lf 1523770))) (node (node (node (lf 11678236816) (lf 102266795671606) (lf 11678236816) (lf 11678236816)) (lf 132504104607889) (lf 6376104027) (lf 7986667575)) (node (node (lf 88520954929289) (lf 139654083887216) (lf 88520954929289) (lf 88520954929289)) (lf 11585104751532957909034) (lf 1144037465621479582) (lf 141304359002305)) (node (lf 123708011454623) (lf 12953526449) (lf 7584145509) (lf 3359063)) (node (lf 101716705222821) (lf 132506252353737) (lf 131407411994799) (lf 102264782405656))) (node (node (node (lf 7748434236364146507923) (lf 125356808634426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 68725718605909) (lf 8255135803)) (node (lf 1269787) (lf 12953493677) (lf 123709890961617) (lf 3449251)) (node (lf 15235063971) (lf 117111747289221) (lf 7449976939) (lf 3285391)) (node (lf 1053937981860438178) (lf 981902380739747986) (lf 132507057660081) (lf 109961632350236)))) (node (node (node (node (lf 13221568645) (lf 131952670539816) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 188024407908434) (lf 2007251)) (node (node (lf 117110136283269) (lf 138551887888456) (lf 117110136283269) (lf 117110136283269)) (lf 170432221659191) (lf 139103322218701) (lf 17249050861)) (node (lf 10805813397) (lf 106115691405495) (lf 1053968771944571042) (lf 3506485)) (node (lf 125905424130181) (lf 972888033719779464) (lf 139104396091627) (lf 3359103))) (node (node (node (lf 110512261243017) (lf 100067638165556) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 119311441764505) (lf 16443547861)) (node (node (lf 963870386419859607) (lf 126458870415456) (lf 963870386419859607) (lf 963870386419859607)) (lf 106115288719529) (lf 1576312652513886294) (lf 140204578824415)) (node (lf 1318945) (lf 9371810785588751548574) (lf 1892455) (lf 3547567)) (node (lf 819750800968704162) (lf 13758931085) (lf 9298240007368015970476) (lf 1753174))) (node (node (node (lf 11879587985) (lf 117659958689846) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 14832853203) (lf 16577781975)) (node (lf 88520954912905) (lf 12819325083) (lf 53332690051105) (lf 141304224686305)) (node (lf 106113677893777) (lf 141300197695649) (lf 7584145481) (lf 3277149)) (node (lf 792726454291169416) (lf 1080987069898653896) (lf 1144045712696983726) (lf 117657945423896))) (node (node (node (lf 46732801155093) (lf 139650460008506) (lf 46732801155093) (lf 46732801155093)) (lf 1387137825643986964) (lf 53332555767837) (lf 16980598971)) (node (lf 102814874558611) (lf 16980123821) (lf 123709890896033) (lf 3375385)) (node (lf 12013887651) (lf 1026932878649892996) (lf 16040960235) (lf 3539315)) (node (lf 1417261) (lf 1531274456545771540) (lf 9445818464107209818288) (lf 125354795368476)))) (node (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 119311441649815) (lf 2023635)) (node (node (lf 87421443301523) (lf 125358553464916) (lf 87421443301523) (lf 87421443301523)) (lf 105015642742935) (lf 121510330736797) (lf 16980484317)) (node (lf 8117288054694580748428) (lf 140200686117047) (lf 7315693605) (lf 3424567)) (node (lf 125906229436549) (lf 1794253) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 86321394720901) (lf 116560312827956) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 123709622493385) (lf 1040503)) (node (node (lf 153933775577108) (lf 126459138850916) (lf 153933775577108) (lf 153933775577108)) (lf 106115288703129) (lf 140202833862871) (lf 9445881521099734106334)) (node (lf 53330676293657) (lf 175926223028256) (lf 135805726941383) (lf 3293515)) (node (lf 1384489) (lf 1712209) (lf 1648379043718709350) (lf 1966192))) (node (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 16846151899) (lf 2056315)) (node (lf 119309428007061) (lf 12953542813) (lf 1585320401323032608) (lf 1157564759124345056)) (node (lf 123705863905425) (lf 1459221259950293061) (lf 7584129065) (lf 3408225)) (node (lf 1400875) (lf 1728595) (lf 7584210993) (lf 138548666662936))) (node (node (node (lf 117108257235091) (lf 123158187999296) (lf 117108257235091) (lf 117108257235091)) (lf 1387137825643986964) (lf 68725718556701) (lf 16846250171)) (node (lf 120407194820755) (lf 16980025501) (lf 8302034753247350751392) (lf 3522841)) (node (lf 29140078370853) (lf 15436677319) (lf 16040943787) (lf 3424633)) (node (lf 59926672416805) (lf 121510330785989) (lf 974947) (lf 139648446742556)))) (node (node (node (node (lf 92918464454789) (lf 116559775957036) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 9076798002144061571270) (lf 2056371)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 9076653869361651925158) (lf 8265136760400524181660) (lf 14093884496544902529086)) (node (lf 14966595743) (lf 105015911309471) (lf 125909316706469) (lf 3211583)) (node (lf 127004935774371) (lf 6241755205) (lf 139104396091597) (lf 1376296))) (node (node (node (lf 918828892453707908) (lf 126455917625396) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833297) (lf 1008925627905638600) (lf 8523800679)) (node (node (lf 88520954929301) (lf 131956831289446) (lf 88520954929301) (lf 88520954929301)) (lf 864792845495992472) (lf 122610245099679) (lf 9445881518900173848766)) (node (lf 106113677910173) (lf 12953575601) (lf 1071983720075411622) (lf 3391829)) (node (lf 92919941079177) (lf 132505178579145) (lf 140203907735783) (lf 92369177608216))) (node (node (node (lf 10403111059) (lf 109963645616186) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 9224371956933029675162) (lf 8389615675)) (node (lf 7969822190145161576596) (lf 16980074677) (lf 123710025212065) (lf 1157563658807279808)) (node (lf 8265006124671624773776) (lf 125908377215173) (lf 925769) (lf 3539297)) (node (lf 129205167038635) (lf 14295916691) (lf 132507192107217) (lf 98966515908636))) (node (node (node (lf 86321931657349) (lf 138551351017536) (lf 86321931657349) (lf 86321931657349)) (lf 12416622741) (lf 123709890978005) (lf 208915598884972)) (node (lf 981886983952629915) (lf 1135009372759752860) (lf 9445746396616225063072) (lf 3326241)) (node (lf 125905424130211) (lf 119310502125765) (lf 68726792478821) (lf 3539321)) (node (lf 11879686309) (lf 8117540287063797563540) (lf 1007699) (lf 102265856147496))))))
set_option maxRecDepth 524288 in
private def p2482594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a2569c5bf0c92237429d86b7096e0dd2056c4b3028e0c6c27d86bb06a2114c30c864d056a0bfc09682d1015a00140f34ad18b7e19242f88aa3063612ec35f4acf86b60e72566c92b09f52b2e2dd8ac4959318f432a4ac78c721952562c58f0bd12b0e31b8654958316e4284853a957f12c41f0841e957b02740234abb825e0cda55cc17504e12ade1848334956b0f741fe4ab382fe1492558c231008d2abe2c685050a452a9e5578aa70fe52abe2aa85610a9a157c3f787db0fe21f9c28186550c6a18ec31e87eb0fc20dcc554c1a50a812a9e55387e715521952556c08708052aae0128361071d2aa631a86370c7218ec31e87f70fe21fac3f085bf06e614ec2a18503034a1fbc2ad87da954f158c2ac85510fb61fbc3f886550a0618d431b863d0fee1f842df81a50a792a9647f8aa4940b19a45024aa586b20ff2551c2470466011a550c58f15352a7e1e58046953b0e7450683fc9537167c1ce4a99809e083c0234a9781420dcc2124a9584a609c2549c6590cfd2a46491867e951f1de43c44a8d86e627f431085409517049422c84c695130f6420646a5827a011a351c6a50bea1a8a543c663058d2a162fd86010d412a0e2e182310be12a0610c820f03a529fe3c48a7d8ef21d0253dc64306160a2a53cc3d7084529de12887fc94eb18043404a738972011a538c24303a929be230840494db085c0e94a6b86be148a534c30b0591299e32982a094cb0dcc21440ef81de26c2531c5070a492986399839494bf06341414a5d867627ec39285f90dca1cfc1f84a5b8c9a0a8252cc63d13f727ec32a40eb81d604b252bc323064a011a52ac8790b3221f2529c6c514a312dc32586ba949f21e42aa887c949b0c2c4404a4b84c2259a524c083148f126431583db0801291647086548dc71b8c39c4a43895a1a82114c229008d290619082a0947f18842004a3d8cd619b41ce4a3b8c76224a51cc493029a28de1e3843d09fd28d631d865494670c6418d80469463074c0b081d4945f0c3c1504a2d833a0a8a515c1a1008d28a64a483f0944f08c40e94a2584ce09940034a2382fe0742510c5030a45287e0c98a1d8b4a149250dc6390c7620341b9880694330cec4df8278942f15f42f64a158b321492509c2390b4217ca508c18504720752507c64d06520a82506c3ad07561a62505c1a503a128262e18046940f19a434c4a058b7e1ae2501c6290d31280632486ba93ff0e3c1c8835b07a927f61b9864f084927ee482833a93f319642c3867e93ef001c03b89f587be100a4f9c19d000d27c632f868093df18bc4f6c35f0a5127ae0ce8261054527a6128827493cf0c5c32686b893b706844ed831313cb186415249e3833a098414e49e18eba1e2a4efc20d13bb047402349db86260a724ecc22f0342074a37cc6eb0df1275e117804693ab05fc00349d383aa074c0b0819a93a30f7420049cf87220e3c1d28370939b135c373c6e70eb1272e31786210a0e26cc20149c987b20fc24e3c64b084527161b98540938711bc1fa49c180fa26c24c6c98d0e7d26fe46f8724937b10ec03b80e0937723ec3ba49b9878e0e424dbc835031a22224dac3c709fd26ce03b800693630f7c03349af887a056407149ad848617aa4d5c2b7057220024d4c62d0c6622724d3c2b9031a07424d2c2430be1268e2c9895a93431e3c3aa499f86161a824cec28b016e1c4c3c886ee93371e043994999853e0a8c09380aa932f0c2c4254995891610024c9c4d30e571cac3adc75d0eb52646269898f8f0a26363c3875693170f6c212498980fa001a38dc6eb0e35261e3f3898588de04d4269498392de0a0a3c7c7910f1d2606337862692ff1de43bb497d8a0614f24bdc36b12f309744bbc25b000d25d6090805f01511bb63768747081925ce25684d292e304c419d496f8306065c003496d80fa023c003496b89521a724b4c16512cf098c003496587b6108a4b1c7950e2f1de438b4961843617324afc40d12bb1e543bc874a92b7168c1ce49598246117a4abc49109060e724aac6eb0e21254e1ed841e92a302e44a7c709129b1e1c378494b8afa19fa4a4c9210e1d251e03b83df0801251620083fd00ee250e00c8006927f14a449f8524928311dc340493f875a0db249ec157008d24ee2a9888a8edb1db430349398486050c1a8493784aa0c14145493582860554023493388e6134a498c17704e124be0bd8270925b05a40da492b828e056c023492984a20a22477c2bb0636090c023802911dd249e2ce81930a4924962ce8524924723b43c449218dd21d0a48fc25304e5247623f891b89120e7248bc137122d246648a8336922f0cdc34089158e4a244e3c3878492230f3427d490f92121dca486c3e50c4d242e39189098f221c4a0b3c1670a1d241e19b89058eee1de439349038e1a1dac3b0490184a209ca396c6eb0e5923fe24288fd892a0e7247dc7870e7d23e6240848f073923de0208043065523d6245869891e71dcc471c6ed11c523c61cd84a491df074c0ea8161036923b6373870a91d7197c33f48e9879a09142f848e78f0a23963c3877491c71c4c14548e18eea237e3c3870891bb19c4339839c91b705440a0804691b305f40c5800691af06940e948d590aa153442b48d386be0ff2468c8d1116e153445c48d18aaa152445f48cf90a6155442b48cd84460cd2465c17d000d) (ReplayFast.packedGroup 6 0x1ddc5e981750ef20d4c2968ac78f122d9a477c2b30c9a23bc563877717a61de41a9878913e21a1442e857d04be0c8429682a102fe063c58c48ef848a08c435288ee958f19341598ac7064e0ca45c9804700fe01cc0148a31000d2b1e1598bb7158e21ea477c64d0566091411880470652027415282a10386292c03f80da894f19ec1f48461177e12845dc84a711de2e8e5df879e91df044c08a86cb04860aec1a8831b062e0c6402388ef174600a4281874b01ca01541c08374894f1b2c3df824317760c4418b84a697770d4415782d7094f1f143e3863d094d2ee636584a1029e04fc0a587bf0486011c5dd83190b86166c24e88dd089a1af24ffc74108c22e345e28bb913fe1f425dcc6cb08c22efc33d83e90942052c5dc87770ef21e244f886850b0e202c43382bb04860c441a84bb98cf61b2c2308bbf03de09ac4ff880b17722b244294bc590f227fe0bd87088e8311843a0887d13fe2ed62aa887893ff161434287850f0e1dd45df88010a9a157c43d88710caa18ec31e8875176a21223a0c67b07d207bc5e28461171a27fc3ea85850d0a1c243c487790e821e143c3877502ea05ec3e8852d06a62f624ffc67b07d207bc5e28461177e12840a58bcd02ea2f244ff82b1062e1934296835307562f4c24e839b0ce611343608bd50b0a1a143c487790e822f661f68bd78bf219525eac80f176e172c1078219039927fe5e48175177e14b41a98bd3174e1954034863d13fe0aec3fe4bd38eee1dd43bc87870f121cfc3408bd18bfe0fb2296c52d0c1a149a5e4c17b02ea2efc5e4880b0d0a0aec3c287870eea2f4456488ce97a322e4468855f034a22245e7c02f03a12f36230870897970f642074bc98b0e161445c4bc78cf60fa40f78bc508c22efc5e382a1053e02640b08007031e1e7a5e3c6230c22148c00d8a4a93ff215c3fe85850d0a1e243bc874107da0f64427855f11aa2e8c425802f086a0dcc4ff4bc5876216bc1cd849c978700a40234bc18346172429e4ba3848200a406d81d51462026c0c780068e132e8c3848270977f2e8c49887098e121c2c3c387790eea1e2432a85f50d012ef6128817716961c1c3c887130c7a0a325ddc0470b8617aa253cb5b13e11286253839709412ee615d83170c9a2b945dc81a1008e02740a182a106a2097c0e182ff0226036a5dcc64d053e0a9430f80a1013a1aec22684c4976f0694281829f054a150452580a106ea2b8e0138ae2976b069457a4bb38bf617e45be4bb1974a09ca5d7c6590c6e2eb65ad86809757192c1e383c309ce107c1bb88dd0b7e1ada5d4c5030e95239623088e4971b11840378b8d11cb09cc2fd860507de239439f4b8d88c201bc385870f0ef21d743c4874307de17e45c64ba797462bcc13985f5174b1c2c5478680974717ec5ad8a7497430d4c1c94b9f8a0614142e74b9d8aee079a5cdc629031e14925ccc6090c1a068c2e0853c972f09145cac02d03a52e4e1948327008e09140a4802901b62e4614b81d2971f094c13b4b8d94ea2bca554c6090c1a2aa23b8c6590d411cc63b887309717038c072805701612e260d28b87805e074a5c2c9bb07d91d2e32485bf0a751b9e373874a9707184c3048b818b3e1a624edc2af13b52dfe212842707c2131a5bec27316f725241f74b79876600f25bbc6550eea1e1c39f807114fe2bca5bac40507fe0f6c2224b738cbe2dc6239868096df01ac5a147398e720e525b6c23b12160cda5b5c06f16852da62b785f096cf15f43424b6584a20a325b1c49908012d8615081c5054d2d7e1ed842d08012d76242845e93bb0a8c150821713b92d6e3c288e591ca19525acc9070ca92d5e14e82a1037e182414149cd8c660a0c3128402880f27343bb43ff87fe183c2034b5580fe01cc0034b53805e0e3a5a8c46d07dd2d3e1b98abf0a7614241ce4b4d8bfe0fba5a5c25104e12d26384873f168f09d453fc60507dd278653f83ee851706744cc423b8c8e0a2a115c23b0456011a37ac9e10de91bce3bc86f28dd701a405e46e58dd61bda137c25302f21b941374b45874a17ca5a1c2730dcb1c243728b418de202f259fc12b09952cf630e860b1679035e30e860b07fa035c2024b3d89fe0e941fe4b3b8cd21eea080c12502012ce610481e8966f069414f4b358772135a599c0a505452cc631e885a965f04c419b494d929a1cfa596c0a108492cae09b80b6961f017c58749c986aa2722594c0a105412c9e181829e964b04cc05e4b238c72230a590c0a105660a8258fc17504e92c7603783f095e72bcc32a4b1b848617ca063c0c703952c6604c8006954b28f4335861d0c162a9258bc35d00220ed258ac19d053d2c4e1b2852a8e6b1d3c370c3950dc21cd2374c6e90dea02f2588c21102d207b2587c12102012c3658480b8961702dc584c77d160f1d7437a4b058c52186c28288f90d312c0e1b185289603094c4984ab38a062aca57fcad7031e2bf60e885250a520eb4007836c95f7063c4ea493d828a24f257cc0a10546037c071800b14952bde05082a295eb140c32789c495e723841394af1922a0cd2577c4bb15452bb655388e104e12b6e2428ada95d701bc13c4ae98f221d1a573c05908a603f2572c15504820aec1a84ae3831e0742570c11f15bf013c0234add832a06040034adb87ba10124f6c50313d92b661b2839c95af18bc0c78ad586d6)) (q (ReplayFast.packedGroup 6 0x2f1c023812705452d3e21a864f06e61d1c24e8b23889e113420f4aef977e161434287850f0e1dd456487bf0f9e1f142aa81a515ea1f4253bcb93135f18dc591496b895a1032089cb8d0f36044c3d445c7887a193c1b98abf0e8e0e445a7839d09b60f242e38bab084d1d1e1d583a707151c2632783730a0614ec21383b38b6a25aa089c4610b0a1a143c187910e8e0fa41d981130c762f2a089c159087a07bc33d826b0ac2201c01782bb01ca038c02b81130e12025400c801707260e9c2d785550a5a228a089c02f087a056415d811301c90ece21e815908c21614342878d0e5e1c441d9802f057603940348901057600bc4d780a10f491d0e18a8313008d0ece21e815908c21614342878d0e5e1c441d984a70ca60ac405080e301be00940348a4b123e09e41508177061e1ffa1d9c4610b0a1a143c180ad8f221c4c53b401388c2004c05683b3094e18f45de8b93101d129e3fe856110ad0ece25383b300262e343a14ae782f605dc4054ad38d9a140c56883c315a529de31e8b6493ff09e4139817714ed23964ab87da8e8727fc47285bf0e8624ee49d85630aa220323a1c5bb02b21b343a149ff8d9a1efc2b185530f961f4c1e38ad08e870f1c21e874309fa17cc22689f387620e7249dc93b1005239636688e5079a136c51986bc91cb1b342f88247154628cc25d86bc8e870564366843d15de13f21d9c013094e20043a1856110fa1b242ad85630aa621e4438887b078e19242df88e50d6e0ec42c68115889a0e72056c013094e02b41d98801022a275e36487c98ac221f208ac013094e02b41d9880108c21f24190885d0cbe0452472c5530bd216fc43d47c9894e004c05683b30e86200432684610d761ae425b88750c762e2c2df855310f51d0e009880108c2195c33a811510b90ece0f783e90cf609ac1d981ef0cf609ac3a143b3862e0ac4366815906a2193435d86b909b6136425d820f13fe012c07280e30226015c17f870915ce025412f82d10006079a056c64d0026129c5c684610f921efc3668317015a1aec32b86750f8e04565d28b00815b1b340f784610cf609ac25b87cf0c762e4c3ea87430d7216fc2a987d28027129c5c681ef0cf609ac056864d022a004c3e48317055e0ecc3a186ba8767137c25d8351049b09044eb40138566004c0ac831715ca0d44121822f049a136c26c89fe849b193435e86bb0c3e15d414f81a50b95004e159864d002618ec31c887510f610cc25b80a1034a108c31282a280270acc0f7824d0026137c0ab8bb6802727cc159864d08c2239427384d9176e09143de83b311ba1aec35b85bb073a120c01f80110026036c14b81ca976f19345b386bd0d76170c30f8047013a0a824f9c2b30c9a00a40118a4b16ce0a8414f809913e52d9e1938329008d239632680e501c601a4050809d10ea0f641f7873d0f221d1c20684a909fa0f341e1804711ba0c9c35d424d856619340f7887d0aaa15342af887910f621c428181a5176e00bc21e8bc10a7a074c49e86b5049a1c361e484fc822b1b2436687c9022a21f2277c0a101c50456159864d0aaa153443c887b0a0606945db86ab0a7902b62538461015a045436688e4822b02b42538b8d08c20fa408a8b6708c2239426d84e709de07bc33d826b177207bc230867b04d61d0431d870d17172e4c43e470d85761c34500c04100522e2a386c2bb074e1c341e98a33045e00bc50080e48e83229c3a0884e9403044c5004bb989ce13bc15d8bb900522b94072831102260bfa5dcc2bb074e13bc38683d3045e00bc4d78bab813e011a08ac0ad171a118408a8b678faa1d043e24115815a129c0f7846111ca056408a8241045e27fc21e84d903de11841f4867b04d628cc35e8a010922120c5b385cb0aea1aec31a8b93111a154445f4ba1881e2ba43b94b938b0a17f25b3c6bd150717141ce4a018d7a0bfc38486751402172a4ffc4fd11e312ec02348e590fa21243a0c5850c7a17f65ad8684822b19ec1358114815b129c5c681ef0cf609ac36485fd04861d04056811582b20aec1a8831105fe045438687bd80520152056c74104861b2423083e90cf623c405683110f8e197c2f985f10afa0ec42dd8683073a1e34241872f0f7a1c4403888e4815b090c36481ef04d602b4021815b0d7a13f42df85bb0be60ec446e839d0b621aec24184530c32192c17f844305a200b40f3892d02fe073a478c6c9089a17cc2f883b111df16ec1ce476182f61f42056c6c9015a12ec35fca83008d02b636480ad0d7b1afc30986bc815b170c2dd8047015a1d0e33a88dd09220bfa056c6c904861aec32585f307620e7424180ac8e83090c36483cd078e13bc1e184db0e1a1f2c46e8a330d7a16fc2a887d28e1b0aec51983508bfb129c3648b8d08c20fa433d87c9109209442fe87e500e209cc387875d0e861c341e184db094a113c1f78bab07b221d2386c6c907de0f645418875127a10cc3a04709873223c22fecb8d0f92129c230849109060e74384870b0e1a1de43b587890ec217f23a0c4b709f917f63a0887902f6161c2ac868310e217f41e3802f087a2e8428d47418b761b242c685050bd20f1c4388ad30aa221ea384c49109060e742dd88dd04a21b245a5892f02ea21e42c685050bd2149426d86090d6d129e5c6846107d219ec2508bbf0e8227fc25387c9100223bc4248ac90e12) (ReplayFast.packedGroup 6 0x18ec5444a55878e13ea05ecb3b0c5a1a6417582f505ee156c6468a550ab604c4623833b0e4e1bcc05e4825905216644124c47843e08846238824991b1fcc2cc87ee99170bc417c88331913320c40a4c8785ee1e72642c63d105d0fc63d383f10f35320612982c898e304d419b4c6d873e11f21f8cc6d18e201b41f88c810c6e19543bf872d18eb1d3c63a8c83860e306a640c2f70fda1b143fb43f187e231fc0368c7498ff18dc63ec65518f71dfc63cc6e518ef04dc05d4c7585d60bdc3f24c738d8e1eea638cc6507e131be63788c70d9e22d2637c6c50d8622c23a7c2f505ee1f72370c5a511710fc62b087bb0d861eda1cfc3ef073e0fc223ec6e10e9e11f2615c64f185531b662f8c6d00de1e8a636cc69108a1b0c635c561108131a64a8891e98cf319c44086c310f9319e36386d1118d319631b8b0d961a1952631c6e50171318662d87a298bf1e8c31b8c5d8caa1dfc3728c5b80de02e262cc5a50f41315e18386a098ab0bc43ed4c538a0e001a628c35b0a45313e218841e989b039c254845e989726fc1384c49860e2cba5b2c17716c9311e41485990be61a6430d866b0cda148c622c3a50739310e4a48c30988305dc50c4c3f8cc60c1c5214c3d853e0a8c0938c3b80ae02aa61cc13702621fb261bcae90ddd30d647d83f49867015c0034c3180da11bc1f74c2f8cc6290a616c53b0a8208642e64c2b86e6140c57a853b043217340d7856f02c21492614c20f0b95290e3208a42984f048c095845e984b2a6c41445a98cd619b44ad45978b52165c1ce4c2380de09ca610c42307c20e7260fc3730a763076310841e9837088419a4a79895229e20ecc1d90b6d306638c874d081d305e020824a982b19242e2853a982722b42ad8808982318d44b28b84981f182c30e8400981b073c06981cc98170f3436485f2838b03740e280de947f183451f4237846e08a2604c251125209cc38ac8df0e29301e33c845e97b71084211864f06ed2d7631785050c4d298601583cb00a9234e31788d28f030ec41d684048edf2f6c4d740f58c5e14aa04bc26707be025c07a80668ed7182c30e84028ed3184431284048ebb1f6c0bc87ee8a7f14fc30a85428ea7191c54447218cda2d72382c7210e091bfe39086fe872b1d4c1ca472f8f022982380c72f0e011d363ae874c8e6f1dac3b446078ede181a1cac73707291de6159877895a31b345684b3d89122cf2546c64f151924e615d893896bb0f745ae4aab88762aaa565c6c3159529ee12a8a7a93b30abc4ec49a7805e269a493c631124d27b631789ec95b718ac56d492d842224b25cec2151739301618b86cb06a1300e434855110bd30065a6868097ff008c5254bfd8d9a12dc27c4bd997b22fee23b8bc697b32f643ce4bf98c9e0dcc29d4b5386e62d4a5e2c47717892fde037891e97eb1c4c3d2499b895e0e544cd875097e7156c2b088b897e312a43604be988da2fa2471c25111c51e46383871d8f221c720e0c2a703820b0a4efc04f13bd2fbe283817297db186c29e4beb8cb218dc5f4cb5b0cf91db605282a08ecb23741ce84b30d751cce3c8876c847f08fc116804683bb07740b9432f8b4e16541ce432d865e011419645b7872a16dc39987810ec91e1621e83c709ed1d9e57a88708e071e3c3b946fd8e061d9c37e401380261e143d04be7874e2eaa09fc13f008d1e165ec87850f512f9632980a705411e1e30f86ba8e7f114422686ba8e231dfc3ba872f0f0e1c4439f8a7f94fe09ca5f1c92304f11e1623082d50f0a2f1c3f14be18c3e0a7a5efc9e10d012f760508420951f00bc072470b951e1c2a5edc1ab000d2f6617687a88def1cbc03786f7016d2d260378b4896f705e445c4b4996921e1c3ba86550bf617e45bd827497ab16742964bcd82d6189a5e4c06f174d2f1e0388ba68dc70e5437186fe978b01c45d8478593e21e143c687870e5e1dd43888aa7084f01c448f44218842185c2134bc18cb21a025dec64f06e6109a5ddc9f10f4d2cc631b8b3096cb05e441247138c7a19543b987910e262d925c6c3b109392a3e54789f0970b18ec31e884e969f219443784ad10c5255e4ab87e295f316fc2f84a7382061292487c373083d216e48786548a4f0f645c286548943026c21141138312140c293401380262e3408987a908c22ebc25047d987b20fba3bbc461175d128625084610fb222443bb885b0ac60ac4409824315f2235c5394af98052008c52587430ef21944539c55111851de6150829f013a28aa3bbc63d04a219543bb877f17a61de4397835306aa1e2438888bd0d0a09c42be81750a59171e3768706894319ec1f484a117761952250c6350c6e18ec31e89af0fb222ac42d84a1086a2d3c1b980a10b8e0ac457c8427005606b45394bbb88c21ddc3bf87790e5e1e243888a750d0219643ec893110260aec0178243157207525dcc09901b525ae1ec896a976f068414f4ba58cb22e925d5c5f10be62e2e1d8856f073912860a58159094129de00b80948227004c2308113175e231a089c01308c2044c53b4aef8a9a157c4454a77972618dc2af889092d3292c1514741860616d434f411388c2044c31d8b92822711845c68013022619ec1f48a77177e2bbc3a08b4f100d1d062308b8d0cf60fa4089801314ee2bbc0178b4f10ea1d0415d81a50ca227642aa81d303a2228c120818f12d2))) (q (q (ReplayFast.packedGroup 6 0x248438c4d0d823e132a685c13107de253405b4d09810e26ca683c36b002e14b2682c25b05560a2a681c3ab0a5925ee141897b13993406281854099ff18942004cfd9676319267dc43b080533e6423865f10b133de16882d701f92dae09b8b6a8e531cdc39449e180da11dc4f08cbc99eb06342944cf3877e0ed2678c21102d2079a558c245156128be12f8a2e99df046c0544ce3878e0e4a670c01906dd337e24483c309fd05ae0b581ae99bb11fc25984f899b71dac1d58c0e99af01ac1394cd58c021a7a669c2b10e860a7c15081ad1579333612b82ad0545332e32980a11315078e0f18172996b1d0c1a84cad8c5e0d7c6498528992b12dc4a94c938c1a18842014c9185d21f8a5e4c641095a1a72568c58302f2248e33f892304e11bb632086ec959f08640d74a55814a0f8c4fe4971844a25c22b5c56b0e6528ee3668c94922f11b448b413b82761e9a41dc59b0e6b16341ce46fb87ca0974313413b817a04ec3d6879b0cbe15842a985630ab61edc51d87b30df620ec31b863b0e6a334452a86cb078e327456888a48df7156c2a985610ac61edc37d8a3b8cbe230c672883d106a20fc2818a3a907719543b9877f0eea1e3c4aa891317ee19fc41a883f107615f41e386d50bd213ec56885b509521a744224a5595a624ea51dc6370c76211466a8838918711b45e446fb8f661bec65686548df718dc37d8735959e22d237dc63b19a633446748ccb0b3a33742df85e9078e324c44243eb8c1e148a09dc0bd0cbe15842a985630ab604ec3e688971106226444d8503124e207c1f582e90fd21cd444a86d5078e295437d8ad10952227c32a8baf0ee61dd423c84690f1e244c34e867f0b0216da39ac473175e1a0444f87890e9625fc1b98a3b0ca90fae40f850310e63244677889482771e6c05e865f0ac2154c2b1855b19ae04ec17483eb154e1fb43f987ef0fce1fc43b987750daa0f1c3c7891314aa2b4433f84a9159e1fdc2be869d0b6a17a21f5c06d08ee32f43c48a7d12fe2f5c1f7413b817a156c2b185530ac2335c32f867b0f6e32d466688c305fa04ec66d86550eea244c671867e8277040c3db8cd70cbe19ec36d8acf0caa1dfc3ba83eb0dca244c33f868107461cd409d4acf8c6a18dc31d89af112222ac28183c708620dcc29d8abf071616e456748c385e6249c28188c30fe2336623b8bae999b197c2b085530ac6156c6668cd9199619543ba891319be19fa665c63b19d233446658cdd927632744524ccb8b7e33742cd858d1926332c4424cd98326249c5ea85030a0a24ec457835b199733c452a4cb58ab6158c2a985610f6e335c32f887919b232d432a8775122632f433f87ef0afa0bcc6658ce099af197c2368ce5175e1a042fc863b0f1229f44bf8c31154e0ba4679887910e221ec43e8cd7110133ce236865f0d0231e663c878c9923207c4398cf31922227a679c6c919ba29542cd858d19e312cc1ce4cef8442324409b889f13f61d2c31d8373112533b6381865499d711b45d74cdb8c6e18ec66d4ce98c7a2e1442a8ccf109523ce32a8255061623ca09dc4670275339e18186bc99cb11b45d64ce38afa197c2b187730f1e337c6708871110221dc1e38a550c6e0ecc2f44ce18f4232443dd4cdf8afa154c2b1855b19961ec43da8cdd8c92140c2df853d0bd217ac1e6820b0491336e45a889111560f1c21884fe996b18f431d8637116e304c45e88a3196a214a66cc879194e0fac5614ccd999a1b2434d8ca710ee334c1f58a3499af333c43a4cd586e61d2a669c6c919a3228444388af199f0dcc5d44ccd8cf61b7c36c887d1172223445f83eb0caa18ec31e8cbb114e215c0d684b708620dcc27b8421079232ba665c889116e304c664c3c7198f16fc2f44cc58a06249a661c6c91925330638186a0997f11cc3f446fb8c6e18ec31e8639113e224c4268cb5113104ee39786fb027602ea65ec65f128132ee44688a715ea22fa65cc5bb0ce21ada65bc7a105e61e7265ac5bf192532ce23687b0993b12dc64e4cb18ca2142c0d5853c995f029c0234cad8efe25544cdcbf70f45206e18387708ec70c2c34f458b8daa1ec21cac58b072a1d8a39ac58105e6206a1f5c77512261dfc37287730f1e2ba432f867f0d0211dc23683a308ce1cd405c83eb0f621edc36487bb0c6e0c1c350840f13351cd632f85810ace1cd465488290d9232ae41682f30fed20a63f982f3105132a63f682f31045329e45c88ad0d9222f239ac637060e1a7a23dc73508f5296e18b8a5a994b0a343d24ca38dca02ea650c5030a4902f605e879e993f0c5c5284905920a0cd264ec43109f1326e11187f899330f843134a658c9e299264bc0a315452c2e585865497430f6431d8ba10ca9325625b84fa992712dc4888b670d7932466418c8b920a2b0a1f8c631117502f63dc87ad0f360fc405e8c8b0c36182c335866d073a1a242ad856310ce314442f4c8b8ac221ac6328c758ab6219a632c6290b321a6205ecc650179280e4ad8a0298cb18dc32a877f0e5a3194037806d18ea322c3ef4c8f878613ea501ca9b117102f62b08b3b017a01bc036855b192220f46478a02992318b434c82f7191902f62b080bd0ab6158c2a98c910c1a18a441e88b9117a222445b825315e61d2c31d8373114532462ad80bd16761a64647895117ed323e420859910791b862d086e0988f) (ReplayFast.packedGroup 6 0xd3e1a7813a9c730dac3b44e378be20ea42f54e358b1a1492719c267000d12861f184a09c6337c414f817304260cc2717c6490a7e14ec30d850b13ce34e40d74e2d85620a82715c4b7086613e2714c4970801077e0ef85910b7215ea603c46f00e20f645be40f381e6301a1f5c62107d5324e3178c930a45389e535835f0876324a712cb3b1ba318ac24286989a170aec01480da9a0b01b46854c338c1a30ca57fc6291a092a5e31c8afe8a4f18ec29349958ca62a5a3c3c64d0f0d257e1ed899483c714340f145b388da19643408dc10f0516ae2d583990b650ece32783b28c8319044af48f18d9223c2689c6411a2537160c78dd0938b0abc4e24c338c4230ca693c6331b8934160018d2699d30014682497b8c5e25ea57fcce916612b8e5718afe952f10d454b4e03855e380a3c3c3290f0d335e1298cd69bf717846fd49958c5626526e1c6cb1b8537963268de49aaf192c6ab4e238c5228520f1c26503c538862818c50984b166c62845978b2e30923b7c76f16612cce3298b329be7194c6f948258b32358a370c6e1104930562848c14812f01dc04b4e1f8cee362a70ec6130c2a084c10d857a9c3710f4671460784761c6c3034d0b88ee342a70cc44d0995385e3048615127d38560428e1383160a0a058cd6f0161384602480349c1f01340184e0d86be100a2a7c54f1111382e1d283d299ef0b440908cf69c13185430485249ba30d8c6ee8dd10a5938160d286511a01375e1208db6938b19440d28373138a1504120822f1c0927160d289c50c4618540d28dd69b7f36fc3b94e0798621fd2702c6231c01380e4ec81a1045e380c00681cc9c07010c01989d89c031d0c5f280469bff367c01981d09bfb097c0d0831d053d30ce1fe8401003230ca00fc241003e07526fdc2030ade16ba6fcc003001634c400c81d50a52082c28181b49bef142c0cf853c851700141454df586de10126f9c3e3014a10a2689c4ad1a2537c61518127053d37be32c869c9bdb098c0554deb8772135a6f4c48308bd379e1ef88d90c4a0a0a24bc497090e0e724c7c40308020eac1b7407984ba01e414144d7826611cc26b898f0d0937960d08327053d378e0e6800d03a50a2e130828a830f061c0ea4b1584c22c526f0c6210809377e1ef80570809377601383630719376e0d282a29b4b36945ef4dd98b0a2a4a6dac05f1b69375e14f81d3005a1d0a697c1a50a7a0a7c15181271a5d0ece1b98bf90766107a6eac0271ba7063c0ea4dd187520f521f7c13508de0fba2edc5b50bb5373e23782f70fc137361d683709b9721d411188209b9321ec11188269b4b18146d282769b8f0dcc1c74dc593121002268c3b709a1370e18c85c30d710fbe1f784d29b8319046dfc4ad15d22a2237ac2630e8636ec02340b58dea02d26dec56f0b9d36ee05182a08f83088c3e04db9805e07526dbc02d03a936d609080aa932b10ac4ca4db3896636c633986ba9a3b34740034daf84c206ac1514dad806a038a6d5c0df0016038a6d4c46d0d01369e00783709b4b1c3c47689210f1230026d1c4770fb1368613080069b3f073402581d09b3b01c403587cc9b3719646ccc4731321365e32c8b709667098c599438387060dd26cacc6513cb11845be498d931a134214ec9e50539364e2ff869c9b2318dc56183091981363e0d786510361150e32783730a85363632a877511f62d442ff8ce49b1719e41ce4d898426085c0b94d878ce6192c64c405987ca016422f49b5886e26d22bfc65b0afe19fa152c2bb048208bc3a18047013a0a926c2c0991379360e0508653085e262a6bdc47300d62e9a69cc6491af5171e1ec85c688d311a469c4d8182f6161c1388d7f8c0219fa669c65119a535f64738a929af7172418c86b89af311bc5bb4a0b8566282a6bbc7250e4e237c4bf82730bf6195264ac373192935d604380069ae70acc04e80e29ae30acc46b4d6f81ca046c07048f58c5623d26b6c023000d35ae0d2865105660a7a502c6c30c9228126b4c4b31535359e01783909acb168417d4d638a06053e3148522827f053c09f4d618b7214245fc4d5f84860ad40e64d5d8b72142429e4d5b8bfe10326acc50315ea2b3c5fc4a9f95f2355454f4ccb86e6332a6abc4b70d921ada535c62f14d535562df86490d6e04ac35c48f18bde1af41e688f09aa708e42f54d518cb6160433f4d4f826e0cea6a6c8190b0e219a6a5c06f1a9325446114d4795d2104269ac2731a6a1a026a2c1750a51350e25b841f084218741f180a9024e1aea6a0c4bd073934fe35089a109a534f604183fe9a772ba45e54d398cba1a0269bc129016134d6034846108011e1e08d811f0f0d28a62818ca10a4605d41a98a2904f134ce1ef8006932326443404d318016005c0e84d2f8d56086c19843ef87de1d5a696c06f176534ae1ed88d28dcf1b9c2054b2d8c42185459647878f0e0a82694c2610ca206ac1534d278a0e14a429285a306d93496212841f0252348e02b80a89a430eac1b844d58e561352688c085000d2dfe210842516fe18940958be492bf0a7c181895f0d451ca6688852286730ce439485da931b26341f64d1f87b60ff268ec0870806003c0704d1b890a100268cc3611559345e2f985e9041e173a68ac06b1649344e20685ff1485344600d836c87df23ec1f74d0f895a13423a4c3d907de102c47d87488e33)) (q (ReplayFast.packedGroup 6 0x212a64ac63b1dbd304e2b1888c837318ec31c85f50bf618d460986c9078e325425b843109ea13f4230812f0d021e34396895503720cea64ac6350c7218ec60986c904d63c0476e4c13914e226c64a88be936b158431e863b0c720b2c76c80b304d618d477f8c13136a3bdc31c80b304d618d43348e4b0c763a824daceff0c7618e431a89b5113a23044548c95886e32524dac6390c6a19a44da8e4b896e1adc725895f8c56257a4dac63b0c72224c5c288a5114e10dc2458a05078e26d41938af915c213d2609ceff182634ac25b8f03113a216446088c507b610ac28185bf138e1af414b853c9e0712dc33486290d6e257c725c8990b7e226a4afc4b707b610ac245895f138e3aac27c8057021e0242695c375114a2ea44534c139dfe3c042188c131c9634ac4624c1398262262695c431091634aa780c893114e10dc7254eff8d8a1b244624e4b8c5e0d7c1e383930716392c1bc83db096e3aec20189c70016015c0484e4b93da2be40068e4a85973b6431c863b05963346404855b115a158c2b08cd111612dae2b088b085970b2c5b5887310023b54375863910f617e42fd8c230e1e248458e8353104a1f225b5c79f05963b642fd8eff16d6393277fc63b0c7217ec2b08b6b1132304c720c5631105304e4498ccf11351bde37b874485971e7c72082cb0dd7156c43c42cb9c820b2c60986eb1df3158c3d546eb8c721ed476c863b0dd618343d783730e971d2c5f946eb826e18ec7788eff08c21ebc1ed842d0dd61002778c55b11753b6e1b083fe9c830b2c3d88ed91db61ea2707c3db0c5e0d7c2168373071e0e2c7208e0e9db718e409b8ef11db604dc778863b0a063b7c77c84611dee3bfe2fa85fb0d021e3439689551a9e06e60dc82709df30f6c09b862f0c7a18d42b1888f1af63be43138d870ce23bec0348efd95b2101277dc5fb16853be6317884b0fce0984131800706d6022c2024ef78ac6223a778c62f0c7618e41af8ef1118222941ed842d1deb3a9c779c40308c201a45d34ef18a22140c4f68a6b02ea3bb4625822504421b82777c36101160ffa5d8c40308c201a45d84eed8bea17ec28189ed14d605d42be892285970b2c3cf4edb8ac6222a165c2cb1db624ea165ced91db60b2c775c5630ab62222774c56310e10b2e281863b0c5619a413586351dbe0f6c3138ee70d86166450285bf18ca149416585eb093207fc17d4ee78ac615844464edf8ac6221276dced90c6a3b6c31c863b1436203440383db085a107c25e8edf1016155460a880f073a1b0c2df8ee18b3e0efc2f44edb9db618e4770887b115e3b8c772c55b116d3b8e09b842d07b618ac2fd835f080601a45a14ee18c7a3b6476d842d07b618d41b989fd12a612f476f855b17e6214c50285bf052e14fa76fc37307b63a9c24a8c1507393b6e31c863b114a3b6c76ec55b11453b6e1af88250ac2229a1acc35907393b6631b87ba9933358431488250a0630941b1839d14963262504cb670d761ae42618a089daf2044447855d11753b5643f8ed110e53b4e31b88c9113e3b46037846d17653b3e2fd8e789d4b17e42fd88951d4a225474188ac9a6b3b0444146eb9a6a1bc43754ecd8a0606242944ecb80ca117a764c161035d3b1e1118d4e9d8b087c1db85f29d8716fc29e4ec18bf62daa74cc5fb1d313afe338839c89ab17c41db84d49a6b17d42fd88df122634d226ac13709aa0cda5b2cae716ca1fe275ec61b0c6e17ec0c485250afa169c2b98e3f073a1e342288955184609cc44f8069181d24960c4850312492dc62fa8b709d77123475cc3db1d4d3ade1ee839c9d6b140c2ce8a6a9b8f009c1ae8dc687831ff442b855710a50086010835d07820e4a756cead18453ace57d81cc965701bc5954eb186e62aa2757c35d07153ab64a48e829d570ff400c84009d5309341a280a7053933861fe8401141a33826ffc50315f62b8c6ff445788ae189a4a7c94f16492e965d2827083bf142433b81de9d4f10b446940f389060f840794ea59292308a751c5fb12a209d2750c8850aba228a74fc8b70aba222a74ec8b90aba223274dc3631ac53a660988b6e9d2f0d8c0034e9588023a4e00c8a4a8dc31b84415859d1189312e2fd8c4b06753a462fa85fb15a13a3e1af83fe9d1b228c2d28820929f253c13a4e8b913a125c3fa4e89860e0cda743c25f05453a163ba88fb0efe25542fc85fb00de2c7413a8d4586a63512741c35516392c86329825f164117662ec83349d0304bc05d4e7f8b0a19fa73ec183032e34ca73dc169035d39ae2308e6a9cf304cc5b74e77831a388a73ac257055a0a0a739c099054539c60bb82789653194c5944e6f8c2a05ca736c30518e139ae09784fa9cd308846a74e6788e62eba6a1c64b1a8539964bf86549cc7088455b4e6192aa2a524bdc08912f5357e0c68d5e956f2adc48a8a928a9f153c45b4e5f9be237f40234e5d907a396e2ad87fa9cb326fc4804e578ee639564848286851f22dc0bc883e850f0a3c2fd82869ca7004c43940c98ca206ac0028d29053e03240554e518ca206ac69480c3053d393e40280130ff53936402855b112d392e02580309c9313ec3d84e4791c209e25bdc80f16f62102722c841044a1fea589c1810b4e2c4a721c659148539061b0808b080538fe2fa867e9c7b18a434c85a505f53156404881108de315271dc94f04f1) (q (ReplayFast.packedGroup 6 0x18ec3ae860b0c3a19a43388673113a22a41ce8ad9085612241fe475d8d9a18f431d875d0ecb216464f88a88ebb1b3431e875d12be294418b884c8ebb1b3431d863511262e1471788f5062e164c3b246f78c6e232413a828f8ac6224213acb3b135e140c31d88ab166218d42188c9915ea0dcc52a8c2d0ede164c74d416b89160f6c21586271d2a347a03dc5f90bf601ec037816b04ea0a3c3f682cb88ee2df2147c06f1af62d444dd8aa684eb18f431c81b90eba1bdc13a88af10a2253c45942758c7201ec0b586f704ea0b2c775427580de09ac2fc85fb051e09d43f842cb8dee0b2c3ae4275988609d237bc75d00f601bc31e863b0c7206e431a86f7115e228442888b3062e1b1c334862913ce1aec2e284bd073a168c503846117651bde0dc807b0eba1bdc03786390c6e23043638c950ac222fa37bc16b00f617e42818b6b154e04cc37b8c3096d717e43ba8e8511f618a4703475d82d601ec03786370bf217ec45a87f708de2df20b5c07b02d61d7446188958ac6221a3aec1b900f605ac3ae863b0c72225445788a1136a2daa44ac07b1da205aa3aec67b07d218dc76988b482d705ac77882f1037105ae0b5807b07d218f431d8639037202cc44a860b0cd219d4338867310b22304454839d0eba3bda44ac1b9112a18e417888c0912b05ac31e81b905e221645bd8d4082d706e431b82f1119101ee31e863b0c7206e40598ed902d6182c33486750ce219cc03d889511262264426889d073a35ec3f485631c9a220c3aecaf51c4206b45c6813f027501ee76c816b0cd218e42fd807b194e3a8c750875d1af61ec23aec75d15d93a8676c816b0cd201ec7504ca7994e2302751ced902d601ec3348ea31d4322cc76787f480f718e403d8ee500f63b6477582cb8596333a03dced902d619cc338861b0c7201ec2b0893b14d63a8445f407b9db205ac33886730cea19a430e860b0c3601ec751ceed0ce219cc56c860b0c363a8a537c77512261dfc4aa861d0c16247c4f8806914dd3a8e77385231d43166c1ce407b95b2040c436839d1d161014034808b00f6001c589882b12a22c020b5ced90c7a18e40dc816b113221345bd8e9f8ac2226a725c3730a060f841f18007073a0d8c71083a90a5200341c64ca7915e35ec3f8416b82d618e47728ed90c7a15843d281b916f61eda165c1b9136a2fca137c63b170a2dec453416b84de3b6431e863b0c7206e431a856102d6215445288bf12760c5c36586bb097a0f6c75382cb141105ae317863b0c7206e431a8eed1a560f6c0b58ee684df3b64653826f0f712dee36585bf13cd09be31e8639037209bc4578851129f22b418b8a050aae22c2137c1b905e218f431c826b0bf61584137828f1c961fc2137c1b90d8e3a7c0358133129e16fc50289e70622214c1378846929f01ac13585fb16f6253a74fc7f30fc20c5c5024e4b80d6253a667c63b1db9329e76c863b0c7206e431a862f194e333c46088a907b605ac6a0c5611189333e31e863b0c7206e431a8d41199e392a6a0c6c71c5e22bc4508851062e279c35d85c51a81392e317863b0c72158469583db1c963b3c3f84e4b837218d40b58ecf0fe538be31784951b2b168c5034d698b8a279a667c6c70c7a18ec31c86370ac2332442a88bf13ce166463285bb1c4a23f2664c35f0a06209453588a713460f6c2428ea699872b6c1ce4ca78c7618e405982f1118222a47078ef6989f141c313416b9b861b2c28185bf0c4e14f44f3816a94830d942d3852c936b1b2c1b985bf1c5d0b2e12383cb175506e62fc85fb1db20b2c31c863b0372203440384b7136a20145208c230e1e23b44908789163a38fc1a985150afa202c51083eb0c16286c401855f101e304e2df8d56943718ec40386351436313a520c1b9136a201403782cb1db218ec403863d0ffa02cc40886690d8a29441908bb308c202f24dac2cb1db218ec0dc8807096e18f43fe8639101a10ac520880f0d9226d2520c1b905963b6431d8807096e10ac31a895314361f262af880280430e740238021000d06e61658ed903721f2477449d784be29023e4cc1310e61f2443f80130c7621d425b863d109218e443d863506e610c420f861d13ae13d435d83c916cd1f2631d8875096e18e443d86350cd21b1435b85bf0f91304e31d8875096e18e443d86350856254c1b98ee8936b16fc6ab86bd0ce219cc5b3839d078a122427a495f8d8a257a0dcc63d0c7618e41658ed90c6e17e42fd8635037201bc2b089b5174e156c61184610e1e23b42b189210f122c7471f83530afa3bec0978ca718263b9c49d884b0b7e330a653cca7193a32ee4528cc9114d329e26686c9194e229c45f83eb096e243e218890e936b0b2c0dc85610c7618e476c86351dfe26d460984b719763b5c74e86690d6e16fc74f4cbb9dfe01bc31b8ee71dee32562fc85fb13ca33f2609cd2b1d4126d676c82cb0372158477f806f0c7a18ec31c89b518260b2c2188ed9096e06e403785f90bf632541e389e509e9325613581b90ac201bc5bd8ea298273bfc60988c1199e2312609c431096e17e42fd866914a236541bd88bf10ae32ec14b8bbc936b3bfc31d86390c6a22a445288a70cd216fc1e38ac50d6e35a466341b985963b640598561136a06e46098c951dd6390425b86c90c7a18d41ed842b12a6271c1bb85bf0a061af429e8563052e) (ReplayFast.packedGroup 6 0x18ec76c807b0c6a2e1445081a51af61fac2fb88a30aaa229c4a785bf00d2357429f853d06ea18343108497142710041bf84048bef18d477683751a01155e2df8d5d1475135626a87a88a37140c56b8ad089ab18f431d86391db218dc2ab84d51182215445788a50d86146c44585f719fa240e2ac88b68bef18e424c8e990fe1146e361866900f617dc2fd8635085a3b8c45b8a09048a00b41e58a13072617cc41383530afa05ec13889030a35135603d8ed90c7a18d42df8b3d10a2216433486c3140a1adc6aa830309522ac426a4b3d80f63b6447e85bf0c6a06946ae85430a7a186c2818a3b11762a7e2ac888e94771b0c50486b7048a12f471b839c91fb16fc31d8b851152069433486c3140a14fc6aa832706ea2ac454f45578c72155c47e88c1115e22fc5778ee311a123f631e8ed900f618d451d8851116622c40d288fd1657157c4434ad19496189a47ec3db085a0dcc4fe841f0a82305425e850b11fa30ca51dc63d1db202cc31a8a3b10b2215c5688b1f8abe212a568c62b07b610b41b98d250802305447f4a3b826e3b645688a3b15072a0c45c8559111928ee03d81a507b618d4216837313fa150460a850b18663bec0358a3a95a301ec0d28ed9016618d42818af50c5e2b5c29e8a4b0b8a3bec6c3806900d62b6451d8b74959b0c8412f82a69507157c2aa888894770fa447f8e8a94370d641c545578c76228445488a70aae26d62af88848aaf04dc31d8639114a26d4034806b0fd6279c451855705f220824f3c50306be29ac56d89a2936b04dc77d494f80f606dc2fa85fb04e623b439387891a9e19fc340857f0746161c23287058e721c14113455d95b214a22abc17b0446312a1e2c62f1bfd0c46037807b0bf6029459580070de2009c46f8b1f039d0b2e1f18626837318dc31d88ab07b618d44d785030c5e2cc403d81a51a022b5c52586271676232429e8575082e029475e800715f605cc294821515b219e40f4407b8c6e06e403d88130c7218ec31e880d100e1ff418b82cb0d9a12dc52886bd0c3a16fc50d87c9101d0b2e31b807b102606e431d88070c72203416588050622202c2aa880f136a156440142cb80f6202476882ca862301ec0dc8637102618e4406863b100e18f43fe8311101e20241658d7b0fb602cc70783c486230c5c36585bf16f60c4435e867309860e745518e36878b01ec3e442cb80f618dc40981b90c7a1ff418b8639101a2044502880f0596155440543c199ae1e9a165c07b037218dc409863d0ffa18e440688110d8e0c4431d88070c6a0c5c33486bb097a0e74717880518aa34b203dc1b9066618d403d855d05963b6436683c10c7218f400983c5062e2e1442a884d096e11fc48d86710b8a1ada1e2c333002618e436685f50bf618d46d987ed096e294435e86711236225c44c85bf15a2226a1e0c1b900f63b6436682cb078a0c5c18c863d170a12dc4958a3312220f021e2c1b900f63b6436682cb0aba02cc2fa85fb0c720f1466784b714a21af433a89e70aae01bc44c8ad11475155e05981b900f60b2c76c8639078a1b3466784b70d7a294433a89e70aae253c51dc07b03723b6436682cb199e12dc35e85c90b7e3a744958c9c93cf2a0c45b43c58d9a18d46d987ed096e294435e8671078a0e723f6c63b0f5d0f1630e84b70d9a10ac4f38a3b0b9224aa188c6711ad10b2e2ae807b03720ccc76c86cd0c7a0c44338867305961acc18b831b06322e141ce80471256279c1e2884d002613ea165ced9062219cc33886390aba01ec0dc833305961fb4009891b11321b3425b86bd0b7e3a7a3f6c1b900f63b6436682cb096e1af418886730ce219d4305863901661d743f6806f129e2a0e2e48b50929f31a443447ed8eba1b3425b86bd11320e742e4894f15991d762158ad91a3d0b2e76c83110ce619c431d855d00f606e4199839d0596004c3ae42cb8aba18ec76c83110cea19cc33886390c3a182c0dc807b01661fb4449806f05961fac0a9813a8fdb229456c83fd086e2b4c77343118c7a06e403d8ed90d9a157419980b30c6a0c4400987ed14a20c5c54147ed8c761fb43aec48911250c460dc807b1db202cc3ae83e9167a0c4418c8b51925604ea59ec1b900f63b6431d86390d9a2944452856104dd1d7631e80b30c6a1d7418b8b85150721341ed80a88ebb18ec31c86cd0c6a294435d86b9114a1fb444984bb0b921d7421b8ede8ebb24ac3ae4a3b883e13d41de8376815310ac25b89c70d9a294418b831b063202a4495806117fa33745ae891a8ebb122427f83c5008d0b2e2fc85fb05951bde31b863b115626bc2818b310c6a18bc1ed842b0c4e098c130800706d63bcc755455d80f606e431a86f70eba1b3431c863b0c7a157442c88c111520c5c25b8a510c3a243c76b49e788562cf22aec63d0d9a19a466784b714a20c5c18d831910a61574495804710960f244f2c43109f91d961b98d428ebb06e403d86f70c6e156c45e46f7816609ac2fc85fb0c7218ec31e86f70d9a1d7403787650c1619a4338867310b22304454839d062e12dc35e85c91256253c4f28a3a929f0ea41d28a208ecb1b3431e863b0eca1b3431e86390c6a18a4178876f0fda12dc52886b7062e0c6c18888550a0617141ce848107c2361c22f806501f51fb6366863b0c7218d45c288a5062e279c6d98a828edf18a42478d948ebb))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4598826b01660afc0f9807b0c6a18f45c284b7085630444a9837304ea0184429855510ae16fc26a40618a0618bc6ff800500c109d631e8b85096e18d4215895306e6212c608819f0a6a01840dcc55910a501861ed862f15ae001c03080570c4e361c66d8ebe81e303c40dc827500f606940f986350aae12dc1d485750b7e16b454185fb0bee352c44d45f78abe01ec2fc85fb1106308c38788ed12421e2458e8e3f06a615f42c28113103916b6447855f118915d631a81f30aae12dc1d4897d09aa2a0a2abc63b00f617e42fd86351152224c611870f11da24843c48b1d1c7e0d4c2be8515114625f408985bf10421614453427584ea18bc30681b900f6069431a8557129e15d42df8a828aeb18d403d81a504ea183429e45578c7618d445185570a7909d60dc80f100f606940f9863504ea12dc215894f07b6271c2ba85c50b7e2a0c1ed83390a3515d60f9807b034a18d4215853d1962142448e8c3284eb18ec45485f7114609d41ba8555114e16fc29f42758c7617dc45182750aaf16fc2aa88a684eb18ec2fb88a30c6a14f430d8555114e1b2413a44d597da355a19cc67309a909d61e38d5511d21afa0dcc0f10c6e17ec46481b91a96227a0dcc6370c7622ac03d81a503e618d421583db04ea224419c85030dee18bc0dc853d0aea2f6c25884d592361d7219cc559117909d62158373151a150455f85090a160e742448c3281e301ec0d281f30c6a03c433486c504de0ca413a8339096e1adc2df83a909aa01bc2fd8d4889ab226c24bc55f11050ea62188373183a150219cc26f060618ec33d807b0bf221d447e8893114e01bc6bb8555119a228c7468629145109d6137863b03e619ec03d80b304d618d44af88fd114e26d4362866911ea15f42458875060610dc13a85b50d6a13e427a812f076e0f2419c815d05f2372a13ac62b09161b1433486b70a7a12cc3108509153909be31d81f30d8a19a431a8a0514a21ae46d988a70b8a0e743b784d482d70be446d85ad075213ea078c637167618dc31d88ab00f606940f985f90bf618d4078816b113e01bc6118bb304ea1c3c2308921163a125c1a986990d8e224474188bd0a0633f42c989610a7905ae31b863b115607cc03d8635091618ac21583db02d63aac28d850b000e295413a8ce081e318dc31d88ab110201ec0d281f304d617e42fd86350aae09bc44f806f18462ecc13a870f08c2248458e8353092e1a6436388911d0622f428185a30b2614a41ce8afb09620f8422f80f11c791b1e21883730a860e2c55f856f077b0ef41ce426f8c5605ac311826f054d155e31b863b115601ec0d281f30bf618d412f82a704de227c0378c230e1e2c1c05b813105ca1fda24bc6291d6222f4741889084eb133463785550abe22f413a889084df122c315842b07b6189c2858c3283e707cc31c826f092e2264457806f176611b423788c105e21fc224bc26f0c7a18ec0f98ed900f602cc31a8497114221440d28317055e0a7c5998611138a221c6ff8ea4892f18f43d2826f0c7607cc76c807b016618d40d28317055e0a7c308861f04c62dec2ab849700de2ecc23688a9138a37fc54144978c76224c44d84970aaa37fc44b45578c6a01ec0d28ed904de0c5c157829f0c3e0a742fd86c71a721aec09482f1049a011c1a8812f0092072c0ba827115da1c3c03586e884df18f431d863903e63b6403d863504de22bc4508851034a155c2df85430a7a221c2818ea48aaf22c42aa855f115a2bd4443426f8c7207cc13788991d8221ea137c1f304de3b5476087ac892f2bd42a188970b7e155444d426f8bf6125c6118ec10e1e24842ab826f10e1155e2fc8b1d06a63a0c43c88250623157c43e426f8ece0c4476c8b670bf2125c2fd8c230e1e248458e83530c763b0443a807b034a18d41b98af50a8600b42a0838d0b7e1ad4310850b00a609bc21444979db21d9c334807b034a18ec0f9863510e6224c2ab84968ecf18f40f988491d822132188ced9140a18ec03d81a506223b0443a887d0aaa157c3b38878892f226c31d88930aaa157c44b8af51a690c460f987ac84df0c4452741f38bea17ec0f9826f0c7222bc24b88b71476230465382ed104e24bc2c38a90947718e451d449784de18e4457807b03e618f442a82af078a3b640598a3b1182329c24b8acd117e090c6028e03027d2b36137863903e622bc51d88c1078a125c5774a3b8bf60bc473c87f0878b18e431d88a484df18f413781f31db21e9403d80b30c6a069418b894f055e2ccc14f83c50c3e2dec541476b834a378c525426f83e63b6403d86350c762e140d28317055e0a7c308861f0c4a146c13784d58aaa228a0f9c7a90c7207cc3da44978c5e0f6c216835f1de907ce31e87a51db21dac2df807b0ba2125c26a8635034a253c29e8d5d0a7e1834311850303e6221c2ac88ac83e704dc6bd8efb00d207cc2b4c5590f5507ce1ed85f50bf618d43f78e29082e2b34153886706060cdc39187250e3a237c48982c9058e09c433f8681089607cc2b483a307291dae31e87a5092e3b6403d8635129e1dac3178a828ed718d403d8ed9092e253c3b58b2b11611dae31a807b129e04dc541807b034a0f6c31a85031a02146c29e861f0ce219cc3588efb15b20a9c03484170ed5253e0d283db085a29541b9841f0a82305425e850b000e371c1ce449789aa) (ReplayFast.packedGroup 6 0xd24e2c08105ba0a0c198800d138925762568c2f12ba2a224e3c4ad187e1e4c3cb89130e9a2a2444e881f13f2225a4e2c041006926fe15981a50ca2150431182a31be2033436349b3900e16cc40249af8b6e1a7247cc0cb11f103be12f809901dd26461108c4092d301c432c8bc50c0a2f7a4b0c177152a26fc641495f8ca206b418e82a6929f252413c492f81b223e60a489dc8fdb0f8c0528067151637ca3b7c6330506062c4c747678556069412b850b02fa38c228ac50b0a291d2e006801b0719008601086390f691ace4de80e1010e292c31aca2d000d008631e80210f490186363887c8043018476c86350fda028401082b3034a0a8c3118625132a0ce47618a828bf702842178d1c8673184431181a515c6292a010c0210f3d044e00c85288043008403087ed086a3be2010c11300c23b6431e85f50bf618d419c87ed096e0084359885910a605e4748827110ae23b42df86c918261e243b786710d020e7423083c309e91ace76c87ed096e02844e38bbd0d65008631e806102261e9476c87ed096e028401089c70d6718746098ee68d4f15f465d88848673044c0308ed90c6a19a436287ed096e1adc2e285c9127a23e471541138672044c030863d0d4e3bac76c8373165a1d2a353c55b10a51a0e1ed862b084612a4200846109a50ce666781138c7a044c2b18561152e215a089c3390fda01843d88ed900421a0c05086350226183c21184a90986140c76c85f50c6a158c773888f0b7e11b429e8bb3177e26440d68069103a04bc023823f0b3a037402685ec82270fa42818563022500860508373132a295457a8bbd182a0f840d681ab09860082341ced90c6a1a9c77386c30d051a9e4ca8a5515ea0f840d589a3000e0d8c1f5433980c218f44978339109a1a9c30789951c811a9e31e884d1db239041b9899515ea30540d58e4a8673018431e86351db21a9c31786b310b20ce439fc56310951ace31e86351db21a9c31786690ac2215c2df86c30b321d9a353c3db11fa18bc28180a10846292c31386710d4e1acc39f8d29136523f631788fc925f3b6431d8639112615846958cc91dda22a2495c59501e90186030879a923b0acc0d280f112d1246e15981a5053923f61b58aac91eb027450742a5834a0a9239fc62f0806100439f8ad891af091c2f948bd834a0a940e948b786d6065407a48b1814228ba413c02b01c91dbe33984bd0d6d1d9e281882517f217a42f58a0d00a60f423b2c12b06551d76314818914391cae1ad85288def037c072809f17851ba60a480468dc717d46d446d58c3e187415086b308451b1e55888d68d7f126469e46838cd216fc2cc8a090bef17a42d6c0530bd515d603f80068aaf1b8c09c45158356150226acb670ef100de0ce8a22803b063c01b801c877b010c0af43398bea17ec1ed88d306be2ec2137cb5d15b107ce395833a839300ac02341138bf217d42fd88871106223c23686810f1a1e244aa8a7d04e235141f640f180460acc0d2829d05461dac69889df01b502a60118dab01c2277c00b81ca80f7159c2db40618c6a01ec0f980610c7218f419c86cd01520f1442a84b7062e0abc35d86bd0c3e19c413740a980c207cc19c86cd0c7a01ec05985f90bf618d408984b701e2072442580a9109a308c38789211d06214c56983a98abe215a054c63d0c6a01ec030833903e61b340598113096e03c40e4884b07b602a40dc41138d9a18d40898b84867318ec03081f300f618dc0598635166226bc45581a5138a0ce41d488bd077a227c21583db0aaa231c6ae8e031256135466f84b1073913564e28e0312560abc0d28bdb014e093446b8de30066013427e43bd8c6e01ec0308b31135e02cc31d88ab138a0ea445e88910bf217ec75643a9855e069459989c51bfe2bec7018d9f0c22380219ccb31055e26bc0d2863b11562ccc36a8ea9118e3acc2aa88bc84df379470085cb1256090460241c988621d92089c1a5062e0abc078829d053e12ec6f640f1834a0c5c1578be10d7502a6054862f0ce20ce2030c1f30bf217ec03083c5135e18e443d80f1116e044c44c806f18462ecc38788ed08c2248439387891d062c7444581c91182145471f41c98cd21b145288c9d06062aea089c0610c7218f442a81f3135e0f1425b807b0c6a10ac1ed895308460ddc05381130d920f1c55884f508fe2eaa089c06111a203c603086390c7a21540f989af078a12dc03d80b304d617e42fd8635022623040e4889900de308c38788ed12421e2458e8e3f06a615f4296818f031205fc41380070b0a37cc45f83770d9203c20e4c42b07b618bc4a9842306ee02941af8ebb1d4e100c244847f01220e742828ad68227018431c863d10aa07cc31b89af078a12dc059826b0c6a19a4362895f0c5209d45288899064e01bc5d98c9508c2172c2c9869881e317e42fa8431078e13d423083f30d060d4c2be852d19c607242f9406183e617e42fd863501e22cc4030863d170a2134611870f12422c741a9811310a63a0c425843106e62afc60a83bd0715044e2fc80f100c218f442685fb18461c3c4908b1d06a623b43c48b85166207cc03d850304de216471f857d0a46044c30588170b0a304c42b426f81e2018431e884d109201ec2fc85fb18461c3c4908b1d06a623b43938b3104de18a441283031d9a215c466881684eb19a436286b680c3)) (q (ReplayFast.packedGroup 6 0x1eba65dc42f0fd204d432a877f0e5a3a2419b886106062c82601c1f106ee18d446482b3193e10fc0418ca705ca300c32a826313621dcc0748ae90f1e315c18186a10cc6344c4314c038566020c65386550ee61dfc574878f0e5a300c06d812f027a3a2462b88630606344a601c7730f1e0acc011800713c60c0c35086631805329e014814901b5327e1598653085e27ac5aa87ed0caa097c3b988610f1e23e264cca2d11812dae6168a2d11511ba609e86e88c6b2dac31a4c95806e2ac4644cdd5000d31be6bb833498d311bc37384d298af28ac14e4c55866208340e94635919207c431a8c470aa220d46bc87e6988f20fc6bc87f08c6b0fa421f80a10566311c039807f1b42194c31a4c4787d210fc050865306ee1fb4312825f085212a46238c4b8aa21eaa623c8690cc60c1c660865491f3198c62b47ed8142194c15982a311f21fb40ce8b74988704d46cc4c41954e1c0c5664c2d9b7e2b0a4b4c47712d129fe46f88fb14fd30763f48e6711392f0e5e186549823304432a4c15895a2ff45614b8d916a2e32608cb7d0ee52ff66a3877297db2bb43d64be185ca2c72464c8c903e22ed421d893a97871dcc57488b50f5d2ed65a887ac971b20e43f58d7911252d3e3818ac2963b19543b9878f171923260f88435127511c618387a6851f0a3c6388307106211c4430428f8fbe11c43f441f18ca207c414781a5199a026446c8651034a33340668a0a912b19440d28ccd0132095c156862d0b6f2364141428f8f521ec43dd8ac3051e16dc0f887730eea2ba44898895119225ac21d8ef7143b2ebc239879c92d725ac5d78a2d197d25ae454896b113922563bf872d0ee61e3c17a82df15762b3409a8895113f088419d4895900e30fc3ff428f886a22541478812912b19440f880a1199a06b41568a8b086a10bc2db889f112a202244fcac3055a095c05082a106061dfc396889f066e04d458e87e8919320446cb87da913f0ab412b82a10c5a0b7c198882d10df2874141482d80ea34422dbc7a90f6207c417b85b710262324147843b113e0b7443745b783e220b42db843b169e1dcc5614b4f85ee2ba43c782dd15a62dec1838b4f10c6311c4304b7b8cb2390c6728892916b12b420845b7905a16dc0d581ad03e20bdc32882ad04ae23e4040843f0c660a0c16e82f3116a02640038197158627163b987750f1e244c5698abb13f2228c61f8866916b020415682570542271406d482d8b6e06b40f882f70ca20ab412b88f90102028421a82a101b60b7419882f30082048c01a8009022e1184561877f0eea1cb44898bc1102221b4641882a8b6f07c42db88b5101219543bf872d02060b746548c8310c916de0f88257055a194414f83030b6e204c32a877f0e5a20b2437c86f1487197c672482d85e6306c41645b7958619440f88257055a0a7c66680a105ee14bc3b987750f1e244c2db4881895a22a22dbc30305ba0bcc5698abb0cb22a4c3b88bc11aa21a7c1d18585095616da3a6c46f00e21f620f8cb7b10ee22040f882b3034a19445f08875176a21743318a430f2e1d345d8843b12d621ca5dacb7b03e20acc0d2865104be3a1c6f88e5f01320334363887d1b3e2bec5da4bb190e20dd42ac8d0110f12dee3d881f1034a19445bd884517c22f0c5f088390566069421f8837005e282c0e98bb110620c1c4ae4bb185660694328825f1d0e37c404c8ab115f62ec44204be18566069432880a116662a2c0788006978710ec41a83751a02156441e4bb38ee62ba43c78d5b14852ec62aa883c96fb2ba46234b7b83e21eec32a877f0e5a25543b9878f16f62df45c6c7af187e1e9a521c4ad034a1944521869d060616d414f86230a792df632881a50f1e0acc12f8e87053e03341818335043e072c0ba82710c02290c3d74b2785660694328802f1416074c0ba821f04e20cd41278b2696f719543bf872d0566069432880a11666246c1518a8b0606093c19b8af3025e01a45bacd6d01b507c63d487b103e210ec3d68b6b886a2d4632a8b3d8ee62cc65748aed97961eba0f8c1f115da1eec3ce8b2d9cce1ee2595cd79163b28b43fa4aed955a07c457682e30caa1dfc396879f0f42088419d81350f392bb632a87730efe1e3c39684710f761eb42178acd15a304d474487a6959b1fac61f87e295230c1c6384a238756288a238cd790f3907c60f88a9115da1e8c3dd86550eea244c3b9878f05c214bc58e842f159a204440387f90cb22ebc5498d51095a11942388ad0959b19543ba89130efe255439687730f1e0b8429787a1044224c419d86010f722ebc5668a92963b39044024acd9aa21614232847115992bb63dd86550efe1cb43b9878f0f5a10bc5698baf15c71e9c1838e89099e1dc2569c8a9187e21b2568c585135d2b3626789ae952307c417c82e515222ab63fd8a9d8ac620d2548c6550ee61dfc3c7895515222ab44094a9195221eb42178a9d1577208461f8818955b20143ff842f187e201a54ecb010f4d07c60f88a3b0f7507c632a877f12aa0be417281f1108a204c548c82d160221ba0f8c6550efe1cb40f887fb191220c20f8c6550efe255439687730e3a2a443ff87f904a6198c1838a95058e07c419a4a918caa1dfc39687a7060e306c3d04a8d800e2a2e3288dae94771ee4516c65919c9288e412859906da006c6504a1d8082047406d8a09801a) (q (ReplayFast.packedGroup 6 0xab403a8081010a022414c88b50a6a2b0c3b98ae912d522d664c889885330b7c56182ad0ee61dfc574878f0e5a0a6429a8d2d095a30fc54488608a6b028454642998fe22a44434428f8d060a3c32a8bbd14761e7404187ac851f2b0c14c828f0d0601a43b9877f0f1e25545fe8ae285332b0c1478683197603143b9877f15d21cb45168083010e01dc3da853504be1f7c00381350532394229ac083116a14d43f54a2d851e0b943b98ae9171927166238898931716d4351428f8d0601a465d80c50ca602841478083010e01dc1ed8a4b000e108c254898b138a28b45538c710e461c943c788df0d422a143318273106128b63bf879d0e5a31c24e2c303060e3944434498b993e142c2838ee4851f1a0c0348ac30efe1cb44c5828f19061dfc4aa872d051e247c17c8b749317102465d80c50efe262c41b85351a25262e0508653197603141728c47138a262c3ef49c58efe102406285350f391a0e341879e9037065c0c18d408d07195434180c50ee61dfc3ba878f0e5a244c40d8257055a337c5248ad3138a365c62049c58ee61e3c56982570eea244c5168bc108c22aec31983ff05061004179801b07be2714568c183000d2aee5bd830710c1292617b8c4105ea04d444f8aba90371dfc396868315a21dd4489877f0e5a1dcc3c786830f3a206c66d86830ee61e3c40d8ae30efe03145248d4319812b8e4188c3f107129263b98ae917d9206e3b9878f0d06031432980a1149228ec3d683db084612a457188311036210a571c3db0efe1cb44aa87730f1e34c423084010c5e2b8c66b4d318eea244c5e087b894930314524877f0e5a1a0c1478d31190720c464182f9102934c63bf872d0d060a3c6a1893385f21e82341c0c50d062b0c12f82ad19be0b7c3bf87750efa1cb4489875b1a8a04d469884ad1266227c415c2db105534c60818d309a8b1dcc574825f055a337c45a8c5585ba1faa341ccbb1a8a2b0c062877315d22ef445a8682977b1dd44898c548d071df43ad877f026a14d441f88390ca202844c58683106d262e3be875b0eea23ec09a898508de12a42118bbd07ae20d41f68b3506a60d544208825107914d639681351af20cdc18187b50f5a1ebc328825f01420a9c4c583db0a6a327a6a2c6550ee62ba445a879d0f4632ec17287af0eea244c3bf80c50ca602843da8d431a8a28b45e084611a8e262c1ed8373080218bc7754d4785c2207a6a2c2e11055350e38085b69a8327d40034d1d8ca602845bf8cdf01c234741bb4d3f946a201a69ec25f0ca602841ed8e87000e05b464f4d3986be0e2a69ac72d113d34c64548d970fd529e653c8bde9a5b1fac09a82f5113e2082695cb3d15852dae5b587ac9a3b00945254d1385ca1fa266fc6530142337607080df0092277266dcad315c62f0266bc86d1176333e0bc8a949983292417c8aba9977154c3cf4c9f8cde18ac3134c698c5e383262acd970f7130b617187a097fb247c3d34b759ce22062566c2e10f4126a65fe865491930b8c3ee47978a921eca352c6290a5116de11081770375153e7328758877b154c2a4880a85330c0c19b40c5818a1eea0f8c11d077a0cc2077c54f1171031606287b0803b0d8c00e8dc515623752062c8c9056607c407782570f2e21ec14c80a10132027406280cd0d4a16dc43942998f2e07c443d80ef11920acc4d48875125e00bc14c8075010a001c0ce817d03a10a6621d887307b200bc25682b301b604bc14c8c690fc90a6601782dd053126a60f8887b086a24be2a888708f2f03bc46481f10f2e028404c80c504ae0acc497843b138e26842568c2d11b21fa414181351b3626a24e3c25705660bdc4d08c2d11b20a0c31882dd05e6271c43049a1914a236414186310a92228a497c257056610fc2dbc6330b6d1fb63ad877c8f2f03bc46481f10f2e1fb421d802f125e226445284ad159a21a414c8c3f13421fc2566c89905be16cc460492f919200bc3cb825705662b34256854911460634318892e959b00bc21d8acd0ca926864d08984925f00dc41682828533095c1598081194e036c09e892f18ae0a6462a4acd8ee61df43c7875b193e32ec5ba8acd187e26144304cbb8566020417b8ca701b62b4c09e87710606315a64fc77d0eb61dd448982dd16ea0b7c64f889d1b2e1fa264fc77d0eb6261464ac5b30fe92dd644989850fd51fb6077879704ae09ac46482b303e210fc3198089050606343f689039206222a3f6c5510a9226da3cbc25711920acc0f88653085e10d44f582a106ee1fb43cb84a9085237cc307898791b2001c04282828f2f0c0c3d687970fe204d42378d3f0cb2198c46082df10d11e5e5ba87970eb615444c34b758d42198c5ba8c0385be1e9a5bac7710f711fb612b80810fd91a961f4843f0a9a152443e8c9510f103be07787a8899f0acc2a6854910fa21e401b84cf0342289a267c635000e01cc2674635804601fc267cca70d4a036a077c635199e336c6018635119207c41bb8c9f087e32fc2568cd71152020c32a8baf0efe133c3968e89066e218c18180ef0566329c4f18c57027a2dd264fccbb198212a464f4c039806336e0508bc2980718d46018ccf88761eb2601c6351192300c6678cd7895a32ec3d74ccf980612b425481f106ee23243d78cc18566194c21489eb0c4a2d543f64c038c6a23246018cbb197f19543b98ae90822) (ReplayFast.packedGroup 6 0x1b3c2cc8b050a451c3621e870c930f18342858986978710f401788be977b095c21986530142337c4f5882c899f001c28384ce976716645828e22976334ec3c14b8d88ce1a025bfc017000d2cde3288b3696fb002c00c8ce290570b7c4154a638306298a5b1cb630f612dee42c82ab10212d8e34d833316c52dd61f180a50845285e2da8a1696d701b405b4b4d98da2d325b1cc7d16552c2605d8b090ca92cae00e879a8f831f0419a4b1d8a060ce4697417982f205dc1ca4a2398ca288c4124acf8a0a1492548c61d0cf219dc77e4a8986be206c4f6401d803a1eea542c087139529e612e807505052716632859909362712527cb9b06d9292631583dd1a3528b63198de68edf0a0c0c6876e920f241c5534a1f826a285619b8a0b9caa1c8a4e7c2511789271e4848a7a9343142c1328c9e9303006c003487b826a11cc43d4963890a2b62486c09f08411a863318a7b12c61a82133c2671219165e2c7859685133354144495d9cb20cda497c90906120a1a465c62906e6193c2818c2b0dce2852456c62d0a06287a00ec01d0f51221e038890090f724645e0401d803a0c2472b8654803b00743d24877802a0dba373c5410a760584567464184b226022bac77307df2424652429b86120a6672b8ac2851f0c243d241f186120c1c42340c5844627ea030c17b04f100763dd80c5051e007403080ef84ae0acc2ba829b03e101861f78877051e0acc00e8257018a21cc07786510532069443a8df1095a0f643208bb110f200bc2aa806081df0fbc147887b01de00bc49743ef803a095c14782b3018a232c01180290aea0fbc32881a5199a397c04c8767000d15d60178023011218cc141817d031a14d6699898e87df0a3c465801d07de00bc443802f0046063470b43ef851e232c014801d04ae0acc06283ef00ea02644ee80de87df031414782b3119600bc1bb8535003a15d41f788af0a9222b21f7c02f0052008c4d083ef1132154444143ef84ae1de418182b307de001c0ce8e5f12ba21a21f7c3d9095a1b9c2a8898507de271c3f349a18046095c159800713d603044d045758046095c159818d0ae9232e00e8257051e0acc062829b03e203bc46c8a0a83e3022431982831c2a232a077c0c5051e0acc00e825701de07c4304865306f2385445fc2b305360e3c4e782b3150907c607780c5051e0acc00e829b117e0de452481f111a126f62a6889a83e3292412b82b303e2273c0c581d4917f0acc0508d1d13d63442077c28f003a22fc077498d8a9a22321f7c06901020fbc3f349038a9a229a45fc6090c2a095c15984cf110f240c02ec54900b9133e0c68283010a24fa077c0ef115e154444343b99a761dca077c0c5051e0acc1bb8535003a0a6c26789bd01de28b42568a4f1132222c45f83d906aa0ee44c6846f08da1fc417b88c0949f15442a3888c945b152445249bd84ae0acc0c68631050602142bac007033a2c542838e31059a05ca267c2b30536095c0f888d903a90a6e03a809901c107c61598ab1048a02744ee8d7280bb1544444401d8f621ea414780c51512007402e81f1182a22a473387ea83e3007402e80c503e2182430b829b010610042308cbf095a2ebc454429b803a01745b541f1803a017414782b3018a2dac0f8809d099e00a414d44cf83e2027404182b301ca052414dc0471bfa2c720f8c0830566038406f8ca70046292c4ee405d851e0acc06286530142347429a8a2d13d601a41bb802f099e017441b87df108611b432c8a79188501765958c1c803b0a3c15980c5003a20cc02e8651034a07c443a84ad176200bc2ba87e5151a21cc4de8099053515d632882b30aea28ec14dc09d15c61b1c527405d90660a3c062887b00ba0de443a84ad0aa221c4017829b0fca2a344398a9115a52a363a68b7d0e7926f601782b30d65133e4de8d7485370acc2a88871005e2d8c267809d05361534546887c899f1544438802f099d2d8e5248ad292d718ac4b54575856628ec4f5857501c1017643d82b3018a194c68e8535145a0ddc02e862915a5017632980c500ba2b4e2a48878803b2b4c00e4ae395f6282a569c0c5051e2a260f887af095a0a3c1598bb3158519060d28651067225f42da864083e3069432882b301422ccc48d89eb0152001a00ec01d0c5218ac54481f1112e20f46bc87ee95130074304828f018a2f0c516c2b31a3a01cc516401d982a2a2400e4abb805e2a461af838e951b2ac40e94a898ca61eba542c0371d2d27165cd836d0a4525ae0418b62803b00742a487b483e315244e2401d851e031400e896b03e20de43d98a49805e0acc01b8391071e0d8c0038a4b0132038c02889dc83e300bc15980c5014234744f5805d0fde07c441e8d79112d07c605083db137a17ea02ec2b3005e02840718a4903e2277c02e8dd5137a34f2524c2b3005e028407182a1053a189452581a108462b846ea405d856600bc05080e304be19bc59089dd13be01446ea81d50726025428f805d0c4d25ae14782b3018a0ddc29a8bc2803b0a3c062896b003a1eca516c2b3014234744f58574803b0acc0178a3b006e001c516807f06f235bc00e4a3b813201cc0704a2d96aa34724b5c0c5051e0acc1bb853517c122d6282857a902b0b8c40a468387960e4229ac0a116fd0a3e3d8828f0f510a6615682570142337c545882c851f1e7c3418cbb051e)))) (q (q (ReplayFast.packedGroup 6 0xb6c430884d04b215247268a6711310b6e184882b03e236fc16d4bc5805e2842415c3070606371412b82ad099e06ec4154519978a1e343c4860512aa29f413c851907e536fe31b8b5b13f135ae3d983090f4a0c1c3cd87a711170c0c12f85490ab615644458d6b10052cc618483030fae227442c82ad04ae133c0dd8dbe90d319545988772905720ac4348a670ffd20ae4158cd91a252cc6204863716613716181863704ae152415681bb0caa1dd448989f91b7f2304533881098ab31544314db784ae0ab45944daf8ace0e52656c35f071e0e2c0268031001a002c6564da98c42142c6b64c9f9342327a6d0c2550475327e7198c9e9b3710a44ba845e80f72a4c5e083a3088e01ea6ccca93178235441d1847a8e7316242c0873896bb19dc5ae4d958b36148a6bcc6790c4d35d633c8ad892bb04c4035895c9adb3aac693487b861221ea6b4c5051c69356e3e9836f075a081a6a7c35f150b27bc5428cac9a932ac45184d47828a35ca6a2c1a70539350e0438eda9a831b3c6324d3d86d634f25c8c2b3063e0c74558893d008e00a45c880e29a7b021c1ff4c418a063284291851513012c8621e82b3005e2c8459b8c409a6300941b18e1a81d702740754d2d8c3a19dc33c8ad907f9346e3e98116931f00bc011898e9a2319440408075010a1f6c00381a50ece05f46cf8d1099db1e7c5de87ae837706ec3dc4c9b810a065c14141bb8f3618dc2e9825719b2316c31886550efe1ed43ce8cc501021e8414181750375316e2ad87b283771c0411081ba97870b743ce44cf8f36154c31b8b630a5e095c1f48bc30c62133c3cf4bc38aa618dc5b185d30a5e1e7c5de8379117e01725bec549111122fe4dc843d16fa22fa267cbbd031a31741bc8283178601d4267442780ce185c4ee428f8c6e0a3c32a877f0dca316c2134b1d8ca206941534427884e1e8a514c1310e9f18dc584450f826225c464d833a884f109c31b86550efe1cb42878a29163a23343a74b1d860e0bdc3f14a6785562cda2bcc2ab0ca2376a287c2df084d05c62bc81710a1d28a631b828f141719543bf86e5119304c405d471b8556299a2ebc43106ed109e2e886370ba50a3e31b87f9084e174414788c88b4b18a4316883c884f0a3c2138a0b0ac216942e8828f0ba60cd411185d70ffe28a440c45d7884e0a3c33185d70d3e1e6438d8a7a884f1694213828f0caa211c3b9877f0cc6346a2d2c7f9051e169419a8ced00e2109c14785d70d3e180413983ef87de1c1a577c95512021e92213c7f9084d28a62a6855510d21d7443344278ba20a3c21388c9919a174c406c7a105f21e723a8c2e5119116962e885d3051e1d42213c7f90f36109c15985d10ba616941478b6306660cd410f82230a9a157c514880d031233540ea8b1d005e2bba213c5d10b4a0a3c2138d19866a1fe67328726884f17442e98225084e1ffc38386630f1e175c34f44278ba2089411187ff0ff20bd42138e4482d71a3c0b548bf805e22fa4c3c2b9130d2c763288b1c917b194445e46a18c861a8228dc62f0a3503c632880f0923b194448e4d1184be397a26ac64d09a922c632988b0962718bc58948e38042238a0b5c49302d5181e323860690df049c43748bf81de22fa3b7c6330edd22f615788bc99c318ac670434f836e0d3a5bbc02116ed26fe21e89be977b0ab45de46a186161a82544c62f15111d9e32887668a37194428d45fb87b617ea685c18f1bf104ee0db813a981300846044af380422bca152c65105491b5632686d496a710d45a940c984c20322074c26301d11c360ab870c8d4b140c3524ccb88763462341c02d0d05317615c8e148c8318b43204b89885a332a458c2b111612dd60aa8d0a9627141c5894b6b804235e2494c0211251298e3298b7493af18c4531495f84be257a43bc64d13ad145632885148dc3144437047d3875e21da3e0c2111cf5169614785d3066616943e087d300e22294637855f0a9a0b8c4064a29856623445c48a82901b087c1598dc9171220723e9c6550efe1cb43a8c33504461d423aec5030eb91f062a685550fa61f4432a85030efe1d7439687c08b4b097c33785610a9a1554406880b0ca218a4281862707ae0b7c3fd8071114a1fe42d28a28914b088c63748158ac21efa3a8c2df10290a3e14783070f4e1e6c183830304be335c1598b21166e1d4451a854d114917660988b6a8ba71ee43db86590bb2174c62e830919b61e9418183070caa1d463b98ae91a2112be3a88bcb095d174e69686550eea244c32c87730f1e1a7c2e98a929a5f06143d04d2d860e336432a87751226376469688310fc60bcc40c42db85b6205a696c7a30caa1dd44898dd91a3b0b6c3d04ce38ca20a7a2eccd1d0cfe338c2ec4d1d8f061e3468dc78f0e5a1a7c2eb83349a270b7416d87dc95e3088c5788dd89a231e6c5768b210f4d2d362ff8b4c99c71c8c3c785d30d3d336e3db8cd78ac21e7a57bc65315ed33562d28b050eb933362b8850e9983094461140b5826201b405a8940997f2fe44474c998be217cc2c785ce99072ac463681a1039903a605180e900cd31b65588db7008d311e0ce81cc988706345d949bf88660dd44df49b9887a00bc4dc80e101420de260fc64f183d31061bc89b897671b3c5d94c3f956224f4615c09f01c5307601480e497fb02a45254bed81c6068449e4be18c52) (ReplayFast.packedGroup 6 0x355c35c864d109d0c36186872f0e3d0da668980b5816a17fc682427d8c7a2c220ffc65d171904e631b86550efe1b9413e8c610c6e19543bf872d07d60cdc097833506d21dcc3c781ff0ba61dd4489828f07d202cc32c8baf15261dc434f846108ce11d42be84a90b6a159c09d870513f21ecc3cf863716c6087c09c863115d2063470485eb0bda149465084f10c420ddc20f8aec87d70da423843b982622f0a1b6c2210f3d0da662f8a29178509f63dc81ff8c6e19543bf895516c60a3c0ff827d1452266c15ec86b0fc620c417c8aeb103205d40bd8bb310cd09f65148c8683ff18dc32a877f0dca0b7c63041c7805a015209cc3c70bd9037630d8c251c3d00de06e8ef9006d03ae394852481bb00dc0db80eb0f360a3c0dd88990d360ccc3db843d0c52166436786fd078e34c458285f30bd2388c0ff820f049201040ab802b0e1a28dc1c884cb0d16106420e841b01ba038c313828114960af201bc28f0f6e071c01b810301d606ec44c833302721e7c3678c4319aa0bea09cc66f1a82118424782df02722ddc3fd41398b321b3c5828138838f00dc075879b051e06ec44c87b7087a040c31483330b321b3c1e38b050bd217cc29285230b6a083c0ff8353038e0bec621827d0502092449e8826838f05d410f83c70d9e10f433782df0d32118429383690ff620e401781c7187d0da631b80710b2e2864383870f025e1e3c49084fd07e612a46c9403781d620341b4803706da158c3f3436d806e0884075863705ca11c468c4369851e1edc075879b113228e43ce40378c6e1954075879b051e06ec44c803706d21edc3bf872d066a087c3b9878f0376226431b85990d9e1e742498d410cae1a7c2da85ea86d31a6c181830706120db442b836903e10db61b687f305ca21aa1b6c6290b321b3c58283690ffe1f8c5f082b3173627141b6861f0cd60f0c59b8d1686d31b3c2cc8b050cde0b9463287db091e04e65278be0806f1dfc39680eb0f360a3c0dd8899087a0da419a8e57043e0ee409c87f3101e00bc1598037147632221b4c30706120ee409c836910d50ee642b8a390fc10da609c82e50fe504e651c87990fb503ae3dc8cd9027203ac31b86550f0a2eba075c3090272155c31b85d30f3606ec44c8655175e1dcc3ba846108ce11d43c7891315260ee407582e103e103ae2be86370cb20c1c181828f0a2203ac40c8863072a10cc05086530ace1a742548a6317ba108c56e83770c1e3282075c6370cb20a3c3d7825f0142194c15384330afa144427b8a6317ba2f6c075837707c20fac3ee81df0356001c1b4839c89ef12a46d7869c81d70534050843301d62f7427b8377079a257c02345578c6e174c3cd88990aae1d9a3c2c47508ce196431b828f037614443b987750f1e244c34f8daf15251d9e31b8655175e1dcc3bf84610f1e1cb43b88337095204bc3c2455799b2155a39cc35302ea1bfe5ea87a08aaf0c1c09c879b113206ec31b843d0cb20a3c2888655175e1dcc3ba846708ea1e3c4898a9307721bfc0f8855710c51bfe184843d0cb20a3c3d786ff05c30b8440b46ff8c6e14442abc0a10ca60e542be85650ace1a74254842318420d6c1f543b98c6e089e1dc8654827318dc32a877512262a4c3bf872d175e119c66c82271132133439c879f0dfe04e444f42278f72155c3b381b71132133431b828f0caa336411345578f721d9c44c84cd0c6e195466c8baf0efe1dd423384750e5a244c19b8d510aad1e66159843d1a6200bc6a380371562001c0e9809917d91d9e31b85d311321e6c183830906061e943d3825f056620ac59b87ab0aa21ed237ec66d09023502351c6590f1a1e645498a170d3d146628b8a92844f1dfc396822685b70ae45e241bb83761eb214cc83f06e620e20ddc1bb05b60a62171c07115e506ee3d287b30f3606ec31b82db113219543b9877f0f1e1cb44aa8b210a32156c37e8559051e1d9c17186a28ecf05ec13c80690f3e1eac1598b2713711bf614785970ab205ec17187aa8d471f9c17c881c8b2f01c413c45198a32165c3d1869b06660ab417b87db177a1a8c3f883790aa222fc3f346a385ee1f6c1568d111129165e28c877f0e5a1dd43d186cf066a0cdc10f812f0b2e1eac51b83c709022eaa2cbc8fb0b2e33b228cc5190f45165e1aa89c9020e149a28cc77f0e5a306c267c2f50f410b8e1e3843d0d9e0cd419b821f025e28dc27e848109521a8c2da85970bdd06ee3d981bb05b622642668ac30efe1cb42ad87b9051e36fc113c335066e089c37e813883771e6c44c81bb19b222ea0ddc2e30a32222c31b85d30d360ccc12b82ad0376133c66c88c1102215e45338767013a0264198800717323172171c2e30a3314643dc42e385c6222e66c884285c7097c31b85d3055a06ec2678cd9102223044df8b9114cd0b6e3d683090f4a0c1c3d387b311320b6c3cd888b05c6300a51cc6cf1471300e172879c96430a3c3db42e384be18dc1478303180601c43db8b2105c62d96522827885c70b8c5b24c03860e300c3d142db85b6226631b8b6285b70b6c3d941bb855a133c0dd42db85b635ac3cd87ad0612226441781f110b236fc40b851905c30b843f048998c6e174c44c87b9060e1e9c181825f1642397428c8b318f420b843ce45198cb2250423b80710a3122666df87b89057097c59042db96621e6c18483070606)) (q (ReplayFast.packedGroup 6 0x18c029816b00de02dc5798c6f04a6088c3a887e282d7014c2b3806f00c62a9c3bf871112aa11845758bf7140e1f8c3a8817b1919014e2b3802100c60b9417c805302d629145fb416b80de02dc452881880a7018c09c82e50e0a159c05b82bd0e0e1c3c490871d05ca133403780210cf6014c0b5886b114e094c3ec83d9073e062c39982c7059215b4225847c831719943338b4c82d7124c503858f03fe19341ce818b16ce12cc0a8891080a7124c503864d1676294c25b832704ea15bc029816b09261abc50340538926281c32684b704ea15bc59d8a53064e33f44d185cb16ce236c2818c9d09f63b9c6c38053101e0a443b542bd84d62fdc15e47058ace018c382802105ca1ac45228c228e0b1f8466088e1154d1ac61288253108d0bce03780b705e5159e2b387a28d5f170c2ef88db09f51a9e4d18a030b1e22e233ac11d0655159e643806288eb00b41c6406380c6106e23a87a287d71b241e384b713c90bce6bb833681e712dc33a80f311de355a0b3c7f91835018e2b387b90f3a018c5d080b70ac20bcc34581671142315441088a70d92197c60d8725122619fc2a985630d4d059e2b082dd0d1619340b38ca910521b2425b88090fba1aea0b3c0b707d202cc60d87250e4e244c379897f0caa17d434084611d0204ea031cba105e6018c3d080b708361eda031c06300f31a2c3d840638d92018c3cc8b67096e1ad4474880680c71b2412b864d050a02cc35788070e0a0aac53383eb0d760a842dd84bb0156018c03c8627031a059a357c6c90c9a1ca22fcc59b0bd1159e3dc879d17420b742b382f30bf21ebc36486ae8bf302dc2fc88170836215a357c4b7016e1e143ac86570ce619c4358839d0ece1abc2be812f1047246433f47598f0a12dc19987588f0b29442fc87848d1702dc345481d85561e7a404c3270c9a2d9c371c8db0dfa24442418ebf0dc51e66193864d16ce236c48884830dc619c435888e911c91e1e3c384b70eb3192c35b821b0b760cac46d81230d5e1d641ce47878c961ca65288db30e523afa3b3c6af0786277c2f7475987c237a23abc13716b1159e2b380b70ead106e1118585066a1c9420d87268eaf1a2c428471b84461eda371c6b70b760e74357c491191d1a7646d891109061bf4477468b826e245c19b85f50ff117e605b8e57159102de05b86e2883b28342d18d62816f02dc0378021083a04e42fc8b3b016e01bc181868b02621a7452987eb15e6094c17288628d3b1abc345469184a22bca345c0b70b2f0084584454f84a22d0a24dc2c3054110662a48559197e230217ac30510b102de5d080b683ff167c24d8a06816f1a2c1828303066617e405b8839109e07fc45382f70fd604c42cb89fb05ea372a0ffc1390c9a18b459d86c30d761ae425485bb05ee1fac0c588a1083226120c5c6c31b660e742cf848f140d02de2fc868b0f460c0c09c8b3b14a60c140c586af060607fc05b8cd683ff174409c8b3b14a6214409b85610ffa0bdc3f0806d03fe205c46a875d119d07fe2b087fd0ba2088c52e88d5119e0d4c0c686a483170c0c09c8b3b14a6062c17b8c3883170c0c182854f016e04e459d8a530c960b140ff83e901660bdc05e846105ea1a4435d84a90832134c0c5880888331d5c3ac88fb12fe1a720c5c2570832208c69a877e816f095c09c862d1676294c325871b05562c54052800705ee062c1418069016e1bc458388fb0efa1a7655382570d3a10622a7c1391676294c325885710a21b0c50281370d76373c42a84a90c72153c269470d8fea124445946af826e1ec234ecbd718611a2e3d387a305be17e60ff87b88acf1ec431e8c7c89e320e416f886283ff07fc23ac06f00422c3220ec40915da30dc05c41ff83fe1e8a1f9c70715d21d4a0ffc6e303fe0c0c34584f083ff0fcc18181ff0d3a10720ffc56703fe11d432b884710ca18f467243f38ece1edc2b383030ce219cc0ff839d0f321f741f985f90eea244c65e879c8bf3195455385f913c10fce1e187050d92195c1f480b309221c3425486af07e6201c09d812f061a19fc2be85e88e0b187c33886730cae0ccc0598a6705560f146f286550eea244c340867f08c215f440e870507860e72382c6c90d7a1c1427d878702ba2a64605481d89761abc55888f08fbb19c4339839d016a1ca43ce47998d92195c46e879910c618ec32a8775122625043f184f70e191e6646e8729016a1f8a3b3c1ff0ece21ac18288568ecf159c0ff830308ea1d9a3c2c6710ce60e7439480b50fc11d9e3648657108e237431e86550ee61dd4574891312821f8c39488630ea612a438647298d9212dc386471f929a1f62386c3c309221c1635e84fb0b86236a37ec8db092224422b3c5670dc704e43dd4567860613c420e85670d3b197c37186550c761a72371c775122632cc340469d84ae195420c8c790dc5159e2b387b70d1715843cf854d0bff095c2e9ca670f69165e12b863b078a229c53385778ac2201a2b3c64d0d92294435c85bf078a2d422abc13b0ffd13de25483f289e3107423ac3050f4910760ff87a6838f2ac40e3441b922625fc71f8654877319d43dd41ff877207fa20cc6550c7222bc5338cd086d318c449f427d8aee33c20ffc369027209f40ff830d99461e320ffc2c503fe354420c86850b120c3220ccd5103fe0b1423a830c87e718ec60843eb8d92) (q (ReplayFast.packedGroup 6 0x11d61e58474942f19440d2854090a3170c18c86bc8a5f14bc428482b8a5e20aa3dac52f185105c629781708dfb1bf43da47058e0a1ed2212c4250f6915b62b687b48ccf199c3da441d883a1ed250acc9f0f6928366b887b4940b36a43da4a0395821ed24fec52f193127e658e87b493db307c3da49e798821ed24f2cdf70f6927862978ccc930f261c3da45798af21ed24eacb370f69272670287b48ebb1d743da49c595121ed2352c6a50f6926864d087b49383288c3da49bf95c61ed2373c6e70f6922b645687b49197232c3da49b997121ed24cfca8b0f690a9615287b4878b14bc1e2497d92fa1ed219cc3390f69266e66487b48ed71dac3da4925924a1ed2363c6c70f69246e48d87b4932b28843da4993998e1ed228dc51b0f69257e76687b48a2b14543da495796a61ed2078c0f10f6922f645e87b4923b24743da494d93ce1ed2064c0c90f69250675a87b4927b37fc3da41df83be1ed249dca650f690ece1d987b4925b26543da45438a861ed2495cd010f6924a666287b4924314bc68b491997f21ed248bcd630f69245669487b4922335643da490f9ac21ed2485cd5d0f69209641287b4920f35543da48f197521ed2477ccd30f6923b652a87b491d338843da48e799421ed2472ccb10f6923765cc87b491b714bc49d48d595f21ed2384c7090f69234655487b4919f2acc3da48c193da1ed245fcaf50f6922ce4fe87b4835306a43da41ad835a1ed20d1c1a30f6914e629c87b4833f067c3da41ab83561ed21b9c3730f6917062e087b48b9317243da45c58b8a1ed22dcc5b90f6914c629887b48a17142c3da41a5834a1ed2324c6490f69193e32787b48ca319443da48af8a5e24b20d9c52f036506c629781b0836b14bc0da45458a8a1ed229fc53f0f6914f629e87b48a8315043da453b8a761ed2452c52f11a116fe2df87b48a6f14dc3da45338a661ed2284c5090f69140e28187b486f314bc1bc45cf8a5e173a1bbc52f06ed181e12a8606820f16342f440bb820e02ea450c1930a0a24aa44cc65f1cfd225601780a109de276c49a488b832a14aa0f9c1f31669032e49a80cb13b5219621d8aba90ab00bc15d81d489df10d427748518796010c2f88dbd03fd20fe0118dd28273067409c482b8da2090c2cc85eb0c5202644ed8935180a0d442e78b9f0e860e645ba81ff00ee03aa414c3db085e1002413c62f00d2021c13c89cb11da2b1c291482186be10ec54248198d86281a40bc25d13812026331899e8feb276c49a80da8fe301d45dc428b851625b23f2c4050f020dba15ec4a906060af201bc053006d1ace2ce82fe8a27239c342447b8c5e2a42224c77f12aa094c611877512261dcc32f8253004227c42bf83af8cfe0e8c23d851308921cca1b8c02f085e0acc32980a10d65007601083e1083e2afc25e801c820311640804015802a0ebc1b8401f831e007a212c76b166d026e1f1809b08491f8623987288fbb36ac6d64799817e015c67747878d6209c23c2cd4f15ae27523b6c0210c7620e23b1c6630ec51d9e35c8759842615ea3a8c4770cfa1e2c036873b92420fd2209c41306e90b7616e87e48e6319dc6ba47298b0a1a1238ac47702661c545a0471f8e621cea38ac8fb12263002388c3cb0be11756183807b8cb218dc3b9877f0eea1e3c39689130ee21a7c19a8a930baa01ea382c64f07b6189c12d8d6c8a331c1c3c1851904e11bf612f8ce28de704d419d46e39bc203d2357c2570556297a34ecc8b18e11a2e166821303c9199e3248ec28ccb0e5c1cd85b0861b04dc63d8655061a2dc22ecc7250e4e244c4bf8b710ca902c605880e08baf36d408b45cb84ae0aac70945a58d021a1432f8d4c8adb25bc4f64567823602aa28fc0e9000d13ee339845e88fb147c313444b82c2059414f441b82ae24d400e441984ae0aa414f43f180a61eb21f5c595159d0e7e131876c8453367c11481cc85f30c145b9891518e10bce56c8d94827305fc0e641279d8e1eda079c337121624a205bc1310f39014e09c80530f7501e619087a680a701e4029863b16a101e602987ae80df16941f8884280a7014c20d40638e2a24a2029c0530c5a18c403788bb00c61554462406380a618b403786311176182c3068079116604dc0318639118216fc20c4079982603ca037c06f00f102d648a868480df014c0378631096e1ecc2a482f90f6901be03c80b700a6183c3058609096e304c03780b500a6182c3648a510642355c2e18609096e32e46098caf024e18e437187f0824f02d40318655025e1dd4488891308c227c44ab40b780a618b409387b1096e02dc029863105e60be6541860f0c12243a179c0b700a618c446842c78c02329205bc0530c5a049c05b8079116502de02986310c5a182c60980b7117603ce2a488c0816f014c30580b70c12183c3168631182602d40794127816e04dc3458a1510b103ce19986c9096e355c52885c3024e1fd43c380f30dfa295a093c5c3024e0fac09788db120d049e2e184b70d920ddc2148127008e1a741e687ef0fce2a9c1aa89071cd62f4a15ec993066d0a4638f8b2484eb01b46d141ff879617ca029c053026202dc19b87270de61762037c4290bae108a031c0b716b1014e03185670042014c3628c7d0f61014e3ce80530ace018c172806f03172fdc46f877502d7008432a406f90ca04dc17940538ace) (ReplayFast.packedGroup 6 0xf3427e4c7b80860f42279c3cd09e632d263ccab10be12e962398ba49873194461c4c6f8902123c1ce4c618d0e18a436789c097af2b140efc4810739058e28185b91ad22abc2c686770af6077c5a281631301045608a84fc884310f405088bf06e610840d68bd695c701045714c5f805623ba62ac3c7173131461e3843106e62e645fc84ff07221d1c6d34c4595861eea5ccc58b02b6051c5cc455d8c5e35a42ae4c3787ba11fc4694a2186be3ae45578c1c94370f6c327837314362882611c2570ca2189a083c5b9020d2ace3248ab29767193c1ed8bb298431b2410f823f066a12ec6734705940a1c1260ec489067711fc1ce4225844a0cea553c829128e02c253dc63b13d3291454a495b89660e724a7c629029e14941a98175129e0fd240fc037106e21844028961103d1a1e2258c210f5115d62ba865488970bac343844a901f05840d846878cd619b41ce87a305e219bc4ad8c1d02ea16a446f8775154e1a1c72080710ac62bcc129885e8fb70f0c27f46878aa62e322d4c27104f2094c611444b85d616a430d8629147a27a46288c1d05de1fec33787ff04a605d44ad880505e21f6c03882770e0e24242d48b3b0c3618a461b844b14f61ff2225cc1d10061a1c2d486130c36157c0a7880f074a17cc1a3833f089530de5a289810a452d160008005033127a61758a3d0b52186c3148c510d0e2d144f487a2968b16a430d8243168a053a4f4c2f1183a05d44ad8b3b0cde30dc62188830fce212c42f807113d2271c3834c438abe1eda61bcc1d031e05fc00382af186e22342a88c41939206945998374986f19a433586130c3e30da61fc55f10bd30de1578c37062617342a68c39834a25f261bc54d13a930a60c6879e9847218403887e2982f011460b4c2192b62cec60fc0370f59307630d8629147a168c2924c13806e1ea2048c1030121256e335866d15b219b4335861b12b6053a482c9051469115e22a845688b7116c22e86269823014c3cd4c0b88da1ca2602c3c902b613f2600c431083d2fe61b9843107152fb612b818d0ba6069419f81cc97c3063453c4bd7886a12e402381c907920e425eac42d0c1a28143278373121e2c8c1ac4a1b878e10dc2588373121e286a5e7c44d08aa0ff25e2c3c3091213d25dec3cd14652b3e21b8ace9773140c5354bb386e628825d4c4f900a213d25d0c3c70be52e7e5248401098e122a1c7c391188a0e3a5cdc4f509fe047c0ad8b99808e2a8c2e085f08c8f10f40ac84fe881b191c206482b857620aa595c33317b10bce1cb82f2818f0aec0634b0588762c120e3c041038d2c9615d8b24958f10d4563424182aa09023b1c6430ec520263218808912b0ac444a45f9877e17e2552c4371549214636588508837010c20d47b18876350a36bc6d11655133626686d68db7133436d443f899a10fa220c4cd0881057e266815e89471334251449f899a127a24ec4cd0939111626684448dbb133436e46df899a1b7a1e8c4cd07a10f5626683d4879f13341e744c7899a131a262c4cd0989132626684c889fb13f43d844f989f21ec227ac4f50f6113fe27f87b082af055c3d8415b82b61ec20a0c1410f6105160a287b0828f051c3d844b189621ec2241c4830f61120624087b088ff11fc3d844eb89d61ec20acc1590f61138e27187b0885710ac3d8443388661ec2218c4310f6110f621e87b089db13b43d844e189c21ec2273c4e70f6113ce27987b0879b0f343d844e589ca1ec21e4c3c90f610f1e1e387b089bf137c3d844db89b61ec225cc4b90f6112ee25d87b0896b12d43d844b389661ec225bc4b70f61137626e87b087870f0c3d8448989121ec2248c4910f61123e24787b08d931b243d8448d891a1ec20a6c14d0f6105460a887b08927124c3d844d989b21ec2274c4e90f6110e621c87b08917122c3d846cf8d9e1ec2362c6c50f611b3636687b082a7054c3d846d38da61ec221bc4370f612e5e1d88d02958b16e45624b2b8d861b3c5954b918b2629aa5c6c6290b4623a25c4c64f06e6150257ac24315e92e1e09b859696571ea401087b118fa00845954b8186be10ec4e54b73800a000c04840c7926a068406389da96e3193c1b98d2496c70acc5abc09910ed2d4e10c81b496232c441034b5184c639ca224c77f089239825a6c25705560a0a5a0c25705520a0a59bc25b02fa0ad41414b35835605ca593c19f179d2c960aa8c1c938b10ec4e24b2184163b22479c63d11e52c7601481d4960f095c15689db16ea24d43a18b5701b510960d282af04862e5c3a18424874f0eac1d38392960b0d7c3178d4f10ca05fc0c78379000e0f6c03b840295f3370c0234af585762e1a575c5030c4d2b8e04e87dc959f15b403e89c4869f0adc1a74ac786e6026a560c59911cd2afe156825719352aee2178cde956716fc35b4aa9885a22ca3fcc7f9165d2a461af8824951719ac28485b90af52a2636882430b1e16e42f5478588761e12542c6d11701299e285865104c2189a532c06915b50dc61b883771b05297e35c86b70bd617dc0958a57041a2d9c1954a5d8c52164c5034a5585760d141268a53813a0a72528c2b313a9293e0d588e50e831d0414f47bd811220a2120c2410f7916ae0f785aa94770f6c32786269473082c0d74a3788da17f2514c4730bf9288e0cf853e85c30b844234a21885a107a50cc42d1959)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340bf805c801b025c03980c701320034003407380e60acc322824d03a501ce0de8097034201cc0ce809916fe0d320dec073052e028404e8099045e0acc1f48097037a06744c081a1008e0a941bc8317000e063c452431799a611d421f40e9862e1eea039c073062e1d0c04b80e9037a0a941a18281099a1534420852f0aa220d2359cc6f0d31133603980e9045e0a9404b84cd0d66062417787338a9222ea359c0e9012e0a0411783e9033a0acc0398b5514ee0c3c00b81bd054a274c17f882b1a61133604b8281061e067433d8b2b16aa0bfa039c0e90566133452d8072899b025c00b819d12cd01ce04b80e9034224d415981bd05020d4411782a5165201cc26688390d6607b4669891d10691ace42285b30a9a210c368884080e70acc59481a1126a025c0de8351033a0a940398b550d66153436887f28d671fac64a87f680e7025c0de82b3034224d400b819d03da334c48e800700e61f9a266ce2d0c2a0acc594809701d2068449a81bd05020d4400b8069045e05d415284cd03da334c369891d111e224423b851e899b05d423786b3099a0bbc16c868f13a6053c1a983f50e8a25545c7854d10d51ace0ba86d10f7611bc28f88a9095a2a3228fc6591b4908be3d686b3012e0a9428f822f031e0172359c097056605843598a308c8b0c54529422f845e001a28fc2a506e20de411789d9126a0acc21d8aab1ae6001c1268a308817056421c80e4845f026403b80e985661fd2063c097056606fc01487430539025e06382a50816025c44a898c812f0a9406380971205031e159822f14e1025e063851f056608bc06d80e3012e2ffc15280e903da10e4322833f03a919161a882a10486044c2a6888d0a9622e2089c6090c2a044a117c733018e025c1598029038632d20f6c02f087a038a074c2a50c8a147c399819d012e031c0f682b3045e1de401780e301b610ec4de83510486231c44d83d90b6623145aa82eb05b21fcc420886b01d21d324decdd70e851de6204851f018e0acc3bc89bd0e8600a421f80e2937b147c39980c7012e0acc572835118ae070c21f8d728ef31de428fc7330342025c28f47798e660674063809705661de41a887431a122dd23bcc1c31a12036a399c097056634a4359c24d067e294a28fc09d052e2b94023422f8a9a0a92063c22f018d07b604b8bff09aa0c5c5724097812e07b40d0834d0a3e0304159809d049a075228fc2a5012e07b40d0834d126a06745ff82b301c636ac01780290e861de4205800700ee385c5be440b8aa20a921a6c93505662c9455e80de83db0acc52a81cc8227044c70b40e98cc6094c39e840b0e65025e1a68855012d032e2398684812f2ffc159834316520d34152809707d210fc669891d1319025e159834d012e03340ea40978a3e2ffc159834316520d341528d41012e10fc66986d31379025e159834313c6342421c834305660a745ff82a10c2e18244f189db069a0a940658b0701b62dd40118007012e1b444524097808e025c15980e905fe1acc202836f1ab60e640f646b3856603a402386b316f20e645884d4186862ffc15982a10c2e18244f189db0a3e2ca41a682a50d1e26f4669843f03aa008c01480d5008e1e041b78405000e1ace15980e900ce03dc251451f86860d345ff82a50566073409c81d5107e068401480cd01aa011c3bc8b070c2e385c704868f000e147c4de80970d6534d622684c4937b296c266843913792ffe1598bff03aa0a941218d318a9a1eda45eca4b11dd0a9615282b3117a00a43b588ee9a530acc0e580c7005232d248ec2b3150615444e489bf1872247419c89d506ea00a410d8cae883f10ac1ed864b083d34960ab8145008d345e02983e916761a1c0dd4d1387d200da17dc1ef05f53446087815c94af182435b86bb16ce295c10d86749a0b055c1e484fc9a07142c0cf8b8890b7094431e885b0475340672484f9078e110a67ec43719e30f1c27f4b3f872e0f0c59f8e4899df10e42458946951f10f45474c91861201ea330c3c70bd115ae3c786610ad62f2216ecc9105a60b72648cc9110b908be11789349447140c56b8a23000d26a6256863d1351180e0c78b0288172ba42568603081533b6175880099cf0b7c175885c90cb20dc3e187fb106a219441e4b5394622d4a671c02f0876039266ac6d115f9334e2c5815906a126b62c589ac859709741654cd1885e23f2666c6d70db9332629c85ec80fb18cc000800500fa35b4202843706dd2ede3298743176e3802279c58b09e5331e2c3868496db0c1412a8b6c998b2d6c4754cbf878e0e4a65ec4ef0142106c4ee4a278346289a363c257034a37c43634cb984b60a0a0e8c18d0c620ae40018023107e2afc0e882310369329e0ba8db881d302640398ca701d2011a5f0c63105722f82659c62b09161a624dfc91d013226fa56fc3c3073905460a88046801f18c4281818d0a52003c00c82b9107e269c0728d6f04162b7a658c491073932b629183a50bd132a62598ab2963b2c740234ca3828e12e427e4ca1848a14ba47ac25711e92eae1218baa993f123c34c4c9d86ea14ea252c6310326239a1d5c3ab0949326e2e085bf066106160c282ab034a08e40e6441f896e107a64cc64f06e62c8a647c43109e91dc631b8770991b051c0ad804695fb1a1c63249a78a06063431889a715f9322e1e383909913) (ReplayFast.packedGroup 6 0x268c65949e980a61f0a11ec23d0f41278e24a8a8485ab0b543d0420d841a1ae24f0c3c717f127765ce81e5042214f2177c2ef0f41276e51e8cb2920f241c32485bf0bd62a8c52f4151828205424eccd2509fd16b6165897687a316b41e840e181be384407049bd8c420f7c4b78524933318ac30e866b0cda0d64202498d8d0e19445258eb70da9259e0bf86e8923f1dd4561491d93521eba381c7031791246e44989a910991afe2548e488a5f20bc4d488388203020c31584990a5e053421c8cef0202346c35f49038856291a47ac2f10f51235612a830b0cc60b24626880891570f6c5b88a491155231e3198361011e100a092c459024a131232ec35f1329144e2be851288cb19742328bac91671b442458c5519f922ae32787e2912b0f6c2158400912310dc61b4877831a2302437c0890572338a428c2b91b71211602981ba8dc7197c31786550eea1b8c415c9131295204e2398bac901f1b1471747f78a0e099431347f58a0614a23f9c97517b51fbe3088cfe8fd71b5c57e40ad815a1c1a3f4c6870da913be0e484ee8fcf046c023441b834a106a3f2c58b17411f8e1ed842d0d591f7e3658851191a3922371c77512261dfc4aa8a95123e27c40ba806908c21b8a3c8c6290d8a124c50347798d92235228ec35f07b63bd2145c3db07be185c3198257055623641418089051505b612b86330c9a189c24586c5196605b44b689e10a3a10120b6c63304ae0014001850702da266413f87e48e9b06ac2858b888dd3141c4f746d58c522baa356c3731166254c09484c68ccf04ac69a4635890a19b41ee8ce08b97121455a457989163382297c14d0872123427c45218da227f226ac393085a0de2266c58b191a0d420e5c743068632820e3c3cb038d00ce157829d06a2159c0ad811b000200140cd81cb190600ca23ec12108bd109e25a8e4888370abc18a8743049a2e521b8c45b08bd0d3611c8db8863f12cc18bc4811c910a961ba854483db154c3338bf283870ab412b843319bd059e156825719b9048e04e8045055a095c059816703da048c0c781c3050507b631986310375048e0b381230387022460f4123823a059c091809d055a095c059828310de036c06f802508762b440dd418f853a0a84407865082cf0ab447a87ba82470ab447a809d0082095c0008075031e036c06f8035086a10f421d812305420c0c60f8813115618ec32a877f0e5a059c6388caa8247001402286171b1e019c091829c831f010408c842681e300bc21e8c8a815311d400d8c6c80e7117c1ce405185661ebc050865313d6014421a807306ee069459980f1000d01ce3d7805101520acc0398b3281531ebc0508653056627ac05480068227094c57940a98f5e0284028842f0152070c1598023031e18d4089812f026a036c3f48069010a00dc3ef87f710ee2bcc12987e2831f1ebc0118051085e0a5c0e182b301660684193820d0396063c0dd87ba82271ebc028842f0f5a070c14b830303da044c3ef802116b1044e3d78051086a1f9c08985590fdd07b63d78051086a07b43d5422f84ae15e20f6c0a903862dac3d78051085e00dc050865303da10a414b82b3045e211435a8551034a15143118af6845f095c2a8857883db1ebc028862505662bdc039c1a5086a01ca028c2b30f5e194c05089eb062e014404d800680a30c5c3d782b3054a2bdc0d281ed0ca602844ee805119be033c14b89df13d60ddc00383e3094218e465e86d50d5a1ad411785f111490c5e14b81ed13be0acc3d782a519be033c00b81d4854b0a5c3d780a105660a545fe41ed852e1ebc05082b301c636ac017802914962bdc0d081a5062e011a054c2970f5e194c05082b3086602a45258af70342069415289dd008e07b418bc12b06ee2f72152c02902ae038a054c7af08660a5c32980a1056636ac0548157052a277214bc7af0ca602841598b290c4a0a5c2198a4b084636ac25c815718ad0a5e3d780a11236152414b87af0142246c1b882b3053a068459486110c4636dc01784ef0dd2292c301883d0fde2dac44b42978f5e0284039891a845f07541c9852108f9070e00687a8837f18cc5a641878c06001a082c77f12aa1cb43b9871d1d12061c082891e837b00dc44941878cc60c1c6404113810a18c42e540c78c66172a04bc023030d01ce31c800d056615342a88549111a21c44448073012e06f4003818f107e074410f8245156208c441a809d0c6a1f9c06380db025e27ea063c0870226006444180c70a5a2dac448883b0bca12d45b38db0837b15442a6888d0a9222241598097001a21c431c8be104c6026441a81bd018e22445ab8a0f10be2ac40ea817513d106f62a8854911122f8441a809904c6153444680970c720acc1b880771362221406d8119146a2ac43bf81d503a625540ba81a1152a011c42f8b630835025e039800d10e20acc0118029000e2f841318099106a1354448809702ea06fc14e8303018e01dc4d880e70246011c18e885f04a6198c16487911529025e014802300e6001c13184d51122003443880c70132098c01482b300ee26c404b8b6118ae185407b855c812f00a41598097024628ac0e640c7806e220a04bc09904c6008c1598ab1038637c409186171c2e01dc0334073856609840ce817f17de04e41048ab1047202746f8829d0c120c7c6b481e8801b0a9404b8073005e)) (q (ReplayFast.packedGroup 6 0x39242cf811d02ba042c390839c96ab0b3463786690d9e2acc3d480530f3610f4565c7ab18ca1d9e2a587b283bf0b3433486cf16aa2f5c0ef42cd8cd21b3c2dd858f0ece1adc3048a07059a139c56549f597b221c2166c5bb0d9e1d9c35e82cd13ea28ca166c6690d9e1d9c55985bb0b1e1af435b86150af60b3470e864d0cea13f41e38c4a8ecf16ec56584bb0b1e19a436784db079a2064023860d0c121d9a52dca5b10e92b86367859f091e17bc3ed8b83041a2b8265ec553102132c62418cb08e1b040c3864cb5923e1e92656cb5b1525105607280db082a34da655c8331ca621fa321c0210c8620ba642c021190932a63dd8ca183761ea264ec8030ab2202a046c08d0f3932565c48806904302246348e7d1041038604c80e099270f6c2168c688707037c1c180da99172a8c6694c899a761cf24c1c63113051de61e3877899071b3c6b28cb2990332a43dd4c7b9352201a62bc5110f760fa4627c8450f510e3e21a802f121e193c1b9801d071d28f601086550efe1dd44aa89131b021ee21d2c14d0f39035e2458cb313b6303c06b83a51479313627f8e1909f930e6230847307fe020e041879c986f0bb43ce495786c6255a3c2c62f06be1e1403b83df19f52ffe3278bfe8dd324d4071451b9392140c28d8ad70dd1248e246879c8cbf01ac3ce41db84a6197c49141a7834e076c5f7415382a61e725a0c5490aaa16fc3db49f582b632220ebc1d713e11a2e31d8587198905be0b7868a92a7096c627477b86be18bc21d808913ea1dea40dc62f10362d02077c43b01dd107e20f842b12a60dda610c0891a5e06fa60cc6c51965305e2ce88e6980f0f6c5544189846a06225ffcd03158e001a5fec085004603925fcc6370cb216d42e0869f0606133236ac3e30da9031625980c48fe30ab43f84bf38b162b92510cc7b0bd90fce1f98cc0939713fc72484b1088503b6076812c91d310dc1e3862f06be34e444889cb155e0e741bc859b11d1272e3178a2087fb0ff4755836f072e0f0c5e28d0d09fd1bfe2ce86ff0a46324c00b89ca964b1a6c7128b2497bb1f5c029889c97b31f2c0298882947b034427f41ff947a074a054c04103fe11d40548dcc852f1e6c3d282970f3d0fee1fd80191a412f5e31485a3091e281a5e4c5490aaa06143db4a719092213402987c48f431e8444b49dd90962db444247a194e221e20c9c1930f4106060c087a0831306243d04097812e1e820f7c1ef13b90d361a687a0806707bc01948b7916e1e820c2c1850f41207e0f7881e974b30843d04b9d83de305a11bc2370f412d160f78b4492bf257c3d0492992521e82456c8ad0f4125064a087a0972b354c3d0468b83de1a2a332c1ef0cc916960f785a483bb07743d0422984521e821f5c3eb0f4109f60f7827c85b70b6c3d0450f83de143a3aec75d0f41290652087a0924b24943d0432f865e1e82589cb130f412b7656e87a0845708ac3d04b8197b21e825bfc1ef173908fe11f87a0967307bc59c4a1194221e824e9c1ef13a5076e0ed87a0840308043d041f983f21e82116c22d0f4100fe0f7803e8b5f07bc2d741fd83fa1e82101c2030f4116562ca87a08b6307bc2d84235846a1e820ccc1ef033100ee0f7803a849307bc124424b83de092a0f3c1ef03cd07960f781e483d307bc0f44207840e1e8201cc0390f41169e2d387a0833707bc0cd41eb83de07aa17ec1ef05f90bfe0f782fe8b2316443d045a18b421e82102c2050f4106460c887a0832b06543d041fb83f61e8211cc2390f410bb617687a0860307bc1804b7d826a29625bcc43309f12dd66fd8c9c96cf0954171423b8c7a08ea4c3c65f10251436311898683bb14340ee4b2b96561e82555c2bb008a050c37b4945885e0f6c4a248a186e6193c6818ac71556001a0c9c19301120d7c4fb88a114ee03d2526c08911290c161828a4c81c7038c02b80e485cf0b9c3d04181865e06024fbc62f0c42332c5c041818c5e03d445b818113ed2d8e1e3843d0d9e122c0448cfd09ea29240a284ca939b0944652477b856e02244b789cc851324642da82888e6f34cc20dc2630c4d0ce620d83388bb712c41f08a6308be13e40a380fa818b008432a877b0e6e1dfc3968223018a233409783031c921af41db85da96c318ac2e541cb8396106a395c631031a1caa5acc59b19592d5e0c987a09607065c5814b558d9e3192374c3db07be34cc1ba8afb0dd116762ce87a0966718ac21b848b1be9283e1e38a0e964b0e743158495103106260c488549623123c5eb491f9696237c48f4b0780b609a2386c4830e192bae1e3843d17322b94568c44d09f92706281864f117e242c44786290d0e2b04412801b12c61b5c41a82cb15a1258e412862915fa258c4e0423b87b2306411d4ae5878e191a55ac25117492a362c58b990be6392425a8aa2924716144914a87921616e432783750a7d129625287a0950b06043d04a7798d23a3c1ee89f28e171c2c54a4a7180a61f42493c9270f41297e285800694b71f3c029889294ab34540358e3a94a7094c6034a4783121e8251eca3103691c361ce848f0e190ce619c89d48e8330e432881a506721d02515c3c70d9213d2507cd2509f927f641e8559106927c612a830b150d254e315848b1a3e192c25b86c512a60df427a49c18d0e2702445c88b0f4124f662081a5127919f6236867c93d7) (q (ReplayFast.packedGroup 6 0xc1c3fc416d8f761c3c561877f0e5a31242ac885e81b318b4367801109022bf4039879b01b20f7421c8a4d16c60ff206cc0110d9e120403987bb15fa3282027c0730f761b3c008848115fa03640ef804f02da15644388101078e109c558416d8f76053642287ac81b30364367801109022bf403987bb009e087c1cb89db0bce392425a8ab102022b0c247877f02621cb43ce833505ca0c1c08dcc750ffd036602786cf0022120457e866d0f36035c1ee843919fa15e206bc6cf0022120457e84ea809f013c4ef80730f761b3c008848115fa19b406b82f70f3a03643cd875902ba046408d811f08be1c8431283d70c2e0f840ef87ad108a01b467388750ba614040a6884905560a820a6c7bb0cc60c1430340d980221b3c24080d70c5a01cc3dd8afd1a4a08c43cf80d9029a02244e8414d8ab6077a06cc0b3087210f40ef81bb0e1d035e4ef80730f761b3c008848115fa035c0598d25029a08b4104820f04160bec06c84390283077c0dd8c5710e50366367801109022bf433680730f760364168845909ea0f1c31a84ea81b32bf431186110c3218945128eab03be152429e40d78d9e00442408afd0cda01cc3dd80d701b2046408f84f508be179c307869881b3013c558823f02ba0b940878a49103e040206bc04f13be0044240866d09c6035c06c8ab102ba011c161810b0416117c14e83e107ca159a080c8790ab6200206cc9df0232046c22f86250c2e070415040d789c601cc3dd879b0d9e00442408afd025e087c2478879106621242ad8801156204640a08721063e1e72008c0730f761b3c0b6863709f62a84334848b0c56276c65983c30c36187433786f7043e132c097804f01ae03643cd80af020200444fd88f48023013c097821f073201f4315879d02ba011408c8011080a26c41b380070492133c24788330d622dba247c63713f5092617d8b39049205f4100c19f02e500461fc83b50402004401d410189ea303c08f8d1081b3132c37b816d15421b3c3348cb30cde122c24785ef087204046928c0f045a022417d40d78dee132c02789df02da2a84334848b0d9e276c5c1807d09f61d9c3cc87db01b2035a3edc75905851e664ef8ab1023627e23b3c29f054206b43f34759809e133c17b8249008a0572265c6f700e605b455086cf0cd232cc32b861b0916276c5c183c300fa123c2f784fb09fe392421c842b0952104c2658b3f008a01040948759142e0a8412484cf05851d663dd873b1b221e9239dc8790e1f156443846f78d9e2a8433489db078617ca057c11b0f32225405745d38f7618dc09789df0ba621241828255133919a60b685ef09d513ee27d85ef8d9e05b403987bb15fa122c2decc130f59153e62787ac89f713ec2c786cf02da0e644ed84ea89f701740b686cf073a167c24784eb80e61eec0ef8c570f59123e5528cb28897349421986f683bf21e4422889682db0ccc03986cf0ba205b427581df0a92154c46d83bd0d4e33b440287fb078e2bf4314892105b20bc42308d69155e1ffc3ce817506a6094c03882770e761c3a0efc16d09d61b3c24786290896107463081df0739123e0b684fb091e153c2ad8559073a077c401454f8d9e2c4440583c71dd513ee0b684eb1c9a01cc36785d109f61a9c405807d1dd60bac1e38c5503be3144572883d1c9217cc1ce8b3f11461e6c25484cb02520d1c5c183f30542214a27dc16d09d6393403986cf0ab6156417588031cba0f1c62a81df18a22b94724839d167e201c3cd84a9099604a42cf8b830be601f41a382a107e61ff2275c6cf09162bf41de88b3041b3bac64e416d8d9e1744106848b15fa13ac2a885490d4e05b444444eb8d9e090c5448a9b09d50836550820d1512090c36784eb95be17ca106c2430d9e17442a885490d4e05b42f98889078608341ce44e79096158c3fe41df8d9e077a270c1990a49044e0388112859b1ac457942bf8b7a1d62106c58f0732141431480ea83bf0f1c562416d84862e8203ec6110c3e1a62039c2cd02da167c4ad81df00e61b3c3ef8bbd00f905b603986cf02da077c3ef84bb154617ca0efc2cd18dd05b61668c6f00e60f3451986690d9e206403e860909762be2039c6690d9e01cc0ef8c1902da123c5eb83c317061f6c15f8ae1041a16fc692841f8a921e82167c80100a62012106c5c3041a17ba15fc1df00e619a436784f91752295c40c41df8b3e05b603982cd03be0e74259848102d9077e166895b18de28aa039c2cd00e612cc54d86cf0cd201cc26c8c6509c230640ef87a10a92264a0efc6cf0cd2241c3678669087a01cc26c8aca80e701cc1e384e702db1eac367866918ca1d9c559407d8cd21aec35e86090bbe281a039c2cd0cd21b3c0b686bb0d7a185c2e1807d008e077c2758119170601ca0efc6cf059a0b3a03ec6cf059a0b3c020866902da1b3c35d86bd03be170c326861715660b3427581511a4a013c0248c6517061e6c1ce805309f61eb421b807d057e07fc2a98c9c80fb0b7c03e80fa863f36742a7416d82da077e33486cf1566077c569416d96aa1b3c166816d00a60c7c3cd416d96aa0b34367816d063f055c167cc6f1c9105b616686cf02da2c943d6416d96aa010c33486cf15660b342cf85a1073a0c7c0a8816d0f5a0b3c390416d8cd223dc3d6841f086e0f740b682fa96ab0b3433486cf16aa1eb42458c190872) (ReplayFast.packedGroup 6 0x5063288373158e24b430783e11076279a08dc7bb0ab6154c2b181b71096213c429864f06e6140c37389ef183d046600d86870a060d7c41a81831a66001c611825d109628ec4d48884821f215c00b898c821715843db41018972011a07cc4b10fe6117a076c2af176d03460d6853c8193213c425800707b6231a05fc363111501ce034806b12462252030cbdd10fd00ce2588b788023012416c8011015600cc05f80610886012403986cf00820f340ad8c4c80230184068803306ea02ac05f80110d9e12040248afd01920d0468084b5008e086c10b805d0a7d034605f80ab0092004424086cf15460d2c25a8d008193018405580bf00660044367848115fa03240688d01096a011c02e80d78b8217aa068c049025e0d2406b80110cda1b3c24086990c1201f403080bf054205b427285f28193018401980110d9e120402482ef15fa0e6c068812f028e323406b805d019217040d680e783d6087206bc0ab017e1e6c02482eb01ae1e7406c87a30d622d0a068c03300c20dd405580bf08860044367848100920bac57e84ff1a020d442ef84b5008e017429f81a3035a0b02030c03301ae1e7403987bb017e1e6c008866d0d9e120402482eb15fa12c41f0845f01ce018416c80ec80c3012416c8061009203442f38011090219b401980d70d9e2bf42ed84f3055e0832068c011090200cc3678afd041a00cc05f80d7002212c41f084810cda117c36786990c12012416c80d106ee01f403083cd01ce1e7403987bb0f360bac57e89ad0a72237402380cf02420a9c076c9fd07821ac4383871d01da219c429866314d103b63d385590cc6265c16440d1885208244ba40618d9e00cc0088481015602fc4e5804915fa01745cc40338022120436783c7006612c4647403381a201841e380bf00221b3c240804905d60bbc57e8073048610940e58521034200ca030c0110d9e120402482eb015602fc3cd80d70f3a03641778afd01da1bbc3788ae911be03e4080882f00c2214a080c3c700221b3c240804905d602ac05f879b01ae1e7406c8afd120220f441c85490ea6315435f40f9906e240442640ed80920bac05580bf0f36035c3ce80b901b301b4035883681a302fc05580110d9e12040248afd01a234041de8c5481a301cc3dd80bf0f361b3c008848115fa012417580ab1c9a18dc25482d901a21eca06bc2f10091034672e855b0ffe201c2e38bf6817f012417880bf0f39033e25a8958817f012417587a30d9e0044240804915ca02ac05f82d90f4e094c2ac82e3110502fe008848100921b3c0398ae501562bf43dd8897111202fc16c8866817f01c412982730ac61c1c405800d138e214a055c0490d9e00442408afd01562b9421c863481570124175879b01561e8a05bc30b1b4102ae02482d905e2022e3ce804f878201ac4a8404981b21e8c3d480110d9e035c1cb89db0b420f74315848115fa01243cd8439128e18d44e88eab000e33f403480d1019e04bc0a289911a921e7a024c0730f761ea400880d700921e9433683dd09020944184895d10b62b0c579879d0ee601a4172871d0f1e240c46a88628093035c02486cf0022120457e84370e76012400886cf086e120457e805d016e0044367848115fa03e402480ab0872036404580bf009d02ae21c83dd072e36d405584b50e4102fe02480730f7610e43cd86cf00221204561877f0e5a03e421b8375072e276c2d08303066e0cd4097813104421e74172879f034a14fc2ef84271935022e00883dd0cda18ac533865101f2012421b83750d9e0e5c4ed85a1087203642408afd0c46097c1318a1705f6001c161808b080a1f4c07680bf052a1502076c5670bad02fe14e81ad008e054425a80ec816f012403987bb08721e6c367801109022bf406c8ac30efe1cb43b9878f01f210dc1ba839707ba18dc02083cd017e392425488f9020202ac05b804f0c46097c50b811a816f0104021830306620cdc17280b6815710e461d80ab00022cca080c74f02621e74172854910cd02fe561877f0dca3a02027c65113f2126a024c6cf0022120457e80730f760364027866d07360e5c05f80b301ae18ac1ee89db0c6a274475585a1078e33f452584f5025e043c25484b508b20bec5b9815d0336010c02481e705a20c0c08083370e461e3c4c585f0820321e42a48101034a073a05fc0730d9e00442408afd0f36046422a80bf12d632a205fc0110232115425a879b01f2036403986cf09022bf4336810b078e31346928ca90c56251c64189d11d560c7405f80d11a8a001a085c7bb15fa042a08cc0730f761b3c008848115fa13d41e3810b8c6a050207cc01109620f8432980f90f360284219842281f3004424080730d9e2bf407c81bb00221204258866d07c2117c367810b09f103e60598011090212c433683e108be1b3c07c84f90232082a07cc0730f761b3c008848115fa03e431581c081f302cc0088481096219b41f0845f01b201cc3678afd0d32168417d80f9041606ee21881ba841713e45d4815c83771eec21581ba8413194c2148df3014e03ea0e0c4310377077c3d688450e1d05b62b38db507ca117a06cc0d701b202cc3678011090218b417b879d05be133c03987bb15fa05b41e38cfd086e04bc27a89d1095212d413f828102ba010c636879f0dd618dc44f87230f1e23e43d3416d8f7618dc0b6887910ce)))) (q (q (ReplayFast.packedGroup 6 0x1e743ba89131b022b343d3426d804219543bf86e504da02e2161c0210caa1dd4489877f12aa36043968773020611240298271058619643dd85550ab215245a087b7174a1de4566885e8593103c3d742c38afe0ebc5d6429d80421eb4208862f00e61eba14cc4b70f750a5659b8006851301ac47a879c850f0f442f4428187ba10e423f840082af10f4015815701c9085e2e082170a7d09fe3a1833f079a17ca139c431096213f2124c3cb11ad08b626a838c843b141c0c189ee84230ba43ce4161814a0f6c22d845700ce0fe453140a38b1618bc4ca836b11ce140c2e085b9191a2b641ee847f151a0f342f18047096a13e421c842b07f20dd40b086511496279c051845b00cd058637382c10c26033c266410f9642288476440ab8f8215ea01cc0ab0ac6154c2ad856118b600e43d48161021e3b9c44781bd0da220942cc896306ca16e41e88106821f140c53581eb021e0d7c41287b8821f22441cd839711820d7c3dd88c513362b6c4d4810e83d71a9c41d88c482db05b451d416182c23be20e0c94b11cd05863dd855318b600e42818a6b01bb15f4106403981561ea406e87a30ac21edc3dd85630aa6158462d80dd0072058405581c10f56162c62a83c709fe10c40f5420d9afa2b0a0f5c7bb0c6e34aa0e0c0110b1615842a98461002606f462a83c7020e1c343ce80710382113427e843111521f643a289551ce208f43708ba08383162c1e381070e1a1e740388461002220ec1d585f313c208f44548e7112921f620b0c8371106226c1e3858b020e05843ce8cb1106e05843ce858b18aa2b9416b813a82c3162c1e38c5502c213fc5728e49086236742548ac311262bcc3b986050dd905860088777113900e606e855318b61eec31b85610ab6158c0db81c100de00e444e889b0c522b0416c82f102ea29142d4406f8a06210c41a884100de1b445c688250b321a1c5608afd05de0bc41b184e1093e058422788bf14ce14ba01cc1c10f76316c31b85610aa6158c32a877f0eea255447d81eb007208343ce82f10c6e19543bf89550eea23ec01c820d0f3a0bb458082d710d9083603889c31ce21ce45a3420b895a134209fc2d70f3900e62b085530ac61184237846b08c61fac3ce888f05ae1fac31b86550efe25543b9878f0a0621b4331825316021b841058039073a04fc45484ad07b215ac4d7413f8c6e24641f083b30b8210d409f813a841715944878881135d07ae3dd86370caa1dfc4aa8775111a23140f5846f04130bc43ce41eb91f606dc0f58c5916020b6443541eb8c52245c473835302ea149c1f68b49114e0f5c3ea892d119507063dd86370cb233943d6419b905e26a414c403986b600e206ec55318b615842b187bb0f6e066c3d581c101ba1eec097c2e9143903761cd85610f6e0bac2a98503124e18c40db889d025e096c0c180dd10b223940d582d30b8207a45f740dd8aa626a447988a910da193c1f080dd0fed04be31885031606001c0978859122226a4454412f84ba1944154845705d21e7409788a906e637ca097c46f095a0f646e0873d0eaa30c43ec84d30fae01a4097809918be036a0efc3e50ca2116c0338099014a1f3a0e0c5030c623094175849d0e6a140c3188c251606249c0db89d7132a001c12e839d0b72070430986771216280c1be81070bda0d3c1a28aa31b7628e20e0c5b90af6070416981e4838308cc10885ed06fa14fa0cdcef90ac21edc62d82eb0aa61ee40cd8c550f761ddc169813a8337162c1e381070a0618c46128aeb073902ae2ad80ab0f6500e601c8cf2823318cc1ee866d184502ae2b087b70f7602ac0cd81c103be18bc2a9850303d609ac08c865d06be2304581883b030634cc4b68c2308a2101208cc62f0aa6158c44781bd104a046456041eb8f7602ac0cd81c103be154c32884090ac60ccc0f58375111e06f441a8a03199a258a0f5c62f0a06194432e88c10b3220ec0ba884307ba29ec0e7886c83bf18dc43487ac83831eec60f87bb0cb2154c281819b0ca202ac20486370ac618bc0e08ee706ea14ec50185b505e60e741ee81cf10be0c1c5a7869e839f097c6bc41cb8cb218dc3818654838318bc32e857d15261e244bf8a348337066c3d241bd8ac63b9c0ddc011111d066e14d87ba823711845e040ab8f7615842ad85530ac60ccc055811b0612051c327819b03be222445c83db085a2ecc50d86ad0952326414386a10e2e219c3ca8771117618ac45589a11289066e3dd80ab0236051c2a983090ac61eac28186370caa1dcc484878f0511051e2b0855b0aa6158c44288a3037a140c453899b14d62504454857d1cc502ae05587ae828b121c3ce40ab8aa619442b0855b0ac60ccc0a2867b015618a434381471dce27044128ac102c2006c4c08a4b0da9051e2a9856113361eb4029879b02821eda055c6510f76077c44488b90c560f6c055842d15522ecc3a687e311da029c5cf89430b9505163dd85530ca215842ad8563066605140ef8889117222ec1ed892d085a1d3450d87d111da1f8c186800719323bbc3ce41458f76154c0db8c1f07b605141b9892d143105163dd8c1f07b618bc2a985030ca2158c773888f028e066c41a8c2304ae05140b6c62f16ba05b20cdc62f0a0606dc135896110be097c0b18a3b02db0bcc6c541478a0618bc3dd859d132a22dc5258a3b0e62051642f85d51889) (ReplayFast.packedGroup 6 0x1ecc72d866f84120044099869708c21b443378b1a8d47118410483330d46224c5bb81088d470044175865f0da21a5c124846104120b6435186a70f3604cc56187ed12e51a9e3d9865f084a23bc3d6824f05d608242ad82e30ff51a8e33b80108d4337c433b469b895a1d2233bc677135221344238a53105d19de449884f10c62d9c41c46738716369c1c84671995e24ea337c3b70c6e101a334c50b1799101e20386548337066c573827111be1dd451a803881cb301c0728bb28cbf1b443318eeb0ad21b44331865f1015198e008868712c6166420e85b9050d197e3688a8912c61eca32ecdb50e4204a4264465b80921e8a01cc03919290cc614f8df11b120cc2329c5970a7d19361ed842b0a020a642798bda8c9729ac1434649810620a2322c323064206ba31ac57d0b0a291c292462d88fe27420a2c14513a1187619085c68c1b020c49183fe8c0f0ee419085d28bdf0f6c6038bb316e204a42f4ca49098d039609484c680ff0f641f64025804a01fc072423782ea05ec114823703462c7202ac3c900a9124625d8046847712441ce411d86060ca4192811d1092217427e8255086208ec43a45e78b6e171a180c3c719fa13d408f831f15622da41ac410382060c0217dc10305f50bf608182fc82bf040c0af449f8206127a251c10309450576081815c85ff040c17f40938206024a04ac103012900fe081803e807b040c01e403b820600ea07ec10301f903fe08180fe81f7040c07d4117822e1e72249c4930f391246248879c8907120c3ce413d827a1e72088c1110f3901fe03f879c829305243ce414b82961e7224cc4990f390206040879c821b04343ce45e38d361b722edc69b0db50cc634d83308baf1a6c36c44c78d36131a264c69b0991173e34d85ce865b1a6c19645cd8d3617322e9c6c10f75172e35b87ba8b931aec3dd45c78d721eea2e2c6bd0f7512ee25d87ba8b871b343dd45bf8b8a1eea260c4c10f750c8e19187ba864b0c943dd431b86361eea18cc3190f750c9e19387ba86530ca43dd44bd897a1eea261c4c30f7516ee2e487ba8b6f170c3dd45a98b761eea2cbc5bf0f7515fe35587ba8af31ad43dd432186421eea2b5c6cb0f75159e35487ba8a431b0c3dd451d8c921eea286c6730f75141e33887ba8a03192c3dd44fb8c9a1eea279c42d12c913ae01086e2848b098452740a9848a02a2272c62f0a390586131816083bf098c0ef43438c1e26f2045c00101150b0e32782c284ff0d0c13f44e38c5e1bfa270c58b15d51356062893c89a328b43b744cb8d0e27aa25cc6510ecd12de2ad879e832710ec0c944b38a062d62258c43d141d127615586c689370ae44d3441d8c521072246c6330e090c76319831c84cf19e4133448788762082235c63112a5119631589e288c7091438841a7950a069a22fc2b917f90ce6157833888b3140c5814449831a21420f6c2430fc900e60f68038888f10f468244438a0a2e42213c2af17d910463068a04881f18cc6b643fd8c5e34b21e8cd331a4d0f0e0068e0283eb19ac0fa41eb8a2207aa1d9c6330f79031e1588644811f023c06343af8c5633ba1d5c631157d0e7e3148ac08733163c54543778c621aba1a7c653073d0c764b6878084db140c56782a483eb164c45a415180221eda084c87505d620e2070c9f70f09031602889c908120dd2045c07701c101ce0a8879c809301cc3dc80c50f6e09b402987ad00420ccc024808b0fd604dc32a8461093227ec3bf879d12aa1be4035810903ea09e2062c0c5004219543bf872d00e6233418e40c58b2e04c43ce834f06ee300c06284710f7503165c380530f5a123413686c5101e1e4452e839d0afa03121bbc0730f710d9e5f887ba869f01cc18ec08b0f7101ce01086550efe1b9463b80210caa1dfc37280530f5a09b431780730abe0c72039c07301710d1603580b8863b0c743d5431f89661eea18ec0530f5a0c7401086550eea244c136843711a63a3c310806914d62bcc2be8d7e863b1184246865f174d09b63d983330aaa1edc5c3826c814f194c05384b9084509b6024826c860b1cb4351426d84da1ee2045c933185a022a027cc2d12661e74027879a85e730443d642e58d8a1eea0f3c4c5024a01140f382d0852f18bc1cc82f2828709340a18c2a80f30bdc14687ad0f462dac3ce807912661eb4029879b004219543bf87010ee62ba4010841100a216dc3cf428d806e1ee203cc0370f7200dc3d1829709521eb468b82e505ee193414687b70dae01e435d428d8f5a014c3d182f70f36008432a877315d20a3217bcbf50f450bc632a82ed8ee60ba648487a500422732172cd130f750a361468cd6852f1eb43dc80210caa1dfc4aa82530ee62ba44848b6b0f3a014c4998b010f3632943cf828d979601420bcc63711f100de01b80210f4500de3d680370f7611b40298a430caa2eb42328a370ee61dfc5e986010cb62424574895507420a343d1879b0f4e32945e582710642014414b8cd702f10b5e3e68d7b106d0b0e563850d1231025e11c8096853b1b243dd40738f6e008447480730caa1dcc3bf8ae912aa0a7401087af0f56103c2a886051572305a14ec0210f6e23a403986550eea244c3b98ae906ea01ac02982c311e21eec6cc8baf088e0a72161c55111d21eaa136cb8704da2bcc161865e84db094c13680210caa1dfc4aa827900d6)) (q (ReplayFast.packedGroup 6 0x21fa014cd2505ce16742ef85dd0762004450882db0052011c06a8d1d00b6136409481c480b700442ef85dd076213f4066805b065a01742cb40d58112020406a8ad114e5043631881d51b7229e4011810d023f10e44bd410d98a60da207bc18d0b6234ba073c31b0632011a06fc3c70b16269206bc43d005e2a3c1fd8cbe81a714742e585c709b604ac63c40c389060e7205ec29d002a32041ce409b853a026a05bc58b01d20d4426684df015316dc2e2409b89f6172a035c6310a06308a02dc4fd025a10e4086845314e501663a18313067e0f342e785f0807713ec07485c880371eb416982b7056a0aa42308011003615f401ccbeb0fae216443688a900da02dc38c87d880370ec42be84610022120c3d2839d0b1a2fac00d855b102100c65f581bc803723cc43340158a1a141c1ce4001801214743688b3b0b2e171c1a0833d05d60824177831b15460c6402387110cc603a418185cb0bd638dc2f8858f0d2601341ce8455097a0dd429f8669035e274c0ea80010036005c20a8adb002a1e8c6ce8c08802b06e442540098da2197c16c82ef04120bac01c80091dc20054018865111ca0e7428481ef073100c60088aa1073a19ac48786990c5619da00ac00900723354175820905de0b6432f86d10736005455187110be2011c018803b00fa14fc0d181a90152301c2168c33123100ee008803b0346150c33b403b817a20c4479882e806306b4472831301cd0056336803919aa0bac10482d900220054094812100161c841f080310cee027404d401580820bac10482d9002200ec1ee83e1002a1d0c33b403b8cda00e432f8c2700b20054315806b0076016c509407d86fa0e045b0406b8da224e406f403b8cbe19b401c8c2700b2005403580090072335417582ef05b218dc05486510a76188c03e865500ce01a401d40a9815202f657380d680d7197c315803905d60b6407b806b0f6210ec00384010a2a01a416680a880d701f401c8cd505d6082417782d90ca201aa03ec0090cbe14ec52f836115b6016e0348ac3007700e466a82eb05de1dfc3d1895515ce09e200ac00900720bac10482d9002219ec01d80310029016625f893a802b19dc328853b0c46005201dc2eb008200e466a820905b2197c0088373006219dc04d803919aa1a9a018c2eb04120b6432f8011084a19da004c03905d6082416c865f00221b442dc85c100120f2c1df85df008e01f40188373073a14dc1be83810a7219b45b086990c1e309c00582a70ced00c601c86d10012177c03e85c10cbe0f2c02383bf0b720bac10482d9002219ec1ce866d0d321824307862b184e002c01d84bf006100ee01c85c10cbe00241e58047077e16e41ce866d0bbe1b4434c860f0016309c315860900fa0bac10482d9002219ec21480318cee109400ace2d0179002e094847c801316e401c8cd505d6082417782d90cbe004436880090b3e1a2434985e1002a00ec061805b085a034c005803100d6194428a8d33080a0d64525865d0c4e14cc153833d054500c621683f901220e341ce805900620104264400b86c20e741c6800b15b5034e32f80150da2004410482eb007216e4004859f0d121a4c2f0803b0186016c1ce85370a620dfc1ee8adb0c4e01a41278af30f45016e1ce8a4916c20f741b0809100b2015c02d8c0709920104613811f00620d441c882c10a6e14e415340c38076005400485e10d261a242cf85c10b7200e466a82eb04120bbc16c865f00221b443d8843b126a00fc1ce8a49128e29841ee88bd14be011c613835101a6030c1c88c070a7202a4358819a8077005400486930d12167c01c82eb04120b6432f803b01be10ec6b340df8cbe109400880df022710b42f740df8cbe109401c8cd505d6082417782d900d702a43588af301ae01ac3b040d78c8619544708786815314bc008403b884a16e41ce85370a7214c41ee8af51426189c02d8091000609a200ac2eb04120b6432f801101ae109400a83730ced005632f80d700121784344859f0b8216e401c8cd505d60bbc00886d10ce6005401d8855057600bc3a589d2807700ec1ce4015815211d41a48015038d035e01c82eb19aa082416c87b31cba1e9c2ad825305c6201204dc79b01b22b0c31b8e4d0eea11bc34d8a7f107100ee02384410c9e0f8425f86711b3500262e085b900723354175820905de0b6432f80110da219ec124807d0be62c6c023834701ae00241ce866d0d3218240898673017a23bc21a867680131b4432f82ef041200e42dc82491636035c2f9834b068e1704023807d05d60b64008867b1706044c0b48009007633cc04d8391086a02f204dc3890062026c04f809501bd00261ae83b500120e320b4c67711de1bd428a84411d5e001a089c3730a721a8206bc62b0d3219b44cc8359073a0ed458b803a80731b4434b803900df08cc06b403980de0bbc16c803903ca0e6447f403980de121424a850b073a2a242dc839911ca05a43d2865f152200444d4803880df1eb4008865f05b208241758113073e05d4412835306c61444368869704921a54230837b0cf6174413b806f04862c6c33788cf0bd60e141c387c3000e170415d86e884ef01c45a489c30e8a255413b8b8f049e1ac447787c682271eb410482d90d46044c3d346a38cbe1a8c00882090c9e0dcc355843505d61aa43e146ab96461d1c24f46a985d6) (q (ReplayFast.packedGroup 6 0x16a42bd40c98b4a03245ad412780a61eb40648c7c8153087c0c881c50152014c3d6865b04b6118412c861f0c32188c33d848b092a1214058839d046609cc2bd81e5039a084c29085d30952134c3af872d024d09ce2d488a50b7d08ce230861f0c321a342b785c7057a172a10fc65b04b6097400381970c4618440298ad50f59064602987ad0cb6096c12e80070c22188c0c88ad500a61eb432d825b04ba095c12780c90ae9086e17a886c819318ec31e8b8510a61564425842d0191077e3928727122625fc32a85f50c7a1a0442c40a980a61eb409b80a883af014c3d6892309d204c446383370e4e25fc561829d1505073612d82590c3e18640f28b7f0426171a0e2c0530f5a196c12d825d000e25b40dec76906c238e401c41b98b2e171a0dac51d0b7e141c05585448367140c28e88e70b5e16fc28381af8a76024c1ba41a9848e15ac1a8419b8b2e15ac2e340ff81d2170c1a84067800e01d41f181df01fe019a0c3c60f07c6061a0bcc95717fd007600e87b8820b097c528401d8072007408241298aaa1eca082c1150f650076058801d01e7196c3cd401d829a02c400e87b30f46300c09a810501e61e941ed8549125903ce18480f2820b1ebc072c6371829007605887b3029a10ec1998129020a15242ad8a351cba201c07283730c9e0072082c14d02521e9c0828e5c82d315242ad8a351372201a082c3070c561dcc3bf81050f1e255424c8083185e333c5af8806825304a402887a3095a05ac3b9878f02f21e9a094c7a5025218ac4d4816901062d7c3d7416983e2287a094c1f1092a121424c839d026a0cdc39187270a92155438e897f11421edc51a839910c6075c42740b18f72321c09480b10f721a740088a82825b31c419a80110e3504a63dc82df08e10476110848e81631ee406680b105be321c238869c8163053431984370022122c5528115114a1044058828b184502c60a68437154a122c24688a3190e214c058879b02620b7c5b68866816310dc15c8089005e0ebc0584115802204362aa87b681ef143c3db40d598fe1e6a069cc9901c9033662d879e818705f462340b584fe0d4204dc01b0bd613b42f640398f5600c62ac87b2805315f45f5401b8036000e008829d013600c42db80b5089a11fc258800300522f72001c29d006216dc04d80b5089a12c4241847f0022000c2cb83c7195600e413987ad0f7218e400988390f8602de6448274816b2e2c018c29d076200c400a80928063026c14e8031089a114423f8c81016a1eb414e85c5060618e41e385530be2087c68c8801023a31e205ac09b00620a7422685c5078e0c6c55185f0815304c449140318062026c1e3829d13e617c405482471546039c25d85c4815315cc0548553053a16442b9857d08c2004428e85c70606156c45d8879016a306a054c29d0152034c25b880a8153026c1e3829d0be20de405480f1077902a61e3829d077a31e425d85c513be13f421b841e8073323418c8038813702a42c683b1073a030c05b80a9053a15f42308011089a11442418c810b96026c04986150c121ee42a8884b110a0f64342878d0f12255453e888707da20d41a98cf511b5030e1d880a90b1a035205bcc4b0b2d02a63d9829d076201742ac8eeb0b2e0054069880281270a6428085ca80b713ec30e40398b16137c0548c8c806316344f9401b8afa11845f5800580221ee2001c01b0006001415a8cbb0061006e0018005056a177c2b785dd076200441ce8cbd102211fc2cb8b99003609cc77b4005800615bc1d88011000a0ae419d803910fe32f460f8596807315bc1d880c3000a1774018800305720ec40088a73089a00e42db80f68073307c2a989aa806315f423080cc800b15bc1d8857d08c200441ce847f0f5a001403080298b2e18e42be811480070044018810d000601842308031021a1eb400180110afa00142cb86390bf900163cd805300b5000e2b78011076200a42d88003043204a42e04003800615bc00883b1005216c4018810d073a120c0028093032e1eb4318857d08c2173c3fa8beb06a61f5c03683f518c61d12001c56f00220ec401485b1006204341ce8483000a024c00180b6800b00141698011076215bc018810d073a120c22784510f5a00a42d8857d08c202dc3188beb025a140c03586fb0c9e00e2096c5cf0432357c65e40b78ade00441d880290b62178405b85b70b2e06d4094cd5f1975024e3188093000e060c65c410d8ade0ec419d40318ade0ec401880d586761eb2018c3b10ade004401485b101aa17842ee857d08c20fa4086821119a61e7c539821b089a12c42a980310b2d04361d8856f01860fa41d8856f002200a42d880d50bba15f42308a73089a04341f48beb0243307c43f410d8b6e165c07bc4b111b503562f0856f002203dc086402985ce00a42ce80d50242022431982051ce904863d4859d002215f40a685970e6618e408ac4610bf90356008856f076215f423080d4805316742b783b10afa1184008802905ce03561ce847f0f5a1e84608887f17d615242cb40cd97d6165a014c59d0bc215bc1d88011005208642e080d5077900a62f0856f076200446928029019a035607b81cc819b0b9c2ce85df0ade17741d8857d08c204540088439087a033446d859680530b9c2ce856f076215f42308011005206cc1ce859708fe03360a6805b97d6) (ReplayFast.packedGroup 6 0x289c0d841458772165c0b88a2708c60c92096c4c30b91045653681fe811f02ec3d98555022a1edc3d9803901761e8c2908b3b02d61dfc396812d060615240b840398f5200e4643800b011e1ecc01c80bb021a01e424c862b1676148460186990b3e163c1ce87a3009205ec2a487c70a3a165c53d85cb097a1f3a047c7a90072321c3d9810d0072002c03c862b0932020c3d98b3b0a421a642cf858f198615a4041843b028a0d6201cc0bb019a002c3d981290f6e1ea401c87b90b0e03cc163808f05e615240468597027a02963cd8137014a17d416640a58eae0c0c2ff87a4811f052404685590f96212c05482ab011e06fc268817d088a152400380a5045d05262ac8bd8827b18cc1ed842d12322f5420141118f8a012441740398f7203343d9800b017604a43db81150572020409e87ad0c6628b40888038827b15642368cc70f062ba42a485970a3a1eac01782c3093a2e145764115947a1e8a088c86f0876044420040bb819a1ecc05d81290f6e168429085490695030e0a4813d008d02ee3dc87a9001602ec024830d070102ee3dc87a9019a002c3d9812904661e6c2ac87b70176075408a87a301860b6c425411585f204543d141d588e605ac3bf877512aa244c0658a750a2e09c205dc7b7196e1e8c2ac823904c2145c05d816b0efe1dd44aa891304e22a5453a82e1056607543d542618e2605ac3bf877512aa244c475867f0c0209c40ba8b3104c10a2e174878284c3211c42f82b3069908ce3db82390f5a0a3423682330afa15242ac8bc90b2e17b41db879b196e0b6c09a884b0c7a101a119c28d0f5a15645e4828d0f6e1e6c16d884b0c7a28da0eac43b005e36e46c28c39037328c44c041b18eca172a0d0c59702e2199c2e541718a3a06e2093c5971231045e31083db0549045668e87a6819302846d58a4b16520ca419384ee81631404058400b819a002c3d981290f6e090c06440df8b6e037a07ec2bb140103262a48272818f027406381b104c238b205dc28506fa2d2a05cc51d0a0e16fc2e340af8792191a049c31f073901ce2e18159056203a41a884fb06260bfc5ce83b904be28bc0498277013203f202dc42b00b5017e05d80b880b70a6432680af09f1002e3d98115024e1ea406681b703aa012405480c90016210c42c863316f613ec047828b0342016c06182fd07720c8413786270bfe2c540b8800700be0b4202dc28b011e18cc3d98923011a0dfc5e18073080a10dc3e9836f111e152c08b8397161e08ba005c7a903aa02cc3d98127019a016c09882330b0e196c086829d00160afc2fa8639059b2e1441183030bfd0afe02d81d514161ea2119c0b30cb615543db829d001602cc6978233170a282a02dc0c9024e03343d98923070e0e24319808d112a04a43db82bf06ea016c31c835d17090afe14e808d0c66248c21b8cfd059a0dfc1ff8c0f147e01cc2d4861706020afc2e3405b853a161c66285490ab2165c425805b10bd0e263d4865b03a90e1e3d4838703a903263d98127019a0e241c6810d153e10dc2a480c8871b1ea40ea83890092210c65b8049108618f41428d1d04361fe21c4c38903a903261e3829d0b2e198463c80c9097613d21c4c7a90f660e24163c5870c7a0a1432a87730eea242448982c70cfd0e2631e86550efe1b94464838780920e0665b87a286ff18cc491808d080107563cd80cd0f6615543db829d0a9215640ea437d85d21c1a180c43700360c021b4c1290f6d0cde18f8e48824f1ea417980cd06d210cc14c87b30ab2049c3db829d0f560cdc11884b0824f1ecc2ac80cd06d20dfc2808433053212843d588d906fa049a1bfc7a30aaa15242ac87b7071e1eaa1bec5470f650da63d980cd0aaa1edc14e83690ad107562cb87ab078e07521b4c3c7008a03c463c83790b2d0d8617987a8866f0f1c19b8ba0824f0ae4093432986522f920d0c4fb034107560228c78824f0a64017843d17fe0dcc4f681d508be049c54c4233811e06fc27d8ce9131106860d0823286bb0694329434b8b2e2e52166c4370c5a0e741ac848907fd001600287b684530ee410d415d89f6172c2e484470b760ca4023409389f60ee402d832104520b42005c2990c9a0f6c2158bc501260e74286847f001613e45d4815c8127141c2d48092808b01141664349887a33c202dc3b900b50c96192804686470ee419185e6868f15ac3888e3703990d062be81ec81af035c5f9433f8b2e2394003433b86421bf219bc01b09e90cb62dd8d2486270ac464582ff013a28ba17ac2b119a50b3625d84b0857b13ec2e1815301d20abc1a88243049a12ec2e485c50c3e141c3da89d484e7170c13942a78ae215bc48c429f96a617aa13cc66d1ba109de18f803a84eb0914003404b80962822092c3b90b8a171c280812484e7165c2f88e37079a0732137c4fb06420a82119c327053d08a613e829e83f30ab45a887f1035a07220cec149008e0c9c25c40c39a5e18cc12b82ab169a25b40ce80c3045207e47378df0843f094418488e30a31084e0ac858b09f907961fb836b149609ba0ebc505150a22dc39b8adc839b147407381c5802a066a0c8c2430891049e21984bb1219032600d85aa81630a642e440a98c4a187c31180530f5a196c12c825d04b6095c00381c508c2064410f80a9024e11fc244839d019202c445d821b0aaa075c46281cd0006))))) (q (q (q (ReplayFast.packedGroup 6 0x63447385290a760d942cb85bf0b5d02963cf80050166140c3178ad7031a239c294857d17860d94082884912f2029400a8a3a820b18f466287a680bf002c3d181bf1586041402f8ac30efe1cb43b98bc3029207c460d41299cd21ea2082c0050cb218bc3ba8913020a06340e04105900232443fe40d5843a2442005c00b0f4608442b081b701aa2b0c02fc77512261dfc372805e81df001449487b681ab01ec3db40cd800a140c3178259077228ea051c0050c9e0f6c281862f10be09640b6405f80be2f0204bc00511d2162c2ce823d014617aa03dc0050a060a5c28e85970ad6073400a853d0a76172c02182470e223b241ba84bd0ab9002e002800b0ba201ec04b80cd0b861e8c56782e70f92001456785030c5e063429483650365033600280cd05ce16143f08deb0f1225fc56487fd10ee212a066c0050c5e20bc3fd8ac90abe1dd441a891306be1f844af40978c6e1e8c1738585195901ee00587a515921dd44898c371132084409f883080a30014281862f08560ff451d401d800a22441978bb8801700143db8503052e002c00e85970ad6073412385f704e617c42be83b709ad0076002862f0c6e19543ba8913152615f44738c290f45002e10887a280131444002c07b000a002c3d98009003a0534186813508e61e6c6cb85590f121e2c4bf875b01aa025c028855b01dd025e3d2800b003a002443d800481170034158842f13720284045899f0bf501ee3d487b30a9201ec000836880f700140058b2d001100c6099874e8013025c00580090cf60332004c09702fa00c43d98009030a01243cd85490f66156c005816b0baa01ec181879f020a1e9a004c7b30ab6002206ac00512e6002a004c03102521eb400480d50f3e30843d140d5800a061406a800a8063002440687b30a921ecc2ad8031012e06c43cd81b902fa002c1458a928373002c00281290f5a00243cf8cb7105e26a441c88a113f906c600580050c6e19543bf86e518ee061604b87a88063025c0be800b000a176c3d9858300621eda0bec00b003a21fa018c17d0062002c31b86550ee61e3c2be879f001618dc09487ad000a00245ca85b5039637bc2548cb710722ecc41a417d8016057e1768ac28253002c1f4814d0f5204a400482ee82531ee40be800481af0f4c724405d8ca206b42e0853c800b061404b805d0f5a061400482e70f66156c0c280d7000a04a43db84770016057c4b48beb06821fea0afc47700161ecc4b48ac30f8620d43ba806d06aa30d2002c1290009035e0c2800905ce316c0c2815f00120da459587fb01ae27f20afc1850f6615542a4855906d2057c00080d710210616005805d0a9d057e0dd888c80bb1ecc2ad805c818318443f78e931a3d0176094805d0f3d025e0048c3680bb01740c2843900121edc00281d3012e18cc15c815f1421025e00587b30f46087c3d2405d830a10e400487b704720acc02e802f069a36140dc8cbe80bb061402884090566002421c87b704720dd402e8651141a069404b88d10a2a1dac15180c10a690616002800b036218dc00487b704721e6c0e183c7030a1ea40798d1d196e07c41828b2e83a706c43d441c3801606c43cd8009030a070c0dfcd1d037e32da0e1c00b15861dcc39d892f022106fe561877f0e5a1dcc0a481f1165d05260a48848830b1edc0d881850f3601243d441858f2e00240c2879b0cb620ca0d8c005036206fa06bc2bb02b2035a0d8c00b0f66002416a87a7001a06c435887a5138e14620dfc1b10f3600240058ac30efe255416a83c1186d06c600482e70f4505f6675800a82f70ab412b81c315ee06ac4164009825200220b8c919054e2e2410c85cc82d3162c0a9892319f9057e0448a2d131d05264e3885c827b20244f8876309560762077c16910050026004800b1b7e1eca004c7970f6e002c07780090f7103be00580cd803a1ea205dc65106260c3c17f40398a02143425e85c88017033400582e70071002e3d1813d01de02ec6bd800a827b1ecc2ad80ef0f3602ec3d9800b007203343d185550f6e1e7c23982d50f4e15242b58235027a1c2a0a2c5b70bd504f615d85971c6e08dc02081cc8257147428485bf0a7902ee05d87b881df00e461b80cd8f66156c05d87b30f2e00e41b485970ad61564066861b077200540778e370486200a086c61f11dd03be2cb83471232090c40388110d161ffa066c5970a3a066c18d8aa3068e1eaa063c805001a213205dc7b30f2e00e4000810c811f131413e860680fb13ec2b5807d06460bfa03ec2b101d213ec49a81a9018e011a01cc7a90f6615a4094800b0f66023c01c80bb019a1edc03e80ef028a30443d685490a3a165c4f2896d027a04ac23987b8825704ac18687cf0c7628a2095c51d026a22a451a877f0efa1cb43ad8c7109a60c0c25485ff0452174a077c7b30016033405d8039011e01f43db80ef0f5a04ac0a2c5870f7103be01782b9011218cc43780ef087635bc55383a71562057c25181d300860f2c341866503fe3322095c02f00fa1edc2a4851d0b2e0b0c24e8b8508de19540ef8a370efa31c43ad8303043626141dc836680fb1edc0a28c110f5a15242908b3b0a3a165c0b889e50b96118c4b6812b008e04f463c821700fa13120a2c2b90a422cec0a28ab10a9214742cb81710256172a0a2c02f0a422cec0e985490a3a165c0d2814502e2) (ReplayFast.packedGroup 6 0x1ea409b811c88a305b440e838788121e7a0f2c36503a60a5c12b865102da05f410e83891a660e74035845b000e11446ef881680df01bc3dc41d382da074c0cb822880df002c3d182e70ca201bc074841903560e1c12b80d503c90e1e12b80d502da0fac2018d3300d60c7428385ae80df002c03787a286e30dfc22e80070132205a037c06f0422399c1c381e586e2047a002c1e50009126e31a800483230644002448f8cc60012246cc530009061e0c3800482f305e4002406b80d60012244ccd50009075e0eb8004890f192c00241b38366001214bc297000911f6265800488f723a400240bf817e00120f5c1eb000907d60fa800482830504002426d84da0012062c0c50009087610e800488eb305c002447193060012235c51b00090386070800488c7138c00244599036001222acc930009114e3bd8004889311ac00241a7834e00120cac1950009111e523800486730ce4002418983120012222c9f70009110e456800488533164002442796ae0012212c75d0009108645b8004883f12cc002441d8e5600120c0c181000910565428004882329dc002440b98d20012204c4d50009100e22c80048803249400243ff8e8200121fec7eb00090fee3fb800487f3259c00243f7889200121fac7e900090fae5dc800486870d0c00243e389ca00121e8c4eb0009003e007800487971a1c00243c196b200120e8c1d100090efe4488004877b108400243b7944600121dac55d0009041e083800487572f8400243a7929e00121cfc4a500090026004886482c7058c0024399937e00121cbc49b00090e5622180048723180c002438f907e00121c6cb0500090e265578004870f2b3c0024381988200121bfc3ab00090df65cb800486ef2e340024371884e00121b7c39f00090dae4be800486d3272400243678e1200121b2c50300090d8e467800486bf1074002435d925200121adc92b00090d66460800486af3a3c0024355917e00121a6c941000904e609c800486971a94002414f829e00121a0c8e700090cbe4f380048653209c002432788f60012192c37700090c4e398800486230cbc002430f8ada001200fc01f00090c362fc800481d703ac00243099a7a0012182c9d700090c064b7800485f3389c00242e9927e0012170c8fd00090b6e56c800485ab253400242cd9d720012163cb1300090b0e7048004857f377400242b395f60012154cdd500090a966858004854739dc002429595fe0012146c82500090a2e53580048503341c002427d952e001213bcafd000909ce612800484c300241ca42399346001207ac0f5000908de56b8004846b00244db42338b1a0012117c595000908ae2c98004845314a4002417f82fe00120cbc1970009060e0c18004843f0d8c002421b80120d5a10bc59b000907c62d3800483b3168c00241d586ca00120e9c36b0009073e29180048397149400241c38a5600120e0c52d000906fe28280048377167400241b98b3200120c6c18d000906c63188004832718a4002418586b600120bec35f000905b6317800480df001412b82a90422109c31786371cce2b0c002858b0cb219443b987750f1e244c1228a930afa239c037899504fe13344c08c97031d05ae002862f06be2ee421d8aaf14ed0526571822a828f001432885030c5e0a5c4a0859d06ea22dc4f38a4b140601dc04c89b108b60e7209ec5c30a1a09da097c0050c5e028e1ee81ce80bf001419c82af09a9002e00587b8806b0014281862f0a5606d456c400b80161e8c3cd80350136017c03d811e8137001404489c480bf001428e85030b2e0354243853b0c4a097412d837519a2001a01ac7a3001600d43cd807b025e017c04d8005159e047a04dc005011218bc1408acf087201ec281855d032e060c1e88c1d150e16e451c809a80bf1e9403d89a90f3e028c3d4830915e2229c02f8ee68147001424387a90ba226a4184822118362adc39185630b121c743c78147027a028a03dc0050112140c3178ad70572063403d412f800a1e8c005879b1252064c08f800516ae0224281862f15ae0ae403dcbe112ee0a0a01ac7a3001600d43cd810f00f600143bd811f9dce1e7a01ac0050f46002c3cd877b01120adc087812f023e10e4205819703060f4401a879f183a010c7648a871dcd04be09787a2821f001404485030c5e2b5c5f08294820b001428e85030c5e16742cb8c17052e043c29e400b80161ee206ac0050a3a140c3178597052e005429d8a3b0c4e0dd41ef856c819b0014317850d063e11fc1ee8370814b35a4002405f81aa0012005c00500161e8c02f851d014a05240668105159e05ac11081310ac62964425416b800a14740828acf1dd1041600285030c5e0c3423988490c7a2b244c388130eea217432b891304b2189c34283df0afa25bc47340cd800a18bc0b5879f000a2b3c0828375019a0bf20b5c005061a11cc42488011592063428988e6829300144948b5702921e7c00288c11dcd04a6186812910f905260028b570a3a140c3178ad714820fac1ce850d07ba1bec235800682530c342af8870814b0014317808d196e02940948923159e22541ba81490215053618888708293001428e8503052e280c05e4129800a1ea40948221026e077c2b189fb14b211845c28eb9109502960028cb7011a18bc0528923159e22541ba879f020b001428e85030c5e)) (q (ReplayFast.packedGroup 6 0x29c20a8423047e251426e84db0be5013e027804901ee176c0328051001601240be843b06b230e40ba8415032a34cc194840a80cb01240a381bb069a03e2027c7b901ee002c032804e81531e0c3c7827480cb0374135816d0092022c00683eb06ea016e1a08b45065d013e027857d01ee01240b6808b028e00341b2805b0872047c0be83bf0301016e31b8a29186d013e07b804902da022c0a3800d015101263cd811900921ea40278065079611ac000816503b2047c02d806518e6013c07480b905de046413583cb08d605f41ac8b45073a2b6c10480170121059600080a88233013c08c806482c731ac3fd41618ac21fea04bc16d06ca15ac2cb81bb083e121a032c79b001601243d4816d009e017c032800b0f72008432a879f0ee61dfc0bb8bbf15d22554138856308c218143d582cd0591019600580490f52002c135805b009e05b402f8065027a025c18880a987d6047a032c16d009e017c02d80650376047c11781f10ca205b41b28359082a0654699839d000e143420d406582da017c0b083eb00ca02a42af888e80cb0d9421083eb004219440b686551496058c31385070a1a0ee416d8a6f00c90586010865102da0d9440886550eea244c0b084211496058c31385070a1a0ee416d8a6f0ffd058e1ee8d33058e06ac20a81dd073905862be81f1045e23ac1ce812f0ffd016e02d879b02c201243d48ac30efe1b941a2820882c3013c02d811986ca05840ec822b0f4604641ce4161809e0f2c23583eb155a04a61e5834300d50336328816d06ca0fac0e780cd06e9016e02d879a82230a5c094405b801601243d4805b009e05b402f81108253058c1ce41119df21e7a07cc65102da0d9414b8475050e073c20a85b9130203360b082da80cb158c42f405b87d615f410687b8809f013c0b6811d01f2122c172811300b60dd40898011023e0f2c1728cb30a3a0d9411b835b0472067c18f80cd000e019439040f98f3603e40888129004219543bf895502ca065c4ff4165804219543bf89550a3a05940cb8901163d065e024828882cb0d9411b835907f205d46998271049e0fd2094c1110ba214740828129023e0f2c0b68365046e06341a0834b04560b6c1ee86fb007904a628e8105026e0442082c16d020a100c10e8d3307ea0974187410586b20fac0be823907ba2b6c1fa801702ca0412088c1290a3a04443db814d8a42123a088c17d07d60d640f583dd15b60fd400b816504f604165128b0681f310a41f58425020a047a054c51d06ca23142b58597083e005414385cb0a7607ac25e8374809f03dc0278113002202a41d4884a815303dc02780a9022600443db82eb0abe0a6c43840a98f3618dc054817501f220bc088828916c9044e1f583bf06ee08ac1ce40f98f460124128828915e502a63cd83590022122c1e5816d0f6e0d2c1a0822b05b602a407c882f02220a244248af305b21ac207cc55f106a2214024885b10e20c2c16c885e81530f7421580f8809f03dc054814d009e044c273819703060f2c4d481a703860f2c0b683650c9e0b2c18041a782da0d94003888504ba28ea027c0f701520534089804f0f4a26a41e5816d06ca069c51d88850387158c40341a7968a05944c08173851a047a089c113030625b416a411382260fac115837702fa05d41ce8a6502e620bc7238ac2815303dc0a681a70f3606340ba80a9105e044456182891c8d02a60ba89a9123e06341b283cb02da08d441c8a3b015220cc0008c42834f044c0c687a502e726a416a883900d21a420a6c79b01ee0dbc3db8359029a057c09b414d86de1edc1ac83cb05d6321c16f81330f5205b41b280a90abe28ec4ee87a6826f157c41a404f826e109c21483eb084a013c556413786ca10a40b681ca825319ec08ecbf50015034e06982cc822f045c3db409782da100404b40f781ee1ee2080c58b173613e41e6810081ef002c07b81751969046e2c2820c822f157c3d540f782da08342be834081ab19e41fd406f923a1e9201ec449000d002e00587a300de00f43dc40a38556102201ec03d04ae035409b8ee708a100f60518137007a0146062811e807b028c09b82570ca20d9401e8183035605cc07b811d15862ebc0a6846103c6078402885cd04d903de0d581830f3604dc2eb82570ca20d940b68cb7058e069c0ee81290b9a0e74136811708fe115c21580a71752011a01ec79b014604dc01e811b036e2b0c3bf87750e5a244c0a68bc301ee376443e414d8eea244c0a685d51bb221aa01ec79b014604dc32c8365196e04a45618775122600f44a58420807b109c12b816d13120a0c3cd811b15861dd4489877f0e5a19640b6867f175e11a42be846108f2001c44a8375007a159413089710f5100f6213836502da070c0ea82570ca20e7422d8817052615142e682150086083c01e82068237046c235879e825304a409bc16d07d60d6410e8403084e34cc035831d0ae616ba051c2570ca20d9414b81d3014634cc09b806b0112026c1568abb06e20dd4501839c81470d7412b865106ca05b40c181ab11ca05cc05283b50b82028c0f4413786ba079408e836503a618dc32c865102da34cc035811b15861dcc3ba878f12262ebc54984610afa103c0e7842b06260dd429d85b50ac61a7c438830710bd046e0b6838705562b0c40087750baa25b448987ff02360c9a08ec79b08a2) (q (ReplayFast.packedGroup 6 0x89407740618046003c17b800500b61eb431e80610136204443f822116f9018600782f706ba336a011c00f05ee06c4002805b0f5a005c3d4802300c221643fe846d0442077c19a83030ac21edc39f83650b2e049c139884f09ee0212030c05b0f520bdc5648773121218f449b8bc30f4d008e65b82f6801f0bdc0d8805b002e14740c6805100c206c40c6804f000a0ae41cb83ab033e001c201800f00460e3c21f808f18ba096417e8202811f06c41b28229075a020406180db1bf6105c29d4061800a1eb41b28a7100c218f432a89bb011d025e002806e80b70bdc17582f7002e016c04b809d0ffa1cfc043810a813b18f401e87b9013711bc0d883650caa28dc5e9857d06a6073a04bc21105ed023e11481cb06a615f42368bd117d1016e17b81b1000a0d9416982b5031a013c02d82290afa0d4c108808f109a216467c87510f89023e02780050afa0b4c31e87b9198a28dc430408b830a0702043c5970ad60d1c18682470399021628e80150ba5014628e85bb00a1005e00b807b800a16f203bc7ad0f6e0a3c3d4406f80f21ea200bc04905d600d2005c01700150196002836080b706c400283970756068c0cf8935000e117c2018085071e008c21f824d013e036a024c0490f71013e0d8818d06810126675803d800a1eb201ac15f0f45005e1b281708017193c1b283730dce0d02002c0170016001200ec011023d002e005801d047204a2002c097002e013c00583cb003a194401a800502e500d60058017003a05b4045804f012e0f2c01a83750472016a01ac04902da0d9421780c11475007632883cb009205b41ee848514ce0fd41318065000d005e00b800b0092007401e809b00f60dd403788ff009201ec037851d00ee0b6c044816d080a330c1ef830103b200d203bc04901120f2c0b6836507ba121437d83f5089206f4003406f86ca08ac0da4065810e06f201ec01d170a0bc43d1401d802e147400583cb009205b41b2842f07b60b8400e82cb00790076024800b003a0d9421783db05c205b41e58a3b00ca022c51282fa803b05b424c8648802f019400580170022044c00e8375023e01242458439061200441d7816d06ca01bc11c834106c626040a7406f809210e40b6839b0c5a001c1db819f02fe029a00ec0490016122c04583cb02da0d9451d83b30c92251413282fa802f01bc00583cb009205b41b2842f0c9e0f6c51d82e10b5a005c0058049085e034c03940178016005c024842f01a6019404583cb02da01ec3d1801d0bc60d7c03b839d04561a6417d849880ef05b424282fb0c910196005804900ee31cc047843902b2019423e4097801601240be843b06ee0e545b0839c811f01dc0478097001614740008105023d025e0058c730a3a000404583cb00920d94070823704120dd41af8541007e14ec1e78219048216fc0738047073a13042e4408f801601dc63983cb009205b41b2842f1476025c04781d904560e7424284bd0072251c3248721063603ea047c08b00160f2c0b683650d32389424a839d0b7e02e40b7857a80ef002c000804900ee122c21c81130da6056423e84ff00662d8470580fd023d01de005800100ee0274085808e813b012421780d300ee002c000811e80ef025c005809d03b208ac0378049021e00041e5816d06ca10bc3278a3b00ee0e741348a4902fe033204ec0010f6e0124070816d06ca0d041b1814f130201dc3d289a9136901de0248077085e193c04e40cd93ca067c053c5cd041e303204ec4a1155617a204bc2d90015023e63d87fc802f012421783db05c2005a045c00b099e109421483eb00e72ab4014c79f0216007636b848e802f0d943278a148017007408e80730116002c014804f04d6005c0248439023e05f4081860c8053007408e808b001609ac00b804f00521edc04785611021023e2b087ff023e076c0ba8358802f013c28e804906ca165c472853b011e0dd41ac801702d5023e024842f014d00a6005826b011601cc08e801d0a3a01240b6836504be04bc19083b9005228ec36f80b90b9213140f3809d1229022e08e804f003a336c28e816d06ca165c14b81bb08ea239429d80150842075c066800680e70474027801d00920ac4074808b087204f42e1815901720d4416d860d011e01cc0448458811f0124158804f01aa0522045c7b9003a047404b808b001603a40478021009e1edc2b08585198a1ffa047c51d06ca0a5c0e2408b81d205b4024808b056214741b2825f025e0ee419d8a2f013202740478cf6812f047400e80d5012e013c08f40d587d608141ac405183460daa00bc017033100a61dc851d009205b41b285970a7614f4014805107ba035406e86450876104c2e9402986ca14ec024816d01c208dc4f2802906e903760b683dd04ce0354170800680cb0c7c23f84f8805338cc51d401d81ee007401487b880a305b41b281108053002c027826b0052336c0248439009e19440b6836508f6029c1ba85410a76016c0d685df0bba006c4ec4029801600a408d87b68053013c135816d0052019402880a786ca0a5c0278651009205b405083db08460b845258457076a0e740cc81ab12150196027826b009205b42178051841a0dd42be805a805301240be843b07d630e4014404f80920384062401d8f72012407b804f00ca00740284065809210e4328816d028e06ec23a80a107b6) (ReplayFast.packedGroup 6 0x343fd802d013a31aa016c01d000600343fd8561000a20dc236865906f61edc0a088391b821cf43aa878300fe343c33e83a107761c7c10d401d803a00b402a8051000a27d400a8c4280ab001400e87ad00c200b402880150f6e015405e405b859e1efa02ac00500421eb402d8a5b167a28d2028c097003b00743dc404f8ca20d942dd80d0803b00743d1803d08ee00146ce8ba6804b2dac007401d800600b4002804f003a1e8c0288015004a0302028c7a3000a1eb4461879a809f000c19c803d009e1e8c012c3330026054c002802504a604fc2ab404f867211b43d18ba3165500b601687b90f4625a401e402d800a0bcc3d480490006054c028813f0f4600b4447801d0ac62042016c02d009e2caa016c6590c6e00145d78ac308c21dcc09d878f005a2012028c04902a600140018339027e01443d187b905e6004c09d87bf03161ffa028c005113a20143bb813a809f046c32c86370caa08345d78773074616042338ae90f1e1cbc25789ae803b06941b4805f07860abc1ba86111c020e0400e402d855e0ffa00ec2b31b3d003e16b889c8017323421981008007003c001800b19ae0542008c2e50a3a0f2c240831f09f20cb42e5400b801e000c00582eb00220f2c0c98365084a013c0ec822b003a1474172805105be07a40168033000e100c1ce8481063e172447b867501ad00ce1e581930df608e2016c18d06ca096c100401d8006002c002800f05d6023a005c00f0006004400582e500aa00740168063012623dc03b803307a60bec00782e500aa0f2c0c9800509261a6411587a9073a0bcc18f83a51c9100ce00780030016001400e802d05ca015400887b70796064c01984930d3208ac3d4839d05e60c7c21e83a509f101de17283cb032610a405586b280c700b400887b7180600ce00287ad02c200cc2b087fc806702b4443402d85ca015428e80110796064c1b28051005a024c19588f70cea12ec2e585bf073a12040678e4909f20f941e98391070a001c0bf834a805b0b94028800500221edc02a819306ca00b4075822b026e0bb400887b700aa157c4fa839d146a34942408033110900b6172842500221edc02a851d190a0f2c02d802d1092213c1118905060601da016c05b05ca300c162800500221edc3d6802d148a221a016c425000a1eb428e83cb106613c411183d9146a24143b9830315d21724254840c803b003c001800b003a00b427382e500aa024c18182090f4603340318886819b007400880c3800a030202ac3cb0326076464f402d801e000c005801d05ca064c1bb809301ce0c640ad83c9005a3b241a0823909020cda016c09305ca14741b2812b0a7a0e742bc8316803b082417782e50a3a0f2c0c9800506ca01441af8c8d01260c6c073824d005a0074075822b073a120418f833d003e001c1f28ecb07e900b61c8803f005a0152049c2e50a3a0f2c03bc5c90172024a02dcd0300b5002e002800f000600440058076811f004403b401d82fe0a52005c00f0006030c00e80110326002c25382090022001406082d90f6e023c3b9877f12aa271c44388308187003c00182090022064c3db80c302b20b6415d80cd163e08240698c3f04aa0b8c09b40d3800a125a066c00506ca0e4421e802f151e038c04a40c3800632143cd80050412026e06c8b0c80071ee4007809b002a1edc0018cd6817b1584167881480a704fc3d340038136147400181b1001e00141b2818d009e014411483ad00a60ae41cb83ab033e001c2018019071e112c5ba4053800a003c001809b017a1eb402781b106ca063411483ad06a600543db8a7100a611dc2938a5b019a0e7415380c2819b001400a87b70a3a14341f0844900b6030e2af89f480a718f400287ad03620d9400a87b7093633145e182dd00a61f1a05ec04f03620d940c68229075a00542e182b505ce06cc6eb80c30b5d026e04d87b8814f0014053409b800a026c053ccd90f59026e3d28003042200145e18c1f11e6217200ac597053a00541e3830d020e02f2001c7a300061ee4011cbfb0079000e002800f0046029c04d87ad0f52014c3cd83a5019a00143d687a900a61e6c66d8597053a0d240018660819b005408f40c381ce02e2060ce9f100902ae1b285bf0a0e08bc055812a814f00142de809b80461e8c04d87a5190a09443cf83ef1261027e241823a813b162c5f983c709c2041c11d409b8f46019603287b8811f158469f406586662e0401e40358b160f1c11e81bb0be5008e0078023006a023a00ac01500c9023e0478117002b182c1b28597053a0f0400a408f822e019628e83650b2e0a740d7406193d220ca011cc85004601940bc80051769016e28e836505320dcc0c38c008047003c011813f0f461ac401e80259a961e6a011c153057610f401780e3004a001c0bf8b26802f113c24f400f801e0bdc02d80170a3a008c03084cf011e21243fe8135044215842b189fb04fa1eda047c51d00c2133c3d4813506da2962042c3cb0a3a0d943db8c67024e068413b4061800a1eb42378365084a0a8c0c687b706960d4c293806114e221244278135044605e40f9884a80c306341a58353000a0d9415187b70f5a11bc1e581b115921dfc3ba855f0e5a23ec1f683d708920fd4320825d000e100c4388e6d10bd008e0078c8705ed003e00782f700b6008c030885910921ff42ec8135113e)))) (q (q (ReplayFast.packedGroup 6 0x24402b84f3179e128c005837d0e521e8c0ba8be2805b000416080231a61004e22a80690006004c3d1402388aa01a4166800304861e8c00985010ad6008c01c84bd0636348c279402397ce128a009cd9715de1e32001c2110f72000c0098019004600a601587b680470ccc23d8bf3078e162c2418bab1c9d004e1088012803b10dc491808d06ad004e3dc80010aa6000c3d180130f3e00040a982bd003a34c2009c153066600a4009802b0f6e0f1c2c580231c9213fc3df87fd095210c41f988068057153400040238666004c0a981ed078e162c2be802280530004014880502d234c2014c00102a634c40f683c70b1615f400d80238466085c724839d041a0c7a00ec001055e07b42c58243046601641a840198aa6000200bc16d02fa10ec04182f90712104200acaa3028a011a001c13f00061ee4000863908da19543ba89131775004630d860b04e5000e00187ac8017111c0f8808a800708440014005837e0e72001c7b902fa1e8c1e880528003000c005800100220054002814d023d001600282eb0b7900460018001002a002c1e5806b04ae064c1758651000a0d94201801702a20064156843d077a007403a83e70602001c00882df03560cc200ece7502ce02641804019800a02f200bc01d0002002c0c9840306ee110c00183cb00d6095c1758651000a0d9400b80230b7a013c16f80290d3208ac019801880530b7c156819308060ddc2218257079619441b2868f060a07bc00380990df60a841ce857f03e9008e00a800505d61eb41e5806b07ae1e6c02d83f1186223ec3ba8ac30ac2021200ec001190e002a00cc00703d20c0459a401580460072000c001000600dc01180730015000600c8001000600dc011800b0796064c00280150f5201e460f843d077a0b94027801102ba0f9c25d8a670392011c00383c9043e0e4a00cc001000600dc011800b003200a4002802310661fec03c856102a1006621480050796064c328836506ee0d0405f84151496001c1fa83e5073a1ea460f85bf03f615ea000c003006e008c0058001005a047c00082b10046001417780150076056421e86d3007a00ac1e481570726006404a403d8ca20d943a18351049606b4107853c80771e8c0008285000a2dac74f80c6806f00141b080030016064c02f8001023e002c0018377006e03a463980b9007604f41ce403b80160f2c001803718e600ec07480b9005a0ddc00286510f3603640c9805f000200f40858b6b0ff500f60c9800506ca20dc1ce8af3049e115a01bc02d000a1e6c31b809a805b08240054015832619441318b4507ea0d041f282388017000c005802d002a00dc011879f007a0dfc0208043067e042a021c2ad04ae026413782fc80830dfc156825703620d94213839f14f207f459a8006807b00dc0028121000a00dc0118c1f10023ba40118037000a307c40086590f5a11dc156865106ca00f40bd843d10ea0f645ef856100d21edc0ab816700ba2af201ec023006e001460f88010f5a16cc2b0887502821eda01bc37f04ae19443dc803701d210640318e2c806f18dc01e8023055a095c477865908ee00dc34087830f1e010408f858b048e0f345fc85f0808300f401182ad0f3e18dc32c84770d02158c3c1878f006e095c477804106fe02cc0d8865106ca16cc4428245014222c40334037855a196412b88ef02aa01041bf865103f200f423b80a90d0100563dc8003001600b401b801d0f3e005400287ad0f3601b438a4037814e1ee200ac015021500b600581b1000600b404082111cea060c011879f06fe0ab401b82570ca20d943d48123033a15843db8597009e14ec0238007013207e43f8818f0706012c02682cb0ace17c201bc00b000a08442de402d8016001417982110f51007612b81b10ca20694051832505560d5461e400b805a000c00e800500161eb401b806f002a1edc00a8023023e008401183bd0ac2089c4034037800a210c4198037002a1edc0118160805b002c03d4023818a00bc1cc400b803a000c005802d0f72008c00687fb00aa2a72016c00b003a000c021802d001a012405d811e8093003408f81590562162c0dd823d016900b600280491cce00b2024c00d1559010e0058003003a00340028049077a010c03280bb0f720304038847717821e2453e8da30aee229a021c00d0ff6010c05d8c6a808700343fd803518d500b65b5889c80170074001800d005a052c005811f01d20ac4328819b03520432005c02d003a000c3d180610f72003408f865902960ac41998651050a00141b280510026002c1ba853b00860bd45fc827f10561e4a021c65106ca150429d82190562091c2f088ef0dea1844197400b8562003405084330016010c3ee40618f721e8c016801d186e000c006806108da2e8a030c003050a0014028ce41018d00b600e8003005a1ee4027808701d2052c158800d00a2170c07f8c370172092c04f80ae80a30154043806108da01445df8c3680a3021c158814b00a201843b6800d0f6e201c61b8bb11815018e0d58b1880c300340614055810e00340b14051886a0322016c7b9003a000c0168051013a00f408583bd0c6e00343db8807165616145d88a9280a300b432c8637003a000c006800500a211b461b8bbf178226cc3c180a1086a1e3c1b3405180060034002805102820302028c00501ca224a016c01d0006) (ReplayFast.packedGroup 5 0xa002c02b0016003c002800d0f4600540034005800a1eda007c00b001e00042a680070f6e004c012401596d6006440240138002000c0dc86d1057600bc121829f15e9002e0008003001600462a681508017000c175879b0002000c0058209001e036463983cb066600ac3db81b909120924008846101ce0de42208747093e11342e48615058605d40098a5501b20a4441b401391260e9c08440118a02000c63983cb03720052007c001000a34c2005c79b0062001e1048002800b05f400183cb0da206e4232814f04f20012001c7b9001600042a68001000e004400783790f6e001c21e800317e60f1c3a38213089a29ca007c007087a1edc5f983c70b16003a008c47b0f6d002e00580230002153400087b700220de401380130002154c00080030f5a1edc0088379004e18e405b8806804f001c0f6801b004d003e651801b001d009e00383c7006a170c00180df03da0afc6468217007e39240e384908023001c2e184310532301407380390162141c1ce80110f6d008e00080230cb218fc5d640238016000c23b87ac801f2a8c5d0400b800e11ec0144007800e1ee2004c43b02fa118a003c001000611cc00583c5000e0024007801f99760002007c19103122e4c3db40098032001c004800d000611cc3fd800f178e2012007c0010006001c004800d0016201c1bc817d0876003c0008445001a000c2a6828b0f6e01f40dd400f88e6365c3c5875b04160e2a004c0190002002c1e280070006002401187a50002000c0038189005e0aec239800b078a003c5c987b715ea090c2b5801f115e04540ff86190c260bfc540812505a1003e32c852f139e246a004c00106f202cc1bd83e902fa0e342228009100e1ff451a825114521dfc2be8955157203d2005c7b9000e002c000800f19760adc21a802f02860fda007c003001e009600c8022802b0924073812d0029008e3fd8b6b1009003e0008003005e062400785011a62007e00082bb001a090c2b582ff064607fa007c001057606dc675854d106e031c3db8ab50486329a005c453000210d41c6855307c61fea003c001000e0f143cd800302662c22003c7b9000e000c16980010c72261c3d340078006008c000801f0016000c23982af001e00946ce854d0f6e090c09c82a9000e098c1a780ed01d2375c0ba851e804b1f0c000813300da18e4585401f8016000c0118001085a1154166817d055e00940488281004e0aa400f83b1045a090c1ea402582da0d3c531831501d22f3c263400b8006002c01287a28017000c00580238f4600046bd80138aa61efa005c02d08aa01a421682cd02fa05b400184730046004c15287b70a02)) (q (ReplayFast.packedGroup 3 0x153400080090f6e11ec6254009800215340008553000e0034015800f0f6e000c00481b90f460ff436b8461026a000431c89fb1d8a101a007c02b0f6e002424c83fd0f4500263dc80010a9a00042a9800700120036044879f0017000400387b70756074415c897708e1002601580030012002c3d180210caa176440986f30efe1dd43008955122609c40fb80ca8017001c00087b7002e312a004c0010aa2001c3db80090f55001e00182f30f3600040018007026218e45844007800e002c00e800480171e6c00080030c7231f2003c0f30007000c3d440058f56154400040038002312c00080050022000a002c00505d6) (q (ReplayFast.packedGroup 2 0x4420e85e5001a08c4558839d096a001a001c02b0005001e258800680230fdc0034001800e0744000400f8756001a004c00905d100366c6800c800b18e400040038012000c03c801f0012307c3db8005000e0a74022800f1562006c5d0400f800e000414e83c7087a03c427a829906f100363d680098002) (ReplayFast.packedGroup 1 0x2b00321e7c3db800303620014007818d014a0004005848d00d20a8c00481cb0f72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482594 : (runProg 6 (evenMask 217) (s2482594,get4 s2482594 0) p2482594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h28 h44 h52 h58 h64 h94 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2482594 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u94 Z1116 94),Z2166,(R u57 Z2925 57)⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,(R u94 Z1331 94),Z2358,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R Z651 u69 69),(R u94 Z1552 94),(R u57 Z2490 57),Z3515⟩,⟨Z897,Z1849,Z2762,Z3868⟩⟩,⟨⟨⟨Z180,Z4009,Z180,Z180⟩,Z1193,Z2218,(R u121 Z2942 121)⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,Z1390,Z2378,(R Z3234 u64 64)⟩,⟨(R u71 Z742 71),Z1592,Z2587,Z3613⟩,⟨Z948,(R u37 Z1911 37),Z2794,(R u3 Z3901 3)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4030,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1225,(R Z2272 u124 124),(R u57 Z3011 57)⟩,⟨⟨Z574,Z4160,Z574,Z574⟩,(R Z1444 u124 124),Z2424,Z3263⟩,⟨Z788,(R u94 Z1635 94),(R Z2644 u116 116),Z3710⟩,⟨Z1001,Z2050,Z2839,Z3941⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4056,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1276 121),Z2329,(R u57 Z3116 57)⟩,⟨Z596,(R u94 Z1534 94),Z2466,Z3324⟩,⟨(R u65 Z840 65),Z1753,(R u60 (R u52 Z2665 52) 60),Z3780⟩,⟨Z1060,(R u121 Z2102 121),Z2889,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3992,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1158 71),Z2170,(R u121 Z2930 121)⟩,⟨⟨Z482,Z4108,Z482,Z482⟩,(R (R Z1363 u19 19) u28 28),Z2366,(R u94 Z3193 94)⟩,⟨(R Z678 u30 30),Z1560,(R u121 Z2525 121),Z3564⟩,⟨Z903,Z1859,Z2773,Z3876⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,Z1209,Z2222,(R u121 Z2977 121)⟩,⟨⟨(R Z540 u67 67),Z4145,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1421,Z2382,Z3241⟩,⟨(R u71 Z749 71),Z1598,(R Z2591 u116 116),Z3617⟩,⟨Z956,(R u101 Z1934 101),Z2799,(R u3 Z3909 3)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4035,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1229,(R u37 Z2281 37),(R u121 Z3036 121)⟩,⟨⟨Z578,Z4167,Z578,Z578⟩,(R Z1470 u30 30),(R Z2433 u103 103),Z3298⟩,⟨Z795,(R u94 Z1644 94),(R u60 (R u52 Z2649 52) 60),Z3718⟩,⟨Z1008,Z2055,Z2850,Z3945⟩⟩,⟨⟨⟨Z440,Z4060,Z440,Z440⟩,Z1282,Z2339,(R u121 Z3132 121)⟩,⟨Z626,(R u94 Z1538 94),Z2473,Z3337⟩,⟨(R u65 Z849 65),Z1757,(R u37 Z2710 37),Z3829⟩,⟨(R Z1073 u69 69),Z2117,(R Z2906 u116 116),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3997,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1167 71),(R (R (R Z2195 u11 11) u35 35) u44 44),(R u121 Z2934 121)⟩,⟨⟨Z487,Z4113,Z487,Z487⟩,Z1368,Z2370,(R u94 Z3200 94)⟩,⟨(R u94 Z694 94),Z1583,Z2541,Z3570⟩,⟨Z907,(R Z1869 u116 116),Z2783,Z3881⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4018,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1215,Z2254,(R u121 Z2981 121)⟩,⟨⟨(R Z545 u67 67),Z4149,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1426,Z2409,Z3252⟩,⟨Z770,Z1603,Z2632,Z3635⟩,⟨(R Z966 u67 67),(R u101 Z1939 101),Z2804,(R u3 Z3925 3)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4043,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1239 57),(R u101 Z2310 101),(R u121 Z3040 121)⟩,⟨Z584,Z1499,(R (R Z2456 u44 44) u64 64),Z3305⟩,⟨Z799,Z1657,(R u60 (R u52 Z2655 52) 60),Z3752⟩,⟨(R Z1020 u116 116),(R Z2059 u103 103),Z2859,Z3954⟩⟩,⟨⟨⟨Z459,Z4067,Z459,Z459⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2343,(R u121 Z3142 121)⟩,⟨Z632,(R u94 Z1542 94),Z2478,Z3433⟩,⟨(R u65 Z856 65),(R Z1763 u97 97),(R u101 Z2732 101),Z3854⟩,⟨Z1077,(R (R Z2141 u44 44) u58 58),(R Z2910 u116 116),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1174 71),Z2207,(R u121 Z2938 121)⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,Z1385,Z2374,Z3205⟩,⟨(R u71 Z733 71),Z1588,(R u52 Z2557 52),Z3578⟩,⟨Z911,(R u101 Z1892 101),Z2790,Z3886⟩⟩,⟨⟨⟨Z293,Z4026,Z293,Z293⟩,Z1221,Z2262,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44),Z4154,(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44),(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44)⟩,Z1434,Z2415,Z3259⟩,⟨(R (R Z780 u8 8) u15 15),(R (R Z1631 u28 28) u64 64),Z2639,Z3670⟩,⟨(R u52 Z983 52),Z2028,Z2833,(R u3 Z3935 3)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4048,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1268 121),(R u101 Z2317 101),(R u57 Z3106 57)⟩,⟨Z591,(R u94 Z1530 94),Z2462,(R Z3312 u124 124)⟩,⟨Z803,Z1749,(R u60 (R u52 Z2661 52) 60),Z3760⟩,⟨Z1032,(R u57 Z2067 57),(R u52 Z2872 52),Z3959⟩⟩,⟨⟨⟨Z472,Z4073,Z472,Z472⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2349,(R u121 Z3150 121)⟩,⟨Z641,(R u94 Z1546 94),Z2484,Z3458⟩,⟨Z879,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2745 101),Z3861⟩,⟨(R u94 Z1104 94),Z2158,(R u57 Z2921 57),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u94 Z1117 94),Z2167,(R u57 Z2926 57)⟩,⟨⟨Z479,Z4105,Z479,Z479⟩,Z1338,Z2359,(R (R Z3183 u30 30) u58 58)⟩,⟨Z652,Z1553,(R u121 Z2516 121),Z3548⟩,⟨Z899,Z1853,Z2764,Z3873⟩⟩,⟨⟨⟨Z181,Z4010,Z181,Z181⟩,Z1197,Z2219,(R u121 Z2943 121)⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,Z1391,Z2379,(R Z3235 u64 64)⟩,⟨(R u71 Z745 71),Z1594,(R Z2588 u116 116),Z3614⟩,⟨Z950,(R u37 Z1913 37),Z2796,(R u3 Z3903 3)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4032,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1226,(R Z2273 u124 124),(R u57 Z3012 57)⟩,⟨⟨Z575,Z4161,Z575,Z575⟩,(R Z1446 u124 124),Z2427,Z3292⟩,⟨Z790,(R u94 Z1636 94),(R Z2645 u116 116),Z3713⟩,⟨Z1002,Z2051,Z2841,Z3942⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4057,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1277 121),Z2330,(R u57 Z3118 57)⟩,⟨Z597,(R u94 Z1535 94),Z2468,Z3328⟩,⟨(R u65 Z843 65),Z1754,(R u60 (R u52 Z2667 52) 60),Z3816⟩,⟨Z1067,(R u121 Z2106 121),Z2895,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3993,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1161 71),(R (R Z2191 u35 35) u44 44),(R u121 Z2931 121)⟩,⟨⟨Z484,Z4109,Z484,Z484⟩,(R (R Z1364 u11 11) u28 28),Z2367,(R u94 Z3194 94)⟩,⟨(R u94 Z681 94),Z1566,(R u121 Z2529 121),Z3566⟩,⟨Z904,(R Z1865 u116 116),Z2776,Z3878⟩⟩,⟨⟨⟨Z185,Z4015,Z185,Z185⟩,Z1210,Z2250,(R u121 Z2978 121)⟩,⟨⟨(R Z541 u67 67),Z4146,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1422,Z2385,Z3246⟩,⟨(R u71 Z751 71),Z1600,Z2592,Z3618⟩,⟨Z958,(R u101 Z1936 101),Z2801,(R u3 Z3915 3)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4038,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1231,(R u37 Z2285 37),(R u121 Z3037 121)⟩,⟨Z579,(R u94 Z1474 94),(R Z2434 u103 103),Z3299⟩,⟨Z796,(R u94 Z1646 94),(R u52 Z2650 52),Z3719⟩,⟨Z1017,Z2056,(R Z2855 u103 103),Z3948⟩⟩,⟨⟨⟨Z452,Z4061,Z452,Z452⟩,Z1288,Z2340,(R u121 Z3136 121)⟩,⟨Z628,(R u94 Z1539 94),Z2474,Z3339⟩,⟨(R u65 Z851 65),Z1758,(R u37 Z2712 37),Z3830⟩,⟨(R Z1074 u69 69),Z2124,(R Z2907 u116 116),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1169 71),Z2201,(R u121 Z2935 121)⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,Z1375,Z2371,(R u94 Z3202 94)⟩,⟨(R u94 Z697 94),Z1584,Z2548,Z3572⟩,⟨Z908,(R Z1870 u116 116),Z2784,Z3882⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4019,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1217,Z2256,(R u121 Z2982 121)⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,Z1428,Z2411,Z3253⟩,⟨Z771,Z1606,Z2633,Z3663⟩,⟨(R Z968 u67 67),(R u101 Z1940 101),Z2805,(R u3 Z3927 3)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4044,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1242 57),(R u101 Z2311 101),(R u121 Z3041 121)⟩,⟨Z586,(R u94 Z1527 94),(R (R Z2458 u44 44) u64 64),Z3306⟩,⟨Z800,Z1712,(R u60 (R u52 Z2656 52) 60),Z3756⟩,⟨(R Z1021 u116 116),(R Z2060 u103 103),(R u52 Z2860 52),Z3955⟩⟩,⟨⟨⟨Z467,Z4070,Z467,Z467⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2345,(R u121 Z3143 121)⟩,⟨Z635,(R u94 Z1543 94),Z2479,Z3434⟩,⟨Z859,Z1799,(R u101 Z2734 101),Z3858⟩,⟨Z1083,(R Z2142 u58 58),(R Z2911 u116 116),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1175 71),Z2213,(R u121 Z2939 121)⟩,⟨⟨Z523,Z4136,Z523,Z523⟩,Z1387,Z2375,Z3211⟩,⟨(R u71 Z736 71),Z1589,(R Z2566 u58 58),Z3579⟩,⟨Z915,(R u101 Z1901 101),Z2791,(R u3 Z3895 3)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4027,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1222,Z2264,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44),Z4156,(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44),(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44)⟩,Z1437,Z2418,Z3260⟩,⟨(R (R Z782 u8 8) u15 15),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2641 u116 116),Z3691⟩,⟨(R (R (R Z991 u4 4) u19 19) u28 28),(R (R Z2034 u8 8) u39 39),Z2834,(R u3 Z3937 3)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4049,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1270 121),(R u101 Z2320 101),(R u57 Z3110 57)⟩,⟨Z593,(R u94 Z1531 94),Z2463,(R Z3313 u124 124)⟩,⟨Z804,Z1750,(R u60 (R u52 Z2662 52) 60),Z3762⟩,⟨Z1050,(R u121 Z2093 121),(R Z2883 u64 64),Z3960⟩⟩,⟨⟨⟨Z473,Z4074,Z473,Z473⟩,Z1322,Z2351,Z3158⟩,⟨(R Z646 u69 69),(R u94 Z1547 94),Z2485,Z3470⟩,⟨Z882,Z1818,Z2748,Z3862⟩,⟨(R u94 Z1107 94),Z2161,(R u57 Z2922 57),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 Z1120 94),Z2168,(R u57 Z2928 57)⟩,⟨⟨Z480,Z4106,Z480,Z480⟩,Z1341,Z2361,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z653,Z1554,(R u121 Z2519 121),Z3551⟩,⟨Z901,Z1855,Z2768,Z3874⟩⟩,⟨⟨⟨Z182,Z4011,Z182,Z182⟩,Z1200,Z2220,(R u121 Z2944 121)⟩,⟨⟨Z535,Z4142,Z535,Z535⟩,Z1392,Z2380,(R Z3236 u64 64)⟩,⟨(R u71 Z746 71),Z1595,(R Z2589 u116 116),Z3615⟩,⟨Z952,(R u101 Z1932 101),Z2797,(R u3 Z3905 3)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4033,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1227,(R Z2274 u124 124),(R u57 Z3013 57)⟩,⟨⟨Z576,Z4163,Z576,Z576⟩,Z1447,(R Z2430 u103 103),Z3293⟩,⟨Z791,Z1641,Z2646,Z3715⟩,⟨Z1004,Z2052,Z2843,Z3943⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4058,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1279 121),Z2332,(R u57 Z3123 57)⟩,⟨Z598,(R u94 Z1536 94),Z2470,Z3331⟩,⟨(R u65 Z845 65),Z1755,Z2700,Z3820⟩,⟨(R Z1070 u69 69),(R u121 Z2109 121),Z2900,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1163 71),(R (R Z2193 u11 11) u44 44),(R u121 Z2932 121)⟩,⟨⟨Z485,Z4110,Z485,Z485⟩,(R (R (R Z1365 u11 11) u19 19) u28 28),Z2368,Z3198⟩,⟨(R u94 Z688 94),(R (R Z1579 u15 15) u23 23),(R u121 Z2532 121),Z3568⟩,⟨Z905,(R Z1867 u116 116),Z2780,Z3879⟩⟩,⟨⟨⟨Z186,Z4016,Z186,Z186⟩,Z1212,Z2251,(R u121 Z2979 121)⟩,⟨⟨(R Z543 u67 67),Z4147,(R Z543 u67 67),(R Z543 u67 67)⟩,Z1423,Z2388,Z3247⟩,⟨Z754,Z1601,(R Z2593 u116 116),Z3619⟩,⟨Z961,(R u101 Z1937 101),Z2802,(R u3 Z3921 3)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4041,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1232,(R u101 Z2304 101),(R u121 Z3038 121)⟩,⟨Z581,(R u94 Z1475 94),Z2435,Z3300⟩,⟨Z797,(R u94 Z1647 94),(R u60 (R u52 Z2652 52) 60),Z3722⟩,⟨(R Z1018 u116 116),Z2057,(R Z2856 u103 103),Z3951⟩⟩,⟨⟨⟨Z453,Z4063,Z453,Z453⟩,Z1296,Z2341,(R u121 Z3137 121)⟩,⟨Z629,(R u94 Z1540 94),Z2475,Z3341⟩,⟨(R u65 Z853 65),(R Z1760 u97 97),(R u37 Z2719 37),Z3833⟩,⟨(R Z1075 u69 69),(R (R Z2138 u44 44) u58 58),(R Z2908 u116 116),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1171 71),Z2203,(R u121 Z2936 121)⟩,⟨⟨Z491,Z4133,Z491,Z491⟩,Z1378,Z2372,(R u94 Z3203 94)⟩,⟨(R u94 Z698 94),Z1585,(R u52 Z2553 52),Z3574⟩,⟨Z909,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2786,Z3883⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4022,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1219,Z2258,Z2999⟩,⟨⟨(R (R (R Z568 u4 4) u11 11) u44 44),Z4152,(R (R (R Z568 u4 4) u11 11) u44 44),(R (R (R Z568 u4 4) u11 11) u44 44)⟩,Z1431,Z2412,Z3257⟩,⟨Z774,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2636,Z3666⟩,⟨(R Z969 u67 67),Z1957,Z2806,(R u3 Z3929 3)⟩⟩,⟨⟨⟨Z386,Z4045,Z386,Z386⟩,(R u57 Z1248 57),(R u101 Z2313 101),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64)⟩,⟨Z587,(R u94 Z1528 94),(R (R Z2460 u44 44) u64 64),Z3310⟩,⟨Z801,Z1726,(R u60 (R u52 Z2658 52) 60),Z3758⟩,⟨(R Z1022 u116 116),(R Z2061 u103 103),Z2863,Z3956⟩⟩,⟨⟨⟨Z469,Z4071,Z469,Z469⟩,(R (R Z1312 u28 28) u58 58),Z2346,(R u121 Z3144 121)⟩,⟨Z637,(R u94 Z1544 94),Z2482,Z3437⟩,⟨Z864,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2740 101),Z3859⟩,⟨Z1088,(R (R Z2143 u44 44) u58 58),(R u57 Z2919 57),Z3978⟩⟩⟩,⟨⟨⟨⟨Z87,Z4005,Z87,Z87⟩,Z1177,Z2214,(R u121 Z2940 121)⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,Z1388,Z2376,(R Z3232 u64 64)⟩,⟨(R u71 Z739 71),Z1590,Z2573,Z3589⟩,⟨Z945,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2792,(R u3 Z3897 3)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4028,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1223,Z2267,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4157,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,(R Z1442 u124 124),Z2420,Z3261⟩,⟨Z785,(R u94 Z1633 94),(R Z2642 u116 116),Z3707⟩,⟨Z997,Z2048,Z2836,Z3939⟩⟩,⟨⟨⟨(R u65 Z422 65),Z4050,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1271 121),(R u101 Z2322 101),(R u57 Z3111 57)⟩,⟨Z594,(R u94 Z1532 94),Z2464,(R Z3315 u124 124)⟩,⟨Z805,Z1751,(R u52 Z2663 52),Z3763⟩,⟨Z1056,(R u121 Z2096 121),Z2887,Z3961⟩⟩,⟨⟨⟨Z476,Z4075,Z476,Z476⟩,(R u94 Z1325 94),Z2353,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z647 u69 69),(R u94 Z1550 94),Z2486,Z3472⟩,⟨Z892,Z1845,Z2753,Z3863⟩,⟨(R u94 Z1111 94),Z2164,(R u57 Z2923 57),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3991,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1125,Z2169,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z481,Z4107,Z481,Z481⟩,(R (R (R Z1362 u11 11) u19 19) u28 28),Z2362,(R u94 Z3188 94)⟩,⟨Z665,Z1557,(R u121 Z2523 121),Z3563⟩,⟨Z902,Z1857,Z2771,Z3875⟩⟩,⟨⟨⟨Z183,Z4012,Z183,Z183⟩,(R (R Z1205 u8 8) u23 23),Z2221,(R u121 Z2945 121)⟩,⟨⟨Z538,Z4143,Z538,Z538⟩,Z1393,Z2381,Z3240⟩,⟨(R u71 Z748 71),Z1597,(R Z2590 u116 116),Z3616⟩,⟨Z954,(R u101 Z1933 101),Z2798,(R u3 Z3907 3)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4034,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1228,(R u37 Z2278 37),(R u57 Z3015 57)⟩,⟨⟨Z577,Z4164,Z577,Z577⟩,(R Z1469 u30 30),(R Z2432 u103 103),Z3294⟩,⟨Z794,(R u94 Z1643 94),(R u52 Z2648 52),Z3716⟩,⟨Z1007,Z2054,Z2845,Z3944⟩⟩,⟨⟨⟨Z436,Z4059,Z436,Z436⟩,(R u121 Z1280 121),Z2335,(R u57 Z3124 57)⟩,⟨Z599,(R u94 Z1537 94),Z2472,Z3333⟩,⟨(R u65 Z847 65),Z1756,(R u37 Z2703 37),Z3823⟩,⟨(R Z1072 u69 69),(R Z2112 u97 97),Z2901,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3995,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1165 71),(R (R (R Z2194 u11 11) u35 35) u44 44),(R u121 Z2933 121)⟩,⟨⟨Z486,Z4112,Z486,Z486⟩,(R (R (R Z1366 u11 11) u19 19) u28 28),Z2369,(R u94 Z3199 94)⟩,⟨(R u94 Z690 94),Z1580,(R Z2537 u97 97),Z3569⟩,⟨Z906,(R Z1868 u116 116),Z2781,Z3880⟩⟩,⟨⟨⟨Z187,Z4017,Z187,Z187⟩,Z1213,Z2253,(R u121 Z2980 121)⟩,⟨⟨(R Z544 u67 67),Z4148,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1425,(R (R Z2404 u15 15) u39 39),Z3251⟩,⟨Z758,Z1602,Z2594,Z3620⟩,⟨(R Z964 u67 67),(R u101 Z1938 101),Z2803,(R u3 Z3923 3)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4042,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,(R u101 Z2307 101),(R u121 Z3039 121)⟩,⟨Z583,(R u94 Z1476 94),Z2439,Z3304⟩,⟨Z798,Z1651,(R u52 Z2653 52),Z3746⟩,⟨(R Z1019 u116 116),(R Z2058 u103 103),(R Z2858 u103 103),Z3952⟩⟩,⟨⟨⟨Z456,Z4064,Z456,Z456⟩,(R (R Z1309 u28 28) u30 30),Z2342,(R u121 Z3138 121)⟩,⟨Z631,(R u94 Z1541 94),Z2476,Z3432⟩,⟨(R u65 Z854 65),(R Z1761 u97 97),(R u101 Z2729 101),Z3841⟩,⟨Z1076,(R (R Z2140 u44 44) u58 58),Z2909,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1172 71),Z2205,(R u121 Z2937 121)⟩,⟨⟨Z520,Z4134,Z520,Z520⟩,Z1384,Z2373,(R u94 Z3204 94)⟩,⟨Z700,Z1586,(R u52 Z2554 52),Z3575⟩,⟨Z910,(R u101 Z1891 101),Z2788,Z3885⟩⟩,⟨⟨⟨Z284,Z4025,Z284,Z284⟩,Z1220,Z2260,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z4153,(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,Z1432,Z2414,Z3258⟩,⟨Z777,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2637,Z3668⟩,⟨Z970,Z2011,(R (R Z2829 u23 23) u39 39),(R u3 Z3931 3)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4046,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1265 121),(R u101 Z2316 101),Z3105⟩,⟨Z588,(R u94 Z1529 94),(R (R Z2461 u44 44) u64 64),(R Z3311 u124 124)⟩,⟨Z802,(R (R Z1735 u2 2) u33 33),(R u52 Z2660 52),Z3759⟩,⟨Z1023,Z2064,(R u52 Z2866 52),Z3958⟩⟩,⟨⟨⟨Z470,Z4072,Z470,Z470⟩,(R (R Z1313 u30 30) u58 58),Z2348,(R u121 Z3149 121)⟩,⟨Z638,(R u94 Z1545 94),Z2483,Z3439⟩,⟨Z875,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2742 101),Z3860⟩,⟨Z1089,Z2148,(R u57 Z2920 57),Z3979⟩⟩⟩,⟨⟨⟨⟨Z179,Z4008,Z179,Z179⟩,Z1182,Z2217,(R u121 Z2941 121)⟩,⟨⟨Z526,Z4139,Z526,Z526⟩,Z1389,Z2377,(R Z3233 u64 64)⟩,⟨(R u71 Z740 71),Z1591,Z2577,Z3608⟩,⟨Z947,(R u37 Z1910 37),Z2793,(R u3 Z3899 3)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4029,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1224,(R Z2270 u124 124),(R u57 Z3010 57)⟩,⟨⟨Z573,Z4158,Z573,Z573⟩,(R Z1443 u124 124),Z2421,Z3262⟩,⟨Z787,(R u94 Z1634 94),(R Z2643 u116 116),Z3708⟩,⟨Z999,Z2049,Z2837,Z3940⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4053,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1274 121),Z2325,(R u57 Z3112 57)⟩,⟨Z595,(R u94 Z1533 94),Z2465,(R Z3316 u124 124)⟩,⟨Z808,Z1752,(R u60 (R u52 Z2664 52) 60),Z3764⟩,⟨Z1058,(R u121 Z2100 121),Z2888,Z3962⟩⟩,⟨⟨⟨Z477,Z4077,Z477,Z477⟩,(R u94 Z1326 94),Z2356,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R Z649 u69 69),(R u94 Z1551 94),Z2487,Z3475⟩,⟨Z894,Z1846,Z2758,Z3864⟩,⟨(R u94 Z1113 94),Z2165,(R u57 Z2924 57),Z3983⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482594 ok2482594)
