import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2369277 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1884227) (lf 286725) (lf 286725)) (lf 11745452199) (lf 122609976533143) (lf 141304358887615)) (node (lf 115459056910484) (lf 1126004373065261226) (lf 139103322218653) (lf 3178785)) (node (lf 103914654638235) (lf 96716463925156082222497824) (lf 130857387704486) (lf 3440993)) (node (lf 8264866511433774596240) (lf 7315529805) (lf 1007735) (lf 15302066200))) (node (node (node (lf 42334217805837) (lf 15033172047) (lf 42334217805837) (lf 42334217805837)) (lf 132504104607919) (lf 1008925627905638600) (lf 141304224686273)) (node (lf 1237015) (lf 106115557187741) (lf 105784551419033653416149022) (lf 3178813)) (node (lf 2080595991) (lf 9445602264933327044768) (lf 15772442795) (lf 3375481)) (node (lf 15503581351) (lf 8707854109071898083468) (lf 974905) (lf 15436316700))) (node (node (node (lf 647199) (lf 16107864148) (lf 647199) (lf 647199)) (lf 12819308711) (lf 14698569883) (lf 3416479)) (node (lf 10330428896601853558792) (lf 9298023808194401632412) (lf 1585320401457348688) (lf 3342661)) (node (lf 35736342749209) (lf 1468216364241534982) (lf 139104396091565) (lf 3359103)) (node (lf 58827831861283) (lf 123709085524113) (lf 17114816747) (lf 138550008840236))) (node (node (node (lf 5436219409) (lf 16913301628) (lf 5436219409) (lf 5436219409)) (lf 12953526425) (lf 51132995575837) (lf 3277079)) (node (lf 1270064576834289691) (lf 17114341567) (lf 1859683) (lf 3539285)) (node (lf 106113677910173) (lf 972891882211803272) (lf 132507192058031) (lf 1867783)) (node (lf 130304812884133) (lf 1531274456545771588) (lf 139105067049149) (lf 13423345728)))) (node (node (node (node (lf 73735) (lf 1638479) (lf 73735) (lf 73735)) (lf 16040452263) (lf 999917878962077846) (lf 1153061709118554334)) (node (lf 46731190509573) (lf 35738222026797) (lf 139103053652125) (lf 3424547)) (node (lf 88521223348365) (lf 11806208974138999439392) (lf 7449976939) (lf 3359083)) (node (lf 2885984291) (lf 5167947789) (lf 1007699) (lf 139648178307096))) (node (node (node (lf 112710479126669) (lf 1884239) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607889) (lf 1794139) (lf 1157564759124213952)) (node (lf 10671562903) (lf 16980091067) (lf 140202833862875) (lf 3277119)) (node (lf 6375596055) (lf 680003) (lf 68726792233005) (lf 3473785)) (node (lf 319497) (lf 909391) (lf 8389615723) (lf 102266124582956))) (node (node (node (lf 1433745) (lf 15302574166) (lf 1433745) (lf 1433745)) (lf 104465954029718) (lf 53332555817045) (lf 3195149)) (node (lf 119307817394327) (lf 69823350956091) (lf 123710025212113) (lf 3244363)) (node (lf 35736342732825) (lf 126458200178887) (lf 130307497500845) (lf 3506559)) (node (lf 102266259734699) (lf 1728595) (lf 16846119099) (lf 13423296570))) (node (node (node (lf 14026940557) (lf 17047535742) (lf 14026940557) (lf 14026940557)) (lf 34638710399003) (lf 105181121531399715726917660) (lf 3408153)) (node (lf 12550643867) (lf 12819325087) (lf 15772475619) (lf 3490135)) (node (lf 123708011454623) (lf 876621) (lf 8855513644349823500462) (lf 17046683655)) (node (lf 8707709976289488437388) (lf 121510599237843) (lf 1153060609606910140) (lf 117660629778496)))) (node (node (node (node (lf 1122313) (lf 1867976) (lf 1122313) (lf 1122313)) (lf 35737416622125) (lf 119311441764505) (lf 1148555359906676926)) (node (lf 14295441557) (lf 68723570860061) (lf 9298154428528259072156) (lf 3227943)) (node (lf 8117414157133615939732) (lf 106115691389105) (lf 7449960491) (lf 3162479)) (node (lf 87650737709102135901454371) (lf 14027432133) (lf 13651140118577370775602) (lf 10469531676))) (node (node (node (lf 112161729937549) (lf 16912449615) (lf 112161729937549) (lf 112161729937549)) (lf 12685090981) (lf 104576584825608357357961242) (lf 3187075)) (node (lf 14429659287) (lf 12953559213) (lf 140202833862815) (lf 3408193)) (node (lf 14966595743) (lf 117111747322053) (lf 132507057873069) (lf 3219847)) (node (lf 466993) (lf 1958095) (lf 8523833435) (lf 11543371820))) (node (node (node (lf 1140957193) (lf 139652339056726) (lf 1140957193) (lf 1140957193)) (lf 12752044182) (lf 51133398294557) (lf 3244303)) (node (lf 6789122479188201341064) (lf 69823216705567) (lf 123709622460577) (lf 3178833)) (node (lf 35736342700049) (lf 119311039013063) (lf 9298226494919463764140) (lf 11543085063)) (node (lf 90671650296583557193433100) (lf 14430150867) (lf 68726792364093) (lf 117660227125306))) (node (node (lf 11879587985) (lf 94905178124558541550665770) (lf 139103053766869) (lf 3162395)) (node (lf 14698373275) (lf 17114325151) (lf 129757741859012) (lf 3277149)) (node (lf 106113677893777) (lf 12175328519692063703106) (lf 132507192107217) (lf 105563317338136)) (node (lf 4228243499) (lf 990910679573217428) (lf 2089087) (lf 16107700288)))) (node (node (node (node (lf 10201727113) (lf 17047289982) (lf 10201727113) (lf 10201727113)) (lf 35737416605713) (lf 123709622493385) (lf 141304358904033)) (node (lf 10537345173) (lf 68723570745373) (lf 69825498701915) (lf 3457325)) (node (lf 2214846491) (lf 141300197695649) (lf 16846266603) (lf 3342703)) (node (lf 15369347237) (lf 15906480325) (lf 16779067602) (lf 116558702215196))) (node (node (node (lf 647185) (lf 117661971955796) (lf 647185) (lf 647185)) (lf 12617973924) (lf 14832853147) (lf 3285391)) (node (lf 1253401) (lf 12684992669) (lf 9371954918371161129118) (lf 3547567)) (node (lf 14966579351) (lf 116561924391109) (lf 139104396091621) (lf 3441021)) (node (lf 32438747504683) (lf 132505178579145) (lf 17114833147) (lf 123156845821996))) (node (node (node (lf 3288473609) (lf 138553498501216) (lf 3288473609) (lf 3288473609)) (lf 4362543129) (lf 53332555767837) (lf 3227925)) (node (lf 7969822190145161560200) (lf 106115691405471) (lf 9445746397716005191840) (lf 3342673)) (node (lf 87045020344130017658339344) (lf 972891882211819716) (lf 1648386740299874350) (lf 1638407)) (node (lf 90673421238059478307602444) (lf 1761491) (lf 14020088513050138345532) (lf 16107651130))) (node (node (lf 1269909) (lf 94905178124557991190806554) (lf 139103322218709) (lf 3326235)) (node (lf 18143888187405) (lf 35738356260913) (lf 129757741613220) (lf 3318163)) (node (lf 123705863905425) (lf 128657491869900) (lf 1085498367919390896) (lf 13892780056)) (node (lf 11879702699) (lf 12618104422856248672326) (lf 14093884496544365527102) (lf 14227767363))))) (node (node (node (node (node (lf 1161964990027055108) (lf 1966147) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 12819226795) (lf 999917878962176198) (lf 140204578824415)) (node (lf 1220629) (lf 1126004373065261210) (lf 139103053717709) (lf 3211553)) (node (lf 121506840682651) (lf 11806208975238779568176) (lf 127008761233574) (lf 3490145)) (node (lf 8265006124671624773784) (lf 5436448781) (lf 974947) (lf 15436283928))) (node (node (node (lf 9887797112474236461060) (lf 15034081376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751766673) (lf 977398781112287384) (lf 141304224555201)) (node (lf 47830836387863) (lf 139101174472891) (lf 105785658228184424664121374) (lf 3195197)) (node (lf 4228112411) (lf 9445602263833815416992) (lf 9224444023324234498218) (lf 3408249)) (node (lf 15436464295) (lf 663631) (lf 25233899576) (lf 16107405340))) (node (node (node (lf 647215) (lf 138552693194836) (lf 647215) (lf 647215)) (lf 12819308695) (lf 16846119067) (lf 3449251)) (node (lf 10330428900450345598984) (lf 1564735) (lf 1585320401457348640) (lf 3227975)) (node (lf 53328528793625) (lf 127008023060679) (lf 132507057627309) (lf 3383707)) (node (lf 10994736881380318609451) (lf 132505178546321) (lf 17114816731) (lf 139649520484396))) (node (node (node (lf 9731940489) (lf 17047519358) (lf 9731940489) (lf 9731940489)) (lf 12953526425) (lf 68725718556701) (lf 3293463)) (node (lf 10671595675) (lf 140200686117039) (lf 7181459491) (lf 3359063)) (node (lf 123705863954589) (lf 647245) (lf 140203907735727) (lf 1884167)) (node (lf 130303739076749) (lf 1531274456545771540) (lf 141304224522429) (lf 12885549120)))) (node (node (node (node (lf 188423) (lf 14228717652) (lf 188423) (lf 188423)) (lf 16040583343) (lf 999917328870719638) (lf 1153061709118554302)) (node (lf 1243008891927830532) (lf 35738222026781) (lf 9298167940976811344076) (lf 3457315)) (node (lf 121508719763613) (lf 106115691421873) (lf 7315742819) (lf 3195245)) (node (lf 3422855203) (lf 7315628109) (lf 1007667) (lf 94568469331996))) (node (node (node (lf 112711552868493) (lf 1884367) (lf 112711552868493) (lf 112711552868493)) (lf 864788446912544912) (lf 6376104027) (lf 1157564758318907584)) (node (lf 1253527) (lf 103916399599773) (lf 123710025195679) (lf 3309887)) (node (lf 6375858207) (lf 1613893) (lf 1639370194860736556) (lf 3506553)) (node (lf 3288637449) (lf 1712335) (lf 8389615707) (lf 105564659515436))) (node (node (node (lf 1433759) (lf 15436791894) (lf 1433759) (lf 1433759)) (lf 12752191654) (lf 68725987057755) (lf 3326221)) (node (lf 101715631349909) (lf 69823350956079) (lf 141302345490653) (lf 3260747)) (node (lf 53328528777241) (lf 114912455614661) (lf 139104127393965) (lf 3539327)) (node (lf 128654538801323) (lf 5839167571) (lf 9372081034554964132026) (lf 12482895930))) (node (node (node (lf 10805715081) (lf 16913399932) (lf 10805715081) (lf 10805715081)) (lf 67624193466427) (lf 123709890978005) (lf 3424537)) (node (lf 14698127515) (lf 17114325179) (lf 128658297356515) (lf 3359067)) (node (lf 88521223381137) (lf 745551) (lf 9372026984762365821102) (lf 85772107743256)) (node (lf 1433647) (lf 121510599237829) (lf 1153060609606779068) (lf 123158187999296)))) (node (node (node (node (lf 1677795333) (lf 1884360) (lf 1677795333) (lf 1677795333)) (lf 4362477615) (lf 123709622509769) (lf 141304359002353)) (node (lf 1286293) (lf 35738221912093) (lf 9298167940976408625308) (lf 3522857)) (node (lf 8117414157133615939724) (lf 141300197744825) (lf 109412288176133265261609002) (lf 3211631)) (node (lf 1351717) (lf 14832771277) (lf 2056419) (lf 13423050780))) (node (node (node (lf 112161730035853) (lf 16913129596) (lf 112161730035853) (lf 112161730035853)) (lf 12416491669) (lf 14967087323) (lf 3195139)) (node (lf 1302679) (lf 12953559197) (lf 140202699612375) (lf 3440961)) (node (lf 12819095707) (lf 125907840344261) (lf 139104127639781) (lf 3375485)) (node (lf 401417) (lf 1712209) (lf 8523833403) (lf 13892943916))) (node (node (node (lf 2214731789) (lf 15302656096) (lf 2214731789) (lf 2214731789)) (lf 1515577) (lf 68725718605853) (lf 3260687)) (node (lf 7969822190145161576596) (lf 11732696719070832476190) (lf 141302345441441) (lf 3211601)) (node (lf 53328528744465) (lf 119310502125705) (lf 1957999) (lf 12482723847)) (node (lf 90673421238059478307651620) (lf 14698586323) (lf 1711436586065690716) (lf 123157785346106))) (node (node (lf 14027202705) (lf 94905178124558541550665754) (lf 121510733455517) (lf 3195163)) (node (lf 981886983952629915) (lf 9371810785588751483038) (lf 129757741858980) (lf 3162463)) (node (lf 123705863938193) (lf 1794253) (lf 132507057660081) (lf 10201096216)) (node (lf 7449468971) (lf 972894631594852500) (lf 14093884496544902529118) (lf 138551351017536)))) (node (node (node (node (lf 13422952585) (lf 14227767375) (lf 13422952585) (lf 13422952585)) (lf 4362477585) (lf 123709622493337) (lf 141304358904001)) (node (lf 117108525703317) (lf 11658900734477227884572) (lf 69825498701911) (lf 3522861)) (node (lf 2214846487) (lf 7121298999747529801888) (lf 15906726059) (lf 3482023)) (node (lf 15302230181) (lf 13758931085) (lf 1040503) (lf 117658213859356))) (node (node (node (lf 253959) (lf 123159530176596) (lf 253959) (lf 253959)) (lf 12617973908) (lf 14967070931) (lf 3318163)) (node (lf 18143619768341) (lf 16980091053) (lf 9371950412022486253726) (lf 3178821)) (node (lf 14966841503) (lf 125358017413317) (lf 132507057823949) (lf 3473789)) (node (lf 32438613270563) (lf 132506252353741) (lf 16980599019) (lf 15302230060))) (node (node (node (lf 5435957257) (lf 139653010145376) (lf 5435957257) (lf 5435957257)) (lf 466969) (lf 68725987057741) (lf 3277077)) (node (lf 1269787) (lf 140200686117051) (lf 9445746397716005126304) (lf 3375445)) (node (lf 87046200935750735069642768) (lf 936859236700815496) (lf 132507192090855) (lf 14227767303)) (node (lf 103915728511147) (lf 1794259) (lf 1711436585126035516) (lf 138550948364346))) (node (node (lf 1728661) (lf 105016045559979) (lf 123709890928797) (lf 3391773)) (node (lf 85835946946058649289785356) (lf 35738356260897) (lf 131407143526599) (lf 3342687)) (node (lf 123708011454617) (lf 1679437) (lf 9445818464107209818288) (lf 116558433779736)) (node (lf 11879702695) (lf 12618104422856248672278) (lf 14093884494345342271550) (lf 14362001475))))) (node (node (node (node (node (lf 872488965) (lf 16912449603) (lf 872488965) (lf 872488965)) (lf 16040452267) (lf 999917878962176150) (lf 140204578693311)) (node (lf 46731190542357) (lf 1126003273486385306) (lf 121510330736797) (lf 3326241)) (node (lf 121506572230797) (lf 11806208975238779568160) (lf 130857387475110) (lf 3514795)) (node (lf 8265006124671624741008) (lf 6241755205) (lf 974931) (lf 16107372568))) (node (node (node (lf 9887797121270329483268) (lf 1867855) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607917) (lf 1008925627905540248) (lf 141303419248833)) (node (lf 1252017190694215686) (lf 12685107373) (lf 105785658223678075989245982) (lf 3277117)) (node (lf 6375596059) (lf 565315) (lf 1941613) (lf 3424633)) (node (lf 3288653833) (lf 647239) (lf 2056315) (lf 138548935098396))) (node (node (node (lf 9961593105864873607174) (lf 139652204838996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12416508055) (lf 9224371956933029675162) (lf 3547567)) (node (lf 10330428900450345582600) (lf 35738356244527) (lf 1585320401457250336) (lf 3162443)) (node (lf 53330676293663) (lf 117661570236615) (lf 139104127590605) (lf 3408255)) (node (lf 102816082665643) (lf 132506252353681) (lf 17114816699) (lf 105565599039546))) (node (node (node (lf 10805715085) (lf 1966310) (lf 10805715085) (lf 10805715085)) (lf 1531963) (lf 68725718491165) (lf 3326231)) (node (lf 102815008792731) (lf 140200686117023) (lf 15504023779) (lf 3408215)) (node (lf 106113677910169) (lf 630851) (lf 140203773485287) (lf 1966087)) (node (lf 8707709976289488486564) (lf 1531270608053633044) (lf 139104127525053) (lf 13893107776)))) (node (node (node (node (lf 319495) (lf 14362935382) (lf 319495) (lf 319495)) (lf 1450033) (lf 123709622509781) (lf 1153061709118423230)) (node (lf 1243039678521843716) (lf 68723839311931) (lf 8265136760400524181660) (lf 3506467)) (node (lf 6936696433977169445004) (lf 106115691421857) (lf 7315742763) (lf 3244397)) (node (lf 2886000675) (lf 6241755149) (lf 811091) (lf 102265050841116))) (node (node (node (lf 112711552966797) (lf 1966159) (lf 112711552966797) (lf 112711552966797)) (lf 3959840803) (lf 6376087579) (lf 1157563658807279808)) (node (lf 14429659287) (lf 139100906021037) (lf 140202833862871) (lf 3350935)) (node (lf 10805829783) (lf 46734412128261) (lf 132507057873125) (lf 3539321)) (node (lf 466981) (lf 1695943) (lf 8389615675) (lf 11543273516))) (node (node (node (lf 113261375897744) (lf 16107880534) (lf 113261375897744) (lf 113261375897744)) (lf 12752191638) (lf 53332555816989) (lf 3162383)) (node (lf 119309428007061) (lf 69823350956063) (lf 141302345474265) (lf 3293515)) (node (lf 35736342732817) (lf 119310502125765) (lf 8855504637150434525356) (lf 10200743943)) (node (lf 128655344124075) (lf 6107603027) (lf 2072701) (lf 13893058618))) (node (node (node (lf 11879456905) (lf 17047617662) (lf 11879456905) (lf 11879456905)) (lf 34638576115739) (lf 139103322218715) (lf 3490073)) (node (lf 120409073885339) (lf 140200551866527) (lf 125909316706469) (lf 3178845)) (node (lf 106113677893785) (lf 876623) (lf 9372022478413690945710) (lf 94568200896536)) (node (lf 4228259887) (lf 121510599237781) (lf 1139548160517701820) (lf 15302393920)))) (node (node (node (node (lf 1677860873) (lf 1966280) (lf 1677860873) (lf 1677860873)) (lf 4362477613) (lf 123709622509721) (lf 141304359002337)) (node (lf 14295474325) (lf 68723839311917) (lf 1826911) (lf 3309867)) (node (lf 8117414155484147122316) (lf 141300197744817) (lf 16040960235) (lf 3285391)) (node (lf 3020202019) (lf 15906513101) (lf 2056403) (lf 10469629980))) (node (node (node (lf 253969) (lf 17046683727) (lf 253969) (lf 253969)) (lf 12684927125) (lf 14832853203) (lf 3227907)) (node (lf 1761431) (lf 16980123837) (lf 140202699612319) (lf 3506497)) (node (lf 14966579355) (lf 125908377215173) (lf 130307900350637) (lf 3391869)) (node (lf 10920724719606016802824) (lf 53331750395921) (lf 8255266875) (lf 116559775957036))) (node (node (node (lf 5435957261) (lf 15436873824) (lf 5435957261) (lf 5435957261)) (lf 4362543129) (lf 53332555767885) (lf 3293455)) (node (lf 7969822186296669536392) (lf 12953575611) (lf 9445746397716005191888) (lf 3244369)) (node (lf 53330676293657) (lf 119311039013061) (lf 69826438324271) (lf 12885426183)) (node (lf 90673421184014633310388236) (lf 1745107) (lf 1711436586065690684) (lf 15302344762))) (node (node (lf 7674638256168252833928) (lf 94905178124558541550600218) (lf 139103053766813) (lf 3244315)) (node (lf 1286173) (lf 1581121) (lf 125909249589412) (lf 3211615)) (node (lf 123708011454621) (lf 1925325) (lf 1153054011731837136) (lf 13423018008)) (node (lf 7449468967) (lf 990909030104334484) (lf 14093884496544902529086) (lf 139650862661696)))) (node (node (node (node (lf 1155085) (lf 14228774996) (lf 1155085) (lf 1155085)) (lf 106114751783085) (lf 119311307448473) (lf 141304358772929)) (node (lf 14295441557) (lf 11658900736126696652828) (lf 53332690001951) (lf 3309875)) (node (lf 4228128799) (lf 9445602264933595545776) (lf 16040943843) (lf 3359091)) (node (lf 1368103) (lf 15906611405) (lf 974935) (lf 123155772080156))) (node (node (node (lf 385031) (lf 15302557780) (lf 385031) (lf 385031)) (lf 12349374612) (lf 16846151899) (lf 3326211)) (node (lf 18143619751945) (lf 16980091037) (lf 1843297) (lf 3195205)) (node (lf 1318945) (lf 125358554316997) (lf 132507057823917) (lf 3506557)) (node (lf 58826892337187) (lf 132505178579089) (lf 16980599003) (lf 15436447788))) (node (node (node (lf 3288604689) (lf 1884388) (lf 3288604689) (lf 3288604689)) (lf 1581241) (lf 68725987057693) (lf 3211543)) (node (lf 50031738724379) (lf 12953575599) (lf 9445746397715736690848) (lf 3391829)) (node (lf 87046201075363972919820304) (lf 972888033719779464) (lf 140203907735787) (lf 14362001415)) (node (lf 103915728511141) (lf 1744981) (lf 141304224768221) (lf 139650460008506))) (node (node (lf 1269911) (lf 138001394393243) (lf 139103322218701) (lf 3440925)) (node (lf 85837127663781805736280084) (lf 35738356228129) (lf 131407143526567) (lf 3375457)) (node (lf 123708011454609) (lf 5436448837) (lf 1153054011731607728) (lf 117657945423896)) (node (lf 12819243183) (lf 12618104419007622332438) (lf 141304358985919) (lf 15033172035))))) (node (node (node (node (node (lf 4630683653) (lf 17046683715) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 972895731106496662) (lf 140203773386943)) (node (lf 46730922074117) (lf 1548349) (lf 139103053717661) (lf 3391779)) (node (lf 121508719730843) (lf 11806208975238511067168) (lf 1925227) (lf 3539297)) (node (lf 8265006124671490523280) (lf 7315497029) (lf 974899) (lf 138548666662936))) (node (node (node (lf 95118293082253) (lf 1867983) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 1008925627771322520) (lf 1157564759124345024)) (node (lf 1252047977422446598) (lf 12685107357) (lf 123710025195735) (lf 3326269)) (node (lf 4228112407) (lf 581699) (lf 68726792478765) (lf 3449251)) (node (lf 466983) (lf 778319) (lf 8523849851) (lf 139648446742556))) (node (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (lf 12819161239) (lf 1810525) (lf 3178765)) (node (lf 119307280507029) (lf 35738356244511) (lf 1585320401323032608) (lf 3195211)) (node (lf 18143888220177) (lf 126457663258823) (lf 139104127590573) (lf 3441023)) (node (lf 129205167038635) (lf 8265082710607389065360) (lf 16846250171) (lf 12482797626))) (node (node (node (lf 11879456909) (lf 16913318012) (lf 11879456909) (lf 11879456909)) (lf 34638710399027) (lf 105180088500219139439820828) (lf 3375385)) (node (lf 120407194837147) (lf 12819325103) (lf 15772459235) (lf 3424599)) (node (lf 123705863954585) (lf 745549) (lf 140203773452463) (lf 16912449543)) (node (lf 8707709976289488486540) (lf 1531274456545656852) (lf 1153060609606910172) (lf 116561118134336)))) (node (node (node (node (lf 581639) (lf 15034024032) (lf 581639) (lf 581639)) (lf 3288719405) (lf 119311441764553) (lf 1153061708313116862)) (node (lf 1253525) (lf 68723570860077) (lf 9298167940976811344028) (lf 3522851)) (node (lf 8117288054694580748428) (lf 141300197744829) (lf 7449960547) (lf 3309933)) (node (lf 3422871587) (lf 7315496973) (lf 679987) (lf 105563585773596))) (node (node (node (lf 112160656195725) (lf 1966287) (lf 112160656195725) (lf 112160656195725)) (lf 168229171781666) (lf 6107586587) (lf 3162371)) (node (lf 10671562903) (lf 139100906021021) (lf 123710025162911) (lf 3375425)) (node (lf 12819112095) (lf 1459208065340948484) (lf 139104396091627) (lf 3187075)) (node (lf 303113) (lf 1827023) (lf 8523833451) (lf 13423181868))) (node (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 12349390998) (lf 68725718605909) (lf 3211535)) (node (lf 119309428072601) (lf 69823216705583) (lf 123709890896033) (lf 3342667)) (node (lf 53330676293661) (lf 110514274869385) (lf 9298240007368015970476) (lf 10469212167)) (node (lf 1417261) (lf 6107619411) (lf 68727732019261) (lf 116560715481146))) (node (node (node (lf 14026940553) (lf 139654889193596) (lf 14026940553) (lf 14026940553)) (lf 67624193450011) (lf 123709890977949) (lf 3522841)) (node (lf 12550660251) (lf 17114325167) (lf 130307497435301) (lf 3195229)) (node (lf 123705863938201) (lf 876611) (lf 141303419363565) (lf 102264782405656)) (node (lf 7449485359) (lf 990910679573217476) (lf 1153060608667254972) (lf 15436611648)))) (node (node (node (node (lf 110511187435657) (lf 16913072252) (lf 110511187435657) (lf 110511187435657)) (lf 3288702993) (lf 119311441666201) (lf 141304359002305)) (node (lf 1745045) (lf 68723839311901) (lf 53332690034775) (lf 3391789)) (node (lf 8117414157133615890572) (lf 141300197744801) (lf 15906726115) (lf 3309935)) (node (lf 3020201989) (lf 14832738501) (lf 1859795) (lf 13892812828))) (node (node (node (lf 385041) (lf 17047347326) (lf 385041) (lf 385041)) (lf 103366442385556) (lf 16846135515) (lf 3252619)) (node (lf 14429708439) (lf 139101174472877) (lf 8265145767599913156766) (lf 3522881)) (node (lf 12819095703) (lf 125908377247941) (lf 139104127639725) (lf 3416479)) (node (lf 1400875) (lf 1513254010252525584) (lf 8255135803) (lf 117659287601196))) (node (node (node (lf 2214731785) (lf 16107962464) (lf 2214731785) (lf 2214731785)) (lf 532537) (lf 68725987057749) (lf 3326223)) (node (lf 7969822190145161576584) (lf 106115691405487) (lf 8302034753247350751392) (lf 3260753)) (node (lf 53330676293649) (lf 119310502109321) (lf 1648378493627121710) (lf 548871)) (node (lf 90673421238059478307651596) (lf 14698602707) (lf 1711436586065559612) (lf 15436562490))) (node (node (lf 1237141) (lf 94905178115550791936065562) (lf 123709890928845) (lf 3277083)) (node (lf 51129237069837) (lf 35738356260921) (lf 1062975421309026468) (lf 3277151)) (node (lf 106113677861009) (lf 1925339) (lf 1153054011731837104) (lf 10201194520)) (node (lf 7449600047) (lf 1761367) (lf 14093884496544902398014) (lf 1638467)))) (node (node (node (node (lf 24740957921293) (lf 14362001487) (lf 24740957921293) (lf 24740957921293)) (lf 132503030849709) (lf 123709622395033) (lf 141304224686305)) (node (lf 14295474325) (lf 12953559227) (lf 69825498701855) (lf 3359035)) (node (lf 6375612447) (lf 9445602264933595545760) (lf 16040943787) (lf 3252619)) (node (lf 1324083581831888902) (lf 14832738445) (lf 8523800663) (lf 15302098972))) (node (node (node (lf 385055) (lf 15436775508) (lf 385055) (lf 385055)) (lf 12617810068) (lf 14967070875) (lf 3350935)) (node (lf 10330428900450345598996) (lf 139100905906333) (lf 53332690051105) (lf 3227973)) (node (lf 35736342749213) (lf 1630279) (lf 139104396091597) (lf 3539325)) (node (lf 58827831877675) (lf 132506252353737) (lf 16980598971) (lf 16107536428))) (node (node (node (lf 5436088337) (lf 1966308) (lf 5436088337) (lf 5436088337)) (lf 1515673) (lf 68725718556749) (lf 3227927)) (node (lf 1270064574955225115) (lf 12953575583) (lf 9445746396616225063072) (lf 3424597)) (node (lf 88521357631641) (lf 972891882211819656) (lf 140203907735783) (lf 15033171975)) (node (lf 97318390243469) (lf 51132995624981) (lf 139105067180221) (lf 12885450816))) (node (node (lf 1728667) (lf 855787295844155546) (lf 123709890863261) (lf 3522845)) (node (lf 85837127663781805736230924) (lf 35738356162593) (lf 130857387704518) (lf 3408225)) (node (lf 7084274890716363292816) (lf 6241787981) (lf 1153054011597390000) (lf 123155503644696)) (node (lf 16040468655) (lf 122609976631495) (lf 141304358887647) (lf 1867843))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130a438c33507dd 0xde2226c44d092e 0x132439c4750912 0xde243ac17302c6) (w 0x1c8a43bc5c10b86 0x16b42ea48798e6e 0x21f615a85e890f7 0xdc431a871f0d91)) (q (w 0x11f41bc487f8006 0x1cdc36e488188da 0x1ada442c6b11107 0x18dc31a46b78c8a) (w 0x1cc432746358006 0x18de00180450c66 0x1c94443c7270d65 0x93a445c3051113))) (q (q (w 0x1662446c1a300ee 0x2ac127488f89d6 0x136a449c25f1123 0x1cdc39a4895878a) (w 0x175c44cc6b1112f 0x2264182489b860a 0x226e0aa889a913b 0xf8a44fc1cd03cd)) (q (w 0x6642794885910a 0x117426148a18a7a 0x11431f86569147 0x195e01381e88c7f) (w 0x8fa452c2a7047d 0x1c742c848a7813e 0x1c7623185d68b23 0x19a2454c3d507e1)))) (q (q (q (w 0xf4420148ab8e6e 0x11fc2378378915b 0x22c63a186ae915f 0x1b9a459c54506f1) (w 0x22d63a386e78e4e 0x8fa45bc4950be5 0x52418448b9812e 0xf542cc48bb842a)) (q (w 0x22fe24d84c2917b 0x932460c7270e49 0x95418348c38142 0x231e3a18740918b) (w 0x232622c814f0985 0xb0c465c0ab0499 0x1d064588740919b 0x1662458c1990471))) (q (q (w 0x25c11d48cf89da 0x1cd439b86fe91a3 0x1c1438148d38986 0xc2246ac6b50e07) (w 0x16e42f448d79132 0x236e23d83f091b3 0x193c46ec7310d8d 0x1bf246fc04506e2)) (q (w 0x238e2f988e1918e 0x8f2472c07b0b31 0x81c0d148e7811e 0x22ca474c24f049a) (w 0xf5404048b38a66 0x23b6441872291d7 0x17a2477c2b10471 0x23c11d48f18a8e))))) (q (q (q (q (w 0x23d604b88ea91e7 0x19ca34bc7370d2d 0x11641f346738e62 0x23e61e583e491ef) (w 0x190e26386430e01 0x198a47dc08f0101 0xf4c1f8463b8c76 0x23f62a085e88cc7)) (q (w 0x1a6216dc2db0505 0x19fa34cc73b0e36 0xb74124467f8c8a 0x23fe097804c8e77) (w 0x1c1439e41fd83fa 0x240e16c804c9203 0x1752482c2e10c15 0x175a34cc1d90d32))) (q (q (w 0x16b42eb49078b12 0x242e1ea83f29213 0x101a486c8890611 0x157c305490f8686) (w 0x244e2dc85e69223 0x1df248ac2bb0471 0x245e2ce87830686 0x24661cc83970bcd)) (q (w 0x15e248dc2f10499 0x1cdc33d491d8a4a 0x6642a384f28cf7 0x248627284f0923f) (w 0x932491c2030099 0xb94026492585aa 0x16742d1492785c6 0xefc20f84de9253)))) (q (q (q (w 0x24b62ce88389257 0x16ec497c5bd06f1 0x24ce175824c9263 0x248a49ac2af0bd5) (w 0x248e1418285025e 0x240a49bc49b0bed 0x171443742d785ae 0x165420249038b7e)) (q (w 0x24ee256860c9273 0x14e43f8493d8c2a 0x24342d1493f8fda 0x190436e83e4921b) (w 0xc2448686b10b0a 0x216414a87b88c83 0x250e14487da9283 0xa0a173c2e70501))) (q (q (w 0x1b1c1b84945854a 0x25261a1840a928f 0xfd24a5c33509e1 0x714173494d888e) (w 0x394174828285cf 0x253e173804d01cb 0x10122c5c58b0bad 0x187c47e49518792)) (q (w 0x255612f823a92a7 0x1ce436fc7270dbd 0x210430f883a92af 0x17ec2c085f892b3) (w 0x17ee2c783e48bf3 0x12e24adc3cb07f5 0x61a4aec135087e 0x24ba0c1c183008e)))))) (q (q (q (q (q (w 0x17bc2f5852f0a7e 0x257e2d385d4830f 0x2586141843f0c21 0xdc24b1c0b1121d) (w 0x1aea318c6310d8a 0x1b1619786c50e5e 0x1324b2c53f06f1 0x88402649678786)) (q (w 0xad42f549698452 0x25b62dd837892d7 0x182a488c5b91221 0xb8427f896f8b26) (w 0x13fc272879e92e3 0x1e843cd855f0686 0x168c2cd859d0f4e 0x13c24b9c7a30f26))) (q (q (w 0x18224bac52d09ce 0x2bc02649778952 0x129c1eb840292f3 0x156c27484fe92f7) (w 0x25fe2cd85a292fb 0x15744c0c52f0ae9 0x261619983789307 0x183a4c3c5bd09e2)) (q (w 0x15f44b482e50962 0xcd427a49898abe 0xf4c1fa498b89ca 0x263e04b83f4931b) (w 0xb4c32987150d51 0x1d0c3714991808a 0x2636238898c8dc7 0x264e0aa88d70ba9)))) (q (q (q (w 0x61c2f483971261 0x13941a18502830f 0x265e058824e932b 0x179a443c8870cd5) (w 0x22062c984e71102 0x1cac4ccc7050cd9 0x267610081cc9337 0x18e61b886390d95)) (q (w 0xa2418146cb8de2 0x26864b18868933f 0x13c24d1c49509b5 0xb408b49a58666) (w 0x26a619583e6934f 0x2fa4d5c0b10499 0x22ac36e49ad82aa 0x26be0a483049157))) (q (q (w 0x26ba364c6c906e1 0x2d412749af8516 0x26ce05580d09363 0x23ca4dac199047d) (w 0x1dc11d49b784c6 0x26ee2a289a49373 0x206441b89310b26 0x97411c49bd8b72)) (q (w 0x93c103824c937f 0x202446c077111a 0x26ec43140ad815a 0x1b44397864c9377) (w 0x270e1db89c1808a 0x20dc49885931375 0x8ea4ddc5b91032 0x3341fa49c58126))))) (q (q (q (q (w 0x45a066c59507de 0x8ea4e3c11300f2 0x27411d49c9813e 0x193e32780449397) (w 0xfc2322c6450cdd 0x1c9c335466f812e 0x19b6480866c8cd7 0x876111821d0099)) (q (w 0x1764111c95707c5 0x255e2c483e29203 0x8da4e6c45707c5 0x190c39249cf8566) (w 0x2746146887a8c87 0x1cd639a88790b45 0x93c126820711fd 0xf4420783f090f3))) (q (q (w 0x30c443830891ff 0x2756152823e93a7 0x175a367c6cf06e1 0x27662d689d788ba) (w 0xf824edc55f09fd 0x1c7c35f49dd91da 0x1cbc31780028d7f 0x277e2d385f68c5f)) (q (w 0x72a4f0c0e90221 0x139c2b649e38a3e 0x1cd42c549e589ca 0x13944ed458b8b0e) (w 0x27a639a85d693cf 0x123a4f5c5a70b36 0x13fa247c49306e6 0xf2c1fe449389ca)))) (q (q (q (w 0x175c2c483e093db 0x1cdc39c86dd13df 0x1b7639287230e4e 0x1c961d883ab0af9) (w 0x1c824f8c7350bb5 0x2c406b49f38dc6 0x27de1e084dc93eb 0x27e617782f10099)) (q (w 0x27ee2ba855f0fdd 0x1dd43c183bf1311 0x1324fec61d0ef2 0x22da4ffc2df05ba) (w 0xe4c1ac4a018aa6 0x166c4344a03872e 0x10d42198402940b 0x28262a985f4940f))) (q (q (w 0x15fc1ce851506f1 0x20c0694a0b8afa 0x283e1e583e2941b 0x27761e589dd0b45) (w 0x18324fdc3bf13f5 0x24e625684131272 0x28462ae85310af5 0x15f2248c0f50921)) (q (w 0x22bc3c64a138abe 0x28562a1857a915f 0x1f4c3ee849b0fa1 0x10dc21c8282942f) (w 0x157c4b789da8873 0x194e38a865292df 0x1022362c6c506e1 0x169c2eb4a198686))))))) (q (q (q (q (q (q (w 0x28762b2860a9437 0x287e326872f0d01 0x1120acc04502b2 0x157c2bb4a1f943e) (w 0x14f427c4a218c36 0xe4c1ce857a9447 0x28962ae860a8727 0x171c513c1c70501)) (q (w 0x175a515c2ab1453 0xe7c0f34a2d8446 0x10cc3064a2f873a 0x19a405f4a31886e) (w 0x28d605b824c9467 0x1c4a51bc8c70e41 0xdc42ab86c70e62 0x1c4e19583e08d8f))) (q (q (w 0xa0251cc3db0101 0x87c0264a3b8b8e 0x1d0c2c8421f844e 0xefc20984d48b23) (w 0x93251fc4ad147b 0x1cd42e94a41816a 0x29162d3859b1487 0x1a7a0fec07103f9)) (q (w 0x115c521469f8e86 0x18ce31980029487 0x12841b888dd0de9 0x291e2e2861091bb) (w 0x13fa329c6530089 0x255c2eb4a498686 0xb8430d83209497 0x25761d7895c949b)))) (q (q (q (w 0x15b24f1c20513c5 0xebc25b456d8762 0x12ee1d784ba896f 0x12e22b5c3b10ad5) (w 0xec42b443af875e 0xeae1d583c68973 0x27921e3c2eb148d 0x2c05345698762)) (q (w 0xd060078340814f 0x1282251c3a70945 0xe9c25244a1874e 0x155e1d48556894b) (w 0xeda197c325065d 0x2c05243b78746 0x36006819e814b 0x260a0cfc3a90ab1))) (q (q (w 0x1f3445745598c26 0x25862e48960915f 0x1b1a4c1c59b1341 0x18744c446c78752) (w 0x1c963928a0a9313 0x180428a856f0ad5 0xe31e80028c03 0x11231ec6510089)) (q (w 0x1954022464d8c9a 0x19463438190808b 0x64232ac68b0321 0x1a340c846878d12) (w 0x64634781908d13 0xdc2117c69d045d 0x1bac21843718d9a 0x144e38485128863))))) (q (q (q (q (w 0x144a218c7430861 0x1c6c32a45138e86 0x1a2e38286e88cab 0x1a1a328c7370ca1) (w 0x1ae434d46878e4e 0x1a3e35c86928d1b 0x1bca0c8c6b90321 0x1cbc33846938e5e)) (q (w 0x1a6e39787108ce3 0x1922326c72f0c99 0x1cc435146498e62 0x1a8e39886bc8d3b) (w 0x1c2a35cc7310ddd 0x1cc431946bd8e62 0x1b3639889468c67 0x1962361c71f0d85))) (q (q (w 0x1c7c32f46598e3e 0x1a4638f86908cbf 0x11236bc7150dad 0x1be41b840458df2) (w 0x192e356864a86e3 0x19e2332c6ad0cc9 0x1ab434246798d5a 0x1a9e35686a68d0b)) (q (w 0xd02001c6ad0005 0xd1a1a0c3a5064e 0xeb41a24347875a 0xd261d68348868b) (w 0x260a105c20b0c01 0xaac4a74601882e 0xb6e2e282da8d5b 0x1ba617585c50501)))) (q (q (q (w 0x1bae2e480f10505 0x1bbe1ce839907e9 0x1d2048c0910159 0x166203ac0170786) (w 0x28a41bc40ad89ce 0x159427485228de7 0x1bee31f86fa8df3 0x47c21584a100ba)) (q (w 0x277c18283030bae 0x1c8c46386b7112e 0x1c162d387210e5a 0x18da32bc2ab0cad) (w 0x1c263fe88210ebe 0x13fa385c59507e1 0xa4c3d447118aca 0xe6419c47158516))) (q (q (w 0x1e321ccc4f509e6 0x1c6e38a878b0512 0x13fa38fc215133d 0x1c5c2ab47278b2e) (w 0x7cc288872f808a 0x14462d985f504f2 0x102420385ff0e4d 0x10b621680de880f)) (q (w 0x1efa2ffc7e506f1 0x762393c7b312ca 0x312398c217003e 0x237a39bc01502a6) (w 0x17ba3a1c499093e 0x253e15b89478a82 0x2143d282b30475 0x1b0c1a049838106)))))) (q (q (q (q (q (w 0x24c3b5499f8c7a 0x24de2cf89369343 0x1daa4f2c3d90b31 0x1b3a505c09308b2) (w 0x22d41fc4a4788aa 0x8242b548b58be6 0x243a527c4ff0a06 0xa1c11d4a5187b2)) (q (w 0x295627284f294a7 0xf8a52bc5b3126d 0x199a52cc08508b2 0x220c52c4a5b8dc6) (w 0x5540a4879c94bb 0x16cc164893694bf 0x298e417837894c3 0x1c9c532c5410a96))) (q (q (w 0xb2c166863c8e4f 0xd061a083f894cf 0x29a61bc802d138d 0x151c2f685bb0b7a) (w 0x154c27f4a6b8fca 0x240604a6d867e 0xeec2bf4a6f8016 0x13c41c8837894e3)) (q (w 0x179c2c985bb0b7a 0x1efc3d985390afe 0x29d6050825094e7 0x1e40894a77833a) (w 0xc7c16f821c8227 0xaf42f54a798646 0x29f616489ae94f7 0x29fe2dd85330bd9)))) (q (q (q (w 0x8fa540c39b138d 0xac44f4a838336 0x2a1616885f68057 0x2a1e1e6844907c5) (w 0x1e92544c2b31389 0xb7c4b44a8b8126 0x2a3e16485f6951b 0x2a462d9849f1509)) (q (w 0x2a4e3298661014d 0x2a561d483a70be5 0x2a5e08e811f0bed 0x2a162d981291509) (w 0x6540c4829d04ed 0x12642184189845a 0x2a4a54cc3cd0892 0x29844d683070426))) (q (q (w 0x16cc4638a9502aa 0x10ac1f14a9b8592 0x4a405f4a9d879a 0x5441834a9f8282) (w 0x2a1405f4aa18436 0x1442542c5b3152e 0x151c2f64a9781be 0x21b2551c7c310c6)) (q (w 0x1fc230bc6170c42 0x185e30b87f50c26 0x2a9610982c50605 0xcbc00980a70181) (w 0x193432986bb0cc2 0xb1c1824aa794de 0xc941f24aa98282 0x2a742504aab8652))))) (q (q (q (q (w 0x114454e8430955b 0x17ca218c3cd01ba 0x115425f86cd0a1e 0x231c54a83e30b22) (w 0x2712287ca871556 0xad43d18aaf84ba 0x6ec3d54ab18c42 0x6a43f6865114d6)) (q (w 0x624558878f057a 0x29c06080130c66 0x143c2c683cb01be 0x220c5438aab0d3e) (w 0x1934350814b0e46 0x194c330864f0ce6 0x2a142d98a9514de 0x1c84463872d0c8a))) (q (q (w 0x62612d859b0b46 0x115425f8341154d 0x6242c783e307ca 0x2a54371863d0d86) (w 0x19145428a6f0b66 0x220c39088c70e5a 0x96c2cd85a30e46 0x18d40ca81d48313)) (q (w 0xcb41c48387053a 0x19dc33886390d42 0x144413880df0cea 0x7bc1f383e30b1e) (w 0x17d425f81f30aaa 0x52c0c482cf0bee 0x16cc54a868d0d3e 0x1cb43228a8514de)))) (q (q (q (w 0x2a1c5558721118e 0x166c2d187231106 0x126c1a0418984b6 0x198437180a70796) (w 0x2a5431e86c30ca6 0x131a14ec5b3118e 0x37c22a88f706fa 0x29c32e86730d9a)) (q (w 0x291a196ca871556 0x163c11683e30006 0x7cc2aa832d04f2 0xa7416785f514ae) (w 0x62405f80c50026 0x1cac381869f150e 0x2a1453785b3152a 0x1c84463872d0c8a))) (q (q (w 0x168c39188831556 0x215a0c4c25b0b36 0x1fc20f9c6230c42 0x7cc196c7eb0c3e) (w 0xd020c4c1890683 0x1cb432281890e6e 0x62612d859b0b46 0x231c5428a6f1535)) (q (w 0x11a21a0c2c91542 0xf2c47c83e3070a 0x194c37686f70942 0x11a21c4ca9d0c9a) (w 0xe14234c6390de2 0x2aac1e588f907c6 0xf8c1c283e48a1f 0xe142c78a96870b)))))))) (q (q (q (q (q (q (q (w 0x128437a86730d9a 0xd041c485550a1e 0x17d455089af153a 0x2aac0c482c90bee) (w 0x220c54a8a6f150a 0x1a7c46386b70c8a 0x168c390872d0e46 0x62612d859b0b66)) (q (w 0xd061f28385065d 0x19841a083cb014d 0xd0632686530d76 0x143e1d183a70989) (w 0x4c4d68a6f0681 0x143c3968645018a 0x168c395870302aa 0xb14183462384b6))) (q (q (w 0x188c338c2130ca3 0x1cb435b861702aa 0x9e2311c25b0b46 0x1b3411685b50382) (w 0xedc36a86d30c6a 0x4c26284c308aa 0x31409381290242 0x188c0208143017e)) (q (w 0x1a7c322870314de 0x168c390872d0e56 0x9e65438aab04b6 0x1bdc1db84a50989) (w 0x19c432686530da2 0xedc38184c48b6b 0x1a4c36986b5094a 0xb1435d86a3060e)))) (q (q (q (w 0x3140d98aa7065e 0x16d2311c15504b6 0x266433586b50e02 0x55412d86230b6b) (w 0x1da430987648c47 0x4c2da80c48ce3 0x185c0aa86710c46 0xf942ce8a8704b6)) (q (w 0x16d613c8585070a 0x188e41a86131059 0xc1c338c1b30189 0x50c39686b70c8a) (w 0x1c0c0e086888ceb 0x6bc0d484c50c5e 0x50c01d80c5153e 0x144c0e0862e8d13))) (q (q (w 0x67c1db86890cce 0x149434d86310da6 0xcbc2f686bb0d46 0x26ec33a8973057a) (w 0x96c163803f0076 0x7062a3885e807f 0x17b455186130f7e 0x1c7c18282870c5f)) (q (w 0x4c06289990d6a 0x26ec12d82c7007e 0x16d430b81430c46 0x16141f28a59070a) (w 0x9e42c385810b06 0xfe3118aab150e 0xa1c0a1c2890c5d 0x55406281b30612))))) (q (q (q (q (w 0x1b8435b86450c2e 0xfe4dd825b007e 0x9e615d82bd0f15 0x16d61bf837d07cd) (w 0x188e30a861310ad 0x188c436861f10b5 0x50a01fc03f0c5f 0x86c4b98309057a)) (q (w 0x168c2c2861714b2 0x266444186b50e56 0x96c0a987370cd2 0x62401f862f1376) (w 0x78c08b879e807f 0x184c3df41438332 0x9e42f681431546 0xa240c4c23f0287))) (q (q (w 0x7640a14675850e 0x8fc00e85250326 0x25cc15e81170bda 0x1ac435986971182) (w 0x9e40c441438612 0x55433a8143042a 0x26ec042808304b6 0x62612e823a8287)) (q (w 0x19d615a82bd0f1d 0x30a0a1c1430c2d 0x30a344c00b0012 0x1984349c1b3014e) (w 0x84c330c6890ca6 0x5545308aa1060e 0x1cb432286b70592 0x1c844638a951522)))) (q (q (q (w 0x166c2d9825b0b46 0x112622484c28d37 0x14e427289870bd9 0x1f843f786a194fe) (w 0x6243f2862b0fda 0x21433a85f10106 0x17b401689308d47 0x50c34d86a28d87)) (q (w 0xb2438f4143897a 0x1a8e13c86750d37 0x1b563dc819910a5 0x1ee408b85410d85) (w 0x1b0e41188570f3a 0x78c2f680eb12d9 0x1efc08b8111005a 0x1b0c30f87a3105e))) (q (q (w 0x1b0c34d832c8d87 0x1adc35181f3047e 0x18bc2cd85a30e5a 0xfc04180850286) (w 0x184c3c2403f84b6 0xe1423441438f12 0x11a654e83e3065b 0xc12361c77914d1)) (q (w 0x1b0a376c28b029e 0x15042f685bb0b7a 0x1dfc376876b057e 0x1adc34d876d0c3e) (w 0xb243c285a30e5a 0x50e0a1859b04ae 0x24c2361c2b50311 0x18843c246f18ef2)))))) (q (q (q (q (q (w 0xfe01f81430ee2 0x50e3ee86130fb1 0x1f9600a81510189 0x1f5a411c92f0bd9) (w 0x1f643ea87c90d42 0x22ec3c646a18f9a 0xa1c15d82bd0f52 0x25fc39686b70d42)) (q (w 0x50e3b7825b0286 0x1f62350c25d0635 0xfc0a187c50c42 0x50e46183fa807f) (w 0x22ee3d185390f3d 0x24be358858514b9 0x24c60a48309121a 0x83410a8a730f75))) (q (q (w 0x1efc29c87ba92db 0x20d449d881e930f 0x9cc31882c31042 0x7640e980f7037e) (w 0x4c0d7832f0d76 0x10c41c283e3018a 0x1a7c34b88830cd6 0x16042c2859d064a)) (q (w 0x1abc35886b30b0e 0xc2448686411262 0xa1c12d814912da 0x179c4c385250bd6) (w 0xaf445d893f1376 0x17ac2f382b50576 0xefc26d40f79376 0x25b62ce895a9263)))) (q (q (q (w 0x22ea0e0c5410381 0x291e2f585e7057a 0x3de4dd80f7010a 0x259642f882712c9) (w 0x297629c854514c5 0x51e00a81470189 0x2592534c3bb09b5 0x16ec2de896594ba)) (q (w 0x17fa535c5ef0bd6 0x26942f385bb0b7a 0x1fbc3f0893f09ca 0x1a8c15a8a7d0fda) (w 0x168c39686b714d6 0x3de12d80f70b36 0x1f54351c5390bcd 0x14fc3ec4a6b8fb2))) (q (q (w 0x26943e44a738bde 0xde453985df0faa 0x29ac2c985bb0b7a 0x3de01f80f70f9a) (w 0x1e122efc9bb0bd5 0x2692535c7810d46 0x1e142c986f10a7e 0x3dc53587810eea)) (q (w 0x20741bc403f807e 0x1a8616186a081ef 0x3da535c1550609 0x29ce53f85ed0b7a) (w 0x17d441c85531491 0xc1435788c714c2 0x166c2d98a73050e 0x1f9c42282c902aa))))) (q (q (q (q (w 0x13944d286210c26 0x20fc42089590a72 0x96c3e7883d1016 0x16f44d280f692b3) (w 0x1a8c29c84e50b76 0x20f4405883f1082 0xfe01f877b12b2 0xde24acc093047d)) (q (w 0x6644ac4a739066 0x2a1e170824c950b 0x2a5e12e82e10495 0x194254dc0830311) (w 0x1674486465182aa 0x21641a18155109e 0x25fa54ec61913b6 0x2a8e34d8aa19112))) (q (q (w 0xa2410a8a9d10de 0x22843e04a9d84b6 0x21ac40b8a9d154f 0x2a76430886709ca) (w 0x295c2a98a49109d 0xa741678ab18bea 0x16cc40b8767017e 0x2ac214ec737118e)) (q (w 0x52c14e4ab18b66 0x9744c1829d8f4a 0x13943128859155e 0xa72559c61b10de) (w 0x97455989830566 0x2184272862510b2 0x2ac4168861b10de 0x1c8439688c70c8a)))) (q (q (q (w 0x2164437859b0b46 0x2a743f986250c36 0x205c433886b09ca 0x96c42187db10c2) (w 0x183a14ec03f0f0e 0xb46256889513f2 0x4c1a082130ca1 0x1adc0aa89ad018a)) (q (w 0x19143f287231106 0xe3c01143418e5a 0x6540dd81d303a2 0x19460a8863c871f) (w 0xc7a4c1c25d0641 0x25a254ec2e104ba 0xc7a558c983146a 0x2a3612e8323151a))) (q (q (w 0x27fc2fb84951129 0x268c1fc4ab38586 0x1c8442c86e3077e 0xf2c2ce85a30682) (w 0x276c19f8343109e 0x96c418876710de 0x1b8c1fe434190d6 0x168c48687210176)) (q (w 0xd0c42783cb0b3a 0x21bc1a089db067e 0x96c14482151546 0x13944358aa710d6) (w 0x276c1a1884e8683 0x2a8c486886f0b3a 0x22843e08289042a 0x21ac12d83410282))))))) (q (q (q (q (q (q (w 0xb84307434189ca 0x1c8437183f9092a 0x213c1e5859d0b46 0x157c4ed833f0686) (w 0x17d41618ab09347 0x20cc1a184ff0aa6 0x2cc4b44aa78b66 0x21645598983049a)) (q (w 0x2a9c42783cb14b2 0x97454682b30f4a 0x1c8446385b31066 0x166c2d187231106) (w 0x96c27289a310de 0x219c43583410fe6 0x1f6c14e8861102e 0xfe01f88430f0e))) (q (q (w 0x15aa14ec3d70b31 0x26541a184ff0342 0x104c26c434189ca 0x260e44483029067) (w 0x20943ff876111bd 0x1d443d688de9347 0x2aac46f4aa78f62 0xae44ac4ab194de)) (q (w 0x26a427b4ab38332 0xf8227bc5250ba2 0x1302194c329064a 0x1e2a2e8c3a3074e) (w 0x62411c81990126 0x77c18d49a984ba 0x24c3ce41df939e 0x49c0908272939f)))) (q (q (q (w 0xf9447c858f014e 0x18c433286bb065e 0x19960098aab0d9e 0x2ad615982b10f15) (w 0x77a365c6cb08cd 0x77e013825d13fe 0x2ade2cd82c90be9 0x217c429861910c5)) (q (w 0x2aee4e7823e9573 0x2a143df4abd8daa 0x2b0630c87a3157f 0x2b043e18a850f4d) (w 0x1ee2542cab9157a 0x1efa560c79d0572 0x1e9a561c7a30572 0x2b0c30c87c30572))) (q (q (w 0x142455b8a851582 0x20d2542c5ad0a4e 0x20844168ab70c32 0x5441844ac58752) (w 0x237a564c21b158f 0x237a565c75f0ffa 0x237a566c7651006 0xff2567c769100e)) (q (w 0x1b8c46f8705064e 0xff446e43278e42 0x2ec193800f0eae 0x166c16483050bee) (w 0x2b2c5668619159e 0x2b145648ab107be 0xe2c2278a851552 0x17542eb846308ae))))) (q (q (q (q (w 0x96c2d6828d154a 0x1adc39088c70dc6 0x225c441872d0c8a 0x15542fa43278e46) (w 0x1c1655987ec8aab 0x45a3abc5270f56 0x26d442f41df83be 0x9a44ef48dd8f7e)) (q (w 0x231c2d684991532 0x14ac1b8870e84d3 0x77e04181de86e3 0x1df2387c0b70099) (w 0x6644774a85816a 0x84c165830291df 0x5041668304958b 0xc22568cac511be))) (q (q (w 0x2b5610a8ad382aa 0x20ca56bc45713d5 0x157c1684833895a 0x1d3c3c888de95b3) (w 0xea455b883495b7 0x2b7e2848ab695bb 0x96c0628665017d 0x21c1c786348ccb)) (q (w 0x18fc0ae820f0cca 0x1b3c342864b0d92 0x4c0dd8002841f 0x47408c80c104ea) (w 0x1b3c12d86650236 0x9dc09182708183 0x21c31a822d0376 0x1822060c6c90182)))) (q (q (q (w 0xc8a08cc55d0b82 0x2654432427584ba 0x284a332c815109a 0x7bc3634685877e) (w 0x16b4148871c95c3 0xec0ae868895c7 0xec060820e8077 0xee366868304b6)) (q (w 0x211441c8ad9107d 0x30640e859b0b3a 0x29e20aec38f0c65 0x4a4261420f84ba) (w 0x28dc2fb411b8236 0xe3e5648ad08253 0x2952341c1950005 0x2b4629e8a798332))) (q (q (w 0x1fb43f787f10f56 0x2192572c28d051e 0xcac51184f509ca 0x6644da808307ca) (w 0xf841be83b687cb 0x2b9e0aa8457098e 0x2b9c429861905a1 0x2aa42af864d0da2)) (q (w 0x218c4248ac9154a 0x217c413876110ba 0x16741f287ed104a 0x1c0c2d185850b36) (w 0x1cf435b86df1182 0x96c572873f0e72 0x217c53c886487cb 0x2af630c8abc94f3)))))) (q (q (q (q (q (w 0x2ba655c8ad110d1 0x2bae3f68ad10fdd 0x2af4193897f15d1 0x2af657581cf04b6) (w 0xefc574c55f0ae9 0x204442e885315db 0x2bc604987a095df 0x2bce4da88a109ca)) (q (w 0x14244bf8a37156d 0x1ffc577837110c6 0x2bac55e8af3104a 0x113c22f852514f2) (w 0x2b8c2eb85d508ae 0x2b942d681cf07ca 0xf0438743e584b6 0x104c1a184d70812))) (q (q (w 0x199442681a1095a 0x219419385a30b3a 0x189c3f8885f102a 0x96c2e6882f0c5a) (w 0x19961a189e68c4f 0x1c3e423880f10aa 0x18c00c4ab78c32 0x104c1a1835f138e)) (q (w 0x281440c8851077e 0x25cc55c8ab70c52 0x166c2e6846308ae 0x8544c940638b3a) (w 0x96c3f687bb10a6 0x2b9c34489c09327 0x27065648aa902aa 0x1fa255ec34313b5)))) (q (q (q (w 0x1f843f78ae78cca 0x2adc2e88aeb9382 0x191435b86191326 0x1cf438186df0e7e) (w 0x23042d1859d0b0a 0x96c2d685d50e72 0x2b24554863695e7 0x1da43fa88350376)) (q (w 0x9cc0f88af30f86 0x25cc08880db04ee 0x24040418085010e 0x16142cd80630652) (w 0x1b7c46085a30b0e 0x1cfc39c869f0d6e 0x2b942d685d50e66 0xc9c4944af384b6))) (q (q (w 0x96c55c87eb156e 0x2ade31386190be2 0x27040dd87550005 0x1c3428681f10a56) (w 0x1b0435f827704e6 0xe1c088832f01b6 0xf844b98083010e 0x17442c28a59139a)) (q (w 0x230438183290b46 0x1a7c35b86450dbe 0x1ccc39f87390e7a 0x16b422b85d70b16) (w 0xc9c4bf400384b6 0x162e12d87ed1572 0x271a031c0630b45 0x13c4d286c18062))))) (q (q (q (q (w 0x1eac3ab803b09ca 0x1f7c3f087ef0f1e 0x1a3432288830fc6 0x1cb439183270d3e) (w 0x113c22f80630e42 0x149412d85ad08c6 0x189c57980030b16 0x18e01f8ae507ca)) (q (w 0x168c27885850e25 0x21a436f88c109ca 0x18c2eb89eb0e72 0x14940018ab70b16) (w 0x2b942d6862715e6 0x18e01f83e504b6 0x1c5c0df819f0a25 0x168c0228acd0b06))) (q (q (w 0x23045648aa51552 0x1ccc39f87390d6e 0x20b43b285ad0baa 0x16620cfc25b1546) (w 0x3ac03f83790b82 0x14944d280930222 0x113c22f87a3033e 0x21b4272882f08c6)) (q (w 0x67e432825b1546 0x191c1f1808702b9 0x193432781490b0a 0x2a9455483090b46) (w 0x1a3436f88c11592 0x175c39f87390d6e 0x217c40a8215033e 0x200c41687f10f7e)))) (q (q (q (w 0x96c57285ad0eca 0x218c56c884882bb 0x166c413885d10a6 0x2b643db419f8b3a) (w 0x144e3d987b90f7a 0x1c364078343108d 0x237c00e81bf03ad 0x1fec40f875d138e)) (q (w 0x276c307870d095a 0x24c20ebc4e50abe 0x2b664258755895a 0xb0c0eb881310aa) (w 0x2a9428982150e3e 0xefc20984de83af 0x2bce42d881910a2 0x96c5648aa903ad))) (q (q (w 0x1fac3aa87e883af 0x67c57981d70fc2 0x168c4b9859b0b3a 0x1ce435b868d1182) (w 0x2b942d685d50e7e 0x208456541d784b6 0xf140fd822a8eab 0x157c28085750aee)) (q (w 0x27ec3f54acb89ca 0x149c3aa49fb8fc2 0x149c46f4af58f72 0x1ef441487631002) (w 0x2a945548af51596 0x96c57789fb1592 0x2b7c3e149fb8a4a 0x149c5674adf954e))))))))) (q (q (q (q (q (q (q (q (w 0x2aa456e8adf1546 0x96c2d68ac9154a 0x166c500857495bb 0x1fd43f583bf1262) (w 0x1adc4fd8add0fc2 0x16b4390872d118e 0x2b644094a018a4a 0x67c579870f1596)) (q (w 0x28042d1859b0b3a 0x113c22f81d70a4a 0x96c572846308ae 0x2bac4c941d782ba) (w 0x1adc25e80030ba2 0x1cf4381873f0c8a 0x9cc13b81f10b3a 0x2144b9811101b6))) (q (q (w 0x1b7c2c283e30106 0x1ce446085a30b0e 0x175c399869f04b6 0x1a143f740038b5a) (w 0x1a1610682150fc2 0x2b2c2c9893b1095 0x1a140ec852509e2 0x144c387823f0326)) (q (w 0x1a340ae8003033e 0xf84195859d0e7e 0x9cc1618117003a 0x2144b9811101b6) (w 0x1b7c2c283e30106 0x1ce446085a30b0e 0x175c399869f04b6 0x2bca001c5ad15ca)))) (q (q (q (w 0xc3fa88351382 0x36c13b827303e2 0x20c04289730222 0x161c2c2859d07c6) (w 0x1b7c46087030b46 0x1cf434f86b70c8a 0x27ac399873f0e72 0x18c0ae81d70bae)) (q (w 0x2b942d6825b07ca 0x115c4f44003807e 0x276c3bf891700c7 0x2a8c3c4415d8c32) (w 0x95c2d6815d03af 0xb0c307415d8ee2 0x1adc1fc871f092a 0x1c8439683cb0dc6))) (q (q (w 0x245c1a185a30efa 0x95c2af89db067e 0x1db40ae81d783ae 0x1dc427282571142) (w 0x1e043ba87830f0a 0xe01f8ae50006 0x161439c86df07c1 0x76622b8a430ba6)) (q (w 0x2374441808311f1 0x166c42685a30e46 0x215c30e886d0682 0x149429a832b03b2) (w 0x73c0cc8a7909ea 0x217c43284e5102a 0x161454d89cc83b3 0x1ce436f88c10b46))))) (q (q (q (q (w 0xd0622b82778bae 0x269401d804f0d81 0x1754292852707cb 0x1a343228883112e) (w 0x1cb439187a30d3e 0x118c227845f0e42 0x21b42cd89eb0b46 0xa3c1a088570c3a)) (q (w 0xbd42d681d90f7e 0x2054416880304b6 0x76642f886509ca 0xf92107c82f041d) (w 0x14942948527089e 0x2b8c2ea85d70f46 0x1a343228883112e 0x1c8439687230d3e))) (q (q (w 0x139441688030b5a 0xf963df828f10be 0x168c2cd8a9d10d9 0x1efc147834107ca) (w 0x205443281d9041e 0x76612d82f50b5a 0x166c2d686a10be9 0xe1c0ef83e6841f)) (q (w 0x220c107850906e2 0x1c8c3cf88c704d2 0x29142d182910e42 0x1ffc431859b13d6) (w 0x73c30d8825104e 0x1e820efc457044a 0x21a44f580930522 0x66445084e5047e)))) (q (q (q (w 0x77e30d845703be 0x215436a853d14a9 0x18940e781df10a6 0x83e14789ea83bf) (w 0x26a2134c7bb10c6 0x9dc1a0c28f0522 0x96c2d6845704d2 0x9de018811684d3)) (q (w 0xf9601d804f139e 0x17542928527134a 0x191444188970f3a 0x113c22f869f0d1a) (w 0x1c84396872308c6 0xa3c27285a313d6 0x203c42a87fd0b36 0x216c3dc882110a6))) (q (q (w 0x186c31281df04d2 0x76412d82f50b5a 0x9d6112827483bf 0x9a2289c34b0ae9) (w 0x209c5464269953a 0x166c2ce8af28d0b 0x24c428488b68d43 0x1ebc3e187b906e2)) (q (w 0x1e72360c7b10f5a 0xf9641087fd07ca 0xc42f989c70f4d 0x15d424a82290aa6) (w 0xf941df89310afe 0x231c34f82f5134a 0x1cb4322868d0e42 0x96c2d187231106)))))) (q (q (q (q (q (w 0x1e4c540833887cb 0xf9635084f107ca 0x15fc2ba82210ad9 0x139c4098855077e) (w 0x1b0429383e509ca 0x175c292844f08be 0x231c44b8ae30baa 0x1a842d187210e46)) (q (w 0x9a43428a9d0682 0x96c0ec81df04ea 0x15bc52441d98b5a 0xcac1e584f10efa) (w 0x62404183e707c6 0x115c2eb87390dbe 0x2a3427286250efe 0x1394450876d051e))) (q (q (w 0x1e043ba87830f0a 0x16b400181d90ef2 0xd0c41c4003807e 0x211448689db0b3a) (w 0x96c10a8aa302aa 0x1174557879883b3 0x22843da828f13d6 0x2a320efc84109ca)) (q (w 0x1f9c0ef88450c36 0x96c405881d03b2 0x139445087b5051e 0x3da0efc841107e) (w 0x24c429d852d0952 0x2112134c6191596 0x1ed43f382691546 0x9d63128a8c84d3)))) (q (q (q (w 0x22840ef883b04d2 0x20fc420825b09ca 0x20743bd883d1016 0x2702001c03f0006) (w 0x1cfc32286b7154a 0x1c0c2e887390dbe 0x115c2d685d70e7a 0x1fc457387f483bf)) (q (w 0x77c3f687e10fde 0x230452c89730566 0x16142ce87390dbe 0x115c03189eb0bae) (w 0x77e12d82870b5a 0xcac39c86df07cd 0x13d4042846315c6 0xd060e781991586))) (q (q (w 0x14a4293844f0d9d 0x2a942ea85d70c7e 0x5040a886b7112e 0x168c486872d0e46) (w 0x21b4419884d0b3a 0xd043df82151546 0x2194313885709ca 0x20b43f8885f102a)) (q (w 0xa1c2d687651006 0x2b721a0c1df04b6 0xe2c22782b915de 0x17542eb879f0a4a) (w 0x231c35b889715c6 0x168c390872d0e46 0x16b43f6858b033e 0xd040ef825b050e))))) (q (q (q (q (w 0x24c42548378833f 0x2154415833307cb 0x288c27284e71026 0x203227ac1991142) (w 0x14b41d682d107ca 0x157c56589db0a76 0x20cc42542d189ca 0x167438782d11026)) (q (w 0xe2c22789fa85a3 0x1adc44b85d50bae 0xb442d1872d0e46 0x96c2d68ab709ea) (w 0xf9623189ea85a3 0x228427288690f42 0x261227ac2870572 0x13fc4bd83590ab6))) (q (q (w 0x13941df84130686 0x281441b881910a2 0x9222b6c59b0b3a 0x43c0ce82c300fa) (w 0x1b1c01881b50bea 0xdc0278015042e 0xec0c98231046a 0x1d5c2278a55134a)) (q (w 0x175c27285250716 0x1fbc3fa87ab0baa 0x225c3f187df0fc2 0x1a3434786451106) (w 0x1c8c193869f118e 0x15b42d187210e5a 0xa1c2d685cd0c52 0x96c1a084f503be)))) (q (q (q (w 0x113c500403b81ea 0x225c2ea85d70716 0xec35085a30e46 0x67c16884f50582) (w 0xa1c2d685cd0682 0xfc00181df04b6 0x43e2c285a28077 0x1ce436f88c107c6)) (q (w 0x67e042846315c6 0x14942f985530ae9 0x175424a856d0f4e 0x231c44b89311312) (w 0x1c843918625077e 0x1e7c3cb87930f42 0x67c4b9879d0f46 0x96c0ef803b0566))) (q (q (w 0xc143803f0b5a 0x57412b81d68077 0x284543415d8ee2 0x1df412983cb07fa) (w 0xcfc48b834300c6 0x37454c419f93b6 0x6fc01088de83af 0x74c34c87310372)) (q (w 0x6ec34341b98b5a 0x2242c7858d0c6a 0x1b2419588f707c2 0x1494294852709e2) (w 0x6b40d881d70372 0x166c4f58a91034e 0x1dcc2d6819f0f12 0x1db43ba87770e9a))))))) (q (q (q (q (q (q (w 0x1e043c184e51142 0x231c37184630f0a 0x1b7c39f868d0e66 0x50a044cae30e72) (w 0x1df416182530796 0x125420989df0b46 0x24c42b6878909be 0x1dfc4fe8625077e)) (q (w 0x1b8c46388c10112 0x1dac57187330e72 0x22843b6815d0566 0x1dd43c1878509ca) (w 0xa1c01f803b0f02 0x76441d403b8006 0x139412d87e704d2 0x24b42d140898f6a))) (q (q (w 0x1ce44ed88c10686 0x11744f585d7108a 0xb3c29386c68287 0x225c4ef85f30baa) (w 0x1c8c2328453118e 0x21142d189eb0e42 0x24c40608989092a 0x50c41d8625077e)) (q (w 0x1ed404482b30f32 0x210412d84e51142 0x1dec41e880b107e 0xa1c01d87f9103a) (w 0xe01f85ad0006 0x21dc01dc3db0b31 0x13c429d852d06f2 0x1f442ce89dd0656)))) (q (q (q (w 0x13943e689db0686 0x1e3455787c48113 0x27ac1438299052a 0x22843d480890fba) (w 0x14b41bc408989ca 0x24c42ba84a90a76 0xefc3e686190abe 0x1754293838e8183)) (q (w 0x9d20a1c5a7052a 0x225c0a187c50566 0x168c39687230d6e 0x1f4c06087dd0ada) (w 0x115c227845f0f1a 0x22843d4808908c6 0x1f2c3e387530f9a 0x1f64272825b0f92))) (q (q (w 0x1f3c3b787d50fae 0x175a001c03f0006 0x115c44d408991ae 0xfec05d84c28183) (w 0xf2c2cf849b139a 0x2d4528414388ae 0x67e4e2878a82bb 0x238c26041a78332)) (q (w 0x8941588322835b 0xfe453685f28363 0x6e62cf86e3118e 0x6fe2cf849b0be5) (w 0x1c020ebc2b91389 0x165420141d98cd6 0x85e159878c83bf 0x2892134c59707e5))))) (q (q (q (q (w 0x9d62e3861905d6 0xb3e11383bd1429 0x93a051c0a30c6d 0x6844bc42d184be) (w 0x9844ff824b049a 0xd0616e81a2864f 0x48c01286490c9d 0xa0a091c0fd01fe)) (q (w 0x8040e5438f81d2 0xe861dc83a087fb 0x214231822315c5 0x119614382388447) (w 0xfca27ac1450609 0x13bc2f6458b883a 0x1f3445944ef87ea 0xfc41cb833a8c4f))) (q (q (w 0x17a423686268d0b 0x11f42f746998bd6 0x16f42dd862706f2 0x13c2313c7cd0d32) (w 0x14e42f481870b26 0xfec52d80be830f 0x1a8615e878c8d33 0x5241f188ab017d)) (q (w 0x1cc61c088de8d83 0xf8c1fc88830dc9 0x16ec2f447578796 0x1ec60aa88c48ef3) (w 0xfc240ec88307c5 0x13a42cc482f88e2 0x21de1e583f89067 0x23ca44dc28711e5)))) (q (q (q (w 0x191c01148ab8576 0xce427848b38c9a 0x231614a8302916f 0x237624d849d1321) (w 0x1bfa471c65f0149 0x52c451481d903a 0xc1444380c291ef 0x234e46985d6922f)) (q (w 0x237a496c0951151 0x6224bcc2cb059a 0x4b4126497b850e 0x262604b8188930b) (w 0x264e10d81570611 0x34a4d4c5ab0bad 0x229a04dc16d0136 0x21c319416d8572))) (q (q (w 0x17dc47084c28c67 0x270622b84c291c3 0xf5446d49fb82aa 0x101e1a1840691b7) (w 0x27324fec6f50945 0x225c4418457120e 0x16a429385d4920f 0x28562b1860a9403)) (q (w 0x111248dc0af1235 0x4ec30540e781ce 0x1822511c55f0c12 0x259a512c4ad0c32) (w 0x1ea24b3ca131446 0xce2528c2951142 0x2abc3c64a5b8736 0x228414387a90532)))))) (q (q (q (q (q (w 0x29b63ea87d709ca 0x1f5c3ea84e514a1 0x132528ca6d0f8a 0x29443ec4a6d82c2) (w 0x2a605480d094a3 0x208e3e68a7f1045 0x17741f083c90b31 0x1f3c1958823088e)) (q (w 0x13944d2894b09e2 0x1f5c3e48539030e 0x220c14387cd0fb2 0x29443ed85a30e46) (w 0x208e3e688728bbb 0x1f222eec5dd0fa9 0x13943ea48739492 0x1f743ec855f10e6))) (q (q (w 0x16742cd87d70fa2 0x13a428045dd8bba 0x13a452448738ab6 0x5c45364a518ab6) (w 0x28962af8a2494db 0x2a06244853f0bd9 0x352488c6131221 0x26a254cc0d9025a)) (q (w 0x170c14e49a988a6 0x16fc2e48a72853b 0x1e5e3cb83789537 0x275a54ec3530689) (w 0x118c5074aa38b4e 0x2ade22b85d6955f 0x1832565c01b01ad 0x93256cc4a90b86)))) (q (q (q (w 0x52c4694add8166 0x27fc56e804c95bf 0x2b9e44b8ae295cb 0x285240ec81d0985) (w 0xb5418e4a1585c6 0x2bbe10181ca95d7 0xa0a57ac2b30311 0x1e7a57bc5bf0552)) (q (w 0xa9c11d4af98126 0x2bf64f1861095f7 0x1e3a57fc3770919 0x53c3b54b018532) (w 0x53c22c881c9607 0x2c1603b824c903b 0x2c1e1ea807707e9 0xfca584c51d0b31))) (q (q (w 0x225c4f746858d0a 0xdd457f49ef9106 0x118c042890095ff 0x169c2f949018796) (w 0x2c3607481149617 0x2d42054b0f8556 0xa1c18d4b1187b2 0x27fc51a804c9627)) (q (w 0x2c5629985e8946b 0xa1258bc2d50495 0xddc3758aef95de 0x1acc18340f181e2) (w 0x20de41b83788dd7 0xa1258cc06f0031 0x10cc25d4b1b838e 0x1b0623186c0963b))))) (q (q (q (q (w 0x278258fc2b5030d 0x171c54d4b218556 0x1f363e683789537 0x1c423d9c7b306f1) (w 0x18844a7471189d2 0x1be62e086f8929f 0x29724c3c1c1130d 0x14dc5324b238a66)) (q (w 0x2c9629c892094cb 0x2692048c3d90121 0x13944d24b278a76 0x285630d8a14934b) (w 0x1f92078c5c901e1 0x95456447e584aa 0x2ca617889849593 0x258a4ecc29113b1))) (q (q (w 0x1e5456d4963882e 0x2b364168acc95b7 0xe3a567c835159d 0xe9c3a14b2b8556) (w 0x22d62cf88b48e87 0x28a218c5b70861 0xe9c46e40a38016 0x11a61d384688b6f)) (q (w 0x18da1c4c3a70711 0x17c4cf46379556 0xea400584c30982 0x24dc0fb895b024e) (w 0x126c1fc873d0e06 0x6fc37183cb0b3e 0x169c2eb8733118e 0x170c3e648dd88ae)))) (q (q (q (w 0x2772596c5c50b82 0x21436049dd8b3a 0x11a655584688d83 0x2cbe4dd84710bcd) (w 0x252c19a841d04d1 0x2cce2cb84f09663 0x71c298855b0a45 0x150c2988a72838f)) (q (w 0x287e50f815a966b 0x29ca59bc2610499 0x2bea59cc53b0a5a 0xf543374afb8132) (w 0x2cf629785e89677 0xa0a51dc51b1475 0x2d062e48b3f81da 0x54e0a980150185))) (q (q (w 0x7de2fb81f70be5 0x5b25a1c52f0bdd 0xd1c205416d8332 0x15f41ca85768817) (w 0x2d1601681e6872b 0xa2efc4810bbd 0x1940184b478632 0x17525a4c111022a)) (q (w 0xe742f54b4b8b02 0x169c49b4b4d8bd2 0x2d4644585a2969f 0x5244864b5382aa) (w 0x86446f4b5584b2 0x2d660d1825096af 0xeb41d884931055 0xec646085a2875b)))))))) (q (q (q (q (q (q (q (w 0xfd21d6c3ad104d 0xad44db449387aa 0x20ae04c8af4904f 0x2bea5adc09f15e9) (w 0x3a413f4b5d84be 0x2d7e04f88a484ff 0x3a41c782430101 0x27560cc89d496c3)) (q (w 0x17ba5b1c2a90475 0x17a25b2c481055e 0x1aca5b3c5bf0552 0x2dae1818b698762) (w 0x1ec25b6c079047d 0x2644aa48899112 0x2dc6047895496df 0x27525b9c25f0479))) (q (q (w 0xa644f54b758126 0xad44c44b7788ba 0x2dee09e803e96f3 0x6225bec25f0499) (w 0x16fc151828300f2 0x14940ea407985aa 0x2e0613189ca96ff 0x1c8a5c1c19903c9)) (q (w 0xae45b74ae795ce 0x2e1e195835a970b 0x2d825c4c2bd16dd 0x261c2f64b8b87b2) (w 0x197c0534b8d8b7e 0x130c1bf84c4971f 0x1f0429e886a86ff 0x10f42cc4b91930e)))) (q (q (q (w 0x26541228a189727 0x2e5e2078870972b 0x71e27485c7038d 0x20da5ccc95d0809) (w 0x252a5cdc4750a6e 0x20da5cec4e50a7a 0xeb443a4b9f87a6 0x1361d6804c90eb)) (q (w 0x1ab216bc3ad05ad 0xeb449146ad875a 0x22061d688809247 0x21e24b4c3ad12d1) (w 0xeb410f4879875a 0x249e1d68926843f 0x7f24fcc3ad13f1 0xeb44ff41fd875a))) (q (q (w 0x8761d6821c93ff 0xde2379c3ad0de5 0xeb45464379875a 0xc9e1d68326951b) (w 0x29b20c3c3ad030d 0xeb44b34a6d875a 0x28d61d68a3492cf 0x2c7a572c3ad15c9)) (q (w 0xf445cb43ad875a 0x2e862c089d6963f 0x25bc2af82410a09 0x13c427383788483) (w 0x17041bc43eb87d6 0x216c24087a69747 0x2e9e1a38402974b 0x21b25d4c5630099))))) (q (q (q (q (w 0x1a8a5d5c8630ada 0x17142cc4bad8c26 0x2ec64ed885e975f 0x2ece41c86651081) (w 0x215a5dac1b30611 0x7f43074bb78e1e 0x186443549319262 0x2ecc41f4bb98c2a)) (q (w 0x212c576884c9767 0x8a41e187249777 0xd0c2af8970977b 0x149452a49718c36) (w 0xf442388b96977f 0x2c944a5884d1646 0x244a5cbc33509ca 0x2f0e2418bc18a8a))) (q (q (w 0x2f1630d855f1209 0x29d25e3c33706f1 0x11f45e04bc98342 0x4b403281849783) (w 0xde25e5c111022a 0x9425e6c48508e6 0x3b41bc4bcf85d6 0x2f4e241837897a3)) (q (w 0xfd25eac6130bd5 0x2b25ebc3f1069a 0x16744254bd98b82 0x2f76095899097b7) (w 0x1f0a5efc50711bd 0x2d342f487a71736 0x14245704b9b8bd6 0x2f8623a883695c3)))) (q (q (q (w 0x1325f1c16b01b1 0x5c5f14be5802e 0x2f9e057804c97c7 0x27e4125824d0342) (w 0x2fae2e18bc697d3 0x2c941a2834b15d1 0x15da5f6c9e70a72 0x2fc62ba8bef80e6)) (q (w 0x17a255bc581156d 0x5ac02642ad855a 0x246403983aa97e7 0x2c9452485750aee) (w 0x12cc3044bf589ca 0x2c44924bf78b86 0x5dc0b2804c97f3 0x2ff62e2838e97f7))) (q (q (w 0x28725ffc2290afd 0xccc1ae4a1d8b82 0xf0c50943338686 0x2fec0d0873a9803) (w 0x14e45fa473b84c2 0x2fb63098bec97eb 0x2032389c4470e25 0x18425ddc5251776)) (q (w 0x572601c56705de 0x3a40404c05882e 0xbcc09988ea980f 0x16ec4194c09854a) (w 0x2d45cc80809817 0x25745884b9987b2 0x25761ec80b50102 0x2982606c16b10f1)))))) (q (q (q (q (q (w 0x1d0616486ed0e82 0x17ca064c0c91819 0x6a607c1f70d8e 0xa5c4694c11808e) (w 0x53c2d38c1388ba 0x30441794c158936 0xa1c4aa4c1195f6 0x17a260cc099182f)) (q (w 0x6c0684c1b8b7e 0x2c9260ec047025e 0x169c03143398672 0x5160a284c2983f) (w 0x2c94299862b0bd1 0x17b42a0862a9843 0x1edc53087a89847 0x213c53087da984b))) (q (q (w 0x308e61185ea984f 0x1e32614c3970671 0x1e92615c79b14c2 0x27b43ae4c2d983e) (w 0x267a4f6c00b001e 0x126c43b499f874a 0x13d616684f4985f 0x342618c69b0fa5)) (q (w 0x26412f824d1822 0x68412f80c90156 0x95c0314c119126 0x2d3c50b8839051a) (w 0xde250bc5a713be 0x14541ed8a4f164e 0x1394490808109fe 0xd4c1ab81330336)))) (q (q (q (w 0x68412680d105e6 0x8f457d82b90156 0x32404c8c1116de 0x2dc2064c89304be) (w 0x23c60e4a4f8552 0x53c3c54c1185e6 0xa941818305042a 0x2554619c257050e)) (q (w 0x2c412682c3011e 0x30d639686b704be 0xc140a78c2d0f31 0x93461a8c10985b) (w 0x25fa608c25f0162 0x203c6088c3584ae 0xb440d084170192 0x304620b88190162))) (q (q (w 0x305e0478c170609 0x293c615814f04ae 0x231c12f824d0586 0x30de39686b70e42) (w 0x30e612b82150611 0xaa46128c2b029e 0x31c4aa82870576 0x1adc39088c7186e)) (q (w 0x30241604c378e5a 0x25541438c33185a 0x1cb435b8257011e 0x93416182d10342) (w 0x3246088c3704be 0x169c14b89d69813 0x30260558c0893af 0x30d2609c14f1825))))) (q (q (q (q (w 0xb0c60b4c099812 0x1f0a60bc25f049a 0x30b614382bb1872 0x95c60b80c712aa) (w 0x1cc2063c7a7029e 0x127410d82130b52 0x24342eb85db098e 0x21bc14b845d1146)) (q (w 0x225c381844d018e 0x1cb4391872b0d6e 0x95c41a88070ed2 0x95c49487a7029e) (w 0x30440648c0910a2 0xaa461887b8818f 0x18fa226c9550576 0x30e4367813f029a))) (q (q (w 0x1cc614b89a91402 0x118c41d841d101d 0x21642d382970bae 0x1c8c35b8897089a) (w 0x95c42d808f0e5a 0x216c3ce825712fe 0x1f12063c0c9018e 0x9341618a4f14ae)) (q (w 0x15ac27f49a984be 0x24842728b250a66 0xaec1a983570336 0x255411e8c1d01a2) (w 0x93409782d10342 0x293c179808f04be 0x97c168824d0342 0xa6446e42d18156)))) (q (q (q (w 0x22843f487e70f56 0x1f843f88417083a 0x1fb427282d10fe6 0x31c3fa87eb0f1e) (w 0x8040d140c78192 0xb4612882810193 0x13ca2b5c2150605 0x197c5334c098a72)) (q (w 0x130c05281571823 0x1c84371849b12da 0x1cac38185d1059a 0x174651b897e814b) (w 0x18aa60bc057143d 0x30c62f685eb0a72 0x277c619c2fb0985 0xc1410d8a1e986f))) (q (q (w 0x16fc1564c3b8606 0x237422b8c36855b 0x30f623a8378986f 0x30ae4b98a371855) (w 0x210c14b8b6f0f31 0x97c14389cb050e 0x3106047844c987f 0xf8c0418c2d0475)) (q (w 0x2e243d3814f08b2 0x84c2db4c2d84be 0x97c05588e88b6f 0x2a3a063c0c711d3) (w 0x4a42d14a8f8b66 0x27ce4f985a28253 0x57c5f94c4392da 0x9260ce824882bf))))))) (q (q (q (q (q (q (w 0x231c4648c370f49 0x2fce39587030e42 0x112261bc49b186d 0xecc26344498932) (w 0x311e16487d0988b 0x21e2624c2931871 0x312e06a80d300d6 0x311c50b4c4d8162)) (q (w 0x231c3818c27186e 0x168a623c7210e56 0x8e2623cc4704ae 0x2a8c3cd4c4f8552) (w 0x8543d44c51909e 0x315605580d298a7 0x3132485c3351215 0x2bec3cd4c5784be))) (q (q (w 0x2bec5f94c5984be 0x316e24d825f16c6 0x112c22d815715b5 0x1e2c4f58c391402) (w 0x8ec57d82a50f4a 0x316c61f84f5158a 0x31345b1825718b2 0x225c39686b704be)) (q (w 0xa5c6284c598e46 0x1f02628c0f5109e 0x30fc61c823b054a 0x314424d8bf31146) (w 0x1c0c62c80f5029e 0x1c8c39586b7112e 0x97c6268b630e5a 0x2d8e12b80c712fe)))) (q (q (q (w 0x95c10d81571219 0x53c61c8c2497e7 0x8ec61582870576 0x309612f82571712) (w 0xa344e48c470f9d 0xb243e74c3f850e 0x286c22388a9142e 0x1c8c44b8c3f183e)) (q (w 0x285e39088c7184e 0x309c50b89d71855 0x225c12f8c4d184a 0x1cb439188c70d6e) (w 0x2d8c12b80c70e42 0x22a24ebc25712fe 0x285e44b8a1b088e 0x31324ebc08f13ad))) (q (q (w 0x26a25b1c25f011e 0x1b8c46383fb0142 0x24fc49049a98936 0x1b6c1f0832b0fda) (w 0x2e243c784591352 0x2c043d549a98796 0x1fb43f88ad116de 0x26a43f988dd050e)) (q (w 0x1fb448587e09353 0x1fa44d487e7013a 0x31c4eb87ef16c6 0x2ac60680d29353) (w 0xf924ebc25f0132 0x275c3ce83e5852e 0x1cb435b8c4110b2 0x275e12b883b12fe))))) (q (q (q (q (w 0x113435988c11869 0x1c8a226c09d04ae 0x27411d8287142e 0x275c226885912fe) (w 0x26a43f5825704be 0xf241fc444d818e 0x275e15d8b709353 0x35604780ab01a9)) (q (w 0x280429485ab0d89 0x1f0c14a85db0bae 0x225c41a8807170a 0x273422b89dd000e) (w 0x1cb435b8c2d10de 0x95c2d187231106 0x16dc48646c58796 0x276414b8bf3060a))) (q (q (w 0x1b143d3814f1192 0x21441e58c2d10de 0x220c44b870316c6 0x1cb4391872b0d6e) (w 0x1da406382570b46 0x2114226885b0fea 0x27643ee45b7889a 0x14b45cf83f28d8b)) (q (w 0x2cc42728335164e 0x21b440c886910c6 0x16dc22680c7013a 0x11361ec8c06818f) (w 0x2022dbc2bb1369 0x2736074838f0b2a 0x2b0250bc5470559 0x30822b5c2870ad6)))) (q (q (q (w 0x11d41bc89dd0656 0x2c0661884470912 0xf82462c2151189 0x196c0454b3186fa) (w 0x2e7e5e383f48117 0x30c453f85950b7a 0xa5c44e8a1a980f 0x8541498302913b)) (q (w 0x3086272891e981b 0x309610d814d060d 0x309e0748b1b06f1 0x2f1a615c2bf128d) (w 0xa343d44c2d88e2 0x117444e4c358f82 0xed431f4c3f829e 0x1c662ab86c70e32))) (q (q (w 0x31060a782970609 0x15ac3e985bf1601 0x1fac606869b0f3a 0x2c0629783788ad7) (w 0x311e0a782930609 0x17e2628c88b12fd 0x131a62cc3a9074e 0x55c1838c5b80c2)) (q (w 0x51624f814498bb 0x307a62fc4e51491 0x2a640264c61852a 0x20ba54cc09917c6) (w 0x14fc580482f87a6 0x3196460897e98c7 0x16542e485c7173d 0x126461985f6973f)))))) (q (q (q (q (w 0x16bc23444998b62 0xabc1c744698b12 0x152c2f642af8b7e 0x122461e4c338912) (w 0x2d3421c848c987b 0x30a45924c678bd6 0x4c0624c298d46 0xef61de857898d3)) (q (w 0x126c47c837f065d 0x89c32b4c6b814e 0x118c44e42278d5a 0x89a32bc79d14be) (w 0x113c3aa42278b26 0x31b61c585090eab 0x24d25abca0116ad 0x15142f649358b7e))) (q (q (w 0xe1c47186c898df 0x141c1f0849b12b6 0xde41e4877d03aa 0x2d845c5801d036e) (w 0x3c408682851502 0x4f424c80e90b7e 0xc0c3b5876f0476 0x854623869b060e)) (q (w 0x1ddc11f81990eda 0x1c8446386e30ee6 0x220c396868d0d6e 0x1cac38181450e46) (w 0x8543b6401d8b46 0x126614382bb0606 0x30c434d85bf0edd 0x740cc84470eda)))) (q (q (q (w 0x1cb435b8499047e 0x76063877f0b46 0x1e0224cc34312b9 0x1df200ec0c7003a) (w 0x1d3421380a51732 0x2d416848e38efe 0x1df424c85bf0552 0x1dbc3a688e3014a)) (q (w 0x2963bf82c30592 0x1dac297853f17a1 0x29422384590bda 0x1dbc2df82a915ee) (w 0x1e1400e82c30592 0x76063877f0b46 0xf9c1958b250f05 0x142436340a58106))) (q (q (w 0x1e1405287808933 0x282c2d187231106 0x74063877f014b 0xaf45818c50803b) (w 0x14fc2f748e3850e 0x7612b801c92b7 0x1a244cdc99b0b45 0x2c0e2e885f49417)) (q (w 0xedc1b283690e32 0x1a94368829b0b66 0x51426386530c9a 0x143c50580f50b9a) (w 0x84c10a8a6b0892 0x55412a83070436 0x6cb 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,990908478737612952),(6,161631296610338),(14,345768926170824872671025706218111633752088),(21,4787228084364564846807963481251985),(29,16779067611),(31,8117522257818525302908),(34,14942214005766452543494),(38,11678236816),(49,37783433399989234888572984),(58,72845197015620544632070284),(60,16980123835),(68,309521885453336991442053496864),(69,1801455245721772036),(72,118211795435673),(77,65289853441461269392728214),(81,1764762774112797123438590556241924),(82,626443604557208987061090451480),(83,152837887868951),(84,6789122482486937550984),(86,137454725931218),(96,2535603287145631800695834573996057),(99,1144037463540572278),(100,15436439719),(102,9261256434031359631513),(106,118759605084296),(114,1126003273486295197),(115,75566055071195379098968221),(120,120409141239980),(123,1053962173800874068),(135,25233612856),(137,8117414157133615898764),(140,1153061708514549982),(141,1585320401322631191),(145,212522434585259103273066868442397856799337966311882756),(148,4686022498754260090936),(161,7140255034235639892578951104208921),(162,12987079838376688885791),(163,10330428898801078140945),(169,10330613561229207322641),(172,1582186419313723367543556622385158),(174,127008090284233),(175,95668317429913),(182,125908376985757),(193,1008911880453062808),(195,1153060609002873020),(196,12953550996),(200,130869835760325128897200163),(207,846777896558493724),(211,8449455563655063371804),(214,314473646569911886701293961296),(216,9445818439364708245664),(220,1022608296254307197447427514450),(223,14093884496544365551703),(224,16980484269),(227,1085496718316232877),(235,12349448349),(236,2892057),(239,1130525566757953734),(249,141304224292960),(251,14093884496544902397999),(254,12819243169),(261,141303285129407),(263,4686035995257142181933),(267,869298644414054428),(270,106114751766686),(271,132503030833310),(273,4612068869479650795545),(275,72846488517404130045886621),(279,222105241542690),(288,9445881516150924820665),(292,104465953898535),(308,1022435876964696212),(314,1148550411903049915),(315,544755279439118145865691332752),(316,139100904849436),(319,855787295844155549),(334,140202900938967),(342,1153060608666984621),(343,139100973129885),(359,9445818464105129156753),(360,9224407969235293659286),(363,106115691405456),(365,1148524020469555354),(371,1126003273486426285),(403,127006546272400),(404,186923151433795),(406,3791295481418417005295087090829540971006623764),(407,178125984538628),(409,69823915664426324584898696),(412,76473450461726245536760008),(416,126456790769831),(418,14362935495),(419,15436677319),(420,15436792007),(434,3925366758411068493621694197571031872190267417),(440,32947139699609123953328172),(444,15705260236),(447,1585320401457225760),(450,1531270608053706772),(452,462804623993757532755614960456840637448198),(455,1126004373065261213),(457,9445818464106203160752),(458,1153054011731583152),(460,1031448573710500004),(464,72846488485888830138253452),(469,1008921229187940496),(470,1153060609002873025),(471,1144037465621479582),(472,28253798456),(475,184723389906960),(478,8892402629995448893585),(483,140203706269883),(498,4686035991409254137885),(501,71335072961464259262980300),(510,128654404575399),(515,77682892790167791954632854),(517,8486502191235264479382),(534,1270067323734294555),(536,124834135071054884078067732),(540,995415926924345531),(548,12987079838376621940768),(550,968376734759174292),(562,12349374525),(564,6896333739492785170225323514757140),(583,1135030266232471708),(584,9298154428528259072029),(585,120960574849172),(588,4095668126206027907118),(592,12913153249393756520478),(593,12913288357932669026334),(594,12913288357382577635358),(603,1008928926708973726),(604,1080995317913796782),(605,1144036915530088606),(631,5132068668962636007108238560764052),(634,96718751479049958212435999),(635,6896586310089920551600576849747988),(647,193520556695584),(648,4259869748676089669299589223705081016104386566),(649,77380144857966262361841861),(682,115457101795695841316945967),(683,201218077835310),(684,1148557009375551696),(692,1144045712361414830),(693,239475632420146488777172095535260559132603085698301997),(694,1144046811873026167),(709,7859258841836089974932),(712,15237560108916392214578),(730,1531270607986597908),(731,139103590260884),(744,25703735352),(750,102258675499064),(751,9445872500152691040382),(764,1720444884026638398),(765,1531270607113969684),(767,1053962173263904832),(768,9371914378826547929207),(779,141304223744064),(785,141304359002208),(787,77380587539285586558271546),(791,141304223744096),(792,14352044320389790793794),(793,118780098020886115820675078),(794,1787965338231554052),(795,56493914018807785020356442695307149316),(796,14794766178158820032578),(797,3318039),(798,14610172612439680614406),(799,15089787958356128956422),(800,210470360815795071778252128276),(801,1697910392007295008),(802,3547417),(804,3219725),(805,3350797),(806,14351918195407746891782),(807,14462598659850004201478),(808,980472087565787576298069237766),(809,14794640053176776130566),(810,128451984121095870547787811),(811,37221548252350366554399984303986901017),(812,3252501),(815,3252503),(816,46524724332833542493271736666726539280),(817,990912329042010260),(818,9408924972111030313161),(821,3449113),(822,3121433),(823,120960776315090),(824,10330428909796664221716),(825,3219739),(826,139100905013276),(828,3350811),(829,3416349),(831,3547421),(833,15089733914611314376708),(834,8412688192243150422164),(835,127243058301481241373081635),(836,1261038684137005063),(837,3514711),(838,3547437),(839,3547433),(840,3252519),(841,693330445517368379868509880345),(843,3416365),(844,2393557092255444856382902600122388),(845,11806488200064876871725),(846,3219773),(847,3383611),(848,1139514622056284188),(849,9445872513900143747292),(851,3350845),(854,1126002722790940816),(859,3547457),(860,3219805),(862,3219821),(863,3252549),(864,309510702520570672447161049110),(865,16980123796),(866,114857324647118024362172445),(867,4095654615407145795630),(868,14610298737421724516418),(869,2150173130585465956269840052797468),(870,14499618272979467206722),(871,15053020595190753755202),(874,123156376059948),(875,3285329),(878,13909408032113662918716),(879,3449173),(881,3383639),(883,3449175),(884,140200350539946),(885,15495557789980421390368),(886,96717644530288698228932637),(887,1067470223769706644),(888,1139548708125474840),(889,8043699254927570722989),(892,1148547663124029610),(893,12949965645805820968966),(897,3514721),(898,105564727386176),(900,67703387880465662587568132),(901,1130524467246309524),(902,1040454672580345942),(903,9408924971011182166102),(904,140203505017030),(905,1531345382561980498),(906,837764093053476893),(908,18445188617121266254634220855740317702),(909,837764099160416317),(910,14020088513048594579485),(911,11806208975238712459309),(914,9445818454760153022640),(915,1139541013557887020),(919,33551602555355647738773510),(920,517282369375152203173858713549941116215302),(922,25569443896),(923,10330613561229207306257),(925,1040437627600445590),(928,38386973832963681618952221),(929,2576128492272046993798200480104454),(938,37220919445650406879758205935899885584),(939,35666780080896418228256788),(956,1153060608667377852),(971,1053962173263609884),(984,11806353092076257017881),(985,1053962173263740972),(998,1053962173263855674),(1010,1261043631469527057),(1038,29319919496391667547873300),(1041,9335106465118356217914),(1043,16980123801),(1045,12953297049),(1047,1139531116745236628),(1049,137454725947602),(1051,1144042962843959422),(1080,8449599696438547857609),(1081,132506923622566),(1082,123706736386205),(1083,12618104422856248696902),(1084,101165875511440),(1085,1711436585125773371),(1086,1153060609606910145),(1087,262470492037476332791580901380),(1088,9445872506202757030113),(1089,3416405),(1090,1445706063625732116),(1091,2629913),(1092,13909281916479145902105),(1093,13909137799641668452384),(1094,15436546197),(1095,1126028565139980498),(1096,12349391001),(1097,1360025),(1098,77380144799411771899379857),(1099,3416445),(1100,3121473),(1101,12349284413),(1102,314474552304843224613042520093),(1103,584378427639960483573290868876),(1104,132506520928429),(1105,12987070831177568092189),(1106,102815344337044),(1107,117110606168221),(1108,120960776315028),(1109,139100570362009),(1110,999917878962200774),(1111,8634089657920746111004),(1112,125906699354285),(1113,1582216129874555527191914881269764),(1114,38387896273766103323918406),(1115,8707894651364618895560),(1116,14295728292),(1117,139104126992412),(1118,16779067605),(1119,12987079838376689066016),(1120,3449209),(1121,12752191511),(1122,11806479192865823457325),(1123,3383679),(1124,12986944728738130567197),(1125,12752191641),(1126,12349284415),(1127,1126025815018479781),(1128,14295728312),(1129,37783433305411993916112928),(1130,2892097),(1131,14056711751131564736544),(1132,1153061709319864508),(1133,1013428677709635732),(1134,4686035998007800537148),(1135,2150158270771006118235229424582662),(1136,314473646569853338256736239648),(1137,5131917617002589546238099453313048),(1138,16779067541),(1139,12349374617),(1140,1884313),(1141,117108324352148),(1142,3088725),(1143,125907034898605),(1144,9445872513899338105005),(1145,12617973913),(1146,14295449750),(1147,12987070831177568067609),(1148,1531271707766587412),(1149,115459056935062),(1150,9445872513900143411373),(1151,990910129817329812),(1152,309521886043731894736724926489),(1153,138001259675772),(1154,1153061709118554305),(1155,15385147560759206051860),(1156,1711436584052031547),(1157,1031443076219478164),(1158,4353724368360340586528),(1159,8523368657784919367830),(1160,1148557009375518910),(1161,1153061709319864540),(1162,139100570362020),(1163,160950945671164970507236982792),(1164,1153060609606656197),(1165,140200081875097),(1166,1085498366040080493),(1167,139103590695085),(1168,129757876101316),(1169,9224218816399864447120),(1170,106115422945430),(1171,140200686117008),(1172,25233645624),(1173,77380144799410671112683673),(1174,120960776315037),(1175,11843345677009207664665),(1176,5192928280801425467863165119832241),(1177,140200283406486),(1178,1153060607593242781),(1179,14093884496543493054526),(1180,77380661308241986201305238),(1181,9445881521098324631742),(1182,9408979025751650787518),(1183,139104127287360),(1184,9298167914030587977789),(1185,9297996750854388424749),(1186,1126004372998037658),(1187,9445872508950931800237),(1188,8523395679382683590806),(1189,1062975421309165769),(1190,959382182505381981),(1191,1139543211641413805),(1192,999917878961684563),(1193,9335178533710127923373),(1194,12617719956),(1195,1531291499445788692),(1196,12617810077),(1197,9445872508950931939516),(1198,1144037465084444820),(1199,1711437685778645052),(1200,9408911454712460968123),(1201,1040449725517078681),(1202,139104127631578),(1203,633902378359572664730294550702),(1204,132504104607902),(1205,1153060609606779073),(1206,1540282755446382614),(1207,9445881516150924820670),(1208,9408924972110090674369),(1209,206718655463452),(1210,132506923606212),(1211,9445881521099197128923),(1212,21103644591356310488466182758950109190),(1213,12953223229),(1214,132506923622598),(1215,25233973304),(1216,9445872508952140144848),(1217,13909137799641668452400),(1218,104465953988767),(1219,16980484140),(1220,14295769276),(1221,1040457422299799716),(1222,1139531116543770772),(1223,120960574963908),(1224,311984466277949301900057903110),(1225,11806353092076122865681),(1226,1040457422434017446),(1227,118209849376921),(1228,3514649),(1229,18858557496),(1230,128655344099495),(1231,319780864324141062),(1232,83572883161112),(1233,68912682833143240375648272),(1234,1062976521022054601),(1235,66498484090646673965162644),(1236,12618523270816203464774),(1237,118210252177561),(1238,84628386334139105665007636),(1239,96716463925155532466528281),(1240,14429913254),(1241,828750302635262088),(1242,125906699264148),(1243,12953551001),(1244,12617973911),(1245,16980598910),(1246,139105067114622),(1247,12953551012),(1248,12987070831177568526368),(1249,24483625881570601938845702),(1250,12617973917),(1251,990895282853224588),(1252,117110606332061),(1253,117110606332057),(1254,7010609527554449784980),(1255,123155302318108),(1256,1711436585125814331),(1257,160950341060645181805954252808),(1258,125906632155284),(1259,16979959961),(1260,1711436584387567645),(1261,1148550411634622662),(1262,414379000178704440),(1263,14093884498194169839678),(1264,8117414171977224265876),(1265,16040427691),(1266,16779067607),(1267,1148550411634647238),(1268,4612235522459287650360),(1269,572025878327296056),(1270,1540348728224423943),(1271,15385147558010427047996),(1272,4612217502563220029496),(1273,23019307064),(1274,7969961814928219381896),(1275,77379554490087314501664913),(1276,17114325136),(1277,106390084249006641368277017),(1278,14462814860124271362078),(1279,12953575568),(1280,1711436585058664493),(1281,995414278663643334),(1282,17047535735),(1283,995415928669397190),(1284,14094388902452215595070),(1285,531455544502984711),(1286,7969822190145161576469),(1287,1531274456680013844),(1288,77380661380310575825158317),(1289,9445881516150924902576),(1290,1148555360107765935),(1291,1153060608197222573),(1292,8523395679932774949014),(1293,1711437685778513980),(1294,1153061708111863998),(1295,1947304454500553425822304321011718),(1296,9408924974859943420080),(1297,9445881521099398504607),(1298,9408965510005369086167),(1299,9224430487233430511789),(1300,1058450378654703789),(1301,1058450378587480221),(1302,37783433282889047305846804),(1303,8154384221869138354346),(1304,1153061707172241598),(1305,15347943288499343638548),(1306,968380035106193552),(1307,3137913),(1308,120406859235476),(1309,1067482317055295675),(1310,77380144799411771899830473),(1311,77380661380305079072645321),(1312,14429962424),(1313,37783433399995283008036920),(1314,572025879401300024),(1315,1153060609606778908),(1316,1071983720075550921),(1317,114860497212360430753120276),(1318,9408924951217289167008),(1319,16980074649),(1320,1085496718316462281),(1321,12349243453),(1322,129757876101284),(1323,14093884482798926413883),(1324,12544222866021097381913),(1325,116561655931021),(1326,1139541013557977306),(1327,1008892082800304153),(1328,14093884482798926438459),(1329,131957100593356),(1330,139104127500461),(1331,119688341966159519812812806),(1332,77380144799411771899748512),(1333,96717644530288698296041497),(1334,106114550341789),(1335,1261038683667202055),(1336,9445818463006959968432),(1337,1135035763589218428),(1338,12752044055),(1339,12751003671),(1340,16108060845),(1341,1153060609606779037),(1342,96718751334931471333040153),(1343,1139539913710731452),(1344,9335178533708785746077),(1345,125356943442068),(1346,83573017853976),(1347,140200686059670),(1348,12953518237),(1349,138548465336348),(1350,1153054008711544992),(1351,14093884494344268292155),(1352,14093884494344469569567),(1353,25994783020972103023329286),(1354,1720444884832141391),(1355,17114341542),(1356,65289410679065606159016072),(1357,138002401026172),(1358,119311374540937),(1359,84628312547162811229478932),(1360,21542985784),(1361,14020097521897922068509),(1362,11806208974139200831535),(1363,425883413369146834369548369936),(1364,96716463916148333211803673),(1365,186922681524244),(1366,866660789736636187310775582740),(1367,12544348967910376710164),(1368,31060032041904160412696564435997506873484902563856),(1369,15369347229),(1370,106115556016156),(1371,14020088511400132649020),(1372,141302546022496),(1373,1008909681630642204),(1374,9408924972110828986569),(1375,1080989817268052012),(1376,1008910226822627356),(1377,131954079268892),(1378,11806488200064943980591),(1379,96716463916146683407441937),(1380,1441187618913198097),(1381,65289373785569761890058384),(1382,72539460291987127899766800),(1383,628911625031406149845175746576),(1384,132506655170733),(1385,96717644530287598515912729),(1386,96717644530287598515888153),(1387,4686035998007666114616),(1388,1153061707440677054),(1389,386269332112014665571836854288),(1390,12752191647),(1391,309521885637935054160797081625),(1392,4095668126206027907121),(1393,1711436583582261277),(1394,106115221536912),(1395,1697925784700149789),(1396,9445881516151260635344),(1397,9445602263834016809136),(1398,77380661380311127124877513),(1399,75566497662431714960834714),(1400,15436259356),(1401,633902075795981753116357558358),(1402,12953297044),(1403,139100973129882),(1404,15302041628),(1405,102816686514329),(1406,9408965499557256724651),(1407,1058469072567173276),(1408,1139543212782469324),(1409,4686022498755333832760),(1410,12752191637),(1411,120960574849175),(1412,137454994415826),(1413,14093884498194169970782),(1414,8117414171977022865548),(1415,8117409660680814100620),(1416,14899929286),(1417,7121298997547969544253),(1418,9445872513899741094076),(1419,106115422945446),(1420,14026997897),(1421,9224430486133851660442),(1422,1144036915731415198),(1423,1031445275377049801),(1424,8117409660681015500948),(1425,139104127590618),(1426,1139543212379906244),(1427,1085493419445952713),(1428,140200081891487),(1429,1126004372998037661),(1430,140204578537530),(1431,9445872506202085826686),(1432,12544200348022960955469),(1433,129757741736132),(1434,9298244510966569345148),(1435,106115624018070),(1436,9298244510967307911292),(1437,14765719765),(1438,9445872513900143796412),(1439,9224358429639392583837),(1440,986392784616775837),(1441,9445872508951938695356),(1442,71334187369106840803950749),(1443,77681601432501593035972760),(1444,66498447197157976588894356),(1445,1711436585864364092),(1446,1153060609606656188),(1447,14093884498192760496190),(1448,4353724369460120715296),(1449,35666890639749924973379609),(1450,4353724368359803559961),(1451,34712057805698466077407168145950454178217357197318),(1452,126456589303958),(1453,14295769245),(1454,12550643865),(1455,117110539059357),(1456,75565612205204828130091156),(1457,14497276057),(1458,9445872506202488266909),(1459,140754468831419),(1460,21542912056),(1461,4353724369460120715312),(1462,12617810075),(1463,12617752729),(1464,1540249),(1465,11007107220),(1466,125906632155293),(1467,4686035998005719834653),(1468,16980287681),(1469,8117522257817988202529),(1470,12751937686),(1471,90678180443985650374705164),(1472,117110941909145),(1473,8707894630471481794730),(1474,11611119769),(1475,936859236700323909),(1476,16979828889),(1478,1139531664621789228),(1479,218258829721623),(1480,130307496837164),(1481,124259781009618),(1482,69823915691448472776024249),(1483,9335092958719332917334),(1484,1144037465151692948),(1485,633902076238838734267370274844),(1486,8892371100950303678637),(1487,9261296970277437530260),(1488,14020088511400132444189),(1489,140204578652364),(1490,9372085521654668328988),(1491,8486502191785355919560),(1492,1148550412170936464),(1493,139653077254263),(1494,9408979025752724644060),(1495,140202900865211),(1496,1148544913875157190),(1497,9408870918468261298260),(1498,11806208974138999308297),(1499,1148543814094028886),(1500,141304358772860),(1501,9445881507353690218582),(1502,77380144781395173091844241),(1503,127008962281581),(1504,9445881522747860590797),(1505,9445881522747860492493),(1506,1148555360108077249),(1507,1053968221517553861),(1508,127006345125911),(1509,4543804502870635766708869174321300),(1510,128657693253789),(1511,140200283259030),(1513,1139539363418030293),(1514,9408979025752724570300),(1515,8117526774615044055188),(1516,140203505000658),(1517,15436791927),(1518,311989604766107510881617313798),(1519,4766589109642071602924424840478726),(1520,76776124651994072158019710),(1521,65289410679056260041703569),(1522,905319193217540233),(1523,95667780509840),(1524,1148544910921769104),(1525,9408970009756571443397),(1526,9408979020804251230422),(1527,9445818464107209826449),(1528,1153054011731837073),(1529,531478086706233361),(1530,5192923331761462159491166986043607),(1531,1153061708313092311),(1532,968380035307602073),(1533,106114550341785),(1534,1148522371202113693),(1535,9445818463005819019409),(1536,77380661380308376332140689),(1537,1148555359436914863),(1538,127008023060633),(1539,5152358506206670995293271810867348),(1540,1139543212245663908),(1541,139103993389266),(1542,11806208975238511042589),(1543,7748194942241507995818503239729218),(1544,84327261742431616452657158),(1545,4612235510914549817373),(1546,4686035998007800373277),(1547,1947304454500553425822304320954374),(1548,10537345085),(1549,1153060608666992827),(1550,60453338465717368663490708),(1551,38388006990260991733235768),(1552,139103724937389),(1553,628950013739444769074527568045),(1554,11806208975238510911505),(1555,75565907425168151411007645),(1556,633901773896662857417586540744),(1557,9445872508950931677341),(1558,9335106469518751998149),(1559,103367843581523604846321734),(1560,628950013739467289273566757052),(1561,9335178513916435472541),(1562,9297996777242667491372),(1563,7748752016770601999922370842370113),(1564,1441187618913361952),(1565,3568249913155088812065552803786558907011497990),(1566,139103926198429),(1567,38388006895667805828874269),(1568,96718677692073663508447261),(1569,4353854987594887528470),(1570,1585381974309830688),(1572,1441187617906622493),(1573,972878684850667668),(1574,972895729361297556),(1575,139100771778724),(1576,4685765762786892644384),(1577,837764093053452337),(1578,972878685320454292),(1579,118761685459092),(1580,210015244378174),(1581,12986944727636202749969),(1582,871606505301559601066620157969),(1583,1071983720276877513),(1584,314474553264218044279002955821),(1585,139104396091610),(1586,28253872184),(1587,5192923331760834853076527809519772),(1588,10330428900450345582597),(1589,3925393992799774802845594188137130901813493764),(1590,37220919458033736392242254416787521552),(1591,9335178527112722751676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369277,get4 s2369277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193414d85d11521 0xedc36986d10d3a 0x2a4628785cd098a 0x1ebc4068ad1174d) (w 0x22843d94b8b884e 0x16542de8b8b164e 0x2e2e6188a7f0b26 0x8b40538633017d)) (q (w 0x126c22480df0a22 0x19dc31e865f0c9e 0x554287849f0ca6 0x1cb432287210d3e) (w 0x282c3ff80df8b46 0x2e2c2e8815504aa 0x126c32986a50536 0x11545488495093e))) (q (q (w 0x84c10d8365088e 0x31c5358307042a 0x95450580f50b9a 0xd9600e81550a1e) (w 0x1b3432685af0aa9 0x14461db86d30da2 0x7412a8aa106c9 0xa6c35386ce86cb)) (q (w 0x15562d985af0b62 0x1c0231ec475184d 0x7412a836518ca 0x1624598855486cb) (w 0xda438c46a78652 0x1c8c44183290a22 0x168c39088c718b2 0x314435385f503de)))) (q (q (q (w 0xc1c39088c718b2 0x1cb435b8c5d0892 0x131c0a287231106 0x168c395870302aa) (w 0x173410a86a784b2 0x1cb435b830701ea 0x1b4e0aa82590b46 0x16ec39382890fb1)) (q (w 0x29ec49a85ef0b7a 0x314450586d3088e 0xd94315815504b2 0x16d42884365803a) (w 0x5142638c5d010a 0x1cb435b83290d4e 0x231c62c87231106 0x1cac38184490e42))) (q (q (w 0x1a9e0aa82590b46 0x1e2c61185bf007d 0x1734353844708b2 0x282c06383650306) (w 0x85400e815504b2 0x168c39686b7060e 0xd9600e815504b2 0xf842c7858d0ca9)) (q (w 0x6941b4837d0386 0x30c48686331386 0x1a54053829b135a 0x114327865f0d4a) (w 0xb341648a670ca6 0x1cb432287290596 0x143c39188830652 0x1c0c261849b098e))))) (q (q (q (q (w 0x70e0aa85a30e56 0x29c14d869d0cb9 0x16c03080c3121a 0x191416682c90386) (w 0x130c24d84c70e5a 0x5542d1872b0e06 0x29c02d8c108387 0x70c04280bf018a)) (q (w 0x143c26184c70936 0x1cb439586450e06 0x70e16681550b46 0x55450583650b9a) (w 0x11541db4369803a 0x1c0c287863f0db2 0x30a2c6c5a30e56 0x126c34941b38366))) (q (q (w 0x1cb4322858d098a 0xa6c4868a670cbe 0x1c0c28786530d4a 0xb3416585a30e56) (w 0x17341b282c91416 0x740aa836908b2 0x2fcc5c685dc8b1b 0xb241b484470b1a)) (q (w 0x16fc140436986ca 0x7540db85dd0b1b 0x24341db83830702 0x131c34682c90586) (w 0xb2c396863f0db2 0x1cac381850f059a 0x163e10a81550b46 0x278c0e581f90af1)))) (q (q (q (w 0x16fc2f482810c56 0x6f40ea85250bba 0x197436686330a0e 0x243406280c3014e) (w 0xed410c805b00aa 0x131c24d83b30b1e 0xca428784490986 0x191434688830e06)) (q (w 0x168c39687230e56 0x282c16682c90586 0x741b281cf02aa 0x6dc5bf405586d2) (w 0x16e2df82810bda 0x21c01181bd8bba 0x191c22382c90586 0x7e616682cb0c9a))) (q (q (w 0x31aa10cc0051165 0x8640de43b58026 0xb2416181f9018a 0x116422382cb059a) (w 0x1cb4346864508aa 0x168c39587030a1e 0x29d20dec155121a 0x14451d80c307fa)) (q (w 0x16fc02d82810bda 0x1cb43468645039e 0xb2416181550bba 0x111c0aa890d037a) (w 0xda402a82150b46 0xd9400e81551416 0x144202ac01d04b2 0x31641f385b5064a)))))) (q (q (q (q (q (w 0x231c441866b0d12 0x112435786b10d66 0x14841fe405b898e 0x1bfc4418956837b) (w 0x51624f814511c2 0x1cdc10d866b0dd5 0x51402d41f982aa 0x16e35a870302aa)) (q (w 0x1e3412c82c918a1 0x70c628414582aa 0x243210cc1551416 0x173410c8325842a) (w 0xaa40a2845902aa 0x7412c8287057a 0x30cc31e405580aa 0x5163ce85bf1846))) (q (q (w 0x8663dc85b710a5 0x8640418a9f0711 0x1d7c2e6821b0426 0x1c8c441872d0c8a) (w 0x1c8446385b30bee 0x228210cc25912fe 0x17a4315885309ce 0x12241bc85bb0a6e)) (q (w 0xc1c09e803f08ea 0x1cb435b85cd0432 0x7412c80c712fe 0x1ee40a287d30f3a) (w 0x5143e982c900aa 0x1cba0a2c0550f72 0x255a0fac1b503ea 0x7d405e8219865a)))) (q (q (q (w 0x17e42c485af0b62 0x1c3428141f58bee 0x214c42a856b09ca 0x13fa196c1b5033a) (w 0x214c2b584e50e1a 0x11a42fa855310aa 0x5040fa832d017a 0x173410a830702a2)) (q (w 0x231c3af87fd1042 0x1cb434786b70e42 0x9644bf87231106 0xb0c15787d283eb) (w 0x1cb435b81f50d36 0x5143ce825912fe 0x12820a2c055003a 0x17dc1098a9f0df6))) (q (q (w 0x2e3c53341f5860e 0x2fc0a381f5059a 0x255c50783cd0292 0x2084611844707c6) (w 0x220c39088c70ebe 0x16fc32280850e46 0x1cb435b8a7d0fa6 0x1ee20a3c25912fe)) (q (w 0x5140a481471892 0x9644bf872d0d6e 0x1f4a0a2c055003a 0xaf4154879d14fa) (w 0x25fc39686b7028a 0x7602a801d04b2 0x227a02ac48918dd 0x28bc1cf8393040a))))) (q (q (q (q (w 0x24c4da8780828b 0xa1c14a876d03eb 0x30fc60f82af8ed6 0x11542aa432d8f0e) (w 0xd962d388050d4e 0x14943818c450af5 0x115c2d18a430e56 0x1d0c1c084c686d3)) (q (w 0x290c39585090e06 0x86c0aa8a0b0b46 0x17dc2fa87b10426 0xda4401439388ae) (w 0x194c352829b0726 0x17d42fb8553093e 0x5545058c5906ca 0x84c10d820d14d6))) (q (q (w 0xe4e2e882650f62 0x25fc395870301bd 0x194c35288050536 0x31641b285f7093e) (w 0x1f6206fc1551416 0x154c06f828d06d2 0x282c62c83650bea 0x84c1c985d102aa)) (q (w 0x29ac3d8820d0436 0x227435340df9542 0x55450580df08b2 0x25fc10a888881bf) (w 0x74314832d01be 0xf9415740df818e 0x6d214dc787183e 0xabe00a815314ee)))) (q (q (q (w 0x2e440cc82271141 0x1f6c43587c110c2 0x270a113c2c90f4a 0xabc196c2cb059a) (w 0x1c0c54a84c70702 0xbe446386450d1e 0x290c390872d0e56 0x55416185a3183e)) (q (w 0x282c11384570b4e 0x282c0e1422782aa 0x89c22c83e502aa 0x7540db82808387) (w 0xdec1c083831536 0x55416184c7065a 0x2d44e641d5842a 0x26b41da80c4844f))) (q (q (w 0x213c0aa82270106 0x11541db84c50936 0x1afc32f86d903aa 0xb341618a670c7e) (w 0x1f6c41881550596 0xa4c3d282af0592 0x1a3c4418703050e 0x1cac48686450d1a)) (q (w 0xb0c4bf872d0e46 0x75610a81551416 0x115c14a88d71435 0x70c0aa821503aa) (w 0x31c00e80df0536 0x70e630878681bf 0x37a0eac093046d 0x154c48e40df84ae))))))) (q (q (q (q (q (q (w 0x1dac0498a52844f 0x21c634429b852e 0x7940e28568855f 0xbe629e88a10af2) (w 0x2be2084c10903d1 0xa5c5298239034e 0x225c50d8287052a 0x2a4a196c4570dfe)) (q (w 0xa94458400b8016 0xda615389c486cb 0x37a0ebc1d70f81 0x37e2f882f507ba) (w 0x2b4c4d680610015 0x126c48386b10cd2 0x27ec2638083050e 0xcb411e82390a1e))) (q (q (w 0x55422b82cb059a 0xcb423280c0865b 0xa1c0ea876a865b 0x17c406389eb07ca) (w 0x115c06f819305ea 0x169c19641d584ae 0x6ac02d87b0865b 0xcb40ea405b83f2)) (q (w 0x75606f819304ae 0xf9414381f50ed5 0x31c0e1876d13d6 0x115c2e685f105ea) (w 0x2b5a0e1c1d504a6 0x2a5400541f584a6 0x1c0c61b8737135a 0x1cb439588c70c8a)))) (q (q (q (w 0xb3416585a70e42 0x94c11f80830b46 0x37c0c981f5050e 0x3120fac1c303aa) (w 0x20c02d81f99336 0x55422b8193047e 0x94c2d380c1050e 0x37c0ea81c303ea)) (q (w 0x8dc143890c80b7 0x26b406180830356 0x1cb432281550326 0x313c3c388c30b46) (w 0x1ea20e1c2570326 0x245435b82871872 0x5542d1872d0472 0x95c0e1876f0fb6))) (q (q (w 0x70e16482c30326 0x7561548b6d15ed 0x64c17a80c70f0e 0x1afc32f8c6a83eb) (w 0xb344d6873714ce 0x1cac38187231106 0x168c3968645055e 0x22943d2423982aa)) (q (w 0x20c411c8083010a 0xcb60aa8a0b0326 0x8e439587030a1d 0x75211cc1550b46) (w 0x7d4129832d0326 0xb0c17a80c70386 0x7562f880df00b6 0x20c04286a1047d))))) (q (q (q (q (w 0x1dbc3ed87530472 0xb240e1825303aa 0x64c2f882f5018e 0x8fa0e1c05b01be) (w 0x64c12b88e3014a 0x16c3c381c301be 0x16e17a85f1018e 0x5543d881ab03f1)) (q (w 0x64c11f8aa10106 0x37c0e1805b04ae 0x2941438c50814b 0x16c0aa81c304ae) (w 0x1d52052c85300b7 0x27ac5648a0108be 0xb2c12a89410f72 0x275206fc859059a))) (q (q (w 0x225c05280df139e 0x168c39687230d6e 0x31c3bf825507ca 0x7442c82c90fa6) (w 0x16c2f882f507ba 0x8542318088814b 0x37e0c98aba8113 0x37c1f2814710b1)) (q (w 0x16c3bf8255014a 0x70e17a85f1018e 0x8fc04187e50e11 0x70c3dc8197032a) (w 0x9542d1872d0c8a 0xb3416580c70efe 0x64c2f882f500b6 0x169c04440a5814a)))) (q (q (q (w 0x21643dc879d14be 0xa1c15482a5054e 0x95416487d3014a 0x17c4063805b0efe) (w 0xf6c613408985ea 0x2c3c040802d0b2a 0x214a052c0e91796 0x17520e1c9cf13aa)) (q (w 0x2aa45628ac918da 0x70c3e9828d13d6 0x2242d383e50bea 0x1cb435b8721118e) (w 0x9542d18723112e 0x17c4063805b0efe 0x51c06f41c385ea 0x1ee40e18859003a))) (q (q (w 0x31c02d877f07ba 0x720a3c2f50be2 0x2314606885901be 0x168c39686b7028e) (w 0x16c3bf825507ba 0x22417a85f1018e 0xae432b8858803b 0x54432740df8576)) (q (w 0x1ee410a8b6a828f 0x22400e828701be 0x16c063877f04aa 0x1db200ec5f105ea) (w 0x38202dc76f054a 0x113c2eb4089885e 0x70e14b871c81bf 0x179a0eac41f13ed)))))) (q (q (q (q (q (w 0x225c0e141f588fa 0x2cc071808083f3 0x8e648c833c8167 0x2fa196c8990385) (w 0x47c61d43818cda 0xe4e562811f860a 0xe7e61385c706f1 0xe7a1dac46f08fe)) (q (w 0xb401389230b92 0xed45878111085f 0x1156578844981d2 0x29ca232c0930891) (w 0x6d2234ca9b167e 0xed4088419d833a 0x2be4224449f81d2 0x277a224c79f0f76))) (q (q (w 0x1cfc46386b70726 0xa9c23244a18e66 0x15a60a086508a23 0x52404283810385) (w 0x1e8422a87bc8703 0x1e6c5ba87b688ab 0x163e24089348ad7 0x11b43cb82930f65)) (q (w 0x17a42f58b4d0a66 0x17e623687968b6b 0x11f437845378a6e 0x15044a985ef0c67) (w 0x11b41bc463d8576 0x17ac5a686518a5e 0x19562df82a90bd2 0x195e23e854b0bdd)))) (q (q (q (w 0x19762dd85bd0f2d 0x19742f585370bd1 0x14de143871b0cae 0xde232fc5bd06f1) (w 0x163c2da466d8a7e 0x2dea2c7c2870b7e 0x5040a345b58902 0x13ae28b84ea828f)) (q (w 0x1e8a349c5410559 0x23cc14d46958386 0xb0c1c7429b850e 0xb4403e89448d3b) (w 0x1efc28887d88d43 0x232a352c295051a 0x1b4e16186a784be 0x2c3a004c009182d))) (q (q (w 0xf943d146d9805a 0xb243ec825f15f6 0x12f41f284a08dd7 0x20b43b28257003a) (w 0x1adc1c985f68943 0xe4e390872d118e 0x12840e186fb8b46 0x1d942d3801d097a)) (q (w 0x95c3c286eb105a 0xa5c35287a28943 0x128600e84a10dd7 0x149c386c5110f7d) (w 0x1d9416489790fb2 0x17d238ec803105a 0x117c227871d0932 0x2b244f58ac512be))))) (q (q (q (q (w 0x231c35b88970d4a 0x1e8c390872d0e46 0x200c25083e50b46 0x126612b801d0b4e) (w 0x269a250cb6f0f49 0x28a4545846908fe 0x21aa234c7a5054e 0x162410c44998932)) (q (w 0x25e210cc5af0b62 0x2fa2d7c90d02a2 0xcea2d8c149010a 0x14e459c439b8736) (w 0x1c762a08b348d4b 0x2bb2394c6151781 0x9845fc472f8c32 0x1d0e14b8ba08e6f))) (q (q (w 0xe7a3aac5b917a9 0x97c06a439f8556 0x3e007899e81ab 0x75215fc2bf1865) (w 0xaac1da41d582f2 0x167e2cf8c2e876b 0x307224fc2ab093d 0x187c31e4137826e)) (q (w 0x195630f86548c7b 0x2d522c7ca170b1d 0x186449848898b3a 0x15562d38554913b) (w 0x86238cc3a90e31 0xa545ab42198b4e 0xeb631083ac913f 0x17da108c211113d)))) (q (q (q (w 0x1d4444fc5b3023e 0x1e32452cc590f52 0x22ce62c874f113e 0x31643b1889f0fad) (w 0x230e27289e4913f 0x1262226c0b50899 0x104c0ae48cb8b36 0x23862098a1891af)) (q (w 0x2a471c13d13c1 0xb241c941218242 0x246657d87a4922b 0x1286143829b0941) (w 0xe4a48ec25707c9 0x1bea498c2c9051a 0x2714153876f0592 0x95c48e876b0536))) (q (q (w 0x1d342cd801d097a 0xa6e3c385a70eee 0x92a466c8cd1819 0xb0c1668009033a) (w 0x8544628c39158a 0x2634786b7052a 0x1eec004872d0b45 0xa9c11b8193093e)) (q (w 0x20943cf809902de 0x166c00e84bd04ae 0x2a9444f419d923a 0x231c3eb82c9051a) (w 0x227e39686b70e42 0x30d43d487511229 0x245639088c7152a 0x2a543a789310f19)))))))) (q (q (q (q (q (q (q (w 0x24c62d38721118e 0x1f54164828d0df5 0x95c0ce88250ec2 0x24742d3801d097a) (w 0x257a0cec59b0536 0x2444b8193177e 0x25cc3c5872d0e46 0xd9457d87950f42)) (q (w 0x8f40c9800886cb 0x2b4404c8a95122a 0x1cb444f8931118e 0x12841b285a30e42) (w 0x95c2d3891d033a 0x166c24c801d097a 0x23343e040098536 0x219c12b886115a2))) (q (q (w 0x1f6c34d81d6833b 0x1adc0ce87a51232 0x95c00485a30e5a 0x2614d859b0932) (w 0xa543b789d50ed9 0x11cc1cf419d851a 0xa6e05281d7890a 0xde21b2c53f0de1)) (q (w 0x12861558a2b1682 0xfe237dc61f0d45 0x236a1e7c42b079e 0xa9c4e4489f813e) (w 0x236e2e48bc6919b 0x13c248ac5c90b31 0x11fc36c49198a76 0x24c6223866e8db3)))) (q (q (q (w 0xf3622783cd1459 0x2c1c1c785c7178d 0x24d61538b41139a 0x2b24a0c09713a9) (w 0x149c367499b8b8e 0xe2c365499f8a52 0x1b2e4af8a1b1402 0x2b824d3c44b133d)) (q (w 0x257c50d838b0856 0x251e15d89469393 0x87a28dc51b0509 0xa943c549f785d2) (w 0x165c3374a0b854e 0xd7458c8358942f 0xcc41bc435d866a 0x28be04b890a9453))) (q (q (w 0x2c4240ec0851039 0xaa42f64a75892a 0x24743c34a778b7e 0x2a4612f89aa923b) (w 0x2a4e3e882a70f35 0x20f4004c25f0011 0x743bd4a9f8f02 0x166c2f882f5018e)) (q (w 0x1dbc32a87849543 0x2a7c55dc2c91542 0x128254fc2c30d4e 0xe4a250c0930db2) (w 0xe4e2d3859b04ae 0x1efa36cc0090f01 0x14bc2fc48ab9156 0x17e62f48b4d0bd6))))) (q (q (q (q (w 0x1adc60689d70f75 0x275c5c4879e93af 0x1e042cd85a30e5a 0x1b6612b8a9f0db2) (w 0x20f21b2c3650bdd 0x269413b46d98db2 0x13c3ba87830126 0x4f450f8525088e)) (q (w 0x225c61c895f1436 0x168c39687230d6e 0x1b6455084bd054e 0x1ddc3a6859b04ae) (w 0xb3448e876b0f0e 0x73c164876f0596 0xb243b784a10eda 0x24743b58aa10586))) (q (q (w 0x257c11385f484ef 0x89e2d3873f0e96 0x247413b83930b45 0x95c55084bd0f0e) (w 0x9de3bb874d0b36 0x11b437d43939576 0x18f43b644a18b7a 0x1cb435b8303042a)) (q (w 0x2a8413b83930b46 0x9de3c2859b04ae 0x1e1c0ce82971341 0x17bc31985e8833b) (w 0xa1c0ce85390c3e 0x1b64550878504ee 0x17ba004c00904ef 0x1b6429c8481057a)))) (q (q (q (w 0xe4e0048aa10c3e 0x1cb435b86d30605 0x95c10a839312e6 0xb24452439384ee) (w 0x12045b28c2b0f52 0x18ce30f84bd0b36 0xab445982c90f19 0x1adc56286330f16)) (q (w 0x168c390872d118e 0x12f429c861f0726 0x242cd82571542 0x2e243d142ad8db2) (w 0xab60048277055a 0xe4e30f853916cd 0x12ec2f083ff0b31 0x5c0ea892b06be))) (q (q (w 0x7fc115804702f2 0x15fc2ba8c0903ba 0x12841df8881030e 0x61e20f85390c3e) (w 0x1b4c606825f1155 0x95c2d1872d0d6e 0x240c382ad0b36 0x17c455086d904ee)) (q (w 0xe4c004418785ea 0x1f220eacaa10db2 0x61c0ea81dd8592 0x83453888b683ab) (w 0x95c39686b70606 0x187c0ea85391102 0x2a8436c8009030e 0x20542cd82570b46)))))) (q (q (q (q (q (w 0x29f429b4009830e 0x163c2f786270902 0xa1c12c85390c3e 0x7565778b40830f) (w 0x29dc59181ff81da 0x2afa156c5bf0a22 0xab414387d90512 0xa1c3d1848114fe)) (q (w 0x168c39686b7030e 0xab62cd801d04b2 0x283c1f189511099 0x29dc22384cd0996) (w 0x1f644c380a10b1e 0xa2c14980850b62 0x1c8c4418645055a 0x168c39686b7030e))) (q (q (w 0x61e2cd801d04b2 0x1e32156c28d10cd 0x8fc15683938126 0x12641438ad10332) (w 0x250a156c59b030e 0xffe61a83e3852a 0x1152156c187055a 0x740c3849915a2)) (q (w 0x166c15681cf050e 0x132e4fb82d088ab 0x11543c5828712b1 0x3b42e481d4899b) (w 0x75629d852d0f66 0xc22c7c4550f5d 0x444086847f00ce 0x8340748307027a)))) (q (q (q (w 0x154c0d382330af2 0x1c8446385f5099a 0x9642d1872d0d6e 0x169c3c582ad050e) (w 0x741df84550f82 0x166c0c384990b1e 0x171c59387b28063 0xb0c5a0838f0b26)) (q (w 0x1e2c15682870062 0x61c24c858f08aa 0xa1c3c581d50b36 0xab42cd81870932) (w 0x2c9c54d403188aa 0x19c08641a78b26 0x278c02688750af2 0xe3c14280e50406))) (q (q (w 0xefc3d28a8b01d2 0x14b40ff4067834e 0x1e940d380670d4a 0xc414a881700cf) (w 0xa1c00e82ad08aa 0xc62cd81870932 0xefc0d384cb05f1 0x28440b8ad10332)) (q (w 0xa4c2d887db0f82 0x17c4018828b052e 0x168c3968645003a 0x61c24c828704b2) (w 0xa341c940318b36 0xffc14389b51516 0x69e016839e830f 0x2c3a0eac21f03cd))))) (q (q (q (q (w 0x24c4e641a7834e 0x2c3c217849e83cf 0xa1c2cd801d0126 0x166c00e83b501d2) (w 0x8ce2e38b1a83ff 0x7fe0ff80310f3d 0x24c01882871505 0x171c28d42ad83fe)) (q (w 0x1e9414a878a85f3 0x1e5a0ffc1ff055a 0x187c2fc43938a5e 0x7fc2df82ad0f46) (w 0x7fe143859b003a 0x7fc156c28d0bb9 0xed6018886104b2 0x1f32217c03110c1))) (q (q (w 0x16f429f87270512 0x187c53d85ef1686 0x197a22ac481050e 0x115442f44cb8b76) (w 0xc42cd801d076a 0x187c29b43b583fe 0x1e8c3c6828d0f4a 0x166c00e81ff076a)) (q (w 0x7fc14b842e83ff 0x7432a885e876b 0xc61da80310b36 0x195c2dd85bd0f99) (w 0x10be3ec861f12a6 0xc414582870e2a 0x166c00e81ff076a 0x3f41c680248063)))) (q (q (q (w 0x193c06d864901f6 0xabc16182cd15ee 0x2b140a48085060a 0x20b428887a31592) (w 0x740e789530eca 0x1cb433f86450d6e 0xc42cd82590b46 0x1efa0ffc2a90b7e)) (q (w 0x111c2f5861f1872 0xb0c57b80db01fa 0x740a48085060a 0x168c396867f0d6e) (w 0x16fc018859b04b2 0x25921c6c1ff0552 0x29dc1618a3b1682 0x1e8c10a84810606))) (q (q (w 0xe3432a82a90f7e 0x1cb435b801d03fe 0xc42cd82590b46 0x1e8c32e895283ff) (w 0x4f401f848108fa 0x10bc1648a7d060a 0x173412c80b90576 0x29f46298308871b)) (q (w 0x30e21dac2590292 0x1e343d4848116f6 0x16d43c5442f8b9a 0x10bc164869b060a) (w 0x96405c83b50b9a 0x741ee81ff071a 0x9642d1872d0d6e 0x17da0ffc0310b36))))))) (q (q (q (q (q (q (w 0x2aac2cd82190712 0x38407d438998b2 0x19dc091802508a2 0x9632686470ca6) (w 0x11841c2808901f9 0x30e415780248113 0x16432986770112 0x20c41658309018a)) (q (w 0x191434481ff07ca 0x21435b8305059a 0x1c8c44180310292 0x9642d1872d0cfe) (w 0x79c3d240258b36 0x17ec0c840899416 0x142c2868637065e 0x69435f83cd1562))) (q (q (w 0x86453382af0356 0xb2c166801d097a 0x1644418aab0d12 0x1adc1848645018a) (w 0x1c8c44b895f0e5a 0x27ac22f859b0b46 0x2a5207dc03104b2 0x28404480fb0b4e)) (q (w 0x191439088c7017e 0xb0c132802503fe 0x9642cd85a30e5a 0x275450584488113) (w 0x48c0f3878a8247 0x20c50582c30142 0xc2404486450366 0x994012872d0d6e)))) (q (q (q (w 0x166c12c85a3003a 0x11a43e040898062 0x8bc000832e8247 0x29bc16585690d7e) (w 0x23e42c8864504b2 0x1bdc2f98aad0796 0x194c022850b0a12 0x231c25e8a6f1562)) (q (w 0xb3444186450e42 0x1cb435b8ac90596 0x1c8c44b895f0b4e 0x27ac22f844f0b46) (w 0x4f4091803104b2 0x99401282c30112 0x62cd801d03fe 0x16440c7818b0369))) (q (q (w 0x14ac1b7850b0c6a 0x1af434782590b36 0xbfc1658569028e 0x1d444ea87608317) (w 0x21c05e83df0316 0x1cb439080010106 0x1c8c44b895f0b4e 0x9644f5845f0b46)) (q (w 0x22409e81230062 0x7fc13280250586 0x169c54a859b003a 0x74044813d0246) (w 0x9642d18721118e 0x99401281ff0b36 0x96419240018586 0x2182044c0310b36))))) (q (q (q (q (w 0x1e94153881700ce 0x166c0ff8499003a 0x40e78265004a 0xa9c04188e280cf) (w 0x113c22f8adb1562 0x19c4f58a01088e 0x225c441872d0c8a 0x166c12c85a30e46)) (q (w 0xb3413280250062 0x404481510596 0x2a542d388308003 0x231c0ff8001004b) (w 0x166c12c85a30e42 0x20c15389e08003 0x7bc2848ab115b6 0x17d4223844f08be))) (q (q (w 0x19142d389eb12be 0x9439188971106 0x17439088c703fe 0x5040a4813d0606) (w 0x1cb435b8001060a 0xc42cd82590b46 0x1f04041849e80cf 0x1e9456282150712)) (q (w 0x7425e80670ece 0x231c0ff87231106 0x4f4181805d0e42 0x418281410292) (w 0x9642d1872d0d6e 0x1f52000c0310b36 0x1e3415c8083136a 0x9640ff87db07ca)))) (q (q (q (w 0xa033c0010592 0x19c07d8089827a 0x941ee80b90f52 0x166c2d18721118e) (w 0x9644f5844707ca 0x416487db0062 0x8442d7406783fe 0x168c39188971402)) (q (w 0x19c166859b04b2 0x1f6c4f5844f08be 0xc416487530f8e 0x1c8446381ff004a) (w 0x42cd82590b46 0x2f6223800280cf 0x41ee80b913d6 0x1adc0338305027a))) (q (q (w 0x166c12c85a30e5a 0x10b413940fb8062 0x21c31a8673045a 0x7bc1c48569028e) (w 0x20142d985f50bee 0x7425e87670fb6 0x9439188830d3e 0x439088c703fe)) (q (w 0x5040a4830300ba 0x1cb435b8067060a 0xc42cd82590b46 0x16ac06f400181f6) (w 0x29c31d86aa8063 0x274c2ce82d300bb 0x400a821b121a 0x26d43b0406784ca)))))) (q (q (q (q (q (w 0x403389910ea2 0x19e0418a0b04ca 0x1714043c6191275 0x1f0c3dc87bf0f6e) (w 0x214c2e2893a814f 0x26d442488631572 0x19140d940a7814e 0x24342d1872d01bf)) (q (w 0x422b80a681f7 0x1cfa091c0831416 0x160409185d701be 0x29a06fc0fb0b3a) (w 0xc243588897156e 0x49c07d859d01be 0x282c161800100ce 0xe1c31c40678106))) (q (q (w 0x176c4f783290b52 0x225c01888830bae 0x1f944438ac881bf 0x1d3c5ba876081f7) (w 0x407d89910ea2 0x29a091c06704ca 0x1cac4b689730126 0x19a44cc86e3120e)) (q (w 0x49c09580bf0cce 0x282c16180010246 0xd9c1db406780ce 0x282c0534123894a) (w 0x248457840a78b3a 0x20c320832b15f2 0x2adc5a58525014e 0x1ac444b8001121a)))) (q (q (q (w 0xb0c03381ed0612 0x164329406784aa 0x37c3348689018a 0x118c04282d30d52) (w 0xe042c486c0814f 0xc2406f86b08317 0x416980a70d52 0x9640c5812708c6)) (q (w 0x1ac42c081f8831f 0x63c0f68309121a 0x255c0e1418f84b2 0xc243588883112e) (w 0x19c132818e8323 0x1e8c043879c80cf 0x9941538a930f4e 0x1fec0438802831f))) (q (q (w 0x310a043c7fd100e 0x85403341a58b3a 0xb4c02e89d28357 0x560008035002a) (w 0x21c0db868710fd 0x2eac42d405d8502 0x6bc0d4805d0b8a 0x544c8812713a6)) (q (w 0x25cc29482a7055e 0xc45008ab70d12 0x225c33588c10baa 0x161c2c085830b3a) (w 0xc2448686b10d66 0x99416180010356 0x1a0c0e8401580ce 0x1a5c4cf864b0046))))) (q (q (q (q (w 0x16042ea85290062 0xabc3588897121a 0x8e18486b30cd6 0x8c40385c5010d) (w 0x1ac42ce8897156e 0x7b40f88309121a 0x400a803d006e 0x176a00ac0670586)) (q (w 0x2f744e040238a52 0x1cf432287030d12 0x49c053403d8e7e 0x99400081ed0316) (w 0x118c0428191002a 0x2ff200ac259002a 0xe3c3d3405d854e 0xb40898b2080cf))) (q (q (w 0x1f0c3d3883708fe 0x17142e385c910b6 0x117c01140879416 0x1fec3ae88de8047) (w 0x73c2568afc814f 0x2edc42941138502 0x6a630c87a28323 0x1a7452f879b1276)) (q (w 0x6ae16180150292 0x19a0d7cbab0b45 0x52416180010356 0xb0c000818f002a) (w 0x63e00a81550292 0x297c0e582750f45 0xa040e78149071e 0x6ae0a4800100ce)))) (q (q (q (w 0x1e7c5e789e70345 0x21dc050833f0f46 0x1b3437a84a3034a 0x6ac15387a70f22) (w 0x2804011899103d6 0x1b8c44b89ed0062 0x16742d187210e46 0xb0c000818f07ee)) (q (w 0x5440a0814904ca 0x63e00a82fd02aa 0x21b44318b271031 0x17142e385c9106e) (w 0x40c781ab8b26 0x21c505838e831f 0x79e27e8bae8397 0x3240f381a90c15))) (q (q (w 0x72c52f81a9979e 0xa04141807d00fe 0x5540c780871416 0x400a813d0292) (w 0x282c04380670586 0x4f40a48155031e 0x561618001002a 0x6a20c7c287071d)) (q (w 0x63c3ce807d00fe 0xa1c1408283052e 0x403382c3002a 0x5414b82870586) (w 0x21d40e2827e8353 0x21c42d87c30f4e 0xb0c00081a90b8a 0x5414a8297050e))))))))) (q (q (q (q (q (q (q (q (w 0x54143869c810f 0x157c03e82d08353 0xf1c306862d038b 0x1cac38189c1092a) (w 0x173417a81a912e6 0x12f414b82fb05ee 0x541438283010e 0xb0c00080670586)) (q (w 0x19e00a8297050e 0x1e9c04989b510c5 0x17140d4c7c3010f 0xa1c14b829500ce) (w 0x21da00ac001002a 0x20b2033c59d13e6 0x207c2e2893b0c32 0xe941d3825900ce))) (q (q (w 0x1e520e5c001106a 0x2adc3a18287071e 0x1c0444b88c10b46 0x20840aa850f0dfe) (w 0x171416182590396 0x560008015106a 0xa623f8029138d 0x237a0e5c25515a9)) (q (w 0x9645008211158e 0x182c2588ba883cf 0x1f640f7c6190c1a 0xb0c0008991009e) (w 0x13e00a87cb0ea6 0x1f4449d86190fb1 0xb0c093812b034a 0x24320fcc259002a)))) (q (q (q (w 0x222445781ff8112 0x182c3e8855d0b3a 0xf7405c86191276 0x7b42ee87d904b2) (w 0x96400a81f9009e 0x316c569404f8586 0x1aa406f86b10dfe 0x964000899105a6)) (q (w 0x2ada0fcc45702aa 0x2b4c48686b1112e 0x1c0210cc15504b2 0x270455b822f8762) (w 0x7e401a812b007a 0x964000821903da 0xd63e985dd02aa 0x543a987cb009e))) (q (q (w 0x5cc3d0403d84b2 0xc22027c3dd0006 0x111c02741f98112 0x1c8c44b8ae30bae) (w 0x182c2af8bdb0b46 0x2e430c81ef1276 0x13e2d6828d04b2 0x2b0c2098b951161)) (q (w 0x217c10a88150f7e 0x168c2c2822310ca 0x8145c1427384b2 0x2b0c00188751572) (w 0x200c3d182110f7e 0xc410684bd07ba 0x1c8c44b80010172 0x117c344882d0a4a))))) (q (q (q (q (w 0x2b8c2eb85d5088e 0x1cb43918645112e 0x24ec256861104e6 0x13c2d6828d04b2) (w 0x9ce2ce884c840b 0x9d64da81990211 0x1efc561800310be 0x20b440187a30422)) (q (w 0x9fe018820d07ba 0x1754223845f0a4a 0x225c4f68ae30bae 0x168c39087230dc6) (w 0x96405c820504e6 0x81602785ad051a 0x219460188750005 0x175c4b9844705a7))) (q (q (w 0x225c4608223095a 0x1ac4359858504e6 0x2e41028309121a 0x16b4146825907ba) (w 0x11fc5314205809e 0x2194169856508de 0xf743d182738c22 0x13c05c84ad05a7)) (q (w 0x283a17ec2050292 0x1c8c05d8883017a 0x167424a85a3034a 0xf7405c884d05a6) (w 0x8140a482fd027a 0x270a027c259009e 0xf84263837d00c2 0x1b7c38183a70d12)))) (q (q (q (w 0x1ce439e88d30c8a 0x55422b82190e7e 0x168c0c88585156e 0x4244da40bb84b2) (w 0x83400188530daa 0x2b043dc879d07ba 0x1ff43af81e703f2 0x115c22f85251042)) (q (w 0xc42eb85d5088e 0x1c8c35b889715c6 0x2e41fb80bb0e5a 0x16b4146825907ba) (w 0x168c2ce80ba8213 0x8b438440bb84b2 0xabc46f850b0b22 0x1a243fe88210436))) (q (q (w 0xc412c830904b2 0x175c22b845f0baa 0x22444b85ad051a 0x115c42383cb0b3a) (w 0x191444b85d7088e 0x1c8439687230d6e 0xf7405c81090176 0x13c044c5ad051a)) (q (w 0xb0c01e82c5058e 0x9d4431403d802a 0x111c1ee820d0006 0xa342ea85250bae) (w 0x2b8c3d382b90b5a 0x111c1ee81f90fba 0x1f742d6828d0bae 0x175c22f81e70f86)))))) (q (q (q (q (q (w 0x1c8c35b88970062 0x1da412c80b90e5a 0x16b41468807106a 0x1982027c0010fba) (w 0x1cfc35b86451326 0x16740aa8219156e 0x13c0d785a310b6 0xa3416282c7009f)) (q (w 0x96401e88350fba 0x102a01ec0150002 0x2ee25685951272 0x42643a847f1129) (w 0x21d20fcc2b91689 0x81630784db0ac6 0x8f410cc2b90335 0x17042e183788437))) (q (q (w 0x21d40fd8394845b 0x150c10f81f884eb 0xeec23f820483f3 0xb4e30c84ad040b) (w 0x157c0c580a10175 0xbf610f857a8317 0xb4c307818b0f19 0x62e5968619095a)) (q (w 0x1ea4001813d1871 0x9444ce81f907fe 0x125425881a50142 0x70c3c688af040a) (w 0x1cb439186b7112e 0x62c3e8859d0b46 0x17341ee80b9165a 0x186412c85c10b4a)))) (q (q (q (w 0x157c05a80ba8317 0x2ee30c84ad0c1e 0x70e23f82750005 0x1adc32281b30611) (w 0x15d20d9c2590e7e 0x4f40d985d50a4a 0x70c12880a10006 0x2e423f82050c06)) (q (w 0xa3430c85a507ba 0x88a0d9c3bb0316 0x70e2d189730b0a 0x1864258860305f9) (w 0x2c9c21184d483f3 0x14943c5879f03f2 0x1d3c3ca81e7088e 0xc42eb85d50f22))) (q (q (w 0x1c8c35b889715c6 0xeec0d981c30e5a 0x164c1ee80b906f6 0x2ec30c82590b4a) (w 0xb1c1bc818b051a 0x170c00a818b058a 0x62e01e82c30b82 0x21920f3c56710c9)) (q (w 0x21d40f388151492 0xf7405c847f0006 0x1e8c57381c283f3 0x9643ec81f90387) (w 0x149413f81fe83f3 0x168c39188970baa 0x11fc0fc884d0b3a 0x70c07a822d06f6))))) (q (q (q (q (w 0x1f643758765058e 0x541ee80b90316 0x96401e85a50b26 0x1d4c3e58034807b) (w 0xd601e8259002a 0xd416282c70111 0x13a01ac03d002a 0xa3416282c704b2)) (q (w 0x5401a88350fba 0x207c05340158002 0x4740938698806b 0x237c27180a2807b) (w 0x49c09581a4809f 0xf6095803c8113 0x28e2dc85c50fb5 0x2d342f486510ea9))) (q (q (w 0x213c42687d10552 0x29e0518bb91276 0x12cc093c55d06f1 0x62e306860b169a) (w 0x2d342f484391601 0x70e30982a90eaa 0x7e6051884f0fa2 0x205c433866510c1)) (q (w 0xb0c0e1801503ff 0x1f5a051c0150146 0x7e405187db1222 0x217a051c0150586) (w 0x2ed406241c380aa 0x19f433d866b0d62 0x88e22c80fc83f3 0x88a13ac2a917f9)))) (q (q (q (w 0x9d43d1808503f2 0x2bdc06d885702aa 0x29c051886b0fb2 0x2962051c2c3002a) (w 0x7fc435410f821e 0x218213ac01503ff 0x9d4427427f964e 0x43c0c84275802a)) (q (w 0x188c0c5885685a7 0x28c4093418b927a 0x184c54087550c16 0x139c2b28a4885fb) (w 0xc9642f881510ca 0x70e0e1836786f2 0x3ac222436f857a 0xdbc23a84b307ae))) (q (q (w 0x12321b7c2bd05fa 0xdee49e8b4d1462 0x12942d881d90985 0x3f437b80dd0242) (w 0x21407d81f90ca6 0x184c3b2882d0f46 0x26ec1ee818b06f6 0x25ca07dc4470002)) (q (w 0x1c0444188c105a6 0x130c0c841d98dfe 0x178c306849503b2 0x60c01f844701f6) (w 0xf7417a80b906de 0x26ec49e8265002a 0xb0c16282c70002 0x297c15e818a81f7))))))) (q (q (q (q (q (q (w 0x26ec49e80fb02aa 0x9d405182c30002 0x3ee15e82fc8147 0xde429f847d1225) (w 0x23220c5c61315b2 0x1e6c0c5884703b2 0x182c24a855d01f6 0x44dd86130c1a)) (q (w 0xb4e30a85de8317 0x9d4051818b1099 0x2845ac40a38586 0x9d62af88668317) (w 0xdbe4358bb90c16 0xae454589b510c1 0x3d400a82150f82 0xe0613a861086f7))) (q (q (w 0x21640aa837b1219 0x542ce82c306de 0x157c0c5869886f7 0x124306860b092a) (w 0x29620c5c1ef1772 0x21641c2c92911da 0x1e940a480850316 0x16741e582c306f6)) (q (w 0x21820c5c01510d6 0x81430185750d4a 0x29cc4358bb90776 0x205a102c5c10b86) (w 0x170c2e08a7304fe 0x54435818b0b26 0xaf42ef418b8146 0x394223803e86f7)))) (q (q (q (w 0x125425b84c30262 0x4c61548c6681cb 0x1efc04985b710bd 0x215c0aa890d042a) (w 0xb4c4dd80fb0b3a 0x3ee1618001057a 0x2d342f4851506f1 0x217c394837885a7)) (q (w 0x82456c81a3143a 0x244416186150c16 0x28412882090346 0x69430a82c30c16) (w 0x26ec30a860d092a 0xb4a0d1c2c30002 0xe2630585eb1462 0x184c31183850f45))) (q (q (w 0x20743d143858796 0x6921c6c3cb10ae 0x24442b18b590142 0x18343058495071a) (w 0x26ec16181a3070a 0x28c0c580fb0002 0x219c62f88608147 0xf6444740fb902e)) (q (w 0x3ec2af855d030e 0xa1c07a886b17fa 0x213c05180150586 0x16141d840fb802a) (w 0x1254464881d0e02 0xb0c49d860d10b2 0x232442c418b802a 0x7641c08495095a))))) (q (q (q (q (w 0xb0c17a80a70c5a 0x3ec3d2818b0516 0x29e0518015109e 0x29cc40b827f10d5) (w 0x3ee2c985c10b86 0x29a0c3c18710c1 0x2eba053c01501f6 0x1f403f8251037a)) (q (w 0x62e14082831656 0x68e00a82c306dd 0x18b2072c43b01c9 0x394306861104ea) (w 0x99c2c884e10b32 0x2e40c587db04d6 0xa1c16183dd05ea 0x1c0c39083f705f6))) (q (q (w 0x216452c87a50e56 0x1c8c44183cb0346 0x28c00a859d0b46 0x29e00a80fb014e) (w 0xb0c051828717f9 0x26ec14382fd0fb2 0x416180a3014e 0x62e0e08a7881cb)) (q (w 0x26ec17e81a38f7e 0x39414482c30002 0x39605180a7050e 0x184c3d182930345) (w 0xa1c00089bb0712 0x28c05380e50347 0x20da051c2590586 0x17a423680a79476)))) (q (q (q (w 0x39615485eb169a 0x3b45a680a70bd1 0x29e57b82a90262 0x3f407f80510241) (w 0x524322867f0b62 0x1cb40d74121810a 0x28c00088350242 0x8400f8ace8263)) (q (w 0x19ec44180ff0862 0x31200fc6670cd2 0x20dc283801f0262 0x111c23e846d0f86) (w 0xb142f485e70576 0x1f741458149058e 0x21416189bb01ca 0x54437837b0f4e))) (q (q (w 0x218a00fc0a30002 0x4c643680e58a72 0x400a886f003e 0x31200fc2590146) (w 0x48604286450242 0x484370872d021d 0x179c15e84470f4e 0x216c0aa88350bd2)) (q (w 0x7c05387dd058a 0xb0c00a886f1376 0x69600080a307ba 0x26b406280590015) (w 0x168c486872d0c8a 0x5540518001106a 0x69202cc2c7058a 0x28c00a886f0262)))))) (q (q (q (q (q (w 0xa2c5cd41a58002 0x6940d7c2870512 0xb0c00f80a70fba 0x5443789bb07ba) (w 0x7e12a80010146 0x3f60a4808501f9 0x1e9c5d282bd0bd9 0x54317886e834b)) (q (w 0x6f600f80a30002 0x166461c83c91109 0xa0451585210f86 0x281452888188383) (w 0x9640e087dd00b2 0x21bc4dd82bd02aa 0x28c1618851002a 0x294450241c18002))) (q (q (w 0x76610a8819121a 0xd4410f851d0af1 0x2e640598599084e 0x7643e1895d07b2) (w 0x11d441b81c10106 0xaf454085ed088e 0x21bc4dd83dd0172 0x44288259002a)) (q (w 0x6f425e862b02aa 0x7e00f82f50146 0x4842c286e114b1 0x2bdc3ee82c500b2) (w 0x11640fc822301b6 0x55400f87a7010a 0x20d41618259037a 0x28c000801510de)))) (q (q (q (w 0x1f7451387c2803f 0x11f41458293106e 0x17b442d81a508da 0xa240d44059850e) (w 0xa1c3d3869d0fba 0x28c00a886f1376 0x66427c40db8002 0x10e4246839710c6)) (q (w 0xa2c14987dd0f86 0x17b41ee80db01ea 0x7c02c84bd050e 0x28c00a886f1376) (w 0x21bc09880010586 0x7e0518001002a 0x125c030837d17bd 0x130c263883703da))) (q (q (w 0x122423a890d13ba 0x6942f68155088e 0x26ec40388350ed2 0x22400a886f057a) (w 0x1e9c2d1872b0e06 0x9642ce80a30002 0x544378131003e 0x283a02cc0a30002)) (q (w 0x17b422385a311da 0x1c8c49440898b3a 0x17ac2238a0f1106 0x21bc4dd801f04b2) (w 0x36e00080150146 0x21bc4dd81310111 0x28c0008259002a 0x48602c8085003e))))) (q (q (q (q (w 0x144010804f0b21 0x9bc06e826d000a 0x16c406280fd01fe 0x1b6c37086450cfe) (w 0x201c41a8769141e 0xf40a480010146 0x7c1e5859d010a 0x21ba002c2c504b2)) (q (w 0x400a80a30262 0xf60088b868043 0x116431780210bcd 0x1f743e18005088e) (w 0x16409082a90576 0x400a886f1376 0x120405340058146 0x17ac3ee80850f4e))) (q (q (w 0xb0c1ee81af01b6 0x54051886f1376 0x8600282870002 0x218a027c69d0f4d) (w 0x26ec04480830b6e 0x1442a3886280a3 0x13c3ee82890f86 0xa1c00a886f1376)) (q (w 0x400f800505ee 0x2964317404f8146 0x1c8c4418021009e 0x28c437859d0b46) (w 0x7c1e58001002a 0x842002c00505ee 0xc0c00ac0230062 0x2da200fc6b7112e)))) (q (q (q (w 0x55406083050b02 0xde423f8a688043 0xe3a027c6090aba 0x1662e2805185d6) (w 0x28e2e081b306f1 0x15740b9802906f1 0x2ff4051860b03de 0x8342be40a395b2)) (q (w 0x175c39f86b70606 0x16b41e28003088e 0x181c3e889f910ea 0x29e17582ef095a) (w 0x22542378ba3009d 0x13e4fc88750212 0x29c02740c185de 0xf7405c80a305de))) (q (q (w 0x11fc116404f800a 0xc0f388748147 0x24ec30785c50146 0x29e25683dd0172) (w 0xc014846f06cd 0xbac17789f910ea 0x13c42680a701b7 0x1c32027c3dd0172)) (q (w 0xf7405c82730226 0xccc43240a7895a 0x245c008881510be 0x4f426984050142) (w 0x1714051822d0006 0x18641ee80b90b2a 0x29a051c005095a 0x186442680a301b6)))))))) (q (q (q (q (q (w 0x13e1ee80b9009e 0x284405a8bcf0399 0x32401780690092 0x66453881e503d2) (w 0x18643cf853d15a2 0x83400a878b0f46 0x225c18283030282 0x25cc39687230d6e)) (q (w 0x1e6c3c8874f0f2a 0x82017c005009e 0x1c3c4294021800a 0x840178190809f) (w 0x16b43e588de805f 0x176c19483870b52 0xc22389dd0bae 0x1b8c4f6888307ba))) (q (q (w 0x225c01883f70e42 0x28e2ce85a30e46 0x182c5fe855f0f45 0x1e8a053c2eb0b8a) (w 0xb4405386190e1a 0x1714175828300fa 0x2e446282130146 0x5440a0813d0606)) (q (w 0x168c39686b7060a 0x28a053c0050b3a 0x29c3ce821300b2 0xc0c09e814102a2) (w 0x168c39686b7060a 0x2e4010802f0b3a 0x8141b7402f800a 0x11bc5088a7280b3)))) (q (q (q (w 0x27e40148003078a 0x8543e0805905d6 0xc14181813d041a 0x21ac5dc872d0d6e) (w 0xa62ce83dd0b46 0x1cbc2af89770d49 0x16640b886710c2 0x213c00280b90051)) (q (w 0x222c494402983fe 0x213c014885902aa 0x1401787a503fe 0xbe29d85748053) (w 0x1f643eb872f0f91 0x157c40940a78fa6 0x12b40608a3d0c1e 0x175c223804f0c32))) (q (q (w 0x1acc46085a30b02 0x21fa027c6b1112e 0x6ec027882d1006 0x1a2415780a704e2) (w 0x14942238003027a 0x161c2c08b4b0bae 0xc450080230b46 0x1a7c44b866b1182)) (q (w 0x231435786b10d66 0x1401083dd0172 0x30405d860c809f 0x2b045618619095a) (w 0x13e1538021009e 0x1ac444b8bbb0ba9 0x213430c85ad0e3e 0x13c4238a930f6e))))) (q (q (w 0x13e00282b90042 0x4f40a082130145 0x1adc56483050606 0x13c2ce85a30e5a) (w 0x13e00280b9054e 0x1e342d680bd0bad 0x4f40a080151416 0x1adc44b83050606)) (w 0x1e544b9872d0e46 0x2e402787910e9e 0xac00507ba 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69824693149721),(1,990908478737612952),(2,46733606772761),(4,7821991491139132686360),(5,3173191286739758669840),(6,161631296610338),(7,39035750039568),(10,5172482428048093934067118166474777),(14,1008876143438897217),(15,39556537935796761948928054262829361582515601784838),(16,37782510914149167843967001),(17,14020088492707092594733),(18,1720513604644421711),(20,5172638427533625550912164957749273),(21,4787228084364564846807963481251985),(23,9445818464106740056269),(24,1711436583985127484),(26,529870376669163829950157144080),(29,16779067611),(30,936859236699774985),(31,8117522257818525302908),(34,14942214005766452543494),(38,11678236816),(40,1148555356550946973),(42,9335178527111715979421),(44,77380661429858420278435964),(45,851263896349409304),(46,140200484757661),(49,37783433399989234888572984),(51,423386199433461816),(58,72845197015620544632070284),(60,16980123835),(67,1144017671055982620),(68,626473226449838260777690529812),(69,1801455245721772036),(72,118211795435673),(77,65289853441461269392728214),(82,4543804502870635901827303691452564),(84,6789122482486937550984),(86,137454725931218),(89,115459392512148),(99,1144037463540572278),(102,9261256434031359631513),(106,14496768136),(111,126045311546572743184597052),(114,1144053409748197502),(115,75566055071195379098968221),(120,120409141239980),(123,1053962173800874068),(125,140204646031484),(135,113651571266641161774931993),(140,1153061708514549982),(141,1585320401322631191),(143,3568249915979961981861591351663746570399186950),(145,866659581917621217103905538064),(147,1148550412171428044),(148,4686022498754260090936),(152,139654957211774),(155,7379557918178389729428),(161,7140255034235639892578951104208921),(162,42540184510210216843025164645447368877),(163,118477608307068424572575750),(169,10330613561229207322641),(172,1582186419313723367543556622385158),(174,127008090284233),(175,95668317429913),(182,125908376985757),(193,1008911880453062808),(195,9297996750854388424732),(196,12953550996),(197,16980508845),(199,1126004372997906493),(206,9298190421031528144920),(207,846777896558493724),(209,631425891604099921778959687705),(211,8117549279966917795988),(213,16845856894),(214,314473646569911886701293961296),(216,9445818439364708245664),(220,1022608296254307197447427514450),(223,14093884496544365551703),(225,631425893818087586120395620509),(226,631424986791676962827140554907),(227,1085496718316232877),(229,11806353092076122775577),(234,72846488341756047795667084),(235,995412628188012701),(238,900822188578840639),(239,1130525566757953734),(247,9408965510004966146192),(249,141304224292960),(250,9445872513899808170189),(251,14093884496544902397999),(254,12819243169),(255,140204645736572),(261,141303285129407),(263,4686035995257142181933),(264,517249968732870609721648218416342255255558),(267,869298644414054428),(268,125357010493597),(269,1026924631238615188),(270,106114751766686),(271,132503030833310),(273,703179261901438377002587602964),(275,8762597698747093622338256852467772),(278,17114816716),(279,23690395704),(281,1058449279075852442),(284,9445872513899271192773),(288,9445881516150924820665),(292,104465953898535),(308,1022435876964696212),(315,7822104104220903350296),(316,139100904849436),(333,4543787171710085906503455103713428),(334,140202900938967),(342,837738254530224184),(351,1139548158436941981),(359,9445818464105129156753),(361,9445872513900009439420),(363,106115691405456),(365,1148524020469555354),(371,1126003273486426285),(380,1067482316921069722),(402,140203840594135),(403,127006546272400),(406,11843372712350867529757),(407,178125984538628),(412,76473450461726245536760008),(416,126456790769831),(418,14362935495),(419,15436677319),(420,15436792007),(430,8449581680389965529240),(434,633901773933556339514939736088),(436,12550865053),(440,32947139699609123953328172),(444,15705260236),(445,1153060607928541310),(447,1585320401457225760),(452,9445881522749269590204),(455,1126004373065261213),(457,76473450488741795449765916),(458,1153054011731583152),(460,1031448573710500004),(461,125357748953229),(463,981896881503576221),(464,72846488485888830138253452),(469,1008921229187940496),(470,139104396026049),(471,1144037465621479582),(475,184723389906960),(478,8892402629995448893585),(483,140203706269883),(487,12618104422306761334854),(497,1135009365041324077),(501,71335072961464259262980300),(510,128654404575399),(511,1135009372222005309),(515,77682892790167791954632854),(550,118210050629780),(562,1013413282802147485),(583,1135030266232471708),(584,9298154428528259072029),(585,120960574849172),(592,1139543212245655771),(603,1008928926708973726),(604,1080995317913796782),(605,1144036915530088606),(613,16980598988),(629,130307564798179),(631,5132068668962636007108238560764052),(634,96718751479049958212435999),(635,6896586310089920551600576849747988),(647,193520556695584),(649,77380144857966262361841861),(682,314473947325474125029847695388),(683,201218077835310),(684,1148557009375551696),(693,8449572658889340846108),(694,1144046811873026167),(709,7859258841836089974932),(710,1139515171947372714),(719,12618144956902162473030),(728,84627943612281336904228886),(731,139103590260884),(744,25703735352),(750,102258675499064),(767,1053962173263904832),(768,9371914378826547929207),(779,141304223744064),(785,141304359002208),(791,141304223744096),(792,14352044320389790793794),(799,15089787958356128956422),(801,1697910392007295008),(802,3547417),(806,14351918195407746891782),(809,14794640053176776130566),(812,3252501),(817,990912329042010260),(821,3449113),(822,1139543212782600410),(823,120960776315090),(824,10330428909796664221716),(826,139100905013276),(828,3350811),(831,3547421),(834,8412688192243150422164),(836,1261038684137005063),(837,3514711),(838,3547437),(839,3547433),(840,3252519),(841,1153060609002528941),(842,114856808003175421716373569),(844,2393557092255444856382902600122388),(845,11806488200064876871725),(848,9224407969235293659309),(849,9445872513900143747292),(850,1085497817693896828),(851,1556633),(854,1126002722790940816),(859,3547457),(860,3219805),(863,3252549),(865,16980123796),(866,114857324647118024362172445),(867,4095654615407145795630),(868,14610298737421724516418),(869,517250301749798462151743692890155155562524),(870,14499618272979467206722),(871,15053020595190753755202),(873,1253439),(875,3285329),(876,1026937271796375576),(878,13909408032113662918716),(879,3449173),(881,3383639),(883,3449175),(884,140200350539946),(886,96717644530288698228932637),(887,1067470223769706644),(888,1139548708125474840),(889,8043699254927570722989),(892,1148547663124029610),(897,3514721),(898,105564727386176),(901,1130524467246309524),(904,140203505017030),(905,1531345382561980498),(908,2251609938613435822092305500979206),(909,837764099160416317),(910,1085497816955330684),(911,11806208975238712459309),(914,9445818454760153022640),(915,1139541013557887020),(916,1148557008570163405),(920,517282369375152203173858713549941116215302),(922,25569443896),(923,118210453528729),(925,1040437627600445590),(928,38386973832963681618952221),(929,14020088511400132485149),(938,1148557009375428796),(939,35666780080896418228256788),(956,1153060608667377852),(971,1053962173263609884),(984,11806353092076257017881),(985,1053962173263740972),(1041,9335106465118356217914),(1043,16980123801),(1045,12953297049),(1047,1139531116745236628),(1049,137454725947602),(1051,1144042962843959422),(1080,8449599696438547857609),(1081,132506923622566),(1083,12618104422856248696902),(1084,101165875511440),(1085,1711436585125773371),(1086,1153060609606910145),(1087,262470492037476332791580901380),(1089,3416405),(1092,3210026235789811359769),(1093,13909137799641668452384),(1094,15436546197),(1095,1126028565139980498),(1096,12349391001),(1097,1360025),(1098,77380144799411771899379857),(1099,3416445),(1100,3121473),(1101,12349284413),(1102,631422266597839332668790612145),(1103,123709555384477),(1104,132506520928429),(1105,12987070831177568092189),(1107,117110606168221),(1108,120960776315028),(1110,999917878962200774),(1114,38387896273766103323918406),(1115,8707894651364618895560),(1116,14295728292),(1117,139104126992412),(1118,16779067605),(1119,12987079838376689066016),(1120,3449209),(1121,137454457495767),(1122,11806479192865823457325),(1123,3383679),(1125,1135039056016220225),(1126,117110539223197),(1127,1126025815018479781),(1128,14295728312),(1129,37783433305411993916112928),(1130,2892097),(1131,127008694264009),(1132,1153061709319864508),(1133,9261319493223376789691),(1134,4686035998007800537148),(1135,2150158270771006118235229424582662),(1136,8523409194030191943830),(1138,16779067541),(1139,12349374617),(1140,1884313),(1141,117108324352148),(1143,125907034898605),(1144,9445872513899338105005),(1145,12617973913),(1146,14295449750),(1147,12987070831177568067609),(1149,115459056935062),(1150,9445872513900143411373),(1151,990910129817329812),(1152,309521886043731894736724926489),(1153,138001259675772),(1154,1153061709118554305),(1156,1711436584052031547),(1157,1031443076219478164),(1158,4353724368360340586528),(1159,8523368657784919367830),(1160,1148557009375518910),(1161,1153061709319864540),(1162,124259512500411),(1164,1085493419445952708),(1165,140200081875097),(1167,139103590695085),(1168,129757876101316),(1169,9224218816399864447120),(1170,106115422945430),(1171,140200686117008),(1172,25233645624),(1174,120960776315037),(1175,11843345677009207664665),(1176,118761551708253),(1177,140200283406486),(1178,69219120699701139239837844),(1179,14093884496543493054526),(1182,9408979025751650787518),(1183,139104127287360),(1184,125908377100461),(1186,1126004372998037658),(1187,1153060609002799277),(1188,8523395679382683590806),(1189,1062975421309165769),(1190,959382182505381981),(1191,1139543211641413805),(1193,9335178533710127923373),(1194,12617719956),(1195,1531291499445788692),(1197,9445872508950931939516),(1198,1144037465084444820),(1199,1711437685778645052),(1200,9408911454712460968123),(1201,1040449725517078681),(1202,139104127631578),(1203,633902378359572664730294550702),(1204,132504104607902),(1205,1153060609606779073),(1207,9445881516150924820670),(1208,9408924972110090674369),(1209,206718655463452),(1210,132506923606212),(1212,21103644591356310488466182758950109190),(1213,12953223229),(1214,132506923622598),(1215,25233973304),(1216,9445872508952140144848),(1217,13909137799641668452400),(1218,104465953988767),(1219,16980484140),(1220,14295769276),(1221,1040457422299799716),(1222,1139531116543770772),(1223,120960574963908),(1224,311984466277949301900057903110),(1225,11806353092076122865681),(1226,1040457422434017446),(1227,118209849376921),(1229,129207985914043),(1231,123315045777652445849600045),(1233,68912682833143240375648272),(1234,1062976521022054601),(1235,1010196855010560369844457848877),(1236,12618523270816203464774),(1237,118210252177561),(1239,96716463925155532466528281),(1240,14429913254),(1241,828750302635262088),(1242,125906699264148),(1243,12953551001),(1244,12617973911),(1245,16980598910),(1246,139105067114622),(1247,12953551012),(1250,12617973917),(1252,940872817863847743616889356337),(1253,117110606332057),(1255,123155302318108),(1256,1711436585125814331),(1258,125906632155284),(1260,1711436584387567645),(1261,1148550411634622662),(1262,414379000178704440),(1263,14093884498194169839678),(1265,16040427691),(1266,16779067607),(1267,1148550411634647238),(1268,4612235522459287650360),(1269,572025878327296056),(1271,15385147558010427047996),(1272,4612217502563220029496),(1274,7969961814928219381896),(1276,17114325136),(1277,106390084249006641368277017),(1278,14462814860124271362078),(1279,12953575568),(1280,1711436585058664493),(1281,995414278663643334),(1282,17047535735),(1283,995415928669397190),(1284,14094388902452215595070),(1285,103916398542876),(1286,7969822190145161576469),(1287,1531274456680013844),(1289,9445881516150924902576),(1290,1148555360107765935),(1291,124809335472341),(1292,8523395679932774949014),(1293,1711437685778513980),(1294,1153061708111863998),(1296,9408924974859943420080),(1297,9445881521099398504607),(1298,9408965510005369086167),(1300,1053962173867958469),(1302,37783433282889047305846804),(1303,125908578640073),(1305,15347943288499343638548),(1306,968380035106193552),(1307,3137913),(1308,120406859235476),(1311,77380661380305079072645321),(1312,14429962424),(1313,37783433399995283008036920),(1314,572025879401300024),(1315,1153060609606778908),(1316,1071983720075550921),(1317,114860497212360430753120276),(1318,9408924951217289167008),(1319,16980074649),(1320,1085496718316462281),(1321,12349243453),(1322,129757876101284),(1323,14093884482798926413883),(1324,12544222866021097381913),(1325,116561655931021),(1326,1139541013557977306),(1327,1008892082800304153),(1328,14093884482798926438459),(1329,131957100593356),(1330,139104127500461),(1331,119688341966159519812812806),(1333,96717644530288698296041497),(1334,106114550341789),(1337,1135035763589218428),(1338,14430027871),(1339,139104060407995),(1340,16108060845),(1341,1153060609606779037),(1343,1139539913710731452),(1344,9335178533708785746077),(1346,83573017853976),(1347,140200686059670),(1348,12953518237),(1350,1153054008711544992),(1351,14093884494344268292155),(1352,14429962393),(1355,17114341542),(1356,65289410679065606159016072),(1358,119311374540937),(1361,14020097521897922068509),(1362,11806208974139200831535),(1363,425883413369146834369548369936),(1364,96716463916148333211803673),(1367,12544348967910376710164),(1369,15369347229),(1370,106115556016156),(1372,141302546022496),(1374,9408924972110828986569),(1380,1441187618913198097),(1381,65289373785569761890058384),(1382,72539460291987127899766800),(1384,132506655170733),(1385,96717644530287598515912729),(1387,4686035998007666114616),(1390,12752191647),(1391,309521885637935054160797081625),(1393,1711436583582261277),(1394,106115221536912),(1396,9445881516151260635344),(1397,9445602263834016809136),(1401,633902075795981753116357558358),(1402,12953297044),(1403,139100973129882),(1404,15302041628),(1405,102816686514329),(1407,1058469072567173276),(1409,4686022498755333832760),(1410,12752191637),(1412,137454994415826),(1413,14093884498194169970782),(1414,8117414171977022865548),(1416,14899929286),(1417,7121298997547969544253),(1418,9445872513899741094076),(1419,106115422945446),(1422,1144036915731415198),(1423,1031445275377049801),(1425,139104127590618),(1426,1139543212379906244),(1427,1085493419445952713),(1428,140200081891487),(1431,9445872506202085826686),(1433,129757741736132),(1435,106115624018070),(1437,14765719765),(1438,9445872513900143796412),(1440,986392784616775837),(1443,77681601432501593035972760),(1444,66498447197157976588894356),(1446,1153060609606656188),(1447,14093884498192760496190),(1448,4353724369460120715296),(1449,35666890639749924973379609),(1452,126456589303958),(1453,14295769245),(1454,12550643865),(1455,117110539059357),(1456,75565612205204828130091156),(1457,14497276057),(1460,21542912056),(1463,12617752729),(1464,1540249),(1465,11007107220),(1466,125906632155293),(1467,4686035998005719834653),(1468,16980287681),(1470,12751937686),(1472,117110941909145),(1474,11611119769),(1475,936859236700323909),(1480,130307496837164),(1481,124259781009618),(1483,9335092958719332917334),(1484,1144037465151692948),(1486,8892371100950303678637),(1487,9261296970277437530260),(1489,140204578652364),(1494,9408979025752724644060),(1496,1148544913875157190),(1497,9408870918468261298260),(1502,77380144781395173091844241),(1505,9445881522747860492493),(1506,1148555360108077249),(1507,1053968221517553861),(1508,127006345125911),(1510,128657693253789),(1513,1139539363418030293),(1515,8117526774615044055188),(1516,140203505000658),(1517,15436791927),(1520,76776124651994072158019710),(1521,65289410679056260041703569),(1522,905319193217540233),(1523,95667780509840),(1524,1148544910921769104),(1525,9408970009756571443397),(1526,9408979020804251230422),(1527,9445818464107209826449),(1528,1153054011731837073),(1529,531478086706233361),(1530,5192923331761462159491166986043607),(1531,1153061708313092311),(1533,106114550341785),(1535,9445818463005819019409),(1536,77380661380308376332140689),(1538,127008023060633),(1539,5152358506206670995293271810867348),(1541,139103993389266),(1543,7748194942241507995818503239729218),(1545,4612235510914549817373),(1546,4686035998007800373277),(1548,10537345085),(1549,1153060608666992827),(1552,139103724937389),(1553,628950013739444769074527568045),(1554,11806208975238510911505),(1556,633901773896662857417586540744),(1558,9335106469518751998149),(1560,628950013739467289273566757052),(1564,1441187618913361952),(1566,139103926198429),(1568,96718677692073663508447261),(1572,1441187617906622493),(1573,972878684850667668),(1574,972895729361297556),(1578,972878685320454292),(1579,118761685459092),(1585,139104396091610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369277 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1674027cb690e3d 0x1f6c3e081ff109e 0x543d282a70572 0x92a00ac0050052) (w 0xbac02e402985d6 0x28e30c8a3e80bb 0x156439484a10f2d 0xdec3c9879f077e)) (q (w 0x1e8c00080150c2a 0x400a861506f6 0x2ee272803a814f 0x2c8c4b2852f10bd) (w 0xde42978856817b 0x16641ec84b68183 0xbc416985170c12 0x2d341c4847506f2))) (q (q (w 0x44dd8a7b0bd2 0xa72064c015057a 0x217c0e1886509ca 0x1acc4608929109a) (w 0xaf43118155060a 0x26ec00280c90c26 0x560538001002a 0x5452f888b12e5)) (q (w 0x5612c8005014e 0x2d42053c32d0609 0x14fc0fa40c9800a 0x37629786f881b7) (w 0x12b405183471621 0xd6a051c46d144a 0x160405340fd8472 0x29e0a480050192)))) (q (q (q (w 0x21aa084c9f903dd 0x16600a80a700b2 0x205a089c0a710cd 0x19ac2d880a111c2) (w 0x1f0410a83010d66 0x157c30789f9059e 0x52400284ad0226 0x29c2e185c114e6)) (q (w 0x1a645e4804c8227 0x27e430784950962 0x21dc19f82408243 0x85418086af0dc6) (w 0x125434c80a1049a 0x2140a480050c1e 0x6462af859d0796 0x111c40b889d1801))) (q (q (w 0xc043588883141e 0x1f040c88605042a 0x219c2af8121059e 0x44c42783cb0b3a) (w 0x1642e185c114e6 0x2140a4800510d6 0xde202cc015014e 0x36c25681190146)) (q (w 0x108c03580fc8147 0x128425484d5112a 0xf142ac837908da 0xf7405c83490212) (w 0x44dd80a301b6 0x76c0e4406b80b2 0x17a42f384c90af6 0x12a41bc852f01ba))))) (q (q (q (q (w 0x157c17782eb0c12 0x26ec06d806b1222 0x12e2035c00100b2 0xbbc2568609064a) (w 0x28e00089bb127a 0xa7206ec72910bd 0x3745318b1109f6 0x12b430480a30aca)) (q (w 0x372051c0011376 0x217a06ec05900d6 0x153207ec4a91646 0x145415d8a630176) (w 0x17ac48980fd0c12 0x219406e80011376 0x1d5a05dc06b00b2 0x1c44304833f092a))) (q (q (w 0x111c2368a630aca 0x167443280dd0176 0x26ec03580a3109a 0x54042800100b2) (w 0x1ae1758af680b3 0x28e182892f0191 0x29c0a4800510b2 0x1ac4441810e8177)) (q (w 0xc1206ec6b31182 0x3f600a8149000a 0x5407e80dd10a9 0x1405188568213) (w 0x14e442940a38292 0x27e440783c30aea 0x37408489110abe 0x16405d80a301fa)))) (q (q (q (w 0x13ac2cc4059802a 0x16612c80588147 0x213c40b8413080d 0x2ea07ec61510ce) (w 0x16c405080fd0c46 0x167435980dd0cd6 0x96405380c9060a 0x540a4800500b2)) (q (w 0x1660428aae802b 0x22642ed40bb9106 0x4260aa80c881fb 0x12ea087c43b0975) (w 0x50400f4113887a 0x168c064872d0e46 0x201c41a8769000a 0x1f0a00fc001002a))) (q (q (w 0x216c2b6801f1566 0x21b405387a70042 0x5443180150002 0xdec3d3401f8002) (w 0x32442d862f0292 0x8600a80010212 0x36c46b833910c5 0x21b44dd83dd0c3e)) (q (w 0x842ce8851140a 0x54000801f10de 0x17b45288be0814f 0x1e9c15e88191502) (w 0x554098830501ba 0x281442880a710b6 0x1443680210b3a 0x5400f886f1376)))))) (q (q (q (q (q (w 0x23f200ac2550002 0x14bc3df401f8c26 0x312010ca650e4e 0x63a01ec3e7007a) (w 0x442053c01505d6 0x2a032c11500ca 0x29c156400b8236 0x3d40c340c9802a)) (q (w 0x29e05380c9002a 0x1864305855f0d41 0x1e2c3d180c985d6 0x5414b8287052a) (w 0x12540e283c681b7 0x36c3ce89fb0f46 0x1cac38182eb128a 0xa5c14a89730f16))) (q (q (w 0x13206dc015050e 0x4d4379871d077a 0xbac2af83c712c2 0x374183820d10ce) (w 0x251443580c910b2 0xa4c3e082eb05ce 0x1406d87a50292 0x32600a80a7050e)) (q (w 0x36e14b828d0f19 0x36c3ed828b0f49 0x29e00a80a70192 0xa3405385c50bb9) (w 0x29e05380fb002a 0x26ec17580510345 0x5414380a70002 0x1f6414487be80a3)))) (q (q (q (w 0x8414488228193 0x1d542f484750a5e 0x32206dc2870c26 0x1444dd80db0316) (w 0x36e00080a7002a 0x1e8a073c4b501cd 0x7c00a87d90516 0x405389bb050e)) (q (w 0x5402880db0e36 0x2754431401f84b2 0x5414a87c30126 0xdea028c001003e) (w 0x14443784bd0c5e 0x30c2053c001003e 0x20644318a5117c2 0x168c4948a0510a2))) (q (q (w 0x1acc43688c11502 0x854053885b0f62 0x54143800505ea 0x7c028886f1206) (w 0x11d41cf40a78002 0xafc0498465014a 0x21bc48180a70f86 0x417a80b900a2)) (q (w 0x14600f8015050e 0x240c143895310d9 0xa5c43782930f86 0x7c00a80510f4e) (w 0x2c2d840a58002 0x1cb439586450e06 0x20d452c85850b46 0x2e22c8001003e))))) (q (q (q (q (w 0x2c37086450ce1 0x84c43685410112 0x216c06e8307184a 0x21bc48187c3014a) (w 0x52414b80850526 0x1400080510f4e 0x1600f8015050e 0xa243e18287010d)) (q (w 0x5400287dd0516 0x612a8001003e 0xfaa002c5b91759 0x17c429c8005165e) (w 0x2f1c48c40059786 0x5620783468017 0xa6a00fc3d306f1 0x14ec2bf40518556))) (q (q (w 0x22612e824a810f 0x2960bc8bfb018d 0x1092053c2fb02b1 0xcea06dc23d04be) (w 0x3761b985c3119e 0x12dc21e8377111d 0x4262e1844481f7 0x27c08dc21b0475)) (q (w 0x166428e86108243 0x23ac1bc82430b82 0x2cc07d81090263 0x97c1f884250662) (w 0x217a0a0c09f07ea 0x23ac12285050abe 0xfc42128bd70282 0x97c04f81010216)))) (q (q (q (w 0x170441941018242 0x61407580648217 0x298a073c37901ce 0x39c2c985c313b6) (w 0x42c1fa8bd70662 0x97c04f8b5b179a 0x50608581010242 0x5040acc4250d09)) (q (w 0x506090825f013e 0x16e424380a30bd9 0x8342bc8acc8147 0x2fcc552845b0896) (w 0xa3455485d7121a 0x225c39686b70b5a 0x1f5c3f685a30e46 0x1ba442988610f02))) (q (q (w 0x13ac28e85210a0e 0x2f6c09e859901ce 0xfd41aa8331045a 0x94c04f8b5b07e2) (w 0x504051812104be 0x3ec09840a38202 0x40c0a0809f008e 0x484051848508e6)) (q (w 0xbc40968b588147 0x28c0c240fb8096 0x48412f8b5b01f6 0x48412f81590282) (w 0x96c3b840a3813e 0x49c31640fb84ae 0x18443068487090a 0x66c08281d48203))))))) (q (q (q (q (q (q (w 0x27c4e288a70262 0x17042cc85210a2e 0x1214239837907aa 0x11cc23d81008207) (w 0x18b428e86088203 0x2d6c1ea81030b32 0x11cc1bc847b090e 0x11cc23d84b7090a)) (q (w 0x4161ea80ac8207 0x11cc24283790206 0x12142398ba28207 0x4d409c88ea8243) (w 0x48408182f10202 0x2172080c09f16b6 0x2b62e0810b015a 0x11cc08083d106f2))) (q (q (w 0x72c3c34101890a 0x402085c25f0207 0x2d425b41218432 0x27c05988eb0262) (w 0x41c242847308f6 0x16b43ea41018202 0x48411e41078bae 0xde2080c09f0202)) (q (w 0x1214239810117b2 0x95c027410187aa 0x216408187c0809f 0x1c8c35b8897020e) (w 0x167442441038e5a 0x112c5528aa6820f 0x1ea45548ac908b6 0x4863b687b90f82)))) (q (q (q (w 0x4843c081cb10a5 0x49e50087ba8243 0x49c42c810b0f81 0x40c35b88970242) (w 0x41c2d1872d0e46 0x40e12f82530fda 0x1fcc3d5828f0f89 0x40e081810b87fe)) (q (w 0xde428e89f90c21 0x8b42cc80eb096e 0x2cc0888117004e 0x40404f82b90146) (w 0x10941988103004f 0x40404f83f507e2 0x28e5ad825f07aa 0x9c051819b16bd))) (q (q (w 0xfd41f884250662 0x97c080809f07aa 0xfc42078810804f 0x9c1e88101013e) (w 0x204420c889e804f 0x12a406d4027804e 0x3ac4758109016a 0x2f6419a8bc701ba)) (q (w 0x27c1ea83f507e2 0x1fba013c0270202 0x28e43387bd118a 0xfd45ec8beb0b31) (w 0x29fc00f84ee8167 0xaf4453809f00aa 0x78c073811680ab 0x27c1b983d30a9a))))) (q (q (q (q (w 0x17b4453875516b6 0x15453d8615057a 0x1bba02ac1010b72 0xaf42f6809f07aa) (w 0xde206dc1010b72 0x145c45e405580aa 0xaf42f680db00aa 0x9c12f81010b72)) (q (w 0x15604f811b004f 0x15427683d50165 0x9c04f823d0202 0x9e04f81010926) (w 0x225c46087430b45 0x48a02ac6b10d66 0x194c32686f70da2 0x1c0c34484c700c2))) (q (q (w 0x1cf41d3812b0c8a 0x16043a18c130e7e 0x27ac0aa85a31252 0x15456981ed08ba) (w 0x2642059c259052e 0x131c287812b00c2 0x1c0c34489d911ee 0x1c8c3958645112e)) (q (w 0x2b4c0f680b30e5a 0xa5c22e805513d6 0x142030c15504b2 0xddc2a84051812a) (w 0x80c0e440b386e6 0x1be450e80db84f6 0x39e15a89be81bb 0x1dea080c2a31835)))) (q (q (q (w 0x12fc184410384ee 0x166c5008211181e 0x112c22d85a709ea 0x1c8c46386b7112e) (w 0x166c2d187210e5a 0x17d44e483028213 0x231c35b889713be 0x166c390872d0e46)) (q (w 0x171c2cc411b8b4e 0xb24146811a8243 0x4ae1e1857c8247 0x4c644188971495) (w 0x1c8c05c80fb0b45 0x118c0988a590b0a 0x19e40704141810a 0x4941c185a90d9e))) (q (q (w 0x3fc57180310bae 0x1b7c33f87390446 0x131c45181410dc2 0x1f8c3ef81310dfe) (w 0x3860a58463010a 0x1e3a07fc5c711b5 0x1c0445f4125854e 0x56627287ee8283)) (q (w 0x6162e08b090c15 0xb840c3c0ab166d 0x6461708a90831f 0x6560ca819710fd) (w 0x280401180310d91 0x1fbc55e87e8832f 0x104462b41a38b3a 0x9c06341a5813e)))))) (q (q (q (q (q (w 0x12f40d287e90b3a 0x6a601387f4834b 0x6a20d7c5251295 0x17fc27381af148a) (w 0xfd4223848508e6 0x3ec04f87f3066a 0x6941ea87e10fda 0x16b402e87c4834b)) (q (w 0x37c003808a80bb 0x16242e7895707c2 0x220c05c80f50fc6 0x1fa460287ee8117) (w 0x24841a68be281bf 0x31c3f789e717d2 0x149425e82530b42 0x2643f887ed0fc2))) (q (q (w 0x168c2ce80de8353 0x175c39c88c10352 0x1f840d287e708ae 0x94c2d141a98fe6) (w 0x22c3e2872315f6 0x30640d485810b5a 0x1fcc0d287e708ae 0x4c4003832e8117)) (q (w 0x18c439186dd0d76 0x16042e785ab0b46 0x5640d141a988ae 0x56656b80630fea) (w 0x13c4599859316c1 0x11343f489dd0656 0xa1c08583690126 0x22c07d81a902b2)))) (q (q (q (w 0x14a43f687f10fc2 0x149438287ab0a4e 0x1f9c22b87e30fbe 0x1fc2045c7f3034a) (w 0x1f841a187ed13ce 0x290c2ce87ef0fd2 0x56622b8a450fea 0x3ec52287f500ba)) (q (w 0x1fcc0d287e708ae 0x5c068405d8116 0x1f843f78be902d6 0x94c05585a1018e) (w 0x1fcc3e285ad02b2 0x22c0d287e7097a 0x1745ae805d0132 0x175c4d385d480bb))) (q (q (w 0x56617586a68117 0x40d1c8e90f05 0x15462041a58fde 0x18612c805580c2) (w 0x68a0d4c61310c9 0x95c0d4886700aa 0x69441f80270f42 0x9c3d041a98fde)) (q (w 0x412c883f00aa 0x1fbc43388e90f06 0x252c04b8268835f 0x217429c8005066a) (w 0x441f88651026 0x6bc47488690f06 0x163f788690352 0xaf42438c0710b9))))) (q (q (q (q (w 0x7441f80970be2 0x1fbc25e80050b36 0x257400a8b988353 0x1ef42db885c802b) (w 0x6be38386b71892 0x111c2778c230335 0x16fc11f81af117e 0x212c3a087d70552)) (q (w 0xf540d487a1002a 0x96400e883f012e 0x166c063878302aa 0x1fbc00285f1097a) (w 0x22fc14a8108802b 0x1134028884b0f7a 0x12f441488010ec6 0x27c3f7878302aa))) (q (q (w 0x48c3d087030fae 0x219c2d180550e56 0x20fc3c18259002a 0x17c42cd801d018e) (w 0x1fbc40084bd000a 0x5620c8812800b 0x1442a847907e2 0x441f809707aa)) (q (w 0x1e82028c7ef0346 0x286c0a48447126a 0x28c14a82c31872 0x225c3eb89d50f7a) (w 0x1cb439181230d6e 0x20fc04b82591002 0x25fc43387ef0002 0x68c12c885d00a2)))) (q (q (q (w 0x2f1a028c7ef10d2 0x2f641f883f308d6 0x215400a83d5012e 0x1642e8051000a) (w 0x1600281a5107d 0x26c2028c08f1365 0x1412e8a410682 0x20fc05d87a08147)) (q (w 0x168c46889c50e46 0x2f6c425800504ba 0x19ba05dc1a30146 0x20fc42a83d5002a) (w 0x175c57189d9088e 0x2f6c2d18723112e 0x1e8414385ad0146 0x5600280bb0566))) (q (q (w 0x5600a825b0345 0xad40c4825d1119 0x5600a800510ce 0x622051c6df0281) (w 0x1f5c16a829f160a 0x16002825d002a 0x27aa00ac2210639 0x244a05dc4630522)) (q (w 0x3b45a441098c26 0x8a416b414186e6 0x520d1c31f0646 0x68c0b88a6d05ae) (w 0x105c4fa40158542 0x6a622b8908834b 0x171430589e30501 0x260008008835f)))))))) (q (q (q (q (q (q (q (w 0x15d20d9c49513bd 0xa7c16d41bb8a5a 0x7062728004837b 0x120e1c4e90009) (w 0x13fc00241c58abe 0x7562818004839b 0x120ecc5010009 0x156c00241db8a0a)) (q (w 0x7962b3800483c7 0x120f3c5610009 0x68400241e98686 0x7be48780048343) (w 0x120fac9950009 0x284c00241f99316 0x81637c800483ff 0x12108ca550009))) (q (q (w 0x269400242139442 0x5760ae80048433 0x1210dc3270009 0x279c00241b98372) (w 0x8e651180048447 0x12122cb250009 0x21cc00242679222 0x9ae528800484d3)) (q (w 0x12136c9210009 0x2924002426f92de 0x9ce4b3800484e3 0x1213acad10009) (w 0x2524002427792c6 0x71e0e3800484f7 0x1213fcb9d0009 0x2ec400242899432)))) (q (q (q (w 0x90612080048517 0x1214dcbc50009 0x2fb4002429d92e2 0xa8e57480048543) (w 0x12156ca1d0009 0x300400242af8e76 0xb165cb8004857f 0x12163cbf50009)) (q (w 0x2fa400242d1980a 0xb6e605800485a7 0x1217bcc210009 0x230c00242fd9852) (w 0xc964be80048603 0x1762002c0dd0009 0x103c1ae40dd92ae 0xca62078402864f))) (q (q (w 0x6f412e807d1265 0xcb622b89f0837b 0x1bba198c3c907e9 0x1c40264333812e) (w 0x7ee18f81fb025a 0xc7c191822913fd 0xc821a0c2610673 0xb745fd434393fe)) (q (w 0xa0a1a3c341063a 0xb1c150434985ae 0x2fc44fc42c7838a 0x78c29143518c16) (w 0x9121aac5bb0386 0x26ba1adc853066a 0x18221aec25916d2 0x10446264367838a))))) (q (q (q (q (w 0x16e430982c686d3 0xdbe0e08598858f 0x216442982c710ad 0xdee4a5880e858f) (w 0x20ec407835b10ad 0xb1c42d859b003a 0x2de43f5401d90b2 0x256a163c859003a)) (q (w 0x2d1a1adc85703e6 0x16f4060437d84c6 0xad41ad85eb0bde 0x743f5885903e6) (w 0x16f40a2848c86b7 0x150411285e90202 0x66a080caff056a 0xe0615a89bf075a))) (q (q (w 0xd1e1a3816512d1 0x215c16381010701 0x743f5885903e6 0x3043bc410186b6) (w 0x404244847506f2 0x1fac15a81f306b6 0x2b2a00ec859003a 0x71430540c1815e)) (q (w 0x34400b880e8203 0xb744ff8bfb011e 0xb1e055825f16fa 0x23c160815f01a1) (w 0x203c00b88f30156 0x742e682d30342 0x57e0ac82c704be 0xb0c423859d009d)))) (q (q (q (w 0xa412580b10fa6 0x97c3dc815f049e 0x31a014c2c70fd6 0xb1c014885b0b36) (w 0x1f4c14f823a8053 0x31e00e85d50b5a 0x285411c896904e5 0x96c3bf415f8b86)) (q (w 0x100430742398052 0x71412e8a8705c2 0x216c11188470c36 0x93e42b859b0b3a) (w 0x1c8c44b825d018d 0x214c12782390b46 0x25c3dc801d0532 0x214c0e0837a818f))) (q (q (w 0x1e72063c0c70a4a 0x8f2063c0c716b6 0x100425b423984ba 0x9bc30785c30272) (w 0xb8454381c50536 0x216c30d825d049f 0xacc3e9879d0176 0x20ec42b801d053e)) (q (w 0xa43bf825b018e 0x6be30d81ae84df 0x372137c26f0311 0x225c441829908c6) (w 0x118c4f5885a81bb 0xb544e781af0532 0x1ee400e829f04b6 0x1dfc063883b10ae)))))) (q (q (q (q (q (w 0x93a0d7c26f0052 0x96c4f5885b0c36 0x20ec42b89cf08c6 0x9bc014877f018e) (w 0x740d787d3051e 0x27aa063c25d0f72 0x203c19a83d5129a 0x1ee400e8295012e)) (q (w 0x1fac000883b04b2 0x76014877f018e 0xde40d7c5c30b31 0x2c9c4ba83d5049f) (w 0x1fac000883b066a 0x704014877f018e 0x7442d880f10ae 0x7044a5401d90a6))) (q (q (w 0x19449181108053 0x7413a885280cb 0xac40c4401d90ae 0x9be1dc82a2818f) (w 0x8be11781550a1d 0x252a139c5450431 0x78c4c0429b8a66 0xb1e20c801c8547)) (q (w 0x720bac1750039 0x187c00e42d38c3a 0xdee23c801c86b7 0x721c1c41b0039) (w 0x120400e43858c4a 0x5ce0b9801c8713 0x720b7c16f0039 0x186400e438d88f6)))) (q (q (q (w 0xed623e801c8763 0x721dec47f0039 0xeec00e43c788ee 0xf36256801c8777) (w 0x721efc4a90039 0x12c400e43e58956 0xffe257801c87d7 0x72200c4c90039)) (q (w 0xf0400e43bf877e 0xf161e2801c8783 0x72201c4d10039 0x107c00e4407899e) (w 0x104e209801c8817 0x7220ac4150039 0x103400e441989a6 0x5ee0bd801c881b))) (q (q (w 0x7220dc46b0039 0x11bc00e441f88da 0x109e253801c884b 0x720b4c1690039) (w 0x58c00e416782ce 0x5f60be801c82c7 0x720bcc1790039 0x135400e442d89be)) (q (w 0x10c626c801c885f 0x7221cc4db0039 0x137400e443d89ae 0x111625e848e803b) (w 0xeba224c4bd096d 0x12f40c143af897a 0xeae25e83aa8307 0x18aa227c4bd0c59))))) (q (q (q (q (w 0x12f42454451897a 0x117e25e848c88ab 0x10820c0c4bd0301 0x12f43144421897a) (w 0x29602480a488c3 0x2612017c3b9005d 0xa540e5412f825e 0xd1e13083468397)) (q (w 0x502005c3730015 0x474053414188e6 0x102c0bd842c814f 0x25a40f3857c8773) (w 0x107c1bc4465809a 0x20b41d689a288d3 0xd8c02180410072 0x8ba235c36d06d6))) (q (q (w 0x1ddc40f82590b3a 0x8be20e840f058e 0x11b61d383a500cd 0x11b43bb82d10069) (w 0x10401c82570002 0xdb41b583630086 0x206a237c46b0fc6 0x28a223bc46f012e)) (q (w 0x20bc1ea83f305b6 0x1f8c237881b045e 0xc72117c47708d6 0x5f44b4846b93fe) (w 0x2022237ca8d02d2 0xed42f7422f845e 0x11a61da846888ef 0x28ba194c1e90651)))) (q (q (q (w 0x11ee4048479858e 0x19ba23ec41b06f1 0x25a4392447f8836 0x34c21681390836) (w 0xefc04e826302f6 0x122e0bd80d28903 0x10401c847b1345 0xdb41b583630086)) (q (w 0x123619a880888f7 0xf5437780ad049d 0x2b60e0826d012e 0x207c04f83311169) (w 0x111c22e8b1f0f2a 0xe941d185a7035a 0x8bc41883a70752 0x2b441a41ad88f6))) (q (q (w 0x20942468809035a 0x576207815c815b 0x2b42ce80351012 0xd8c02180410072) (w 0x92056c36d06d6 0xf041af41ad8ba2 0x105c1ff804d17ca 0x95c0c787e2849f)) (q (w 0x20d437187210b46 0x21dc3738747004a 0xe941d380ad1036 0x8bc168881f0b3a) (w 0x2b4236881a804b 0x1f8c14e882c831f 0xd4056881b0002 0x943bb825b031e))))))) (q (q (q (q (q (q (w 0x10c020836306d6 0x6b201ac36d0072 0x96c01a88350b36 0x20240128777045e) (w 0x7a42098358804b 0xf040be801c806b 0x1db400087aa8073 0x110422185988083)) (q (w 0x2b621d8b928087 0xc7c19182df0439 0x6b61f2843c831f 0x2972117c3470681) (w 0x263a14ec5bd0b76 0x16ec5e384cb0906 0x13ca198c5bd0b2a 0xd062c984cb0a8a))) (q (q (w 0xc6418b8b050475 0x26dc1cb85ef007e 0x164c2e684f106f2 0xcc42de85bb0b7e) (w 0x11da01fc2b5053a 0xeec216431983e6 0xd661ff8438868f 0x1121b1c0250d91)) (q (w 0x943294045804a 0xdb6012863e86d7 0x18c21d1c0250d99 0x941b843a5804a) (w 0xe9e01288de86e3 0x1cc21d4c02514cd 0x942aa43e5804a 0x47e012811e8877)))) (q (q (q (w 0x25e20a3c025028d 0x943654441804a 0x11de012899e88db 0x29a0cac0250329) (w 0x940cb40a7804a 0x96012808a832f 0x438d8b6f0205 0xcc42df880b0012)) (q (w 0x6644de829d0432 0x324004408b8682 0xa1c004880a8193 0xde410c83310116) (w 0xa742dd85bd137a 0xde410c87e08117 0xfc14e85bb0b7a 0x27ac422403f8116))) (q (q (w 0x1ed414a838f05d6 0xa9c12a8447073e 0x22fa045c0f70b8e 0xe240aa87b111aa) (w 0x20e4422808b1086 0x111c10a844d05d6 0xa9c1c782c30126 0x22e3bd80f70b8e)) (q (w 0x434034857b1081 0x29b416b83130622 0x1ed411d808b0fce 0xe3c10182f9136a) (w 0x24c07482850a3e 0x2dbc07b82a70b8e 0x1afc1b14069854e 0x4361e883288117))))) (q (q (q (q (w 0xde20ddc1e30375 0x17a2101c59907b6 0x1fd44dd82b501ca 0x21b400086170002) (w 0xf4c20d887081cb 0x5f40b48464853b 0x25fc43642f9870a 0x2b4588431184b6)) (q (w 0x7a41358b27106e 0x168c2ce88511032 0xc4412d897f0382 0x10b4501833c8623) (w 0x104c0f482f9006a 0x5d45464035877e 0xc4443143138566 0xeba188c25b12fe))) (q (q (w 0x180414483d70276 0xeba144c0b1082e 0xa2440c4329887e 0x1674428825f1356) (w 0x1d2144c3110f12 0x9d40bb80338066 0x86c4158b270452 0x1fd40e0886d1032)) (q (w 0x1d62d1825710c6 0xa2618887890512 0xcc604e826301a5 0x26aa19ec0170435) (w 0x35c1a0c01713fe 0xd8e058826102f6 0x21441c7c41516c5 0x11c060439f8b3a)))) (q (q (q (w 0x25a40578b368183 0x113604e8c54887f 0x7a420481a1049d 0x1d20fac0b103ea) (w 0xc443c48289073e 0x7d620581f480eb 0xa5c146856b0fa1 0x1b4c462424f852a)) (q (w 0x95c41e82750f6a 0xa2639f86b70fce 0xe7e2e385c901ed 0xb344c9836d0049) (w 0x46c35b88970596 0x962d3872d0e46 0x9ac07b83d704ed 0x1ed401289291072))) (q (q (w 0x95c3ad87f904ea 0x7044058b270fce 0x9d43da43d7907a 0x1022232c2950813) (w 0xf5c0818311004a 0x1d6c3fc85f108ca 0xf5e41e87e704ae 0x29dc078806908bd)) (q (w 0x154c13840698552 0x231c52b85f51072 0xb2434d85b30d5e 0xbdc3da80690f9e) (w 0x166c1eb88430a72 0x210459387e704ae 0x1a641e81c11016 0x1a8c151841f01ed)))))) (q (q (q (q (q (w 0x27aa1ebc03f06b6 0xf5c421846504ae 0x202c5938069077e 0x21043f3883d0382) (w 0xe2c1e7846688f7 0x5444af86b9001e 0x225c16582cd028e 0x1c8c08d890d0dc6)) (q (w 0x17c418888890e42 0x352007c2570b36 0x102c4ba8325069e 0x83423d800f0ef6) (w 0x78c29688390af2 0x11943ad87f904d6 0x1a41df83d71086 0x20f40e0880b164e))) (q (q (w 0x8aa007c8410fce 0x10f40e781eb02f2 0x142424a83710d8e 0x1abc46385f50bee) (w 0x1ed20a3c20d0606 0x89c35b88c51142 0x95c3fc859b028e 0x3c07b84290b4e)) (q (w 0x111c4af838b0816 0x1f9c23282891436 0x1a41df83d71086 0x21040e0880b164e) (w 0x172401d4147907a 0x51c16487cf02a3 0x2c9c00780f70fce 0x20f40e0880b1082)))) (q (q (q (w 0xdb423b8408828f 0xb2c1668ac912be 0x1c8c08d86b7112e 0x51c08183110e5a) (w 0x119400780f70852 0x1a41df83d71086 0x210440581c1164e 0x1d6c3fc85f1107a)) (q (w 0x192007c7e704ae 0xdc2032c5c901da 0x69a034c38b0a12 0x14ec07b414780ca) (w 0xf3430641a78a5a 0xf14201834283d7 0xa2614f89b6844f 0x1a8a1b6c25916a5))) (q (q (w 0xb0c5a943cf807e 0x170c1b3810107be 0x5a40be804c87af 0x10260f48a068807) (w 0xc7416e802b13fd 0x9d441e402b86ea 0xaec46c44679082 0x11ee0cc821088ef)) (q (w 0xd442e185c101ed 0x21ea137c1c504de 0xffc00e4351851e 0xad4117448d82d2) (w 0x1e6400a87ce891f 0x5612e8299051e 0x14b407b859d07ad 0x7041378b271766))))) (q (q (q (q (w 0x21121ebc80b107a 0x11941eb8497801e 0x2bd21ebc83d05ea 0x2a8c3cc84658126) (w 0x21141888723112e 0xb641cf82808933 0xc4f18969053e 0xefc17c85750afe)) (q (w 0x111c24c880b0432 0x119c2ea8a1b0a4a 0xf5c3f380b9107a 0x1c8c44b88450b4e) (w 0x119c3da80150622 0x9b200ac3d70fce 0xb660e282230a26 0xb64296815f01ed))) (q (q (w 0x57e41e81c1164e 0x2fc4110825d1469 0xd145fb81a70426 0x5411181c502be) (w 0x5641e83d70fce 0x9b42ba8391116d 0x71441e81c104de 0xbf416c849682bf)) (q (w 0x210c29c83ad007e 0x5641e825b002a 0x8441cc853b0065 0x2f9440540338382) (w 0xcc11a80ab01a2 0x124023822902ee 0x20f410d822f1056 0x119c00a877b04c6)))) (q (q (q (w 0xce1ef8366802b 0x564228015001d 0x69c0d7c3db035d 0x5441e81c102be) (w 0x57e16b8280802b 0x2a34575812f12d1 0x15d2097c25d053e 0x21020d3c4f10722)) (q (w 0x5cc0264213802a 0x1ed45ba87ce82e7 0xa5c14a828d0f32 0xa061df82a284df) (w 0x21e2151c37b0bcd 0xb660d280b1014a 0x1e9a0d8c3850361 0x1cd41a8439f871a))) (q (q (w 0x89e1c2822687af 0x19bc1fa82c70675 0x2fec06c433b812e 0xd24077804c88cf) (w 0xe140bd832081df 0x17e02f84c08693 0x21aa24bc5390bd9 0x253c3dd4499857a)) (q (w 0x130a24fc85f0fda 0x85c3e2405f80be 0x85c14f8124842f 0x17602e878e824b) (w 0x2f5a04ac0950ed5 0x10b210bc33f1352 0x128e16384a1877e 0xc8c088813312d1))))))))) (q (q (q (q (q (q (q (q (w 0x12961318099063e 0x720ebc1d7028d 0x298a1e0c1790782 0x1b62253c3b5083e) (w 0x41ee89bb007e 0x12ae223843c8953 0x59e0bc81670099 0x4c2256c1230621)) (q (w 0x10cc22444af88c6 0x12ce46e88608963 0x1e6c3d388dd0f49 0x12de0048838896b) (w 0x27f206bc17901ad 0x11c43c43a38746 0x1f0c5c287a68973 0x1adc3ee804f0dda))) (q (q (w 0x21442ce85a30e5a 0x82c10944bd84ae 0x1b6414384f10012 0x165c0e688f3097a) (w 0xb0c17481330102 0x105c205841d049a 0x34c00d835706a6 0x2e404784b901a2)) (q (w 0x97c48d80af008e 0x82e12f8c4a8267 0x97c47342e98156 0x1345f280d686a7) (w 0x6d206bc247040e 0xc0c00882c30492 0x4f435b868f01a2 0x1674494890d0e5a)))) (q (q (q (w 0x9f4179424784ae 0x81c04081c10b32 0x2144548899707b2 0x25540558287048e) (w 0x6643e1808f042a 0x97c17a83530326 0xba2103c8630266 0x10841da4247813a)) (q (w 0x244c002837904e6 0x9cc21042499646 0x924102862306f2 0x36c1ea83db1646) (w 0x934105859913ca 0xaec12f80ab0382 0xc8206dc5b912aa 0x1122102c3850806))) (q (q (w 0xb84482860f0b86 0x9f61c1848a8493 0x1eea1abc43f0691 0x105e04e841d1216) (w 0x179400244498f5e 0xf2c24d81b8800b 0x122e09c83ae8373 0x1f042d18a37169d)) (q (w 0x12e62cd8487071a 0x24dc535837f0875 0x1cac46386b70e06 0x5542d187210e5a) (w 0x126c3b6825d0f56 0x12e449682c7083a 0x233412980f50f5a 0xebc1c6437f8b36))))) (q (q (q (q (w 0x7bc456892d0272 0x1edc20783d103d2 0x50401387c306fe 0x1ebc07a8a0b013e) (w 0x4860e1812086ff 0x7a40f7848b1159 0x7be20783f108e6 0x120c23882db0f65)) (q (w 0xec408043af8cde 0x24a416887b68877 0x2dc4020448b84ae 0x12f635380408973) (w 0x6a439c88c10915 0x1f041608a990816 0xbbc5f282eb0f52 0x243e1891b097a))) (q (q (w 0x1eac1ee84b9050e 0x35a245c04104be 0x36c0cd40d78816 0x1f0c245808f11ce) (w 0x1ebc25c82870012 0x1eac1ee804104be 0x8f4485819a8083 0x122e12f809d083a)) (q (w 0x96402a84790f75 0x1ed4245876d0973 0x12f63e087ab0082 0x9c3d484ad0f85) (w 0x1eb425e878b1416 0x1ed4245876d04b2 0x12f63d587c10082 0x9643d681230f51)))) (q (q (q (w 0x1f0418887c30f56 0x1edc03481be8983 0x22a4163840f0896 0x1eb44af8a1b088e) (w 0xb1c45440698b4e 0xf440f744c7871a 0xbc0cd41ef813e 0x1c643df85070f66)) (q (w 0x22fc2a984c50896 0x7bc3db81bf0936 0x1a417d84c708c2 0xdfc0a082cb059a) (w 0x231c44b87030982 0x169c39087230e56 0x27c45387c30622 0x1db43d68751004e))) (q (q (w 0x1f0402087b50916 0x1e2a013c4bd0f56 0x122c3b680270972 0x1eac3e080410f6a) (w 0x1ecc273829a804f 0xcd44c683f50906 0xf5404b823d0336 0xefc21740698f6a)) (q (w 0x126c1bd82c706b6 0x9e44534141892a 0xf541d741ef8f16 0xb0c0c287c2847b) (w 0x178c3d4835d0e82 0xfb43d9823f0552 0x7bc12c848308e2 0x9e615488b8830b)))))) (q (q (q (q (q (w 0xb1c0c28bd70481 0x184c11e840f0f6e 0x840844185812e 0x1efc0c283d307d2) (w 0x9e43d487410f86 0x8f4163840f0f6e 0x1a43b6825903de 0x1043da848b004e)) (q (w 0xb1c59d41098f56 0xfc0cd418586f6 0x1ecc08287ba83df 0x8601085ed0906) (w 0x8423884970335 0x42411887bf03de 0x1043da802700d2 0xf4420783ae8043))) (q (q (w 0x9c010859d0f6e 0x863d780410f6a 0x128a013c5c50875 0x1061c28175071a) (w 0x84170897f0f85 0x10e41e287be80d3 0x1f042eb89d9088e 0xa1c15a830d061e)) (q (w 0x17dc24a8723112e 0x166c2d98721118e 0x1a446881058586 0x1ed45ad878b04ba) (w 0x1f0c16a87a913fe 0x1db2034c02105c2 0x9743da89cb04b6 0x11243b641098042)))) (q (q (q (w 0xb543d481050622 0x1e2c4ff82e10f86 0x1a408487b516b6 0x2b744b440698042) (w 0x8412e87bf020b 0x684102410980d2 0x424034802104ba 0x2ca415f818083df)) (q (w 0x27ac3e18a4d0c36 0x1e2c12e81ef08ba 0x42401087b516b6 0x82084c25b0172) (w 0x1efa0c0c7b51312 0xad43e082870212 0x9f2084c0210302 0x105c3b641818156))) (q (q (w 0x2243d787b50212 0x2ea034c02100d2 0x4e4307410984b6 0x2b7a0f7c1c512d2) (w 0x7bc3078205092a 0x1f0c3df861b038a 0x92c0d0825b13d6 0x1a455a8463050e)) (q (w 0x1f0414f87a90b5a 0x7be126802101ce 0x1a451680830471 0xf2c01080e70f82) (w 0x7bc3b689ab0f6e 0xa7c23187a90b5a 0x1f040348287156a 0x25a20f7c02101ce))))) (q (q (q (q (w 0x4b4026416982d2 0x7ee0fd831c825b 0x7be0f78b05046d 0x24c3b681090f15) (w 0x1a43e08237011e 0xb843e182d50f52 0x84073802103de 0x15f41e187ae8213)) (q (w 0x231c2fa85530f7e 0x39c3e08ae30e66 0x424185830f156a 0x1f0c3d4859b0b66) (w 0xb0c17082d513fe 0x426034802103de 0x42411a833d01b1 0x84205817b0042))) (q (q (w 0xf0458e842c83df 0xb8416f89ff00e6 0x102c1b1831f0646 0xe143df407382f6) (w 0x840f78073046f 0x67e02c819e80e7 0xe1418f81690639 0x7be0c4802082d3)) (q (w 0x2ad415a8ae30f81 0x1a401082d50f52 0xad402c87c08473 0x220c0348021156a) (w 0xb542018002847b 0x1a41ee802105ba 0xfc0f9896a8483 0x1e2c02c819b0f82)))) (q (q (q (w 0x4243b6802102ea 0x1edc0418a0f088e 0x67c3e0410980d2 0x904084831f03e6) (w 0x7bc0418a0f088e 0x1a40108883047a 0x1a63db80730eda 0x1edc2ce825b0b45)) (q (w 0x1db403487230213 0x67e520806980e6 0x166c161825b0251 0x1f0c16a87a90b66) (w 0xe424a802105c2 0x1a420980730eda 0x8dc010819f13fe 0x2f940d240698042))) (q (q (w 0x231c53a85f680e7 0x7a412d85a30e42 0x1ea42d9859b0586 0x8417087c305aa) (w 0xb7403981298eda 0x67e010831705be 0x230408488f30ed9 0x67c3db8a570e8e)) (q (w 0xb543d482c3061e 0x1a401082e10f86 0x1db411787be833f 0x225c46082390212) (w 0x1edc52b87450e8e 0x1f0c16a87a90586 0x1ca084c02105c2 0x67c084812917f6))))))) (q (q (q (q (q (q (w 0x8416e82df00d2 0x42601f836e80d3 0x8ea094c0691481 0x1dc2d18723047a) (w 0x96c09487b70b3a 0x61a094c069049a 0x84094876d00d2 0x86010825d0f5e)) (q (w 0x1a61df840b0039 0x4a60b783850949 0xcba0cfc4631489 0x11744f4408b8116) (w 0x4d609a8328834b 0xa720f7c0010db1 0x10341f841f3858e 0x112c4f4423787a2))) (q (q (w 0xf1c1f742398b56 0x27400b8466847b 0xe4493424184c6 0xe620983cd03d6) (w 0x6fa0f5c5bb1629 0x7c1b741bf946e 0x2fbc1d5401f807e 0x58e0b1817284f3)) (q (w 0xa8a0b9c40d1159 0x8040ec427d8996 0x2b2a14ec9e30392 0x59602381650272) (w 0x2a1a15fc2250041 0x115c2e942dd8272 0xbf601f82fc861b 0x2a1c16c801713fd)))) (q (q (q (w 0xc5e0588261166e 0x1312194c1670039 0x23c2197c49d023a 0x441c4363807e) (w 0x2284010437f8efa 0xebe00087808757 0xee21e0c47b0041 0x8a42bc43b9877e)) (q (w 0x20440f4884887d3 0xf3c61682fc87db 0x10cc00e42fd848a 0xefc20582f90772) (w 0x105e0f7883c87df 0xb1c1bc8a290479 0x1e7c1598128847b 0xca2094c44708c6))) (q (q (w 0x1c0454329877e 0x27bc09885a9070e 0x225c01889e90bb6 0x22e1bd85ec800f) (w 0x26d2098c53d0041 0x17d4164805b012e 0x40c2cd8721118e 0xa43ba405b839e)) (q (w 0xaec01043878206 0x1e1429c8386885f 0x251c01043878f12 0x11261ad86a28877) (w 0x1e12225c1c11179 0x40c1bd87810892 0x17bc1ad87848893 0x119e081837b0576))))) (q (q (q (q (w 0xb24233804f0041 0x11242df876f0b36 0x11242ca86f10666 0xb1c43844498206) (w 0x166c4f484470eea 0xa5408187810b4e 0xf54224878704ae 0x16c3c044678206)) (q (w 0x4fc0a683a70a12 0x119c010874d0ee6 0x1c8c44b895f0716 0x166c4f4845312fe) (w 0x16e22487870b4e 0x8408189410f01 0xc14164876f08ce 0x25fc39686b700b6))) (q (q (w 0x46e165811a80b7 0x47e2cd811f0bed 0x1dbc04a82ab028d 0x1dac08f813f8592) (w 0x27a4223811b00b6 0x40c2cd874d0ee6 0x231c23380210b4e 0x25fc39686b70e42)) (q (w 0x51a02dc4490f0e 0x1dbc04a876b071a 0x40c143828d052e 0x119c01084490f0e) (w 0x47c07d805a823f 0x944bf405b85ea 0x11042848b0a804b 0xc0c1848157097e)))) (q (q (q (w 0x17da08fc45b0b36 0x51e2cd82ff097e 0x47c0a3813f0609 0x1dac22380250042) (w 0x69411c89e912be 0x40c2cd874d0ee6 0x1c8446385a700b6 0x1c8c44b872d0d6e)) (q (w 0x1daa08fc25712fe 0x843b7809503ae 0xa1c14a828d052e 0x1e0204ac103023e) (w 0x2543c385f1070e 0x184c59e8c3c812b 0x88c3c041038eaa 0x1dd208fc59b0f12))) (q (q (w 0x16743be811f03d2 0x664010411f8f0a 0x51e1678020827f 0x244a0a6c53b034d) (w 0x16e41b3415786b6 0x14bc1bc83df06b6 0x4620abc1570a7e 0x55c23485590802)) (q (w 0x14bc43e411986b6 0xd6c1da84690de2 0x4643c4805b0ee2 0x25ac15a836482af) (w 0x69e1df82f88333 0x16c3b881570331 0x1e141ad81190f12 0x16e415e810280b7)))))) (q (q (q (q (q (w 0x854149890c8207 0x11da02dc05b029e 0x1dac02d80210a82 0x2543c486130206) (w 0x16e12b811f0f0a 0x150401586f10bd1 0x9740978381044a 0x1dc415a87710c42)) (q (w 0x1dc2015c78500b6 0x5144a7405b812a 0x152c15b8621044a 0x1fcc49f894a8207) (w 0x152453141458fc2 0xefc2bf41578a6a 0x98c0d880208333 0xa6450d41b182f6))) (q (q (w 0x820ebc7f50f1e 0x16b40d2422586c6 0x17bc2dd84a68557 0x105421842b78bd2) (w 0x7a40ef80388597 0xe616983cd0826 0x24c3d18299095d 0x43f8825d0476)) (q (w 0x43f882b303bf 0xb3c25787a2859f 0xb3c14381de859f 0x86411641df8e46) (w 0x125442f85250c1a 0x16741e583fb1202 0x52c1698039109a 0x2fc40a84650f46)))) (q (q (q (w 0xa3c16786e50cd2 0x2840de87d90b5a 0x77c18882e1150e 0x43f8825d04b6) (w 0x21457a87a28073 0x43f880390106 0x84477885e8073 0x43f8825d0072)) (q (w 0x1ec08440399082 0x39c361818b0336 0x21ac42080010fe2 0x11d403240398072) (w 0x129c299885e8213 0x1fc425482b70bd6 0x2c8a0c5c623104e 0x12a442f81c10076))) (q (q (w 0x129a0dec8270fe2 0xaec0de8913000a 0xf02002c6230316 0x17b41c487a30526) (w 0x62e14388410952 0x3243d180990211 0x2e442a38b230526 0x7bc00482870316)) (q (w 0x209c3f8800510da 0x173401c87851082 0x1674168884c800b 0x53c48680c9902a) (w 0x2dc43c2410984ae 0x854084418b8072 0xaec3d187f10042 0x62c1438499056a))))) (q (q (q (q (w 0xe43c285cd000a 0x24a400387228213 0xa54168884d0b3a 0x205412b84571006) (w 0x29e40d781568317 0x217c0e0818b0042 0x2644ab869482af 0x55c436418b8106)) (q (w 0x55e43587851196 0x237442682d11029 0xa1c0558a8710da 0x55c3f88263136e) (w 0x20520abc86b0f0a 0x23c05580d30816 0x168a0d7c17b04be 0x1fc2064c2570192))) (q (q (w 0x1f62064c0c9035e 0xacc14f87a315c6 0x21ac3c28897136e 0x1e140ab80c90e46) (w 0x62c4ea87d8835f 0x2e143d1846315c6 0x62e39188971106 0x3e40f8819503a1)) (q (w 0x95c46283e5095e 0xc45008c390046 0x3207cc897052a 0x6540da81d1031a) (w 0x56c01b805700a6 0x4741d2868101f2 0x30e450080310d22 0x85446281970046)))) (q (q (q (w 0x217c0c58021052a 0x225c0d787f104ae 0x1c8c35b868d0d1e 0x200c3b280c90e5a) (w 0x4240ab886b0f0a 0x7ea006c8410072 0xb5458b8925053e 0xe61588020806f)) (q (w 0x82029c2b90041 0x7840104057854a 0x3e62a080208193 0x82084c5430041) (w 0x73c16041578a62 0xb6016802082b7 0x8aa0c5c1cf0391 0x73c0cd418d839e))) (q (q (w 0x65e0e78550832b 0x820cdc1cf0a9d 0xb9c01041af8d5a 0x6f610f8020836b) (w 0x820e4c1cf0e35 0x247c01041d1843a 0x786477802083bf 0x3c20f8c1cf07f9)) (q (w 0x275401040f1839e 0x5b60b68020843b 0x42a10fc2330041 0x73c093410b839e) (w 0x2ce0e780b2824f 0x82115c27f0041 0x9d4010422d85ee 0x71e0e380208467)))))))) (q (q (q (q (q (q (w 0x8213ac1cf0701 0x31c010418f831e 0x9fe3498020818f 0x820e7c1cf0539) (w 0x65447340218206 0x20f41d787ec8207 0x28e0518a0e853b 0x183a0efc1df0fd9)) (q (w 0x926170824905ba 0x202a065c0cb0859 0x210a152c7750002 0x218a158c7870002) (w 0xa6405342b78966 0x24dc261805f03ee 0x115c2d3849b11ba 0x29e113857e80bf))) (q (q (w 0x5f616b817d0345 0x25d441b853b0431 0x21a0d1c33503e6 0xefc1b040878776) (w 0x2064008832b0826 0x2abc06283e710a2 0x191412d808508c6 0xc4439188830e5a)) (q (w 0x1e9a008c0e510de 0x1fd41c280110626 0x30e2008c8450002 0x68c40c40c5852a) (w 0x4643180110347 0x21140fbc0291031 0x39643180e50a72 0x176c29281f710c5)))) (q (q (q (w 0x175c2c48a59108a 0x220c22e88970532 0x39443783110e46 0x11943d340118022) (w 0x3143fa801103ef 0x21bc188872d0d6e 0x46431823301ca 0x40a4839f1089)) (q (w 0x89e1c283128433 0x16442884130919 0x20641df82270f4e 0x1c8c441838512d2) (w 0x4410c87f50622 0x68c42280e510de 0x4c404280dc8573 0x89c0cc87a70a4a))) (q (q (w 0xc4439183851032 0x21bc00882190fea 0xae40d1884501ca 0x411387f481bb) (w 0x1c8c03a41998f4e 0x4f457980591106 0x374072886f0022 0x66400087f5070a)) (q (w 0x3740d1884481bb 0x7dc3fa40dd90c6 0x4406e81550296 0x16f45e9843a8023) (w 0x3e421785e90b76 0x77c010837881bb 0x12a42dd85bd0b26 0x17a411280dd107a))))) (q (q (q (q (w 0x39a010c0f9085e 0x39601080dd832a 0x142073c1590f4d 0x2dc43b5405184be) (w 0x10cc1c940f98002 0xd9c3aa85e9169a 0x23940c441598c26 0x3940ccc1c1007e)) (q (w 0x3e43c787a30c42 0x1e7c04780da81cb 0xa1c1ee80090f4e 0x39433a80010ed6) (w 0x16fc154815881b7 0x7bc073876a81cb 0x39e06d83dd0002 0x36c07380790f1d))) (q (q (w 0x4527876a80f3 0xaa403c81990f1e 0x115c1d1407981b6 0xf2c2ce83f9000e) (w 0x1e443c982710f36 0x1e9401887210dc6 0x25cc391889700f2 0x88c19f87a7038a)) (q (w 0x8c004811d0f4e 0xa5450088c5018a 0x1adc1ee81c10466 0x25cc39188970e5a) (w 0x1e3c3cf80790f4a 0x170c3cb40078f46 0x15da011c101055a 0xd440d48525070a)))) (q (q (q (w 0x27fc3c68229051e 0x166c2fa855305aa 0xb0c17087a70b4e 0x1c8446380790f4a) (w 0x8cc4b98723112e 0x8a410d80028063 0x286c2018205088e 0xf74132828f0352)) (q (w 0x36c09289b881b7 0x22412e824d0342 0x8cc17a80790f4a 0xc44b98723112e) (w 0x186c0a6802281b7 0xc406d87a7038a 0x1e8c003879f0382 0xc6c14384b4800f))) (q (q (w 0x293403c8a910692 0x8e10d822902ee 0x1e425a80730f25 0x224c06b87928063) (w 0x12402382870062 0x8a40bb8a4d0046 0x1e3c3b589b70436 0x1c129825704b6)) (q (w 0xb0c10240078f46 0x169c2a981e70bea 0x5443cb40238b36 0x7040148b270a5a) (w 0x1e643d1879f0f26 0xa43c94031800e 0x8ec0ad879f1176 0xc40038799012e)))))) (q (q (q (q (q (w 0x95c4c189728063 0x8cc3cf4073842a 0xc601887a300f3 0x257c29282110f3d) (w 0x56c0e580270f4e 0x225c39686b70f4a 0x8c412989730e46 0x1cc12f876b0586)) (q (w 0xc43c787a3050e 0x1e3416487a6804f 0xb0c01382a904ce 0x1e8c3c7828700e6) (w 0xb2413387a6804f 0x1e340e480730586 0x97c0aa876a80e7 0x30e40e985250116))) (q (q (w 0x1a3435b80070f32 0x85412989730e5a 0xc92045c0730b7e 0x94422381f1042e) (w 0x1e6c03e8141117e 0x1e4c0c28135021a 0x1c0c39086e305f6 0x25c12989730e56)) (q (w 0x1e9c2cd80070f32 0x1f60398af701ca 0x1e640aa81850f25 0x1a9c3b540d7800e) (w 0x22c03e830701ae 0x1cb435b858d036e 0x64c10a825312e6 0x1e6404b8073047e)))) (q (q (q (w 0x97c3b54073800e 0x1cc161830701ae 0x94c4b9872d0d6e 0x11e43cf4073842a) (w 0x97c3b581550f26 0x9c03987a5018a 0x94c4b9872d0d6e 0x1e643c787a30062)) (q (w 0x155c2f94027800e 0x1104022842b0e2e 0x166c08d8a1b059a 0x225c39088c70b4e) (w 0x9c03c40318e46 0x111c4c740278f46 0x170c2e085d7178e 0x1c3cc85950b4a))) (q (q (w 0x1c04b8798808b 0x126024824080e7 0x1e4c03cc01700a1 0x1dac055821b055e) (w 0x162a03ec02704b6 0x22e19a809d07aa 0x16b41ea894d13d1 0xbd40398189024a)) (q (w 0x1c3cc807d004e 0x1e4c0038799066a 0xa1c0398188818b 0x112062c027018a) (w 0xf442cc807312f6 0x16743d381c10f36 0x1c8c44b80270b36 0x1c3cc807d12e6))))) (q (q (q (q (w 0x5f40b44007818a 0x1cc3614045870a 0x1e7c00387a5004e 0x1ce1488908804f) (w 0x9c57182890fb9 0x44436407d9056 0x225c03e80118f12 0x1f643780750e46)) (q (w 0x82062caf5004d 0x69c250402184fe 0x209c00840d7858e 0x36c10387f481b7) (w 0x5b442240db8022 0x15400081cb004e 0x218c12b82070f12 0x21bc03a872d0d6e))) (q (q (w 0x1b14003405581b6 0x225c43182b3053e 0x36c43780750e46 0x1fd2003c0550fea) (w 0x440038055136e 0x211404e8180800f 0x1c06d826300fa 0x81c00840078022)) (q (w 0x9a003c0070fea 0x2c7400e4011871a 0xe440654055885a 0xa8c13e870b019a) (w 0x5bc013407586f6 0x32e1a082d880fb 0x1a066c2750041 0xcc00340db83fe)))) (q (q (q (w 0x39606a80fa8067 0x39e36f8b8707c1 0xd2207cc933000d 0x2a74068410192d2) (w 0x644065410d81a6 0x46e1148ae48197 0x9208ec0490435 0x27c0134025852a)) (q (w 0x4d615287e0824b 0x19b415a831906f1 0x5661a3837882a3 0x21f20b6c35b0501) (w 0xd6c0a8852f0b76 0x5f620b87ec82a3 0x22da0c0c25f0205 0xed41bd846902da))) (q (q (w 0xd6c1e785390382 0x464003815102fa 0x9f41dd857e82db 0x6161ad8c6302da) (w 0x12c023818d0875 0x10b421c840d0976 0x5b41bd827d0776 0x4640a88c6306b6)) (w 0x12c0bf4193830a 0x1c401082bd031a 0x9340d0812c8097 0x12d8496))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,990908478737612952),(2,139104328777824),(3,2080894),(4,954832945695694908),(5,8892384611750058303693),(6,1966292),(7,116561118486612),(8,121510329843740),(10,140753663328340),(14,9445732883617782431840),(15,1139539363954860236),(16,140754468872236),(17,7748477227934312649185993428017248),(18,314474552489315170599032954886),(19,1277980),(20,129757741752521),(21,16979787800),(22,112710479093804),(23,9445818464106740031689),(24,4203863354136755856663055525643647721568075782),(25,9445858998151982071904),(26,633898146307430170249290850400),(27,140750441898168),(28,12953559084),(29,16779067611),(30,462830546211567691666303925076315800281108),(31,16980599013),(32,8892290020762505683040),(33,15168397467),(34,8892199941622730260576),(36,7969952817077028069521),(37,633901773564400764615839195288),(38,11678236816),(39,531460494318854189),(40,10738671752),(41,12684861484),(42,633902074873617554223677030496),(43,12685107244),(44,12544348967910376710169),(45,105563317854232),(46,1135012665723715612),(47,520009945263184048810918395418180009000966),(48,563003284097572889),(49,37783433399989234888572984),(50,8117553784117240504468),(51,423386199433461816),(52,77380144785889424118587488),(53,140204712616090),(57,1711436584052023325),(58,633901773380041423464476909664),(60,110511657263249),(62,88520954478620),(67,9445818459157326856288),(68,12953567398),(69,125908377215129),(72,118211795435673),(74,83571407069208),(77,65289853441461269392728214),(81,38386973855493776128344084),(82,1144002826306986102),(83,633898146602587072181396963424),(84,6789122482486937550984),(86,15168430299),(89,1135037413527871533),(93,4686035991408851484701),(94,16980484314),(96,7969894260933808873625),(98,12953223196),(99,12953223212),(100,130304812818476),(101,7933005281335430029430),(102,140754468872385),(106,14496768136),(107,77380144776888824685404256),(109,1153054009718079614),(110,139103523315757),(111,905329088486096960),(112,475406757596500174179351633945),(114,118760141815865),(115,1042408384637393057312571826258),(119,9224241334949502107792),(120,120409141239853),(123,1053962173800874068),(124,102816686456958),(125,12886147129),(126,1445724207111176252),(127,1130529414847176891),(128,72844901930778954537574496),(129,125356674850861),(130,1085473625820561585),(131,15302574199),(132,132507057627180),(133,1135012671696379949),(134,64684873982274299883602068),(135,1144036915261628574),(137,1144052309028421790),(140,140204713058400),(141,1085473625417851054),(142,972894630990848153),(143,10201522200),(144,15772303547),(145,113945944534659763609755704),(146,14295408668),(147,14020552385460957577261),(148,596756014828403658285130686549),(149,9445818464104860745873),(150,104465953988752),(151,140753663172795),(152,132507057823788),(153,10671562817),(154,116561655890072),(155,7379557918178389729428),(159,15369281580),(160,76473450380646053376155735),(161,7140255034235639892578951104208921),(162,8449626716385634648128),(163,9445818464105128927276),(166,9445818464106740203725),(168,1139543211507196000),(169,10330613561229207322641),(171,132507057872940),(172,633898146528813620431483568224),(173,9298023808194401501229),(174,14430150857),(175,9224241334949502075024),(177,95668317429856),(178,67405584337781459711680665),(179,95668317397088),(180,8892199942722308997216),(182,1139543211507351648),(183,88521223381088),(185,999917329072046176),(186,106113677893728),(188,88520954880096),(189,106113677860960),(190,125358554218623),(192,15302074413),(193,864779649611399265),(194,1139543211507056736),(195,12953567385),(196,12953550996),(197,102266259726381),(198,864788446912315437),(199,9445602263833815285804),(200,140202162528409),(201,1139543211506925664),(202,15302172717),(203,9298226494919463764013),(204,139103590424764),(205,9298240007368015970349),(206,9298190421031528144920),(207,4686036004054980034589),(208,1433767),(210,37783433399989233210818589),(211,1085478024068210784),(213,16845856894),(214,66499000725600768852484192),(215,1126002721717092396),(216,1085473623336812588),(217,14094316844858378993726),(218,1126003273486426156),(220,124829929375556008401363029),(221,1153054011530453200),(222,132503030710316),(223,13909417055807270035543),(224,1876195),(225,1925347),(226,17114734831),(227,132506923261996),(230,15973761222),(231,124257297588269),(232,106114751643692),(234,15168225446),(235,940911203730686892447917146157),(236,15973761190),(237,15973531814),(238,900822188578840639),(240,125907034898476),(241,16175194347),(242,17114718383),(243,16175194287),(244,14430052551),(245,1153060608600219836),(248,128654337433645),(249,1031444725486919776),(250,1031442525657964640),(252,125908377215140),(253,77378373754336014710923415),(254,12819243169),(257,137454658797772),(258,72844901930778955745706080),(261,118757524684948),(263,4686035995257142181933),(264,15839568036),(265,17181605972),(269,12953264272),(270,125906631950380),(271,1058449279075696684),(273,140203907653830),(277,1085493418573504556),(278,16980418604),(279,1153054008711544985),(281,16175112236),(283,990910129816895584),(284,4612217496515838967864),(286,8634058128326919790688),(290,139104396026052),(291,14497259673),(292,77380661366788231064387681),(295,8449572624804480557117),(308,16175161510),(309,132506923491529),(310,15839568068),(311,8449563617605091598397),(312,130857052070089),(313,139103590523081),(315,118211594494105),(316,633898146676459625666590605409),(317,999917328870744214),(325,140203035214022),(333,9335110973118714912969),(334,125358554218648),(336,1148557009375502550),(341,37783285731440710327402525),(344,1135023664531472449),(347,76776087731416149401444412),(351,132504104607788),(354,1139536614101950550),(355,119311307448416),(357,77379443800615120482279520),(360,14430052505),(365,16980467922),(372,14496768148),(380,1085481872358908000),(382,9445872508951871660232),(384,16779092183),(390,14020088513050138386517),(392,25235013657),(393,1153054008711290976),(395,968384433756512374),(402,16175161542),(403,8449577176790338158744),(404,633898146086073738915277381728),(406,37783285781000648938455096),(407,12986944724889504309279),(408,7969952812676766965910),(409,130306423800013),(412,9445818439364976771232),(413,8412706206641659936864),(414,110513871855753),(417,9445602261634255159440),(418,14362935495),(420,72844901930778955745534048),(425,1343641),(426,1139543212715499690),(427,8892199942722040307808),(428,77379369991116979216572512),(429,141304224686176),(430,4353724369460053385241),(436,968391030222299284),(437,1805968741356404742),(438,4353868486297598263321),(439,16779092178),(440,4021867639112307589164),(444,15705260236),(445,139103053717600),(446,9482617362365917118649),(447,963886878691082305),(449,119311307055200),(450,141303418986592),(452,139103053258848),(455,14429659232),(458,1153054011731583152),(460,1031448573710500004),(461,125357748953229),(464,72846488485888830138253452),(468,14610393299268996825094),(469,132506520928300),(470,139104396026049),(472,141304358903904),(475,184723389906960),(476,77380144776882227078439008),(477,132505178579040),(478,121509793472608),(479,132505178546272),(482,132505178087520),(483,121510330736736),(486,140202699579488),(487,1153060609002873052),(491,4612217502561005404205),(497,1135009365041324077),(500,8892402629995650359441),(501,140202699120736),(502,15302451286),(503,77380144772378627451068512),(511,122609976205408),(515,121510061940832),(516,995415928669397193),(517,119310501748832),(518,119311441764448),(521,119311441666144),(522,119311441272928),(523,125358553686081),(524,141301808111712),(525,121510733455456),(527,139103053766752),(528,977398781112287329),(530,121510732996704),(531,122610245099616),(534,9445723876418527690848),(540,9445732885816805687392),(542,8191345279406278180960),(543,1085473625820504217),(546,1135028616360591457),(549,16779092181),(550,972894629849727129),(551,1157563658807017569),(552,1157564758318645345),(554,9298154428528259072097),(559,8154442781860312612961),(560,1157564759123951713),(562,1581213),(565,9445602263833815416976),(566,63140905975317195086882768413532725276),(567,9445818439364976771168),(572,125908377215072),(574,1053963823135424608),(575,986407079945846880),(576,5192893613039347578155651225034848),(583,1153060609002578073),(584,9298154428528259072029),(585,120960574849172),(587,9335178533710396620988),(591,1139536064814776364),(593,77380144776888824685133920),(597,8191327260606500438109),(598,628911927963729235865934168089),(599,15385147554160458309652),(600,1004424227301081185),(603,7896161296493450895420),(605,1144036915530088606),(635,6896586310089920551600576849747988),(709,7859258841836089974932),(719,12618144956902162473030),(767,1053962173263904832),(779,141304223744064),(801,1697910392007295008),(802,3547417),(812,3252501),(817,990912329042010260),(823,120960776315090),(834,8412688192243150422164),(837,3514711),(845,11806488200064876871725),(850,1085497817693896828),(851,1556633),(859,3547457),(865,16980123796),(875,3285329),(878,13909408032113662918716),(879,3449173),(881,3383639),(886,96717644530288698228932637),(887,1067470223769706644),(897,3514721),(905,1531345382561980498),(914,9445818454760153022640),(923,118210453528729),(928,38386973832963681618952221),(1089,3416405),(1092,3210026235789811359769),(1096,12349391001),(1097,1360025),(1099,3416445),(1101,12349284413),(1108,120960776315028),(1115,8707894651364618895560),(1118,16779067605),(1119,12987079838376689066016),(1120,3449209),(1122,11806479192865823457325),(1123,3383679),(1125,1135039056016220225),(1129,37783433305411993916112928),(1134,4686035998007800537148),(1141,117108324352148),(1145,12617973913),(1146,14295449750),(1147,12987070831177568067609),(1149,115459056935062),(1151,990910129817329812),(1158,4353724368360340586528),(1162,124259512500411),(1165,140200081875097),(1170,106115422945430),(1172,25233645624),(1176,118761551708253),(1179,14093884496543493054526),(1189,1062975421309165769),(1194,12617719956),(1199,1711437685778645052),(1202,139104127631578),(1204,132504104607902),(1205,1153060609606779073),(1210,132506923606212),(1215,25233973304),(1219,16980484140),(1229,129207985914043),(1243,12953551001),(1245,16980598910),(1253,117110606332057),(1256,1711436585125814331),(1260,1711436584387567645),(1262,414379000178704440),(1266,16779067607),(1268,4612235522459287650360),(1269,572025878327296056),(1279,12953575568),(1284,14094388902452215595070),(1286,7969822190145161576469),(1287,1531274456680013844),(1291,124809335472341),(1293,1711437685778513980),(1300,1053962173867958469),(1302,37783433282889047305846804),(1305,15347943288499343638548),(1308,120406859235476),(1312,14429962424),(1313,37783433399995283008036920),(1314,572025879401300024),(1315,1153060609606778908),(1321,12349243453),(1324,12544222866021097381913),(1325,116561655931021),(1328,14093884482798926438459),(1338,14430027871),(1339,139104060407995),(1343,1139539913710731452),(1346,83573017853976),(1348,12953518237),(1350,1153054008711544992),(1351,14093884494344268292155),(1352,14429962393),(1355,17114341542),(1361,14020097521897922068509),(1367,12544348967910376710164),(1372,141302546022496),(1380,1441187618913198097),(1394,106115221536912),(1404,15302041628),(1405,102816686514329),(1409,4686022498755333832760),(1410,12752191637),(1414,8117414171977022865548),(1416,14899929286),(1417,7121298997547969544253),(1427,1085493419445952713),(1435,106115624018070),(1437,14765719765),(1440,986392784616775837),(1447,14093884498192760496190),(1453,14295769245),(1463,12617752729),(1464,1540249),(1465,11007107220),(1467,4686035998005719834653),(1472,117110941909145),(1481,124259781009618),(1487,9261296970277437530260),(1497,9408870918468261298260),(1502,77380144781395173091844241),(1522,905319193217540233),(1523,95667780509840),(1528,1153054011731837073),(1533,106114550341785),(1535,9445818463005819019409),(1546,4686035998007800373277),(1564,1441187618913361952),(1572,1441187617906622493),(1585,139104396091610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2369277 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4b402580cf00e9 0x5b41bd835b0bde 0x1c40fe815118c6 0x2432025c1850326) (w 0x22243e840718b36 0x30e435788c7151e 0xcea03ac59b042a 0x107c1e7837307a6)) (q (w 0x1a067c35b0096 0x107c1e7811902fa 0x33e067835b0096 0x16f41ad841f12d5) (w 0x15da025c0cf0096 0x109c165411983ce 0x5b615887f282a3 0x2420bfc1a103b1))) (q (q (w 0x26c056816501e6 0xf4439b80b1080a 0x113204dc2610382 0x7340ea820917f6) (w 0x20440e0809b068a 0xa7c022409b84c2 0x59601f844a808b 0xb4440b82950755)) (q (w 0x2400088cb033a 0x6160e082f5001e 0x266c00585c906f1 0x1f24164804e8327) (w 0x205411985990326 0x6141e881c10b36 0x9dc193404f800e 0x6141e8804f03d2)))) (q (q (q (w 0x574408404f800e 0xbd4027818582fa 0x614003404f800e 0x61401f8300830b) (w 0x2552027c2f5009e 0xdfc143836f00f6 0xb1401f800f0012 0x13c424880d05ea)) (q (w 0x11cc0134185800e 0xde401281f28327 0x252c11589750a76 0x213c12784b7066a) (w 0x21243fd81c1030a 0x13c406884d0eba 0x8ca027c00704ae 0x3c0068009052a))) (q (q (w 0x12c40b418585ea 0x24a20d4c8150347 0xa544af87391182 0x6de01485250456) (w 0x1d9423c8025027d 0x6de0fc81b71006 0x169c2cd81bf0b45 0x1f241648b02837f)) (q (w 0x2c1bc83d3122a 0xd140e683250aa6 0x166c12b81b7102a 0x169c0e0804f07ee) (w 0x6160038185000e 0x9a0dbc447141d 0xa1c1198b6f0526 0x40048095001a))))) (q (q (q (q (w 0x205a007c2f5001e 0x10dc1fa416582ca 0x7261ea80970b32 0x59401483350d4a) (w 0x1c0c2800f0382 0x9cc14d801e82cb 0x3c0b2881510d6 0x3e00381c1030a)) (q (w 0x9c35b869b0059 0x1f5453087410e96 0x28a424183a114ee 0x12c0be825706f2) (w 0xb6a00fc2f518c6 0xbd40be801f07aa 0xaf43a08026803f 0x59653b85ed0faa))) (q (q (w 0xaf41548075004d 0x261c0ca823f050e 0x1074015815502ca 0x16f4238866f012e) (w 0x12c0a0801f07a6 0x5f442f83f704ae 0x14c032401f85ea 0x9c22387d5013e)) (q (w 0x168c60a8a450246 0x1ffc17a817d0b36 0x194163847e80cb 0xdcc4308525032e) (w 0xbd40be83d306ee 0x1f54256878080cb 0x285c3318915013a 0x1ffc12b82c70836)))) (q (q (q (w 0xbd4003817d07a6 0x1f542e481ae80eb 0x154c091802717e2 0x6fc2d18c15004a) (w 0xbd4032807508c2 0x1ffc3b0859b04ae 0xe82032c00710c2 0x28a40848485005a)) (q (w 0x9c3ea81c706f2 0x168c60a80250246 0x5f43ff87610b36 0x71c11e402585ea) (w 0x2b24018402d87aa 0x175450d87810716 0x225c4628247024e 0x95c39687230d6e))) (q (q (w 0x1ffc3b082f502fa 0x252018c2950b4e 0xc403ac311048e 0x1c0be82c7005a) (w 0x1d2016c85f05ea 0xb1c01687d50246 0x7c4308065004a 0xbd4003817d04ae)) (q (w 0x3c40887ff10be 0x11d4013400f809e 0xb620e811c804b 0xb0c5894031907a) (w 0x2941148b4f056e 0xb410d8849107a 0x2044003859b0196 0x1fb43c0826310be)))))) (q (q (q (q (q (w 0x39a016c5cd001e 0x5c1e5859f067e 0x32c10d88490786 0xc4131859b08ae) (w 0xb43a487470d16 0x1e0442f8811000e 0x123a016c00f0fda 0x1e0401688610c42)) (q (w 0xb600787ed10be 0x111c43080dd093d 0x212424d88bf11ee 0x2d6c013814b02ba) (w 0x1c0c00787ed1022 0xb412d897f0e56 0x2be43614031800e 0xf2c0a18a5910c2))) (q (q (w 0x218431080cc809f 0x29d447b406590be 0x18c143818915f2 0x21241f680650b4e) (w 0x1c84371859b009e 0x1cac38187231106 0xc441e825b12fe 0x1c00787ed005a)) (q (w 0xc442408780805b 0xa6450d87391182 0x111c20d8725057e 0xb1c2518027003a) (w 0xefc0d383850082 0x1c42f804b10c2 0x283c09c8a0c8063 0x4a4131801d00aa)))) (q (q (q (w 0x21841df83850816 0x9a020c8490096 0x1e04027c0590626 0xe1439188830082) (w 0x12c4308811034e 0x2ef410d40419092 0xc443c083b907de 0xc441e80350082)) (q (w 0x217c3f6802d070a 0xde2016c00f1022 0x6ec0e08b2707de 0x13a018c385077e) (w 0xd63918883070a 0xc020c4370075 0x2c9c0188379025e 0xefc0dd81a70382))) (q (q (w 0x10245de4031870a 0x7d41af842d0032 0x69c1c281e90826 0x44c2cc4019877e) (w 0x10421c404f821e 0x34018802c80ab 0xf6c05580808063 0x2a341cc8043046a)) (q (w 0x70412d877502f6 0x98c57d4059870a 0x118c3e48775004e 0x25fc52283d7006a) (w 0xdcc45b852500b2 0x205c0e083ab0b36 0xd61c28015075a 0x22dc02cc52d06f1))))) (q (q (q (q (w 0x26dc11a80a880c7 0x196108826302f6 0x19417c842302b1 0x25a411483970036) (w 0x14ec04383bb04da 0xfdc01a806306ea 0xd6201ac3850382 0x9b44b482f9072e)) (q (w 0xe1429d80870776 0x17241e2815e80cb 0x7c40a88003053e 0xe1402a857103b2) (w 0x96c0cf4055884e 0x5ec0ba8775004e 0x1494296804100aa 0x203403288b700c6))) (q (q (w 0x540188817006a 0x7041d58007070a 0x56016800d075a 0x203405a83d911f5) (w 0x231c381805f0086 0x96c399873d0eea 0x18c2928a43061a 0x7041d5859b116e)) (q (w 0xc62d3880b0eb2 0x2ddc01380931619 0xa7c4db877504b6 0x23744f2880c806b) (w 0xd43e485cb051e 0x14ec1368a5b072e 0x205c018837306ea 0x7041d580071016)))) (q (q (q (w 0xd2c0ed4031875a 0xd611082010af2 0x3ba02ac3c307d1 0x148c01a818b053e) (w 0x41201ac1e300aa 0x6ec2bc837d062a 0xd42e383250696 0xeac136837903c6)) (q (w 0x115402c81c1164e 0xd60e08b27075a 0x1dc3be8b9304f5 0x2a1202ac3db011e) (w 0xf6c02180810156 0x34202ac05500bf 0x20c09e80ab067a 0x296450784c30f0e))) (q (q (w 0xf2c0dc86db0dfa 0x2c42031c4590936 0x9c031884f03d2 0x16640568a890b4a) (w 0x210c0e083db04ba 0x152031c00d075a 0xa645bb88dd04b6 0x70412e8a89004e)) (q (w 0x2cda02ac02d000e 0x26dc032c0ab061e 0x1ce446083110ef6 0x9c3e7845d00e6) (w 0x1541098465122a 0xc401a806307b6 0x1c00683ab002a 0xba200ac02d0382))))))) (q (q (q (q (q (q (w 0x102c3f48aaf0106 0x2304188877103ea 0x118c0eb87390dbe 0x1fcc0e083ab004e) (w 0x13c21e4031819e 0x7d4205816f035a 0xc421283bf0382 0xa1c078810a806b)) (q (w 0x762027c7f313d6 0x2d040f882c31412 0x166c2e480ed050a 0x5fa02ac5a70382) (w 0xc0b1806383ce 0x1d4153805480eb 0x1dc41888721118e 0x1fcc0188425006a))) (q (q (w 0xeac3f38007019e 0xd60e08b270bfe 0x3ec02ac8dd01bd 0x115c02e804f0532) (w 0x13e0e083ab0b9a 0x13c3f9803f0075 0x1f9c00385ff006a 0xd60e087f1164e)) (q (w 0xd3c1a680e500cd 0x1c24d8325067e 0x13e3f8826b0fd2 0x3ec25d84ab13b9) (w 0x58c0c680d5008e 0xc940d0834f069a 0xcac135837704d2 0xefc0188579077e)))) (q (q (q (w 0x14b44ba87e9009e 0xeac01a826b03c6 0x1f843f387f10382 0x56016800f002a) (w 0x1742c580fb16ed 0x25c2ff81f307a6 0xcd41158b2712ea 0x1fc40a287e10b9a)) (q (w 0x7241bc40318382 0x7045938975006b 0x22c3c2404f866a 0x9a033c25b009e) (w 0x174c22e807596b6 0x166c2d18723112e 0x7044a585250b4e 0x1c007803100ce))) (q (q (w 0x1d2033c02d002a 0x3c00a803116ee 0xb40e083ab000e 0x23d2043c067102a) (w 0x2ac00583790086 0x26c2088345064a 0x2054043825b0eea 0x5401881c100ce)) (q (w 0x19e003800f005a 0x96c3ba83830135 0x29c110811a810f 0xf5c22385250cde) (w 0x4bc14387c913d6 0xe142cd818904ba 0x25c1ea8087102a 0x1c007803100ce))))) (q (q (q (q (w 0xb40e083ab002a 0x540338479102a 0x1a944354067805a 0x7040e4409b817a) (w 0x7044a5809b066a 0x78c13c81ba813f 0x91429c82fd066e 0x205440b81a90c42)) (q (w 0x540188067013e 0x3e0078007005a 0x2ffa00ac0b511e9 0xe14237402d8786) (w 0x10c51c403184ba 0xc2c1e2857e8087 0x1194013406793fe 0x5c0bc80d8813f))) (q (q (w 0x29608b8026802f 0xfc200bc40b002d 0x29e1e983830836 0x167400381911091) (w 0x186c42f40a98b36 0x2d64b4885e815b 0x9241048bfb0642 0x2a5c0c8891b015a)) (q (w 0x2b6003826305c2 0x1a05ec3cd000d 0x17c400740cb8762 0x33e1758006819b) (w 0x1c10983b11081 0x2c9c40540d1819a 0x84c07b80d1089e 0xbd401f85c10b86)))) (q (q (q (w 0x20f40e080cd000e 0x35615e802681a3 0xf241fc84bf1871 0x1cb42cc86e30d6e) (w 0x16b42d189e90e42 0xcfc1f188430b3a 0x8cc15083b11766 0x1c11181c504e2)) (q (w 0x34441e81c1019a 0x1f3c109880b04ae 0x1fc03540d99082 0x872035c1c10b32) (w 0x1ee0e0859900f6 0xa0c06fc2a7004d 0x279441c807f1112 0x85417586a70ef6))) (q (q (w 0x1ac421826f00f6 0x33400380d90b32 0x1ae068883d0382 0x932005c3750015) (w 0x1ee12e808903f6 0x22605b83ff0809 0x1205bc163004d 0x1ac3f340058096)) (q (w 0x26004806a819b 0x332068c52f06a9 0x97401b40d9936e 0x39612b88c4806f) (w 0xcea007c28b001d 0x102c19440e787aa 0x3be15a819881db 0xaaa070c00101c1)))))) (q (q (q (q (q (w 0xc3c03340f78522 0x4262e0800680cf 0x1a087c5c3000d 0x17f400341138c26) (w 0x46e30d8006822f 0x1a08ec607000d 0x15740034123838a 0x4a61708006824f)) (q (w 0x1a097c1e5000d 0xbbc003413985e2 0x50e17180068283 0x1a0a2c2e5000d) (w 0xfac003415185da 0x57e307800682b3 0x1a0b1c60b000d 0x182400341658c1a))) (q (q (w 0x5be2f884ba800f 0x11420bac5f105e5 0x3a401341798be2 0x3ae075802681d3) (w 0x9a071c0e3004d 0x121401341858912 0x26604c80268313 0x9a049c093004d)) (q (w 0x121c013418b8566 0x5ae0b58026831b 0x9a0b8c171004d 0x1094013416182c2) (w 0x6661de80268323 0x9a0cfc389004d 0x444013405380a6 0x9e08a80268223)))) (q (q (q (w 0x1112079c0f501e5 0x3d40c1411581ea 0x6b607a845e8307 0x17fa07ac0f502b5) (w 0xa640704025804a 0x56e067828281c3 0x1fe2cc807f0505 0x920d7c0e9043d)) (q (w 0x33c0b14025830a 0x6e60c98662830b 0x168a0dfc41b0cc5 0x4620e2c59b0c86) (w 0x73c06841198442 0x4241bc40d18386 0x26409b410f821e 0x22f2076c13b01da))) (q (q (w 0xc209dc5170a32 0x124407d81cb8316 0xe7402583790276 0x5960948164839f) (w 0xe40e9c36f0165 0x10dc02580fb0062 0x25a20e7c1cf086a 0x5a4191822101da)) (q (w 0x40a076c17b0316 0x40e12981cf0a5a 0x65c21b843506dd 0x12c1ce81030bfe) (w 0x4c43f6410384ae 0x40e12b810302d3 0x3b4248843703a5 0xe141ce804b0362))))) (q (q (q (q (w 0x74048816e8363 0xb7c16a83c501e6 0x5ec1c2812913fe 0x2bc19840918706) (w 0x441c180910202 0x2460bd81b10836 0xe0c1e8816f0039 0xb7c1e280ed0922)) (q (w 0x10d41ab812913fe 0x5ec1ce804b0122 0x73c0818253070a 0x1e0412c87ec8123) (w 0x3b60658006815f 0x32c087803306f1 0x5140a1804c8207 0x51652287f28287))) (q (q (w 0xe741bc841b0539 0x6441bc41b18a2a 0x4c420b8122839f 0x3245b9416982d2) (w 0x6c40b4809d1396 0xe401840c98262 0xe7423e40c98192 0x3241b7819682d3)) (q (w 0x14541bc8435086e 0x512064c04b073a 0x48c0cbc05b0002 0x12c1bc841b0426) (w 0x2441ce8525088e 0x4c20d8c5150ade 0x4c620b80090526 0x974064825f0361)))) (q (q (q (w 0xe741bc40c98192 0x74e13183488363 0xd0a09dc13b02d1 0xe142b98407078a) (w 0x704020849082d3 0x14b41ce804b039e 0x12440e540418276 0x15f415f80410166)) (q (w 0x3241ce804b02d2 0x10612e83850276 0x10dc21980c901d9 0x3b605e80068167) (w 0xde209dc0bd02e5 0xe74408852d0166 0x10cc21b80068167 0x1661ce805882d3))) (q (q (w 0x1fb414a80fd01c9 0x12c0b182c310c2 0x55c28c8525088e 0x5640af40e58196) (w 0x39411489690286 0xefc06581b10afa 0x25a202cc0590166 0x42059c15f02b2)) (q (w 0x5a402c40e58292 0x1aa02cc0c90196 0x25604a80c98002 0x210a020c041032d) (w 0x111c0258041148a 0x106c02c80910a4a 0x3f614b80088083 0x14942238a450345)))))))) (q (q (q (q (q (q (q (w 0x29120a4c0590122 0x1640488525088e 0x5240bd806882af 0x4c4219804b0fe6) (w 0x10402c841b0322 0xe140a2404182ae 0x106c0c881310082 0x24429284470096)) (q (w 0x26c430404180b2 0x106025804102ae 0x40202cc0bd0039 0x5ec02080c100ce) (w 0x10cc0b7811c80d3 0x76020801d0af6 0x1a61c28069045d 0x44205ec89b0011))) (q (q (w 0x4445440c181d2 0x7c4244101824a 0x7e430841702ba 0x2042038c21500e1) (w 0x1064052401f803e 0x2961fa83f10736 0x202088c129030d 0x23c1ec805f01e6)) (q (w 0x48c08d816280bf 0x73407683448103 0x476091816281db 0x4066815501c9) (w 0x48c00340e585ea 0x5162078b3a8263 0x2060a1810f0101 0x820a1c1470099)))) (q (q (q (w 0x2644aa41478226 0x264092829c8293 0x7c0a3885e82af 0xefc06d414790c2) (w 0x50a06dc0cb1022 0xcc0b1837902a2 0x32c0d58123038e 0xbd45b8829c8067)) (q (w 0xf1420a80588287 0x1bb402680cb02ce 0x212454882c30282 0x230412b81331252) (w 0x1cc39f87390d6e 0x14c02b84630faa 0xa740be885f0286 0x1660a382f500d6))) (q (q (w 0x23ac07981a5014d 0x1f542ce85ad0156 0x294c02980571092 0x97c099895506d2) (w 0x95c02c8147013a 0xb2406d885e80d7 0x1674444835d041a 0x1ce0a38061052e)) (q (w 0x25c0df80f30029 0x51c0308059081a 0x1e04039884904ca 0xfb409d401580d6) (w 0x22400a40978b36 0x1cc42483d1081a 0x1e040a3806100b2 0x24c42eb401580d6))))) (q (q (q (q (w 0x6d4019407387aa 0x2042019c5a50b4e 0x225c0198073058e 0x95c2d1885f0e46) (w 0x1e040a38061052e 0x543ea805700d6 0x25c424401580b2 0x51c03080150b3a)) (q (w 0x56035878100b2 0x38c42f81bd0afd 0x1bbc1c880a5004e 0x124c07382c70736) (w 0x55c1ea80110202 0x16400a805305ea 0x141c5148492804f 0x8e41c58371088e))) (q (q (w 0x1f5414689d113d2 0x51c3ff80e901d6 0xce17a815700b2 0x116c1b583b7065d) (w 0xdb44f4890d03da 0x1cac381859d02aa 0x2d3a039c6d71252 0x1f5414181ab0752)) (q (w 0x196c32c8073051a 0x2fc0a98013011a 0x23d405082430186 0x231c32288970066) (w 0x24a4390872d0e46 0x204420788490b3a 0x95c1ee81470ec2 0x14c17a81570476)))) (q (q (q (w 0x9c0aa8059002a 0xc92009c06b0f02 0x27a4013c59d07da 0x28a40d787d5051a) (w 0x19bc1f98685088e 0x95c0a380130372 0x14c17a815707aa 0x56a009c059002a)) (q (w 0x169c2d687d501d2 0x14c42f80130b4a 0x4b2009c147002a 0x560b5804d0282) (w 0x224402881a117c9 0x6545b9403384be 0x14e17a81570026 0x6342f5811310bd))) (q (q (w 0x218400f89bb01aa 0x16617a8053053a 0x204448688ff020d 0x1ae10a825502aa) (w 0x2042039c195047d 0x1f5434d8ab90946 0x4f435b807301be 0x168c486872d10be)) (q (w 0x1ac11b88490b3a 0x1e0412a829d02ae 0xa5417a821500a6 0x2432035c0590026) (w 0x6241bc885f004e 0xa5403580e50326 0xa7412a821500b2 0x4c17a80530f02)))))) (q (q (q (q (q (w 0x12540898130804f 0x7c26189bb10be 0x1ad4381806110c2 0x212200fc14f1892) (w 0x27412f83691252 0x1acc460801f0f02 0x111c0098c4904ae 0x27aa00fc027029e)) (q (w 0x218400984470526 0xbd4057801f06f6 0x70c2cc4053804e 0x49c0c2405987a2) (w 0x16b442f8ab90faa 0x164424859d13d2 0xbd40578053021e 0x111c00980270526))) (q (q (w 0xf1c1bc837b10c2 0x91a029c01f0836 0x7e00f80530706 0x2222029c1810025) (w 0x9c0098293042a 0x2122009c0530f02 0x7c4088013028a 0x4c029829c8027)) (q (w 0xc442f401385ea 0x11aa00fc0130fda 0x63c0b0817103a2 0x9c12d80f6804f) (w 0x1fb42cd80370faa 0x1ea013c01f0026 0x1fb401380538252 0x58405a40278026)))) (q (q (q (w 0x14c3f6405981ee 0xdc3f640538026 0x96c02c40378026 0xc7418f80370faa) (w 0x166c00f80130fda 0xce442f403780a6 0x27fc12d8b7702e2 0x9c00f80130fda)) (q (w 0x1f5200fc03700a6 0x96c5bb402785aa 0x1fb40c58039006f 0xfb400740538026) (w 0x5942c9825b1252 0x1ce424a88c100a6 0x11740a589d911a6 0x1f542d6818b050e))) (q (q (w 0x4c3f6801f053e 0x36c09180b2801f 0x1fb4094800f10be 0x35c40840538026) (w 0x2ec223883d10be 0xe4029825b041e 0x7c14f87d50316 0x3e00780130fda)) (q (w 0x1fb45bb811b10bd 0x4c3f680c50026 0x3c00987ed018e 0x24943ea401f84b6) (w 0x2be412d80f700ee 0x7c00987ed0b36 0xe40948b048073 0x7e00987ed003e))))) (q (q (q (q (w 0x3c00f838510bd 0x1fb412e80130fda 0x4a43f6400f8026 0x98c1ab401f8026) (w 0x7e00f80130fda 0x7c00980ad0fd9 0x1fb200fc00f0f02 0x3c3c080130436)) (q (w 0x14e54888488073 0x1e04009843f0fd9 0x5dc01c4059801e 0x1fb402c82630636) (w 0x18600787810026 0x20f4408841d0091 0x1e0400987ed11ba 0x1e0401c8053001e))) (q (q (w 0x74c0308287001e 0x1e0400987ed00b2 0x212201cc01f001e 0x1ccc4638937062e) (w 0x98c0c588f28093 0x4c3f6800f0f02 0x2764024881080a7 0x1fb400787810152)) (q (w 0xb0c00f85a70026 0x1fb401380530072 0x10b200fc0390026 0x102c408401d803a) (w 0x10b418b8068804f 0xc2c1e28027003a 0x2a411789ff05be 0x5ec1c2803904c6)))) (q (q (q (w 0x1fb40078781003e 0x1b400d400f8026 0x3e007885e8037 0x1fb400780dd10c1) (w 0x1884010401d8026 0x4c3f6801d10be 0x202007c00f10c2 0x4e08d812b072a)) (q (w 0x1e00381390961 0x47200ec12304e1 0x6ca003c123000e 0x7a45208b110586) (w 0x8604980c0803f 0x704005810f1179 0x22c0074027801e 0xdc02787748073))) (q (q (w 0x4141024049801e 0x257c292811900ce 0x13e1c28723112e 0xc4027808712fd) (w 0x1d414c804908f2 0xc6007825d03c2 0x3a024c335001d 0xeac007404f8a72)) (q (w 0x166278800e80a7 0x3a030c4f7001d 0x29fc0074067879e 0x1ae122800e80d3) (w 0x3a036c6a5001d 0x67400740738732 0xbe017800e80ef 0x3a03dc0ff001d))))))) (q (q (q (q (q (q (w 0x7e40074087973e 0x22e119800e8113 0x3a046c1c1001d 0x11e4007409384e6) (w 0x2964ba800e812f 0x3a053c1bb001d 0x53400740a9892e 0xfe01f800e815b)) (q (w 0x3a057c1eb001d 0x78400740298052 0x2d609f800e8167 0x3a05dc22d001d) (w 0x26c00740bf81de 0x6600c800e8137 0x3a005c00b001d 0xdc3c2400f86de))) (q (q (w 0x30404b88148183 0xc412e80b300ea 0x30e05588f48183 0x3cc06140c58886) (w 0x11c1ea800f018a 0x3045c0821b053e 0x4240cd407580ea 0xa41ea800f0666)) (q (w 0x9c40a40c1804e 0x97405980750182 0xa40e4806c80eb 0x21ac40b808d0092) (w 0xd203ac07500db 0x2340058049014a 0xa540aa8070806b 0x16c12d803700ba)))) (q (q (q (w 0x11b421483788093 0x21c1a2810b064a 0xf740928011046e 0x46046800b0116) (w 0x154c2fa81dd0fc1 0x103403d8345039a 0x111c292866f00b2 0x4414c89eb12be)) (q (w 0x1c8439188c7112e 0xf54007825b12fe 0x16c046859b0b4e 0x4604580350092) (w 0x3141a2832506f1 0x27401c825f06d2 0x2c1ea8011001e 0x14640cd400b811a))) (q (q (w 0x2d41ea800f0666 0x4640a80290112 0x9c008400b8016 0x1d4036800b0023) (w 0x9e04b87f68017 0xa601f83d5001d 0x22c40140358016 0x2014018880280db)) (q (w 0x1240134031806a 0xd4402806d0062 0x4601480110052 0x4400580390fed) (w 0x1a44b2400b8052 0x92008c03f0bda 0x8a40404025815e 0x48c08d8013005e))))) (q (q (q (q (w 0x9e19580588027 0xcb4014c6dd0a4a 0x116404685a30532 0x7400380668063) (w 0x2c046800d0c2e 0x10d40d64007807e 0x48c06580ec803b 0x2b40874035811a)) (q (w 0xd404681230196 0xbc0538102806b 0x48c0658035077e 0x10401389dc805f) (w 0x9e3f48021088e 0xde201ac2950011 0x3c41ec81990242 0x3404680270042))) (q (q (w 0x5fa010c00b006a 0x172013c08d025e 0xd6005809f012a 0x111c00180df0041) (w 0x168c39188971436 0x166c00580cd02da 0xa1c010810a8073 0x14c03180b70072)) (q (w 0x2c0b680cd011a 0x2c006809f01f6 0x102c09b4021806a 0x68412680d302ea) (w 0x17403e88930156 0xa1c0c580df0012 0x8412f809912aa 0xa42d140098016)))) (q (q (q (w 0x403b811f065a 0x334046805d08ae 0x27c07d800b02da 0x86017800c8003) (w 0x600580090002 0x1bc4f281170af9 0x144126810d0036 0x73402680ab0066)) (q (w 0x540068123004e 0x24046805d0266 0x2644aa818b04be 0x24010800b0002) (w 0xdc3bd40018016 0x96c00f877c8013 0x96c3ba40158b36 0x2446e80150037))) (q (q (w 0x2a8c5bb8733118e 0x97405982990016 0x84c1c2800c8013 0x2b94048802c802b) (w 0x1140d380630006 0x974005808d070a 0x1ce4460897f001a 0x2400a84631436)) (q (w 0x97405982990016 0x7c00d897e803f 0x118c50d87391182 0x2c14c8009002a) (w 0xf2004c25d0166 0xecc322888303d2 0x205c3968723109e 0x52c4bf80a3038a)))))) (q (q (q (q (q (w 0x2c421808508b2 0x6dc427401584b6 0x1140d380190006 0x220c006800b1086) (w 0x96c2cd85a30e46 0x21412e800b0f0e 0x1e1c00a800b1086 0x1e1c00a81a90012)) (q (w 0x2d403040098012 0x27ac39182991106 0x118c042819712fe 0x3340b6805b01f6) (w 0x26005808d0012 0x4e00580130019 0x56109811b1029 0x52c12d84af1465))) (q (q (w 0x4c00a8775010a 0x28405982990016 0x8412e8129049a 0xc200ac0090016) (w 0x2c06680e1023e 0x1fa00cc01501f6 0x33c0d5801900ae 0x23408a81830006)) (q (w 0x2c00080150012 0x4004800b0042 0x5b400988168007 0x400580090006) (w 0x86c0bb80788007 0x84c03280d88013 0x1cdc02f40138016 0x23446e880d0162)))) (q (q (q (w 0x2410d80470172 0x4c12f80b30532 0xf14011857c802b 0x5440a83850452) (w 0x242eb8733118e 0x86c2d3829908c6 0x4e009825f0166 0xc3c2bf80430135)) (q (w 0x2ac0288b3700de 0x341148073046a 0x2c04689b70012 0x442004c21b02ee) (w 0x32004c0090026 0x152009c00b0116 0x3f406680130532 0x2f9a00ac0090016))) (q (q (w 0x3400b820b00c6 0x4c14c8a2d0106 0xe3c20587e90796 0x118c12f808d002a) (w 0x2c07e85a7019a 0x2407e87e10012 0x2f43f940138016 0x2412f800b0026)) (q (w 0x23cc07c80f48027 0xd4a00ac25f0156 0x240098015016a 0x2a2000c0010006) (w 0xe01f806b0e26 0x35401f8025148d 0x1c8c44180028013 0x3c1e4897f02f2))))) (q (q (q (w 0x405f80cd007e 0xec00840038016 0x2400180068023 0x35401580fb0192) (w 0xe0058001017e 0x524001819f0021 0x401f808d01aa 0x29dc06882028007)) (q (w 0x2ec01f808d009e 0x2c00e800d0126 0x4049803f001e 0x400580050006) (w 0xba44f284208007 0xfc0018135011a 0x23c0058001017e 0xc00580bf026a))) (w 0x12c40a40058002 0x18001000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h20 h44 h52 h58 h60 h64 h73 h84 h90 h91 h122 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u20 Z2656 20) 52) 60)
  have u50 := (R u60 (R u52 (R u20 Z2662 20) 52) 60)
  have u56 := (R u60 (R u52 (R u20 Z2665 20) 52) 60)
  have u36 := (R u60 (R u52 (R u20 Z2667 20) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2369277 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4093 u51 51),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1167 71),Z2214,Z3246⟩,⟨(R (R u73 Z436 73) u89 89),(R Z1495 u89 89),Z2371,Z3469⟩,⟨Z681,Z1627,(R (R Z2642 u116 116) u123 123),Z3760⟩,⟨Z806,(R u37 Z1908 37),(R u57 Z2919 57),(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z267,Z4118,Z267,Z267⟩,Z1217,(R Z2270 u124 124),Z3305⟩,⟨Z493,Z1529,Z2404,Z3598⟩,⟨(R u7 Z716 7),Z1657,(R u101 Z2745 101),Z3858⟩,⟨(R u91 Z961 91),Z1957,(R u60 (R u52 Z3061 52) 60),(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4136 u56 56),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u91 Z1372 91),(R u101 Z2320 101),Z3331⟩,⟨(R Z570 u44 44),Z1550,(R (R Z2456 u44 44) u64 64),Z3641⟩,⟨Z764,(R (R Z1788 u36 36) u51 51),Z2794,Z3880⟩,⟨Z1041,Z2055,(R u121 Z3142 121),Z4015⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4156 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1426 91),Z2347,Z3427⟩,⟨(R (R Z625 u5 5) u9 9),(R u91 Z1586 91),Z2488,Z3715⟩,⟨Z787,(R Z1870 u116 116),Z2839,(R Z3927 u50 50)⟩,⟨Z1120,(R (R Z2138 u44 44) u58 58),Z3194,(R Z4067 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4103 u36 36),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),(R Z2221 u123 123),(R Z3258 u123 123)⟩,⟨Z458,Z1502,Z2375,Z3481⟩,⟨Z689,(R Z1632 u64 64),(R u37 Z2703 37),Z3801⟩,⟨(R u1 Z817 1),(R u37 Z1912 37),(R u57 Z2924 57),Z3959⟩⟩,⟨⟨⟨Z288,(R Z4122 u51 51),Z288,Z288⟩,Z1228,Z2276,(R Z3313 u124 124)⟩,⟨(R u73 Z520 73),(R u90 Z1533 90),Z2411,Z3610⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1677 1) 37),Z2773,Z3862⟩,⟨(R u52 (R u20 Z980 20) 52),(R u37 (R u7 Z1974 7) 37),(R u57 Z3110 57),Z4001⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4141 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 (R Z1388 u89 89) 91),Z2330,Z3373⟩,⟨Z579,Z1557,Z2463,Z3665⟩,⟨Z770,(R (R Z1817 u67 67) u97 97),Z2798,Z3885⟩,⟨(R (R Z1070 u69 69) u81 81),Z2064,(R u121 Z3150 121),(R Z4053 u36 36)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z4161 u51 51),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1450,Z2353,Z3433⟩,⟨(R u73 Z631 73),(R u91 Z1591 91),(R u121 Z2525 121),Z3722⟩,⟨Z794,(R u37 Z1876 37),Z2855,Z3937⟩,⟨Z1128,Z2144,(R Z3206 u122 122),Z4071⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4108 u36 36) u50 50),Z141,Z141⟩,Z1184,Z2253,(R Z3263 u123 123)⟩,⟨(R u73 Z470 73),Z1510,Z2380,Z3501⟩,⟨Z701,Z1637,(R u37 Z2716 37),Z3818⟩,⟨Z833,(R u101 Z1932 101),(R (R u57 Z2929 57) u58 58),Z3966⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4128,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u90 Z1325 90),Z2299,Z3318⟩,⟨(R u91 Z529 91),(R u90 Z1537 90),Z2418,Z3615⟩,⟨(R u71 Z740 71),Z1749,Z2783,Z3868⟩,⟨(R u52 (R u20 Z988 20) 52),(R u101 (R u71 Z2000 71) 101),(R u57 Z3117 57),Z4006⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4146,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2336,Z3385⟩,⟨Z593,Z1569,Z2479,Z3689⟩,⟨Z775,Z1849,Z2804,Z3901⟩,⟨Z1097,(R u121 Z2093 121),Z3178,Z4057⟩⟩,⟨⟨(R u71 Z368 71),Z1469,Z2361,Z3441⟩,⟨(R u73 Z644 73),(R u91 Z1598 91),(R (R Z2588 u116 116) u122 122),Z3746⟩,⟨Z798,(R u37 (R Z1888 u5 5) 37),Z2888,Z3945⟩,⟨(R u7 Z1143 7),(R Z2166 u122 122),Z3211,(R Z4075 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R Z4113 u36 36),(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,Z1196,Z2260,Z3298⟩,⟨(R u90 Z478 90),Z1520,Z2385,Z3531⟩,⟨(R u7 Z707 7),Z1651,(R u101 Z2734 101),Z3825⟩,⟨(R u90 Z908 90),(R u101 Z1937 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3971⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4132,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),(R u101 Z2311 101),Z3324⟩,⟨Z546,(R u90 Z1543 90),Z2432,Z3620⟩,⟨(R u71 Z749 71),(R (R Z1760 u66 66) u97 97),Z2790,Z3876⟩,⟨Z1025,Z2049,(R u121 Z3132 121),Z4010⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4151,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u60 Z1413 60),Z2342,Z3415⟩,⟨Z598,Z1582,Z2484,Z3696⟩,⟨Z779,(R Z1865 u116 116),(R (R Z2831 u51 51) u56 56),(R Z3915 u36 36)⟩,⟨Z1102,(R u121 (R u73 Z2106 73) 121),(R Z3183 u58 58),(R Z4061 u56 56)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1473,Z2367,Z3449⟩,⟨Z663,Z1608,(R (R Z2593 u116 116) u122 122),Z3756⟩,⟨Z802,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2908 u116 116),Z3950⟩,⟨(R u71 Z1158 71),(R Z2191 u44 44),(R Z3235 u64 64),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R Z4095 u56 56),(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u71 Z1169 71),(R Z2217 u123 123),Z3251⟩,⟨Z440,(R Z1496 u89 89),Z2372,Z3470⟩,⟨Z682,(R Z1628 u64 64),(R (R Z2644 u116 116) u123 123),Z3762⟩,⟨Z807,(R u37 Z1909 37),(R u57 Z2920 57),(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4119,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1222,(R Z2273 u124 124),Z3306⟩,⟨Z500,Z1530,Z2406,Z3599⟩,⟨(R u7 Z719 7),Z1658,Z2748,Z3859⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u37 (R u7 Z1962 7) 37),(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64),(R Z3976 u56 56)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4138,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1373 91),(R u101 Z2322 101),Z3333⟩,⟨(R Z571 u44 44),Z1553,(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨Z765,Z1799,Z2795,Z3881⟩,⟨(R Z1047 u5 5),Z2056,(R u121 Z3143 121),Z4016⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4157 u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u90 Z1432 90),Z2348,Z3428⟩,⟨(R u73 Z626 73),Z1588,(R u57 Z2506 57),Z3716⟩,⟨Z788,(R u37 Z1873 37),Z2841,(R Z3929 u51 51)⟩,⟨Z1121,(R (R Z2140 u44 44) u58 58),Z3200,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4105 u36 36),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),(R Z2222 u123 123),(R Z3259 u123 123)⟩,⟨(R (R Z461 u9 9) u26 26),Z1503,Z2376,Z3483⟩,⟨Z694,Z1634,(R u37 Z2706 37),Z3811⟩,⟨(R u1 Z819 1),(R u37 Z1913 37),(R u57 Z2925 57),Z3961⟩⟩,⟨⟨⟨Z289,(R Z4123 u51 51),Z289,Z289⟩,(R Z1229 u84 84),(R u37 Z2278 37),(R Z3315 u124 124)⟩,⟨(R u91 (R u73 Z522 73) 91),Z1534,Z2412,Z3611⟩,⟨(R u7 Z725 7),Z1712,(R (R Z2776 u50 50) u56 56),Z3863⟩,⟨(R u20 Z982 20),(R u101 (R u71 Z1988 71) 101),(R u57 Z3111 57),Z4002⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4142 u51 51),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2332,Z3380⟩,⟨Z584,Z1562,Z2464,Z3666⟩,⟨Z771,Z1845,Z2799,Z3886⟩,⟨(R (R Z1072 u69 69) u81 81),(R u57 Z2067 57),Z3155,Z4054⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4163 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1451,Z2356,Z3434⟩,⟨(R u73 Z632 73),(R u91 Z1592 91),(R (R Z2537 u81 81) u97 97),Z3733⟩,⟨Z795,(R u37 Z1879 37),Z2856,Z3939⟩,⟨Z1129,Z2154,(R Z3207 u122 122),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u20 Z155 20),(R (R Z4109 u36 36) u51 51),(R u20 Z155 20),(R u20 Z155 20)⟩,(R u20 Z1187 20),Z2254,Z3292⟩,⟨(R u90 (R u73 Z472 73) 90),Z1514,Z2381,Z3515⟩,⟨Z702,Z1639,Z2722,Z3820⟩,⟨Z864,(R u101 Z1933 101),(R u121 Z2939 121),(R Z3968 u36 36)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4129,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u90 Z1328 90),(R u101 Z2304 101),Z3319⟩,⟨(R u91 (R u73 Z531 73) 91),(R u90 Z1538 90),Z2420,Z3616⟩,⟨(R u71 Z745 71),Z1750,Z2784,Z3873⟩,⟨(R u52 (R u20 Z989 20) 52),Z2011,(R u57 Z3118 57),Z4007⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4147 u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1394,Z2339,Z3386⟩,⟨Z595,(R Z1579 u27 27),Z2480,Z3690⟩,⟨Z776,Z1853,Z2806,Z3907⟩,⟨Z1098,(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64),Z4058⟩⟩,⟨⟨(R u71 Z370 71),Z1470,Z2362,Z3443⟩,⟨(R Z649 u69 69),Z1603,(R (R Z2589 u116 116) u122 122),Z3750⟩,⟨Z799,(R u101 Z1891 101),Z2901,Z3946⟩,⟨(R u7 Z1145 7),(R Z2167 u122 122),(R Z3232 u64 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z4114,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R u20 Z1199 20),Z2262,Z3299⟩,⟨Z479,(R Z1525 u26 26),Z2388,Z3534⟩,⟨(R u7 Z710 7),Z1653,(R u101 Z2736 101),Z3830⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u101 Z1938 101),(R u60 (R u57 Z3000 57) 60),Z3972⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4133,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R u90 (R Z1337 u89 89) 90) u122 122),(R u101 Z2313 101),Z3326⟩,⟨Z547,(R u90 Z1544 90),Z2434,Z3632⟩,⟨(R u71 Z751 71),(R (R Z1761 u66 66) u97 97),Z2791,Z3877⟩,⟨Z1028,Z2051,(R u121 Z3136 121),(R Z4011 u50 50)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4152,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u60 (R u20 Z1414 20) 60),Z2343,Z3417⟩,⟨Z599,Z1583,Z2485,Z3707⟩,⟨Z780,(R Z1867 u116 116),Z2833,Z3921⟩,⟨Z1104,(R u121 (R u73 Z2109 73) 121),(R (R Z3184 u58 58) u64 64),Z4063⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1475,Z2368,Z3452⟩,⟨Z673,Z1609,Z2632,Z3757⟩,⟨Z803,Z1905,Z2909,Z3951⟩,⟨(R u71 Z1161 71),(R Z2193 u44 44),(R Z3236 u64 64),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4099,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1171 71),(R Z2219 u123 123),Z3253⟩,⟨Z453,(R Z1498 u89 89),Z2373,Z3475⟩,⟨Z687,(R Z1629 u64 64),(R (R Z2645 u116 116) u123 123),Z3763⟩,⟨Z809,(R u37 Z1910 37),(R u57 Z2921 57),(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4120 u50 50),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1223,(R Z2274 u124 124),Z3310⟩,⟨(R (R Z514 u9 9) u27 27),(R u90 Z1531 90),Z2408,Z3602⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1666 1) 37),Z2753,Z3860⟩,⟨(R u20 Z976 20),(R u37 (R u7 Z1971 7) 37),Z3105,Z3978⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4139,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u91 Z1375 91),Z2325,Z3339⟩,⟨(R Z572 u44 44),Z1555,(R (R Z2460 u44 44) u64 64),Z3661⟩,⟨Z768,(R (R Z1813 u67 67) u97 97),Z2796,Z3882⟩,⟨Z1051,Z2057,(R u121 Z3144 121),Z4050⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z4158 u51 51) u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1447,Z2349,Z3430⟩,⟨Z628,Z1589,(R u121 Z2516 121),Z3718⟩,⟨Z790,(R u37 Z1874 37),Z2843,(R Z3931 u56 56)⟩,⟨Z1124,(R (R Z2141 u44 44) u58 58),Z3204,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4106 u36 36),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,Z2250,(R Z3260 u123 123)⟩,⟨(R (R Z465 u9 9) u26 26),Z1504,Z2377,Z3485⟩,⟨Z699,Z1635,(R u37 Z2710 37),Z3813⟩,⟨(R u1 Z823 1),(R u37 Z1914 37),(R u57 Z2926 57),Z3964⟩⟩,⟨⟨⟨Z293,(R Z4124 u56 56),Z293,Z293⟩,(R u57 Z1253 57),(R u37 Z2291 37),(R Z3316 u124 124)⟩,⟨(R u73 Z523 73),Z1535,Z2414,Z3613⟩,⟨(R u71 Z736 71),Z1730,Z2780,Z3864⟩,⟨(R u52 (R u20 Z985 20) 52),(R u101 (R u71 Z1997 71) 101),(R u57 Z3112 57),Z4003⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4143 u56 56),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2333,Z3382⟩,⟨Z588,Z1563,Z2473,Z3668⟩,⟨Z772,Z1846,Z2802,Z3895⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2070 57),Z3158,Z4055⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4164 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1459,Z2358,Z3437⟩,⟨Z635,Z1595,Z2577,Z3742⟩,⟨Z796,(R u37 Z1880 37),Z2858,Z3941⟩,⟨(R u7 Z1137 7),Z2156,(R Z3209 u122 122),(R Z4073 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u20 Z158 20),(R (R Z4110 u36 36) u56 56),(R u20 Z158 20),(R u20 Z158 20)⟩,(R u20 Z1193 20),Z2256,Z3293⟩,⟨(R u73 Z473 73),Z1515,Z2382,Z3524⟩,⟨Z703,Z1641,(R u101 Z2729 101),Z3823⟩,⟨(R u20 Z865 20),(R u101 Z1934 101),(R u121 Z2940 121),Z3969⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4130,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u90 Z1331 90),(R u101 Z2307 101),Z3321⟩,⟨(R u91 (R u73 Z535 73) 91),(R u90 Z1539 90),Z2424,Z3618⟩,⟨(R u71 Z746 71),Z1752,Z2786,Z3874⟩,⟨(R u20 Z991 20),Z2026,(R u57 Z3123 57),Z4008⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4148 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u20 Z1411 20),Z2340,Z3388⟩,⟨Z596,(R u91 Z1580 91),Z2482,Z3691⟩,⟨Z777,Z1855,Z2821,Z3909⟩,⟨Z1099,(R u121 (R u73 Z2100 73) 121),(R (R Z3180 u58 58) u64 64),(R Z4059 u50 50)⟩⟩,⟨⟨Z386,Z1471,Z2365,Z3445⟩,⟨Z652,Z1606,(R (R Z2591 u116 116) u122 122),Z3752⟩,⟨Z800,(R u101 Z1892 101),(R Z2906 u116 116),(R Z3948 u36 36)⟩,⟨(R u7 Z1148 7),(R Z2168 u122 122),(R Z3233 u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨Z247,Z4115,Z247,Z247⟩,Z1210,Z2264,Z3300⟩,⟨(R u90 Z482 90),(R Z1526 u26 26),Z2389,Z3560⟩,⟨(R u7 Z713 7),Z1654,(R u101 Z2738 101),Z3833⟩,⟨Z917,(R u101 Z1939 101),(R u60 (R u57 Z3002 57) 60),Z3973⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z4134 u50 50),(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u101 Z2316 101),Z3327⟩,⟨Z557,(R u90 Z1545 90),Z2435,Z3633⟩,⟨Z758,(R (R Z1763 u66 66) u97 97),Z2792,Z3878⟩,⟨Z1030,Z2053,(R u121 Z3137 121),(R Z4012 u51 51)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4153 u50 50) u51 51),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 (R u90 Z1421 90) 91),Z2345,Z3424⟩,⟨Z609,(R u91 Z1584 91),Z2486,Z3708⟩,⟨Z782,(R Z1868 u116 116),Z2834,Z3923⟩,⟨Z1113,Z2117,Z3187,Z4064⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1483,Z2369,Z3454⟩,⟨Z675,Z1612,Z2633,Z3758⟩,⟨Z804,(R u37 Z1906 37),(R Z2910 u116 116),Z3952⟩,⟨(R u71 Z1163 71),(R Z2194 u44 44),Z3241,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z44 1),Z4101,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1172 71),(R Z2220 u123 123),Z3257⟩,⟨Z455,Z1500,Z2374,Z3479⟩,⟨Z688,(R Z1631 u64 64),Z2700,Z3764⟩,⟨Z810,(R u37 Z1911 37),(R u57 Z2922 57),Z3958⟩⟩,⟨⟨⟨Z287,(R Z4121 u50 50),Z287,Z287⟩,Z1224,(R Z2275 u124 124),(R Z3312 u124 124)⟩,⟨(R (R Z519 u9 9) u27 27),(R u90 Z1532 90),Z2409,Z3604⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1672 1) 37),Z2762,Z3861⟩,⟨(R u52 (R u20 Z979 20) 52),(R u37 (R u7 Z1973 7) 37),(R u57 Z3106 57),Z3979⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4140,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u91 Z1384 91),Z2329,Z3372⟩,⟨Z576,Z1556,(R (R Z2461 u44 44) u64 64),Z3663⟩,⟨Z769,(R (R Z1814 u67 67) u97 97),Z2797,Z3883⟩,⟨Z1058,Z2059,(R u121 Z3149 121),Z4051⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4160 u51 51),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1448,Z2351,Z3432⟩,⟨Z629,(R u91 Z1590 91),(R u121 Z2519 121),Z3719⟩,⟨Z791,(R u37 Z1875 37),Z2850,Z3935⟩,⟨Z1126,(R (R Z2143 u44 44) u58 58),(R Z3205 u122 122),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4107 u36 36),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u20 Z1183 20),Z2251,(R Z3262 u123 123)⟩,⟨(R u90 (R u73 Z469 73) 90),Z1509,Z2378,Z3486⟩,⟨Z700,Z1636,(R u37 Z2712 37),Z3816⟩,⟨(R u1 Z825 1),(R u37 Z1915 37),(R u57 Z2928 57),Z3965⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4125 u56 56),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R (R Z1256 u9 9) u26 26) u27 27),(R u37 Z2294 37),Z3317⟩,⟨(R u91 Z525 91),Z1536,Z2415,Z3614⟩,⟨(R u71 Z739 71),(R (R Z1735 u36 36) u50 50),Z2781,Z3866⟩,⟨(R u52 (R u20 Z986 20) 52),(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57),(R Z4005 u36 36)⟩⟩,⟨⟨⟨Z334,Z4145,Z334,Z334⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2335,Z3384⟩,⟨Z591,Z1568,Z2476,Z3670⟩,⟨Z774,Z1848,Z2803,Z3897⟩,⟨Z1076,(R u57 Z2076 57),Z3167,Z4056⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4167,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1463,Z2359,Z3439⟩,⟨(R u73 Z637 73),(R u91 Z1597 91),Z2586,Z3743⟩,⟨Z797,(R u37 Z1883 37),Z2887,Z3944⟩,⟨(R u7 Z1139 7),(R Z2164 u122 122),(R Z3210 u122 122),(R Z4074 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4112 u36 36),Z185,Z185⟩,(R u20 Z1194 20),Z2258,Z3294⟩,⟨(R u90 (R u73 Z476 73) 90),Z1516,Z2383,Z3528⟩,⟨Z704,Z1642,(R u101 Z2732 101),Z3824⟩,⟨(R u20 Z876 20),(R u101 Z1936 101),(R u121 Z2942 121),Z3970⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4131,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u90 (R Z1335 u89 89) 90),(R u101 Z2310 101),Z3322⟩,⟨(R u91 Z538 91),Z1541,Z2430,Z3619⟩,⟨(R u71 Z748 71),Z1755,Z2788,Z3875⟩,⟨Z1023,(R (R Z2034 u36 36) u56 56),(R u57 Z3124 57),Z4009⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4149 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u60 (R u20 Z1412 20) 60),Z2341,Z3390⟩,⟨Z597,Z1581,Z2483,Z3692⟩,⟨Z778,Z1859,(R (R Z2829 u51 51) u56 56),Z3911⟩,⟨Z1100,(R u121 Z2102 121),(R (R Z3181 u58 58) u64 64),(R Z4060 u51 51)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1472,Z2366,Z3446⟩,⟨Z661,Z1607,(R Z2592 u122 122),Z3754⟩,⟨Z801,(R u101 Z1901 101),(R Z2907 u116 116),Z3949⟩,⟨(R u7 Z1149 7),Z2170,(R Z3234 u64 64),(R Z4079 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z261,Z4116,Z261,Z261⟩,Z1212,Z2267,Z3304⟩,⟨(R u90 Z485 90),(R u90 Z1527 90),Z2392,Z3589⟩,⟨(R u7 Z714 7),Z1655,(R u101 Z2742 101),Z3854⟩,⟨(R (R Z943 u27 27) u51 51),(R u101 Z1940 101),(R u57 Z3011 57),(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4135 u51 51),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2317 101),Z3328⟩,⟨(R Z569 u44 44),Z1546,Z2439,Z3635⟩,⟨Z761,Z1765,Z2793,Z3879⟩,⟨Z1032,Z2054,(R u121 Z3138 121),(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4154 u50 50) u56 56),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 (R u90 Z1423 90) 91),Z2346,Z3425⟩,⟨(R (R Z621 u5 5) u9 9),(R u91 Z1585 91),Z2487,Z3710⟩,⟨Z785,(R Z1869 u116 116),Z2837,Z3925⟩,⟨Z1114,Z2124,Z3193,Z4065⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R Z1494 u89 89),Z2370,Z3458⟩,⟨Z678,Z1614,(R (R Z2641 u116 116) u123 123),Z3759⟩,⟨Z805,(R u37 Z1907 37),(R Z2911 u116 116),Z3953⟩,⟨(R u71 Z1165 71),Z2207,Z3245,(R Z4091 u50 50)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
