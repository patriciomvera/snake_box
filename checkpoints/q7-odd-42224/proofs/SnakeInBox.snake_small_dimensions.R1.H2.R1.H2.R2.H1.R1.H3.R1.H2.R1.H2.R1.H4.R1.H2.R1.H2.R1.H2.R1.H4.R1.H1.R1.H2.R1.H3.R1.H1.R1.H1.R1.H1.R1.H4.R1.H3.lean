import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1856964 : Store4 := (node (node (node (node (node (lf 1335429) (lf 128108608659625) (lf 1335429) (lf 1335429)) (node (lf 125905424130181) (lf 3440961) (lf 125905424130181) (lf 125905424130181)) (node (lf 1414164371881812010) (lf 126455917625396) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 122060287959190)) (node (node (lf 1695889) (lf 1941613) (lf 1695889) (lf 1695889)) (node (lf 15637749927) (lf 1835143) (lf 15637749927) (lf 15637749927)) (node (lf 35738356244535) (lf 1695802) (lf 35738356244535) (lf 35738356244535)) (lf 136904298930389)) (node (node (lf 117110136316053) (lf 1040505) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460905) (lf 10201579544) (lf 12953460905) (lf 12953460905)) (node (lf 117111747289221) (lf 16644595832) (lf 117111747289221) (lf 117111747289221)) (lf 14832738461)) (node (node (lf 35736342732825) (lf 3416479) (lf 35736342732825) (lf 35736342732825)) (node (lf 16711606453) (lf 136350717116456) (lf 16711606453) (lf 16711606453)) (node (lf 15906611405) (lf 14228111444) (lf 15906611405) (lf 15906611405)) (lf 131407277777095))) (node (node (node (lf 1597603) (lf 136904835915977) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855906) (lf 3514795) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738222026781) (lf 105565330604086) (lf 35738222026781) (lf 35738222026781)) (lf 48934106603545)) (node (node (lf 11879456905) (lf 1941709) (lf 11879456905) (lf 11879456905)) (node (lf 11678343330) (lf 92369177608216) (lf 11678343330) (lf 11678343330)) (node (lf 1581121) (lf 15301640250) (lf 1581121) (lf 1581121)) (lf 136904298930377)) (node (node (lf 118209782161559) (lf 1040487) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328817643540) (lf 15033663516) (lf 169328817643540) (lf 169328817643540)) (node (lf 8412670172895966150788) (lf 126457259802696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1013431976714764496)) (node (node (lf 123708011454617) (lf 3408153) (lf 123708011454617) (lf 123708011454617)) (node (lf 12282306713) (lf 13892943916) (lf 12282306713) (lf 12282306713)) (node (lf 1958095) (lf 136353804124246) (lf 1958095) (lf 1958095)) (lf 1071984270166769830))) (node (node (node (lf 13221798021) (lf 15638241481) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 3482023) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738221977629) (lf 15033876534) (lf 35738221977629) (lf 35738221977629)) (lf 123709622509781)) (node (node (lf 29139004497941) (lf 15906480301) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 105563317338136) (lf 16040468655) (lf 16040468655)) (node (lf 1630403) (lf 13893107776) (lf 1630403) (lf 1630403)) (lf 1810525)) (node (node (lf 10330573015638421454868) (lf 843831) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12685058197) (lf 98967321215016) (lf 12685058197) (lf 12685058197)) (node (lf 1646665) (lf 15302516836) (lf 1646665) (lf 1646665)) (lf 1603340847951945796)) (node (node (lf 1351717) (lf 3408169) (lf 1351717) (lf 1351717)) (node (lf 16711688373) (lf 11543756844) (lf 16711688373) (lf 16711688373)) (node (lf 15101206729) (lf 16644833400) (lf 15101206729) (lf 15101206729)) (lf 57731273498665))) (node (node (node (lf 40134926082057) (lf 128108474212521) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 11275395112) (lf 1384489) (lf 1384489)) (node (lf 12685058221) (lf 12214845494) (lf 12685058221) (lf 12685058221)) (lf 136904298930391)) (node (node (lf 117108257235091) (lf 130857723297968) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605737) (lf 15033630744) (lf 35737416605737) (lf 35737416605737)) (node (lf 125907840344261) (lf 136352327729216) (lf 125907840344261) (lf 125907840344261)) (lf 15101305037)) (node (node (lf 10805780629) (lf 16712007896) (lf 10805780629) (lf 10805780629)) (node (lf 12282290327) (lf 13892911144) (lf 12282290327) (lf 12282290327)) (node (lf 14027432133) (lf 117661971955796) (lf 14027432133) (lf 14027432133)) (lf 129757943210180)) (node (node (lf 55528894341157) (lf 3473717) (lf 55528894341157) (lf 55528894341157)) (node (lf 16711688345) (lf 109963242962996) (lf 16711688345) (lf 16711688345)) (node (lf 120960776315076) (lf 15301853284) (lf 120960776315076) (lf 120960776315076)) (lf 66527500509225)))) (node (node (node (node (lf 1597573) (lf 16712016103) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 3473749) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548349) (lf 136351522422836) (lf 1548349) (lf 1548349)) (lf 118761685827734)) (node (node (lf 1695919) (lf 1941733) (lf 1695919) (lf 1695919)) (node (lf 15637749925) (lf 15301927012) (lf 15637749925) (lf 15637749925)) (node (lf 69823350956091) (lf 14227767354) (lf 69823350956091) (lf 69823350956091)) (lf 123709622493337)) (node (node (lf 117110136348821) (lf 991335) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 100066027552796) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 125908377182341) (lf 1597566) (lf 125908377182341) (lf 125908377182341)) (lf 123710025162911)) (node (node (lf 123705863954589) (lf 3482023) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953510057) (lf 11275321384) (lf 12953510057) (lf 12953510057)) (node (lf 1712335) (lf 15034138710) (lf 1712335) (lf 1712335)) (lf 131407277777063))) (node (node (node (lf 873787397950718084) (lf 136904835915945) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 3391845) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 33539064504365) (lf 109963377180726) (lf 33539064504365) (lf 33539064504365)) (lf 66526426865737)) (node (node (lf 11879587985) (lf 1941677) (lf 11879587985) (lf 11879587985)) (node (lf 103915728511141) (lf 98966247473176) (lf 103915728511141) (lf 103915728511141)) (node (lf 11806208975238779502624) (lf 15435874362) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 136904298930329)) (node (node (lf 118209782145171) (lf 1040471) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347742228) (lf 126454307012636) (lf 169328347742228) (lf 169328347742228)) (node (lf 127008023060679) (lf 136352864600136) (lf 127008023060679) (lf 127008023060679)) (lf 1013431976714698912)) (node (node (lf 7084274890716363292816) (lf 3424537) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16711606441) (lf 117659287601196) (lf 16711606441) (lf 16711606441)) (node (lf 123709085556937) (lf 14362329174) (lf 123709085556937) (lf 123709085556937)) (lf 127558852591782))) (node (node (node (lf 1122439) (lf 15638241449) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 3449251) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559221) (lf 125356540198966) (lf 12953559221) (lf 12953559221)) (lf 119311441764553)) (node (node (lf 46731190542357) (lf 16040911023) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 109961363914776) (lf 16040452263) (lf 16040452263)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (lf 123709890928845)) (node (node (lf 10330573011789929414664) (lf 712759) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103915996881045) (lf 100066832859176) (lf 103915996881045) (lf 103915996881045)) (node (lf 8560262142083443769540) (lf 15436734566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1603340847951945764)) (node (node (lf 29140078370853) (lf 3424553) (lf 29140078370853) (lf 29140078370853)) (node (lf 16711590057) (lf 100067638165556) (lf 16711590057) (lf 16711590057)) (node (lf 15101206673) (lf 1835134) (lf 15101206673) (lf 15101206673)) (lf 66527500738633))) (node (node (node (lf 6198790635083801870468) (lf 16712016073) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920940892388331929636) (lf 1105978) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12685058205) (lf 12885426234) (lf 12685058205) (lf 12685058205)) (lf 123709622509721)) (node (node (lf 117108525670547) (lf 130857723101360) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 125354526933016) (lf 11879702701) (lf 11879702701)) (node (lf 112713432342661) (lf 12885934144) (lf 112713432342661) (lf 112713432342661)) (lf 15101304989)) (node (node (lf 103914654638229) (lf 1941693) (lf 103914654638229) (lf 103914654638229)) (node (lf 104465886920854) (lf 117659019165736) (lf 104465886920854) (lf 104465886920854)) (node (lf 14832738501) (lf 15034122324) (lf 14832738501) (lf 14832738501)) (lf 129757943210148)) (node (node (lf 125905424130211) (lf 3506485) (lf 125905424130211) (lf 125905424130211)) (node (lf 16711491737) (lf 13893009460) (lf 16711491737) (lf 16711491737)) (node (lf 120960776315028) (lf 136354877866086) (lf 120960776315028) (lf 120960776315028)) (lf 15638257893)))) (node (node (node (node (lf 1335443) (lf 15638257865) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 3490133) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738222026805) (lf 12080627764) (lf 35738222026805) (lf 35738222026805)) (lf 1777753)) (node (node (lf 927837191354318982) (lf 15906676941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (node (lf 69823350956087) (lf 14362001466) (lf 69823350956087) (lf 69823350956087)) (lf 119311307448473)) (node (node (lf 6641530511650192507012) (lf 991319) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 10469457948) (lf 1482805) (lf 1482805)) (node (lf 7822338331541218279556) (lf 117661166649416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 123160269275294)) (node (node (lf 123705863954585) (lf 3514795) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953510041) (lf 100067101294636) (lf 12953510041) (lf 12953510041)) (node (lf 1695943) (lf 125358687682646) (lf 1695943) (lf 1695943)) (lf 128108608413863))) (node (node (node (lf 13221568645) (lf 128108608430249) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855876) (lf 3457381) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 33539064504349) (lf 13893025846) (lf 33539064504349) (lf 33539064504349)) (lf 48933972287513)) (node (node (lf 10134659219) (lf 15906676941) (lf 10134659219) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 100065759117336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12953559201) (lf 16643981370) (lf 12953559201) (lf 12953559201)) (lf 136903761928345)) (node (node (lf 118209782210711) (lf 1040439) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387141674136010772) (lf 136349911810076) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 7896134315035445444742) (lf 13422805064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1013430876934635680)) (node (node (lf 11208532131) (lf 3490073) (lf 11208532131) (lf 11208532131)) (node (lf 16711606425) (lf 15033794604) (lf 16711606425) (lf 16711606425)) (node (lf 14027432137) (lf 15302656100) (lf 14027432137) (lf 14027432137)) (lf 1908841))) (node (node (node (lf 1368199) (lf 136904835899593) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 3416479) (lf 127005875298467) (lf 127005875298467)) (node (lf 12953559213) (lf 126456051843126) (lf 12953559213) (lf 12953559213)) (lf 136903762043093)) (node (node (lf 46732801155093) (lf 131407076245678) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 116558433779736) (lf 16040583343) (lf 16040583343)) (node (lf 55531042054213) (lf 15033958464) (lf 55531042054213) (lf 55531042054213)) (lf 15101305045)) (node (node (lf 10330573015638421438472) (lf 2039929) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 103366241058964) (lf 11274764328) (lf 103366241058964) (lf 103366241058964)) (node (lf 8560262142083443769480) (lf 16644694136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1603338648727093284)) (node (node (lf 55528357437477) (lf 3375413) (lf 55528357437477) (lf 55528357437477)) (node (lf 16711590041) (lf 12080070708) (lf 16711590041) (lf 16711590041)) (node (lf 1531274456747122708) (lf 126459138850916) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 66527500738601))) (node (node (node (lf 1302673) (lf 16712016041) (lf 1302673) (lf 1302673)) (node (lf 10920940892388331913224) (lf 1597575) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12684992669) (lf 1597498) (lf 12684992669) (lf 12684992669)) (lf 136903762043081)) (node (node (lf 117110136283283) (lf 130857454665904) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702697) (lf 126454038577176) (lf 11879702697) (lf 11879702697)) (node (lf 125907571875973) (lf 1835203) (lf 125907571875973) (lf 125907571875973)) (lf 14832804045)) (node (node (lf 14966595743) (lf 1810621) (lf 14966595743) (lf 14966595743)) (node (lf 12282405033) (lf 15033761832) (lf 12282405033) (lf 12282405033)) (node (lf 15906480325) (lf 126458065109076) (lf 15906480325) (lf 15906480325)) (lf 127558718357668)) (node (node (lf 125905692565667) (lf 3522869) (lf 125905692565667) (lf 125905692565667)) (node (lf 864791196094234776) (lf 117659824472116) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 120960574849172) (lf 15436071014) (lf 120960574849172) (lf 120960574849172)) (lf 136904835916005)))) (node (node (node (node (lf 1597587) (lf 15638257833) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3539285) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222026797) (lf 12214288438) (lf 35738222026797) (lf 35738222026797)) (lf 48934106603593)) (node (node (lf 10805715081) (lf 15906676909) (lf 10805715081) (lf 10805715081)) (node (lf 11678351531) (lf 1106046) (lf 11678351531) (lf 11678351531)) (node (lf 105565935485086) (lf 1835066) (lf 105565935485086) (lf 105565935485086)) (lf 136903762026649)) (node (node (lf 47832447000599) (lf 991287) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328817643556) (lf 117658213859356) (lf 169328817643556) (lf 169328817643556)) (node (lf 8412634141899923931268) (lf 15034024008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 122609909481630)) (node (node (lf 123705863905425) (lf 3547567) (lf 123705863905425) (lf 123705863905425)) (node (lf 16711688375) (lf 11543199788) (lf 16711688375) (lf 16711688375)) (node (lf 1827023) (lf 126458199326806) (lf 1827023) (lf 1827023)) (lf 130857454854342))) (node (node (node (lf 13221666949) (lf 16712016101) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 3539301) (lf 1368103) (lf 1368103)) (node (lf 35738221977645) (lf 117659958689846) (lf 35738221977645) (lf 35738221977645)) (lf 66526426767385)) (node (node (lf 1220629) (lf 15906676909) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 10201022488) (lf 12819243183) (lf 12819243183)) (node (lf 1614019) (lf 1032250) (lf 1614019) (lf 1614019)) (lf 8265118743802991411352)) (node (node (lf 1253401) (lf 843863) (lf 1253401) (lf 1253401)) (node (lf 12685058213) (lf 10470015004) (lf 12685058213) (lf 12685058213)) (node (lf 8486430125394151096454) (lf 14362992726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1876069)) (node (node (lf 93469629776035) (lf 3522841) (lf 93469629776035) (lf 93469629776035)) (node (lf 12953493673) (lf 136350985551916) (lf 12953493673) (lf 12953493673)) (node (lf 15101206733) (lf 15436873830) (lf 15101206733) (lf 15101206733)) (lf 66527500755045))) (node (node (node (lf 1630343) (lf 136904835899561) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 3383707) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559197) (lf 136351656640566) (lf 12953559197) (lf 12953559197)) (lf 123709622509769)) (node (node (lf 46732801187861) (lf 130857723298000) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 117657945423896) (lf 1450033) (lf 1450033)) (node (lf 117111747322053) (lf 126456722931776) (lf 117111747322053) (lf 117111747322053)) (lf 123709890928797)) (node (node (lf 88520954929301) (lf 16712016089) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 13087604776) (lf 1499191) (lf 1499191)) (node (lf 13826097346) (lf 1695870) (lf 13826097346) (lf 13826097346)) (lf 128108474179749)) (node (node (lf 55528894308389) (lf 3391797) (lf 55528894308389) (lf 55528894308389)) (node (lf 16711688361) (lf 105565196386356) (lf 16711688361) (lf 16711688361)) (node (lf 1531272257522401300) (lf 136354743648356) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 57731139051561))) (node (node (node (lf 1433745) (lf 136904835670185) (lf 1433745) (lf 1433745)) (node (lf 11879653543) (lf 1695879) (lf 11879653543) (lf 11879653543)) (node (lf 864795044384964764) (lf 13422362682) (lf 864795044384964764) (lf 864795044384964764)) (lf 123709622493385)) (node (node (lf 117108525703317) (lf 129757943038128) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686313) (lf 136349643374616) (lf 11879686313) (lf 11879686313)) (node (lf 125908377247941) (lf 15302418532) (lf 125908377247941) (lf 125908377247941)) (lf 14832803997)) (node (node (lf 1318945) (lf 15839494332) (lf 1318945) (lf 1318945)) (node (lf 12282405017) (lf 126455112319016) (lf 12282405017) (lf 12282405017)) (node (lf 13758931085) (lf 136353669906516) (lf 13758931085) (lf 13758931085)) (lf 129757741613220)) (node (node (lf 125906229469349) (lf 3359035) (lf 125906229469349) (lf 125906229469349)) (node (lf 1116998272785121432) (lf 15033860148) (lf 1116998272785121432) (lf 1116998272785121432)) (node (lf 122060287959238) (lf 16644030584) (lf 122060287959238) (lf 122060287959238)) (lf 128108608659657)))))
set_option maxRecDepth 524288 in
private def p1856964 : Prog := (q (q (ReplayFast.packedGroup 6 0xd5c0ab81f302e604fc1bc405f80be0d5c1a1801d06c20e0c0ab816b06fe026c1b9417386860d5c0ab81ed03e60f541bc416b80be0d5c1a1801d06c20e0c0ab837300c604e60c8824506d5033e0d1806281370684031c1cd02b205e200ec01d06fe033c1a6806306e606a40d6401d8272026c067834d00c60d0c1ab81570516096c12e811906e605ac1b98357003a08141c0401d846e08fc05880c3003a00ac0b981cd032e071a0d6c25901c208240e8418b84a60c6209cc063071203cc1bf40fb845a04e410881d881ab0a4c13940cf86860d5c0ab80d506f208b403181f906fe033c07d412183f6076a067c0cf03b607ec1c040fb86860d5c0ab80d506f208b41e140d580c603540f981f701f60dfa06ac12101aa0dfc031834306ae055c07a82c1006608a40fa412181aa0dfc03180fb031603541bf806306860d5c0ab832f00ea0bc411880e101ea03c418c82c1067604840d6418b81aa0dfc09a806304860984138828b0226046419d80f305e203d417180b90582006404e40d5848e0c640c5813500c603540388265019e018c1a1835702ae037c160803304520b3c0e0825e84cb0a0c0ea40d5848e0c641c482e3031604d41a1835702ae0354144825b04c90356031802f01aa037c08d82c100660b3a1c4c06301ba0f22145c34306ae055c144c22907890a1600f812684cb018c1e2826505070a34131828302ed099608c82f100ea0752121c28b03a907e604d833b00c60d0c1ab8157065e038407a80f306320b041718121045206b401981f5859e070408d825e835b00640c683c50206046c08c82cf05e2018405c838700a905b614a827081f703cc171409b80c60d0c1ab8157022608a41e1406386860d5c0ab822903ea0cec197834306ae055c182806306fe0f3c04d837902da00dc01a82cf0582070412f811d05e201e4063827704f209841318271051a03ec1a68135035a07e412c41ad85e201e40f681d481f706b407d825905c603b410480b9063202441be416d865e0d0c1ab8157060a018c1bf83cf01360de4064827b04ca0a141b9816d04b20ebc1a680c904f2098c1468243043a0b8a121c13503da01dc0ea421984060df20fac34306ae055c1e5806306fe0cbc1a1835702ae0c141e781f5059e00dc064827b05120a1412f812d06e605b410ac16f039905b612b81a902da0d320fcc1ab06e507d60e0811704bd026e031837f060a026c01a82c106e606ac076839903a30c64128837c81370dcc182809b018e018c1bf827b04ca0a14086834d041e05b612c81f9030a05da086c1a9042a096204dc06306fe01c410781da811f063400c805480c70d0c1ab810d0382018c19d811701070d0c1ab83b880c70d0c1ab8157045207441a18357021a0704182824506d6055c1c4827704c209c410c806307420b8c17880b9011e07b40fa83d30105023e04d8243011e0df40a5820503d5018e031820d0701018e1ab82a706e605b40cb83ad046e08fc03183bc84330d0c1ab81c100e20e84178807304310e26197810506860d5c0e083bb07b601c41c4821980f20b8c1bc821903b507460e8838184860df20e8c10d03a20c120fcc133026a0f420e8c34d065e091c18c83d7067607440f681fb06f204d41c08077040e0b8a0e8c18b06860d5c0ab832f03a207cc0fc837905c608b40ed81d900e204cc1dd827b04ca03a414282c1046700d40bb41d183160d0c1ab81c1065e07441198379026a0e0403c83db85e20e8608e825e87030e841dd4233848a0dac1a1835702ae0cbc0ed81d900e204cc0ac83bb04f609941428177006a0b0411b823307010f5e1a183570382045c1dc41d1865e0d0c1ab8157044208b411883cf06f20bc409a8079070a0742086c305065e0d0c1ab8157059e043401b80c904f60994142824306fa0f5c1a6818b02ee04cc09a8379045a0f660fd81d887af09141b5820502960d0c1ab815703d6079c059822902da08fc1eb8153032e0dca1ebc357054e056c1b98197075a00940e443d5845a07621e9c13903b10ede1a18357076d0f460ec8378879f0d5c1a18103021a042c16782f1038208c412f43bf86860d5c1df8156879b04fc0ef43cb83720dca0fac1ed03ea076c1bc426d851209b21e4c24706310e1e095838704d50e061ab82a706860dcc1c0838d033607321e3c10b07110e36032838c878b0d5c1a183c386e60f061c0825e819b052c0ff81ea812307c4048809a811b0ee40ad8156811300d4066408381120004046402580ba00ac012407d810601f400540bd82f204fc0ab406780ce02f411f43bf870604dc0bc43bd805602c4012404980920e9a1ddc105018d0ee612f83b78452055a1dac03501910e161c280c687670c0c03b8376876306fc0bd43af843609621d6c16b03990eae08282ae87370464115825e817f02fc1cd406b8392073402e806a875306a412c43a78296060a1d2c1ef03a90e8e06583a1870a075205ec0bd00490a5614a828a873f088c0ed439d8706097a1cdc22b047d0c760a581ea85370c7414d800a8183030411e439983fa09621cbc20304b106de0db817a872b083c12c439383420e460da817a84fb099c13e438f839609ea1c6c06700490e2e03881da871301cc0634227844e076a0e5c265050905ce0b981ca870f0a4c140438584f20a46148828c870706f40ab43818372055a0e0c1c102ad) (ReplayFast.packedGroup 6 0x8840b18169018207b419080ef05f601e4085838503a5022e103808a813b01dc1c2801c813700d40ba40978522025a048c0d503e902360fb809c80570894015408b82ca05a40f4406b840201aa014c21b0051005e00b81e28113088c1ec408586aa051203ec01700f90016002832c808f021402381d880a3024c0284083802e026a040c113065a048c19c407b844602340ef406783220e42006c00d00cd00de0fb803680d7020403d80bf03d5017e0c881b5014d01661aa822d0289014e1aa814c80a3083418e40478056006a021c19502f500a60d4817102a605540068013004e00a402f81c68083010c0db4037826a0142019c21b0751001600283268057083c0ec8159047e08dc0588082803f086c0a7401d80ee068a002c321028e06e40e08321028e0074191800502260bd408b82c5006e06e407c80f701ce04b415782d5060e022413d826d042a06140cc81a9064a0c7c023801900a500760028321034206d400e8147021a04b40314005800a0c840be401d864205e40ae8146800b0c8400e810d00660c8c0d081b502f605e412c814701a205040af815900c6016402d806b008a047c00f802b000a02a405680a3011500ce086801d06520c6c019804105ea03cc08c80e105aa0b9c18380750172080c195809104e2086c14a816d063d0106020810c80a300d40f04041808207b4081807704360c7c09a838503a9010610e82d480670ca4086803307520c7a019c1dd064a00cc0d582ae8067061c09a811d058a00cc0308177050e0104047805105aa011c0758306823b040c08d811d05ea0b9c03c81a4821b0c840f8401d83ae0c8c08682d5042e0774192824b0039075e0d081b503ca05e40eb8258821b07cc081820f03b607640388133021a0bd40f780ed04b20abc0c281a483df026407e81ab835609620f2c32103de0f340a3407f80fe0792092c223011a0762086c1f302360b1408c82e702260c6c081801d021a0c7c07a82af024a03cc16a4125817207e409280e1060d07e60478061070d07d6140812a83e70c840f781f1828e06e412f41ef864208b40a341e584260e7a0f1c2590406086c03e41e180ee0e8a053c17902f6003c05340b380ea00fa00ac1eb03ce02cc00a41dd833209620e3c17103520732047c03300c2023a0c4c04b074d05de0c48176838b090401641c18452097a069c22306a208a4004800301a502260818115011201cc173403d806a00f20d9c24d05a5033e16c80ce835b04d411940cf8006002400380ce834f092c1b4418b84f204d40c541a5811209ec0e58232809b01340c1417382e60bf20d1c1f103a5063e0cc833483170a440ea417d8452051a05dc0610591013602680bb02fd05ce125802c82db07dc09a81d4828f000c0a3416b86aa097c0a6c229028b000c0a2414986aa05340a440d3800e034a0b0c33504a60944199833702af06641cb414f833a09620a6c25f0462000a0a4c25f046205120a3c009000e0a6a0a2c009000e04ba09cc1fd03ba076c0ae801a813b01d404e400b8542002a097c2a5025d034e15180d2819f0a640674131853e04c205fc017017d026e0b2809a80fb059403e4131853a055a004c00902ad000e0018156800f001c0ab400b867a002a097c3410015034e19f800a819f0b5c00540bf8262002a05ec12f0015017e02e805e811b04bc04640638366018a04bc1ef03a500960b38024803704bc0a240138026006a00ac015012d02ee0b381c4814f04bc0a3409b82620532041c169046901f6098814e80d30a5c13f4065855201dc15d405f80be0192033c12f0291019611f816102ad017e097813102a501760b481630479015e0c5836a80ab03241c78174807f07c4048816d03a500f608280c880730a4c135402d86ae0d0c00e836107060dcc0168379007e02f2016c37306ae0d0c00e8361070600b40bd839300ad00b61a18357003a0d841db839d007a0dcc01c838302ae0a9c03283bf02f2018c0a0815900b601140e4802d00ba071c0c1814f00aa0dfc12c812d0416079403580fd050a036a02ac2a7003a0d840178065077e0d5c1a18039076e0e740ab838306e6018c02d803d02f20504022802d02b2072402e81c70306053c099834d060a0cbc1e782c100be063c04d80c904ee09e4130826304d20a3402a801905c6075403c82f1040e02fa032c373003a0d8401fc1a100ad00f61b9803906ae0d0c00e83610706055c153822902de0f04089811b023200fc0bc817b00c601ac0a0803d01a6007c015800b014e08fc11d806f03c608d201fc01d06c20dcc1a1835702ae08a41e0803f00af04e41bf404184ce09ba01fc0d1072500e61ab8343003a0d841c1815700720cec1b98069019d00e600e8361025200e41bc805706fe069c07682590632094410c403980820d5c1a1801d06c20e0c0ab82a7045a04fc1ce817d03be00fc01c807d023d015e020830500ce0b8c0948357068600741b0838302ae0cbc1538077077609e4131828d0106096c1b9816f0346033c0e4817902f6016c02b838d00ca04cc08f80bb038e0e9411f823b030607841be406786860d5c00e83610706019c12d808280cf05ac1ab8343003a0d841c18157054e0dcc0b781a3019e07240bd805700ca019c0e38207029e060a020c357068600741b08383008205ec0d1837282d700741b081a5077d026e00e83610686)) (q (ReplayFast.packedGroup 6 0x7407081a1036a00ec014839b007a05ec06780d1038100f600c803d00c204240208253062600d4172404186ca00d4175403d85860944165403b8342010200ec04f004206bc1cb801c806b02e4048808c8057001c07582f2805306841cb4025832a0132010c0e10042009200dc0070605005e003824d002e0c0c15f80df062d005e1268017055603b4179401781ea0384156401382460012004c1b50011000601480008023013c00b40018026083c11180550106076c0ec8011003605bc015823f000202ac01180868053083c111805501c2000402381da802f06a400b8028804f009c0b540038452000a00ac3970601000604180008027083c009400183fa00540f5800100da04e2007c1a706fd002e0b98007838a001c005800f057e0dfc12680e5062d002e003800f001500ce1b9824b06c5002e07c80e70015008e04a81ea800f001c011837f0063093418b4023804a008c010c157004100960e88249049a0c52011c373049a0c42010c057049a092c187400b858209341564007801e001c07580e9057d001e005833905c200c400782bf06fe092c1b4824906f6035c062802100460ddc1d980c704f20a44003835f02da0d2c0cd8048800f0dfc12583690492001c0fb805a8047003c15f824b06d2066c124837b054a073c011803302a2088c04481fb0242004400d81b902de08fc0e681c9046e02c40124033836a00be017817880630dc4005c00b001e03b416082b10062092c1d582b70086077415981ed03fa0aec0328007018e062c15a401d803a0924125836680630b0412482bc8017003c07682b8801306f40014007836a064401a4003800e000c004800a805f050c09f8131000e002405e401d86fa093c1b54013803a0492001c01d0005001e00e800680130074004400f805a003c019824100260b84124837b04960da4126831700a20d2c0c680e30672001401e827b039608cc0d6813306ee080402c81d8801f0904019824b06d20d7c0188191005e0924126805b02a20c5c1bd801305c2013c06280e306720084064800504ea048c0348101014a06d40b58191040e003c0bc806701260114025803b0302036c08f81c3024e08ac05a80af047101160da8191025e0114035806e806309040198370801f05e4007817a805f00bc01883b1059900ce02e824d0066092c1878199062101760198013049601740cc80eb05b50176075801305b900ce009824b049a09240198315061e0b4c10581dd049a0c44019c01304920e5c07582de802700cc120805f06ee03141d9824b00260da4126824900b6018c0fb803503220dc201ac179006a05ea02dc3690696064c02e803f836a022c0bc4035805e04cc1d14033802600cc125824d049201c401f8203006900fe01f8332806b016c01a4071862a039c19b4063836a0dc202fc24100be09241bd8013011204fc042405f80be00cc009824b066606541248337049a0c240fe8017030603640f5405f8026092c126824901ce0c5418781fd00b7065412c4013802600cc125824900b60cdc199818f072d016e124824d0496004c02d803501ce080c0ee831080b7039c18a403581ce0c3a009c24106be0dc412080330672004c177811500b5004e01a807301960904126831704960da4124837b04f6072c00983770046063403a402386ee0da41bd834b0046065c0ff8095031204bc02c813d03b1004e04c804f006e004c1a5405b8292009e0dc80848027052c0cb820502e201e404281550276056c1d680270025015610781dc8087052c014403380aa092c124809700b60d9c1b781dd0066083c1ba40338492092c02d804306de0d9c0ee81ed033201dc065827905220754099817906ba00dc0194043805e00d4021405b8496016c1cb805f06c606840d48359068a00dc044836480bf06640ca819d06b60d1c01b808906d9016e0998397030a016c0cc8195033a0d6c1a38035046600dc143836d04fa07f41da80cb021e01c411382ec80b700740c2824b06c606840d48359068a00d41198037050e0d9413e83b50196040c038807a808b019c02f800f02ba018c022805b04bd025e0948099009e031407f408b826e021203cc20502e2054a03ac2330266022202ac241036201e40c2805506e206d40dd835f01160b3202ac1850362092c124809706de0d8c0ca819d06b60d1c01a809b00aa00dc143810f06da09f403a82ec812f06140d881a1033206ec1ac82c7011700d4045407980f206c40dc81b5037609241208085012e00ce1cb80330691025e1cb835d059600d40c6808b8222015203cc24904820dbc1cb837080eb07f4065822f071501761bd8369062e0d2c0a5804c80870d9c021835c807f06541cb402386f60da41a580cd06ed00860828004803b008400e816302d208dc10183530046093c1a740238042095c0b2816702fd007600e802186aa09041ab401d81a60174110822b05d20084101802301c20d4c12a82fb003a0a3c13e83c70009008e101835305d20c8401182fb02160272011c2e9004602e4078833080470c3405982e880430ba403a80990442008c010816302d208f405b80c301ce0c3403c803f06a501e60b2816903cd017611582d900f2028404f805c80f30ba4045835301a601e4128830c80f30c840518331020e022c1a9822100f2037417d80eb018e0d5404b827880f301e406e82fa8147) (q (ReplayFast.packedGroup 4 0x954182800105ee039c12682f2800700b40018008800b001412083388017097c0dc800b001a0cd40008372801b002c1b8800701e20bfa005c24106e5002600382f701c20584184400584820006001837100060014000819f007d00160008003000a03ec0424005800600c400183710002000c00481710492003c002837a8013000c0008371032e003a002c14b03120814011815302aa04bc09d800c8007000400f8033000206a4001821f04b1000e0008011002d0006000801b00020dc40008027000600041a580170206020408c811b05de0b34030800500fe0b8405c812b050200e4047835f036a064401740058002005c1a58081000a0464177811b059a01841bb800b05c20934004400b8032004a004c0dd062d000e00780018002000c126802a800703cc000c0030002002c02a800705fd000e0018009000e0b42004c0e10365000e0008017009e04a4004800b000606541cb80fd00fa0092001c00b0012005c001836d06b600dc17f400b8012002a009c1070069002e12680e10621002600081990042001c12480148007001c17c40018006002c00080e106c6094c1884001800206841ca40038026005c002800b00060d1407082530615000e00e802905ba006400180bb06da0b24084803505da00241cd4003837e046c001825e8053) (ReplayFast.packedGroup 1 0x2d0006001400181c500a602140058113000e0004181400384aa000c07880070003))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1856964 : (runProg 5 (evenMask 217) (s1856964,get4 s1856964 0) p1856964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h59 h92 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u71 := Z301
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
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u69 := Z3894
  have good : Claims4 f s1856964 := ⟨⟨⟨⟨⟨(R u65 Z22 65),Z2677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,Z3616,Z906,Z906⟩,⟨(R (R Z1469 u25 25) u61 61),Z4029,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 Z322 71),Z2753,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 Z1005 92),(R Z3926 u48 48),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z1554,(R Z4055 u93 93),Z1554,Z1554⟩,Z2261⟩,⟨⟨Z482,(R u59 (R u57 Z3000 57) 59),Z482,Z482⟩,⟨(R u120 Z1226 120),(R Z3959 u127 127),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1756,Z4098,Z1756,Z1756⟩,(R u126 Z2375 126)⟩,⟨⟨Z770,Z3331,Z770,Z770⟩,⟨(R u92 Z1424 92),Z3996,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u101 Z1939 101),(R Z4139 u127 127),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2626⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2681,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z912,Z3763,Z912,Z912⟩,⟨Z1503,Z4035,Z1503,Z1503⟩,Z2227⟩,⟨⟨(R u71 Z366 71),(R u126 (R u120 Z2793 120) 126),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z3940,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z1606,(R Z4059 u93 93),Z1606,Z1606⟩,Z2266⟩,⟨⟨Z529,(R u59 (R u57 Z3010 57) 59),Z529,Z529⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z3973 u48 48),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1763,Z4109,Z1763,Z1763⟩,(R Z2482 u128 128)⟩,⟨⟨Z803,Z3433,Z803,Z803⟩,⟨(R u92 Z1428 92),Z4007,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z4144,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z2685 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,Z3830,Z926,Z926⟩,⟨Z1512,(R Z4043 u48 48),Z1512,Z1512⟩,Z2250⟩,⟨⟨Z452,(R u126 Z2799 126),Z452,Z452⟩,⟨(R u71 Z1165 71),Z3945,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4069,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2329⟩,⟨⟨(R Z569 u28 28),(R u59 (R u57 Z3014 57) 59),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1326 92),Z3981,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z1818,Z4121,Z1818,Z1818⟩,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z864,Z3509,Z864,Z864⟩,⟨(R u92 Z1433 92),(R Z4016 u127 127),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u120 Z2054 120),(R Z4150 u48 48),(R u120 Z2054 120),(R u120 Z2054 120)⟩,Z2651⟩⟩,⟨⟨⟨Z161,Z2689,Z161,Z161⟩,⟨Z970,Z3900,Z970,Z970⟩,⟨(R u126 Z1544 126),(R Z4049 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2255⟩,⟨⟨Z470,(R (R u120 Z2907 120) u128 128),Z470,Z470⟩,⟨Z1193,(R Z3953 u48 48),Z1193,Z1193⟩,⟨Z1750,Z4076,Z1750,Z1750⟩,(R u126 Z2369 126)⟩,⟨⟨(R u92 Z584 92),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1375 92),Z3989,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u101 Z1932 101),Z4132,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z882,Z3568,Z882,Z882⟩,⟨(R u92 Z1439 92),Z4022,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2164 u105 105) u122 122),(R Z4157 u127 127),(R (R Z2164 u105 105) u122 122),(R (R Z2164 u105 105) u122 122)⟩,Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2678 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z3712,Z909,Z909⟩,⟨Z1500,Z4031,Z1500,Z1500⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z332 71),(R u126 (R u120 Z2790 120) 126),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1011 92),Z3928,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z1557,(R Z4056 u93 93),Z1557,Z1557⟩,Z2262⟩,⟨⟨Z485,(R u59 (R u57 Z3001 57) 59),Z485,Z485⟩,⟨Z1229,Z3963,Z1229,Z1229⟩,⟨Z1758,(R Z4102 u127 127),Z1758,Z1758⟩,Z2415⟩,⟨⟨Z788,Z3335,Z788,Z788⟩,⟨(R u92 Z1425 92),(R Z3998 u127 127),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z4140 u48 48),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,Z2627⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2682,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z914,Z3776,Z914,Z914⟩,⟨Z1505,Z4038,Z1505,Z1505⟩,Z2237⟩,⟨⟨(R u71 Z368 71),(R u126 (R u120 Z2794 120) 126),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1113,Z3942,Z1113,Z1113⟩,⟨(R Z1627 u28 28),(R Z4060 u93 93),(R Z1627 u28 28),(R Z1627 u28 28)⟩,Z2268⟩,⟨⟨Z535,(R u59 (R u57 Z3011 57) 59),Z535,Z535⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3975,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1799,Z4111,Z1799,Z1799⟩,(R Z2485 u128 128)⟩,⟨⟨Z805,Z3434,Z805,Z805⟩,⟨(R u92 Z1429 92),Z4009,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2048,(R Z4146 u127 127),Z2048,Z2048⟩,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2686 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3861,Z952,Z952⟩,⟨(R u126 Z1539 126),Z4044,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2251⟩,⟨⟨Z453,(R u120 Z2839 120),Z453,Z453⟩,⟨(R u71 Z1174 71),Z3948,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1712,Z4071,Z1712,Z1712⟩,Z2366⟩,⟨⟨(R Z570 u28 28),(R u59 (R u57 Z3015 57) 59),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1331,Z3982,Z1331,Z1331⟩,⟨Z1865,Z4123,Z1865,Z1865⟩,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z875,Z3510,Z875,Z875⟩,⟨(R u92 Z1435 92),Z4017,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R u120 Z2057 120),(R (R Z4152 u48 48) u127 127),(R u120 Z2057 120),(R u120 Z2057 120)⟩,Z2661⟩⟩,⟨⟨⟨Z188,(R u120 Z2690 120),Z188,Z188⟩,⟨(R Z992 u28 28),(R Z3908 u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u126 Z1545 126),(R Z4050 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2256⟩,⟨⟨Z473,(R (R u120 Z2909 120) u128 128),Z473,Z473⟩,⟨(R u120 Z1212 120),Z3954,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1751,(R Z4078 u127 127),Z1751,Z1751⟩,(R u126 Z2371 126)⟩,⟨⟨Z690,(R u126 (R u125 Z3193 125) 126),Z690,Z690⟩,⟨(R (R Z1393 u89 89) u123 123),Z3991,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u101 Z1936 101),(R Z4133 u48 48),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z894,Z3569,Z894,Z894⟩,⟨(R u92 Z1440 92),Z4024,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R Z2166 u105 105) u122 122),Z4159,(R (R Z2166 u105 105) u122 122),(R (R Z2166 u105 105) u122 122)⟩,(R u120 Z2674 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2679 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,Z3713,Z910,Z910⟩,⟨Z1501,(R Z4033 u127 127),Z1501,Z1501⟩,Z2223⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u120 Z2791 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1023,Z3934,Z1023,Z1023⟩,⟨Z1560,(R Z4057 u93 93),Z1560,Z1560⟩,Z2264⟩,⟨⟨Z487,(R u59 (R u57 Z3002 57) 59),Z487,Z487⟩,⟨Z1288,(R Z3964 u93 93),Z1288,Z1288⟩,⟨Z1760,Z4106,Z1760,Z1760⟩,(R (R Z2432 u109 109) u127 127)⟩,⟨⟨Z791,Z3337,Z791,Z791⟩,⟨(R u92 Z1426 92),Z4000,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z4141,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2630⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z916,Z3780,Z916,Z916⟩,⟨Z1506,Z4040,Z1506,Z1506⟩,Z2238⟩,⟨⟨(R u65 Z415 65),(R u126 Z2796 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1125,Z3943,Z1125,Z1125⟩,⟨(R u92 Z1644 92),(R Z4062 u93 93),(R u92 Z1644 92),(R u92 Z1644 92)⟩,Z2269⟩,⟨⟨Z538,(R u59 (R u57 Z3012 57) 59),Z538,Z538⟩,⟨(R (R Z1314 u28 28) u58 58),Z3977,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1813,(R Z4113 u127 127),Z1813,Z1813⟩,(R Z2487 u128 128)⟩,⟨⟨(R u65 Z840 65),Z3437,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u92 Z1430 92),(R Z4010 u48 48),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u120 Z2049 120),(R Z4147 u48 48),(R u120 Z2049 120),(R u120 Z2049 120)⟩,Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2687,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z3875,Z958,Z958⟩,⟨(R u126 Z1541 126),Z4045,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2252⟩,⟨⟨Z456,(R (R Z2858 u117 117) u127 127),Z456,Z456⟩,⟨(R u71 Z1175 71),Z3951,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1726,(R Z4072 u48 48),Z1726,Z1726⟩,(R u126 Z2367 126)⟩,⟨⟨(R Z572 u28 28),Z3052,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z3983 u93 93),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z1869,Z4127,Z1869,Z1869⟩,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z877,Z3563,Z877,Z877⟩,⟨(R u92 Z1436 92),(R Z4018 u93 93),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R (R Z2140 u41 41) u58 58),Z4153,(R (R Z2140 u41 41) u58 58),(R (R Z2140 u41 41) u58 58)⟩,Z2662⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u120 Z2691 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z996 u28 28),Z3914,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u126 Z1546 126),(R Z4052 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2257⟩,⟨⟨Z476,(R (R u120 Z2910 120) u128 128),Z476,Z476⟩,⟨(R u120 Z1215 120),Z3955,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1754,(R Z4090 u48 48),Z1754,Z1754⟩,(R u126 Z2372 126)⟩,⟨⟨(R u71 Z740 71),(R u126 (R u125 Z3194 125) 126),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u92 Z1422 92),(R Z3992 u48 48),(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨(R u101 Z1937 101),Z4135,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z897,Z3570,Z897,Z897⟩,⟨(R u92 Z1441 92),Z4026,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R (R Z2168 u105 105) u122 122),(R Z4161 u127 127),(R (R Z2168 u105 105) u122 122),(R (R Z2168 u105 105) u122 122)⟩,Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2680 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z3715,Z911,Z911⟩,⟨Z1502,(R Z4034 u93 93),Z1502,Z1502⟩,Z2225⟩,⟨⟨(R u71 Z365 71),(R u120 Z2792 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z3938 u127 127),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z4058 u48 48) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2265⟩,⟨⟨Z503,(R u59 (R u57 Z3003 57) 59),Z503,Z503⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3972,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1761,(R Z4107 u48 48),Z1761,Z1761⟩,(R (R Z2434 u109 109) u127 127)⟩,⟨⟨Z802,Z3339,Z802,Z802⟩,⟨(R u92 Z1427 92),(R Z4001 u93 93),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z4142,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u120 Z2684 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z3783,Z917,Z917⟩,⟨Z1511,Z4042,Z1511,Z1511⟩,Z2243⟩,⟨⟨Z440,(R u126 Z2797 126),Z440,Z440⟩,⟨(R u71 Z1163 71),(R Z3944 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4064 u93 93) u127 127),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2271⟩,⟨⟨Z546,(R u59 (R u57 Z3013 57) 59),Z546,Z546⟩,⟨(R u92 Z1325 92),(R Z3979 u127 127),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z1814,Z4117,Z1814,Z1814⟩,Z2541⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z3439,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u92 Z1431 92),Z4014,(R u92 Z1431 92),(R u92 Z1431 92)⟩,⟨(R u120 Z2051 120),(R Z4148 u48 48),(R u120 Z2051 120),(R u120 Z2051 120)⟩,Z2649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2688,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z964,Z3881,Z964,Z964⟩,⟨(R u126 Z1542 126),Z4047,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2254⟩,⟨⟨Z459,(R (R u120 Z2906 120) u128 128),Z459,Z459⟩,⟨Z1182,Z3952,Z1182,Z1182⟩,⟨Z1749,Z4074,Z1749,Z1749⟩,Z2368⟩,⟨⟨Z573,(R u92 Z3098 92),Z573,Z573⟩,⟨Z1341,Z3986,Z1341,Z1341⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R Z4131 u127 127),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117)⟩,Z2583⟩,⟨⟨Z879,Z3564,Z879,Z879⟩,⟨(R u92 Z1438 92),Z4019,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R (R Z2141 u41 41) u58 58),Z4155,(R (R Z2141 u41 41) u58 58),(R (R Z2141 u41 41) u58 58)⟩,Z2663⟩⟩,⟨⟨⟨(R u71 Z321 71),Z2693,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1001 92),Z3920,(R u92 Z1001 92),(R u92 Z1001 92)⟩,⟨(R Z1547 u93 93),(R Z4053 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2260⟩,⟨⟨Z479,(R (R u120 Z2911 120) u128 128),Z479,Z479⟩,⟨(R u120 Z1221 120),Z3957,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1755,Z4092,Z1755,Z1755⟩,(R u126 Z2374 126)⟩,⟨⟨Z758,(R (R u126 (R Z3210 u122 122) 126) u128 128),Z758,Z758⟩,⟨(R u92 Z1423 92),Z3994,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u101 Z1938 101),Z4137,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z905,Z3589,Z905,Z905⟩,⟨(R u92 Z1446 92),(R Z4027 u48 48),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R (R Z2217 u105 105) u123 123),(R Z4166 u127 127),(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩,Z2676⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1856964 ok1856964)
