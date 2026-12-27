import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 117661166649416) (lf 286739) (lf 286739)) (lf 11585104749883086422042) (lf 141302345490593) (lf 3391763)) (node (lf 11879587985) (lf 8486430125394151096454) (lf 66527500738601) (lf 3195211)) (node (lf 10671579287) (lf 62127843385361) (lf 69826438291503) (lf 3359103)) (node (lf 58827831894059) (lf 14967070931) (lf 8389615707) (lf 14227767336))) (node (node (node (lf 13221568645) (lf 16107823216) (lf 13221568645) (lf 13221568645)) (lf 69823350956079) (lf 15369789603) (lf 3244315)) (node (lf 1237015) (lf 128107668906121) (lf 109412288176133265261609002) (lf 3424599)) (node (lf 53328528744465) (lf 5704933395) (lf 111225344864161882050265136) (lf 14228185172)) (node (lf 11879686315) (lf 68725718556749) (lf 2089087) (lf 116559775957036))) (node (node (node (lf 109960827576454) (lf 126458199326806) (lf 109960827576454) (lf 109960827576454)) (lf 175926222913568) (lf 129757741859012) (lf 3162411)) (node (lf 32437673631771) (lf 1679437) (lf 68727060930637) (lf 3391845)) (node (lf 11476983971) (lf 121510330785989) (lf 974899) (lf 1597464)) (node (lf 12819226791) (lf 139103322218653) (lf 141304359002337) (lf 12483231802))) (node (node (node (lf 1433745) (lf 131956831289446) (lf 1433745) (lf 1433745)) (lf 117111747322053) (lf 9076870067985174806694) (lf 3473729)) (node (lf 10478164982626875768844) (lf 15906480269) (lf 139104396091565) (lf 3457393)) (node (lf 15503581351) (lf 8191327264458147414166) (lf 8523800679) (lf 10469629980)) (node (lf 132503030849709) (lf 140202833862871) (lf 3416479) (lf 1597519)))) (node (node (node (node (lf 1597573) (lf 131954818023496) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 9445746397716005191840) (lf 3162391)) (node (lf 1543675923) (lf 57729796874309) (lf 62129453998121) (lf 3342667)) (node (lf 1318945) (lf 101553901350691461298487312) (lf 140203907735787) (lf 1105944)) (node (lf 837765199746654370) (lf 1810525) (lf 8523833403) (lf 15435874344))) (node (node (node (lf 319495) (lf 16913129596) (lf 319495) (lf 319495)) (lf 11732696719070832476190) (lf 8634112179769926238370) (lf 3440925)) (node (lf 10256777031044682629126) (lf 647245) (lf 16040943843) (lf 3277149)) (node (lf 123705863954589) (lf 14698586323) (lf 132507192107241) (lf 15301640199)) (node (lf 3288719403) (lf 105180088500219139439820828) (lf 14093884496544902398014) (lf 131952938975276))) (node (node (node (lf 42334217805837) (lf 139652339056726) (lf 42334217805837) (lf 42334217805837)) (lf 811075) (lf 108203214782563847118798918) (lf 3391789)) (node (lf 87421711769747) (lf 5436448781) (lf 59930162339885) (lf 3359079)) (node (lf 24741763391523) (lf 118761551708356) (lf 811091) (lf 14362001432)) (node (lf 35737416622125) (lf 1826911) (lf 141304291885280) (lf 13422362688))) (node (node (node (lf 927837191354318982) (lf 16107110512) (lf 927837191354318982) (lf 927837191354318982)) (lf 117111478853765) (lf 57731273498697) (lf 3178821)) (node (lf 14832378013) (lf 778319) (lf 130307497500845) (lf 3391859)) (node (lf 26940786647049) (lf 9076798001593970114710) (lf 17114783959) (lf 126454307012636)) (node (lf 131953275011216) (lf 8265145767599913156766) (lf 3211529) (lf 15033983072)))) (node (node (node (node (lf 1597587) (lf 14227767375) (lf 1597587) (lf 1597587)) (lf 1417373) (lf 1859683) (lf 3326231)) (node (lf 14161207443) (lf 12101532526851584983048) (lf 132506789404873) (lf 3342673)) (node (lf 53330676293663) (lf 132505178579089) (lf 140203773485231) (lf 11543085063)) (node (lf 1053944579064422562) (lf 68725718605909) (lf 208915598884972) (lf 17046683688))) (node (node (node (lf 1368199) (lf 123159530176596) (lf 1368199) (lf 1368199)) (lf 17114325151) (lf 13134568226422340206628) (lf 3178789)) (node (lf 963857191810515078) (lf 12175328519692063703106) (lf 62129722712165) (lf 3342687)) (node (lf 123156108132496) (lf 14698569875) (lf 9445818464107210014896) (lf 16107233392)) (node (lf 7449468967) (lf 123709890977949) (lf 141304358887647) (lf 109963645616186))) (node (node (node (lf 112710479126669) (lf 15033368672) (lf 112710479126669) (lf 112710479126669)) (lf 1859779) (lf 131407277777063) (lf 3359023)) (node (lf 981886983952621714) (lf 7315628109) (lf 132507057873069) (lf 3539303)) (node (lf 55528357437477) (lf 52232641470487) (lf 2023651) (lf 16107044888)) (node (lf 62125695672361) (lf 69825498701855) (lf 3195139) (lf 14362001472))) (node (node (node (lf 2214731785) (lf 17046683768) (lf 2214731785) (lf 2214731785)) (lf 8412634141899923931268) (lf 62129454243881) (lf 3227975)) (node (lf 2080595991) (lf 1827023) (lf 1957999) (lf 3219847)) (node (lf 10920940892388331929636) (lf 123709622493385) (lf 2023639) (lf 11543085096)) (node (lf 1564823) (lf 1585320401457348688) (lf 3244301) (lf 16107044931)))) (node (node (node (node (lf 4630585349) (lf 15301640271) (lf 4630585349) (lf 4630585349)) (lf 1564735) (lf 7181492323) (lf 3473689)) (node (lf 15944596496389) (lf 128106595147973) (lf 1925227) (lf 3473749)) (node (lf 35736342732817) (lf 132506252353681) (lf 62129856946257) (lf 1597575)) (node (lf 11068262641749675245580) (lf 53332555767837) (lf 17249050861) (lf 13087637548))) (node (node (node (lf 22541666230281) (lf 14228062292) (lf 22541666230281) (lf 22541666230281)) (lf 175926223028272) (lf 130307497681093) (lf 3408169)) (node (lf 1261025489527685140) (lf 1794243) (lf 68726792478765) (lf 3473761)) (node (lf 2885984291) (lf 1531274456545771540) (lf 9445818463007429755056) (lf 17046757502)) (node (lf 12819243183) (lf 139103322218709) (lf 1153061708849987774) (lf 123157785346106))) (node (node (node (lf 647215) (lf 131956697071716) (lf 647215) (lf 647215)) (lf 55530236715013) (lf 9076870068535266394278) (lf 3350935)) (node (lf 51129237020685) (lf 15906480325) (lf 139104396091621) (lf 3285391)) (node (lf 56627600613411) (lf 12617996332616565440534) (lf 2023543) (lf 94568469331996)) (node (lf 62126769446953) (lf 105785658228184424664121374) (lf 3285391) (lf 16107044928))) (node (node (lf 5436219409) (lf 98530627489893313900199942) (lf 66528037642341) (lf 3457353)) (node (lf 6375858207) (lf 62127843418185) (lf 62129856897071) (lf 3441021)) (node (lf 1400875) (lf 6376104027) (lf 8121139304) (lf 1597480)) (node (lf 67624193450027) (lf 123710025212121) (lf 3260687) (lf 16913031292))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123158724870216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 94905178124557991190806554) (lf 141302345441441) (lf 3490067)) (node (lf 14027071633) (lf 8486466157489704943750) (lf 57731139051561) (lf 3244363)) (node (lf 14966579355) (lf 62128917192721) (lf 110620845065368920025317422) (lf 3383707)) (node (lf 10994736874783114616866) (lf 14967070875) (lf 8389615675) (lf 14362001448))) (node (node (node (lf 107761535877253) (lf 983119) (lf 107761535877253) (lf 107761535877253)) (lf 69823350956063) (lf 15772475619) (lf 3277083)) (node (lf 17044108140563) (lf 8560262142083443769540) (lf 16040960235) (lf 3490135)) (node (lf 53330676293657) (lf 6107619411) (lf 13577312605488510795824) (lf 14362001415)) (node (lf 11879686285) (lf 51132995575837) (lf 69826975096895) (lf 117659287601196))) (node (node (node (lf 1155085) (lf 131955757547606) (lf 1155085) (lf 1155085)) (lf 565315) (lf 129757943210180) (lf 3195179)) (node (lf 32437539397651) (lf 5436448837) (lf 68727060930605) (lf 3424613)) (node (lf 15235080355) (lf 121510599237829) (lf 1007715) (lf 13422362648)) (node (lf 16040452263) (lf 139103053717709) (lf 141304358904033) (lf 138550948364346))) (node (node (node (lf 1302663) (lf 15436021862) (lf 1302663) (lf 1302663)) (lf 125907840344261) (lf 1908841) (lf 3506497)) (node (lf 10805813403) (lf 8707854109071898083468) (lf 132507057627309) (lf 3482023)) (node (lf 1035923583015338118) (lf 9076798002144061571222) (lf 8523800663) (lf 117658213859356)) (node (lf 132503030833297) (lf 140202833862815) (lf 3449251) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 13422755912) (lf 1204359) (lf 1204359)) (lf 1532061) (lf 9445746397716005126304) (lf 3211543)) (node (lf 1812127763) (lf 44535120437257) (lf 66527500509225) (lf 3178833)) (node (lf 18144022470681) (lf 123709085556937) (lf 140203907735783) (lf 10469212167)) (node (lf 1053937981860438178) (lf 53332555817045) (lf 8255135803) (lf 16107044904))) (node (node (node (lf 581639) (lf 17046683727) (lf 581639) (lf 581639)) (lf 12819325103) (lf 1876069) (lf 3522845)) (node (lf 10671546515) (lf 745549) (lf 16040943787) (lf 3211615)) (node (lf 123705863938193) (lf 14295916691) (lf 132507192107217) (lf 15301927012)) (node (lf 4228259887) (lf 105181121531399715726917660) (lf 14093884496544365527102) (lf 11543707692))) (node (node (node (lf 9887797112474236461060) (lf 125359358771296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1614019) (lf 108203214782563847118798886) (lf 3440941)) (node (lf 120407060603027) (lf 6241755205) (lf 68726792233005) (lf 3408231)) (node (lf 55528088969251) (lf 120960574963908) (lf 811059) (lf 15033171992)) (node (lf 35737416622121) (lf 53332690034775) (lf 141304157569248) (lf 647232))) (node (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 125907571875973) (lf 57731273498665) (lf 3227973)) (node (lf 990879889489084556) (lf 909391) (lf 139104127393965) (lf 3252619)) (node (lf 57727112224777) (lf 123709622509781) (lf 2089207) (lf 131951865233436)) (node (lf 3959840803) (lf 9371954918371161129118) (lf 3326217) (lf 15301640259)))) (node (node (node (node (lf 1597603) (lf 14228774996) (lf 1597603) (lf 1597603)) (lf 2072749) (lf 6913040483) (lf 3375385)) (node (lf 115459056910483) (lf 12101532530700077023240) (lf 132506789388489) (lf 3375445)) (node (lf 18143888220177) (lf 132506252353737) (lf 140203773452463) (lf 11543830572)) (node (lf 1417261) (lf 51133398294557) (lf 208915598884956) (lf 102266124582956))) (node (node (node (lf 1630343) (lf 125358553464916) (lf 1630343) (lf 1630343)) (lf 1144019321196232862) (lf 13134550210374361710628) (lf 3211559)) (node (lf 13745439023113) (lf 1679555) (lf 62129722712109) (lf 3375457)) (node (lf 123156108116112) (lf 8043744303020015894674) (lf 8892402629997261095088) (lf 983047)) (node (lf 7449600047) (lf 139103053766869) (lf 140203773386943) (lf 13893058618))) (node (node (node (lf 253969) (lf 138553498501216) (lf 253969) (lf 253969)) (lf 1613893) (lf 131407143526599) (lf 3178801)) (node (lf 1286173) (lf 7315496973) (lf 139104127639781) (lf 3359083)) (node (lf 55528088969221) (lf 52232641372183) (lf 2023635) (lf 983064)) (node (lf 35737416605713) (lf 69825364451415) (lf 3227907) (lf 15033172032))) (node (node (node (lf 3288473609) (lf 139654889193596) (lf 3288473609) (lf 3288473609)) (lf 8412670172895966150788) (lf 66527500755017) (lf 3375433)) (node (lf 4228112411) (lf 1958095) (lf 62129856929895) (lf 3375485)) (node (lf 10920940888539839889416) (lf 119311374647496) (lf 8121139304) (lf 12482723880)) (node (lf 1368215) (lf 1585320401457348640) (lf 3162383) (lf 16107724912)))) (node (node (node (node (lf 1409392645) (lf 15302516836) (lf 1409392645) (lf 1409392645)) (lf 35738356244527) (lf 6913024035) (lf 3490073)) (node (lf 46731190542357) (lf 119311039013063) (lf 7449976939) (lf 3539285)) (node (lf 53328528777233) (lf 1728595) (lf 62129454063665) (lf 13422878792)) (node (lf 11068532859376786292772) (lf 68725987057741) (lf 17249050845) (lf 109962706092076))) (node (node (node (lf 40134926016521) (lf 139652204838996) (lf 40134926016521) (lf 40134926016521)) (lf 175926223028256) (lf 1062977070778040516) (lf 3424553)) (node (lf 1261021641035644936) (lf 1925315) (lf 68727060930661) (lf 3490145)) (node (lf 2886000675) (lf 1531270608053633044) (lf 1007735) (lf 327704)) (node (lf 11745452199) (lf 123709890928797) (lf 1153061708313116862) (lf 125356808634426))) (node (node (node (lf 9961593105864873607174) (lf 15301804132) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 55531042021381) (lf 8781695141208057757862) (lf 3375425)) (node (lf 10477894764999764770828) (lf 13758931085) (lf 132507057823949) (lf 3342703)) (node (lf 56628003282983) (lf 12618104422856248672278) (lf 8523817079) (lf 10469531676)) (node (lf 62125695639569) (lf 105785658223678075989245982) (lf 3293443) (lf 983104))) (node (node (lf 82209907429036952849055752) (lf 98531217785703672605851654) (lf 62129454227529) (lf 3490121)) (node (lf 10805829783) (lf 62128917192781) (lf 69826572574767) (lf 3473789)) (node (lf 32438747504683) (lf 6376087579) (lf 991336) (lf 13422362664)) (node (lf 11585104751532957909034) (lf 123710025212113) (lf 3293455) (lf 17047249022))))) (node (node (node (node (node (lf 1106053) (lf 125357748158536) (lf 1106053) (lf 1106053)) (lf 12819325099) (lf 9445746397716005191888) (lf 3522835)) (node (lf 14027202705) (lf 1646665) (lf 66528037642313) (lf 3260747)) (node (lf 14966579351) (lf 101553310987325458780586000) (lf 110621361578709332299202606) (lf 3441023)) (node (lf 10994736881380318601250) (lf 14698569883) (lf 8523833451) (lf 15033172008))) (node (node (node (lf 73735) (lf 1695864) (lf 73735) (lf 73735)) (lf 69823216705583) (lf 15504007331) (lf 3326235)) (node (lf 47830433718291) (lf 8560226109437932765320) (lf 15906726115) (lf 3539287)) (node (lf 53330676293649) (lf 5839151123) (lf 13577312605488242360368) (lf 14362402902)) (node (lf 1062946280693907596) (lf 68725718556701) (lf 14093884496544902529118) (lf 123156845821996))) (node (node (node (lf 24740957921293) (lf 14362280022) (lf 24740957921293) (lf 24740957921293)) (lf 581699) (lf 1892455) (lf 3309867)) (node (lf 50031738724379) (lf 6241787981) (lf 68726792429645) (lf 3457381)) (node (lf 15235113123) (lf 990910679573217476) (lf 1007699) (lf 647192)) (node (lf 16040583343) (lf 121510330736797) (lf 141304224686305) (lf 139650460008506))) (node (node (node (lf 1433735) (lf 138553901154406) (lf 1433735) (lf 1433735)) (lf 112713432342661) (lf 62129454243941) (lf 3522881)) (node (lf 10537361549) (lf 663631) (lf 139104127590605) (lf 3539313)) (node (lf 22542605918217) (lf 9076770979996205891734) (lf 7986798679) (lf 123155772080156)) (node (lf 97318457409680) (lf 140202699612375) (lf 3482023) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 138551887888456) (lf 1335431) (lf 1335431)) (lf 2072763) (lf 9445746397715736690848) (lf 3227927)) (node (lf 82814444134824463330082835) (lf 57729259970569) (lf 132506789404901) (lf 3211601)) (node (lf 35736342749213) (lf 132506252353741) (lf 140203907735727) (lf 10470088732)) (node (lf 1053944579064430763) (lf 68725987057755) (lf 2072701) (lf 983080))) (node (node (node (lf 1122439) (lf 17047347326) (lf 1122439) (lf 1122439)) (lf 17114325179) (lf 59930162274341) (lf 3178785)) (node (lf 14429642899) (lf 745551) (lf 1071986469458690218) (lf 3277151)) (node (lf 88521290514576) (lf 14698602707) (lf 141303419314385) (lf 15436144742)) (node (lf 7449485359) (lf 123709890978005) (lf 14093884494345342271550) (lf 138550008840236))) (node (node (node (lf 9887797121270329483268) (lf 126458870415456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1630403) (lf 108203214755541699262988326) (lf 3457325)) (node (lf 837756402579759250) (lf 7315497029) (lf 132507057873125) (lf 3424615)) (node (lf 55528357404707) (lf 120960776315076) (lf 679987) (lf 15301640216)) (node (lf 35737416605737) (lf 69825498701915) (lf 3162371) (lf 1695808))) (node (node (node (lf 1140957193) (lf 139654083887216) (lf 1140957193) (lf 1140957193)) (lf 125908377247941) (lf 66528037642343) (lf 3342661)) (node (lf 2214846487) (lf 1712335) (lf 8855504637150434525356) (lf 3449251)) (node (lf 57727649128457) (lf 119311441764553) (lf 16577781975) (lf 10469965852)) (node (lf 3959840787) (lf 1843297) (lf 3178765) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 14362001487) (lf 873787397950718084) (lf 873787397950718084)) (lf 2072733) (lf 7181475939) (lf 3408153)) (node (lf 15944596496403) (lf 12101532530700077006856) (lf 128108541542600) (lf 3391829)) (node (lf 35736342732825) (lf 123709085524113) (lf 8855513644349823500462) (lf 12483354682)) (node (lf 26941055131661) (lf 68725718605853) (lf 1711436586065690716) (lf 11543248940))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 35738356162593) (lf 13134568224772871192612) (lf 3227943)) (node (lf 18143619768329) (lf 1794253) (lf 68726792478821) (lf 3408225)) (node (lf 1335331) (lf 1744981) (lf 9445818464107209818288) (lf 1106040)) (node (lf 91277957943850287122169894) (lf 121510733455517) (lf 1153061708850118878) (lf 116560715481146))) (node (node (node (lf 647185) (lf 139653010145376) (lf 647185) (lf 647185)) (lf 55530505183301) (lf 131407143297191) (lf 3359035)) (node (lf 51129237069845) (lf 14832771277) (lf 130307900350637) (lf 3391851)) (node (lf 10773348923200854310916) (lf 65427317907479) (lf 1859795) (lf 17046683672)) (node (lf 62126769446957) (lf 69825364418591) (lf 3252619) (lf 15301640256))) (node (node (lf 5435957257) (lf 1630279) (lf 66527500754985) (lf 3408201)) (node (lf 4228112407) (lf 1712209) (lf 69826572574827) (lf 3391869)) (node (lf 10920940892388331929608) (lf 123159866687688) (lf 8121139304) (lf 524328)) (node (lf 135252682260630) (lf 1585320401457250336) (lf 3211535) (lf 983107)))) (node (node (node (node (lf 2483134469) (lf 15436734566) (lf 2483134469) (lf 2483134469)) (lf 35738356244511) (lf 15504023779) (lf 3522841)) (node (lf 46730922074117) (lf 128107668906183) (lf 7315742763) (lf 3359063)) (node (lf 53330676293661) (lf 5839167571) (lf 13577312605488510992464) (lf 1105999)) (node (lf 11068532859376786292748) (lf 53332555702301) (lf 16980484317) (lf 11543371820))) (node (node (node (lf 40134926082057) (lf 123159664394326) (lf 40134926082057) (lf 40134926082057)) (lf 1441187619047604256) (lf 129757943210210) (lf 3457321)) (node (lf 1261025489527685128) (lf 1925339) (lf 62129722662989) (lf 3514795)) (node (lf 3422904355) (lf 1531274456545656852) (lf 974947) (lf 11543085080)) (node (lf 12819226795) (lf 139103322218701) (lf 1148553160883421374) (lf 126456320278586))) (node (node (node (lf 1187975) (lf 138553766936676) (lf 1187975) (lf 1187975)) (lf 97926090784102505085681668) (lf 9076843046387410583718) (lf 3408193)) (node (lf 10478164982626875818004) (lf 15906611405) (lf 132507057823917) (lf 3408241)) (node (lf 10847144907794593103878) (lf 12618104419007622332438) (lf 8121147495) (lf 13087506460)) (node (lf 62126769446929) (lf 123710025195735) (lf 3326211) (lf 17046683712))) (node (node (lf 10805715085) (lf 127008023060679) (lf 62129454227497) (lf 3539273)) (node (lf 12819112095) (lf 62128917192777) (lf 69826438324327) (lf 3506557)) (node (lf 32438613270563) (lf 104576584825608357357961242) (lf 8523849851) (lf 647208)) (node (lf 11585104751532957909018) (lf 141302345490649) (lf 3326223) (lf 13422420040))))) (node (node (node (node (node (lf 1335429) (lf 126457259802696) (lf 1335429) (lf 1335429)) (lf 104466155389082) (lf 8302034753247350751392) (lf 3277077)) (node (lf 7674638256168252833928) (lf 44535120453701) (lf 66528037642281) (lf 3293515)) (node (lf 14966841503) (lf 101553901283135817486237712) (lf 132507192090855) (lf 3539327)) (node (lf 129204227498147) (lf 999920078253867162) (lf 8523833435) (lf 15301640232))) (node (node (node (lf 188423) (lf 16912449615) (lf 188423) (lf 188423)) (lf 69823216705567) (lf 15772442787) (lf 3391773)) (node (lf 47830836387863) (lf 8560262142083443769480) (lf 15906726059) (lf 3359067)) (node (lf 87046200935750735069642768) (lf 14430150867) (lf 13577312604388730732592) (lf 15033491552)) (node (lf 1433647) (lf 68725718491165) (lf 14093884496544902529086) (lf 125355869110316))) (node (node (node (lf 24740957888517) (lf 138552827412566) (lf 24740957888517) (lf 24740957888517)) (lf 680003) (lf 61029808136231) (lf 3375405)) (node (lf 10404368998033204142098) (lf 7315529805) (lf 68726792429613) (lf 3539301)) (node (lf 124256223805603) (lf 120960776315090) (lf 1007667) (lf 14227767320)) (node (lf 1450033) (lf 139103053717661) (lf 141304291885296) (lf 1597504))) (node (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 125908377215173) (lf 66527500755045) (lf 3547567)) (node (lf 14832345243) (lf 647239) (lf 139104127590573) (lf 3359091)) (node (lf 26940786663433) (lf 9076798002144061472918) (lf 17114783975) (lf 125354795368476)) (node (lf 131953275027628) (lf 140202699579551) (lf 3547567) (lf 14362894422)))) (node (node (node (node (lf 1335443) (lf 139651399532616) (lf 1335443) (lf 1335443)) (lf 12550774941) (lf 9445746396616225063072) (lf 3277079)) (node (lf 10403111059) (lf 12101532530700077023300) (lf 128108608659657) (lf 3244369)) (node (lf 35736342749209) (lf 123709085556881) (lf 140203773485287) (lf 1105960)) (node (lf 1053944578930204834) (lf 53332555816989) (lf 1711436586065690716) (lf 16912449576))) (node (node (node (lf 1237127) (lf 117661971955796) (lf 1237127) (lf 1237127)) (lf 17114325167) (lf 13134568226422340206660) (lf 3359011)) (node (lf 14429708439) (lf 876623) (lf 1941613) (lf 3318163)) (node (lf 123156108132508) (lf 14430134419) (lf 9445818464107210014928) (lf 16107044871)) (node (lf 4228243495) (lf 139103322218715) (lf 115457101795695841518534718) (lf 13087752250))) (node (node (node (lf 86321394720901) (lf 131956428636256) (lf 86321394720901) (lf 86321394720901)) (lf 1728707) (lf 108203214782563847118569510) (lf 3522861)) (node (lf 981871590655615122) (lf 5167947789) (lf 139104396091627) (lf 3506535)) (node (lf 24741763391493) (lf 1761367) (lf 13651140118577370775602) (lf 15435874328)) (node (lf 26941055115281) (lf 69825498701911) (lf 3187075) (lf 14227767360))) (node (node (node (lf 5435957261) (lf 16912449656) (lf 5435957261) (lf 5435957261)) (lf 125908377182341) (lf 62129454243913) (lf 3211591)) (node (lf 4228128799) (lf 1695943) (lf 9298240007368015970476) (lf 3187075)) (node (lf 10920688686960707141640) (lf 123709622509769) (lf 2023655) (lf 139648446742556)) (node (lf 1564839) (lf 53332690051153) (lf 3195149) (lf 15436636262)))) (node (node (node (node (lf 872488965) (lf 15033172047) (lf 872488965) (lf 872488965)) (lf 138550948757660) (lf 6778806307) (lf 3424537)) (node (lf 46730922074131) (lf 119310502125765) (lf 131957033582792) (lf 3424597)) (node (lf 53328528777241) (lf 132505178546321) (lf 1974385) (lf 1105984)) (node (lf 59926672416781) (lf 68725987057749) (lf 208915598770268) (lf 11543273516))) (node (node (node (lf 22541666164741) (lf 131955623329876) (lf 22541666164741) (lf 22541666164741)) (lf 1441187619047604256) (lf 13134568226422339960868) (lf 3309863)) (node (lf 10330320810210796666888) (lf 1925325) (lf 59930565189677) (lf 3440993)) (node (lf 2617548835) (lf 1531274456545771588) (lf 9445818464106941382832) (lf 16912539772)) (node (lf 11879702695) (lf 123709890928845) (lf 1153061708850118846) (lf 117660227125306))) (node (node (node (lf 647199) (lf 126459138850916) (lf 647199) (lf 647199)) (lf 55531042054213) (lf 9076870068535266394310) (lf 3277119)) (node (lf 51129237069837) (lf 14832738501) (lf 139104127639725) (lf 3211631)) (node (lf 1368103) (lf 12618104422856248672326) (lf 16510632146) (lf 10469310492)) (node (lf 35737416572945) (lf 105784551419033653416149022) (lf 3260675) (lf 15435874368))) (node (node (lf 5436088337) (lf 56630687899719) (lf 57731273269289) (lf 3424585)) (node (lf 6375596055) (lf 53331750395977) (lf 69826572574823) (lf 3416479)) (node (lf 10920940892388331913224) (lf 1794139) (lf 991350) (lf 548904)) (node (lf 1531963) (lf 1585320401323032608) (lf 3244303) (lf 1597560)))) (node (node (node (node (lf 4630618117) (lf 16107044943) (lf 4630618117) (lf 4630618117)) (lf 69823350956091) (lf 15772459235) (lf 3195163)) (node (lf 10182981046450943836164) (lf 128107668906181) (lf 7449960491) (lf 3408215)) (node (lf 35736342700049) (lf 6107603027) (lf 13577312605488510992432) (lf 1695879)) (node (lf 11068532859376786243596) (lf 68725987057693) (lf 140754468831452) (lf 13892943916))) (node (node (node (lf 79791760605864921497911300) (lf 125358687682646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1441187619047604256) (lf 127558718603460) (lf 3522857)) (node (lf 1261025489527668744) (lf 1053962173398220994) (lf 62129722662957) (lf 3375461)) (node (lf 87650737709102135901454371) (lf 119311307530437) (lf 974931) (lf 524312)) (node (lf 16040452267) (lf 123709890863261) (lf 141304359002353) (lf 131953878499386))) (node (node (node (lf 1302673) (lf 139653278580836) (lf 1302673) (lf 1302673)) (lf 97926681079912863791333380) (lf 9076870068535266164902) (lf 3440961)) (node (lf 10478164982626875817996) (lf 14832738445) (lf 139104396091597) (lf 3441009)) (node (lf 15503515811) (lf 9076798002144061571270) (lf 8121147479) (lf 109961632350236)) (node (lf 91882494582086001678942224) (lf 140202833862875) (lf 3350935) (lf 13422362691))) (node (node (lf 10805715081) (lf 7896134315035445444742) (lf 66527500738633) (lf 3162443)) (node (lf 14966595743) (lf 53331750363153) (lf 69826438324271) (lf 3539325)) (node (lf 58827831877675) (lf 14967087323) (lf 8389615723) (lf 1695784)) (node (lf 11585104751532957843482) (lf 123710025179297) (lf 3490065) (lf 116561655005256))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97e121825e87b30ba41ed43d785d20f5a184c2e907b10976121825c807f009401f427b805609ea13cc02b04f10c16172830481530b941844041804e02a2016c02d008102c601780b082c700c40b142f385e61452178c2f107d50cce127833284e3092c138442984a210a21f4c2f107d10a0e126828284ff093413f4281849a0a024b2c1bf12c9040e1788102934315b413e84568bf317e402d438380060e0c305499f8aa2110245cc3d7056222e435545d18ba2000a4cec481090e216232ac48d08ad03f638186548103020407e499b8842051a22ac45503e91b5e1f0868186260dbc20245fd8e0617f20f0c1e303c201a2310c187028d174e06380030ba61882281c2b10a061a0437886d6933300bc01887390ad607d23d9c3e10b791b1636285928e2b1ecc38a49978a1216da4cac55d1189264e26e8442932311fc2bc498f8e0605e432a81fa8c5b18b402d428787e20a1c1ab462d8be61bbc31643678a1e16da1b0c3610aa60d9a4c6c57d0b25262e2b6827d06cd17e636c85f89307138c29a497f92fe260a139c24b04e514de248850b0a6d262628484d10a69261e13e835e930b0c7419c49838a6e14e416e84a3057d24ae2ad892a85af02841ad42d585ae0b541514981806200cc22f497d92fa122c239878892ff092c12682a292fb1dec23a880692f71c3c245871a92f308bc118806885db0bcc176853692ef164c2a2833692eb0c741ae4973898e130c42c497185fa149a4b7c4870ae925b620e845692d7142c2da4969883a1a8238ac71500d1259e2b8855692cb12ac0c543cb86460f2c1ab49638df2163a4b0c57d0b51173637785cd000519ae375866a8d43159c28584568bc70fcc2f186a092bf0d2c1a6832706e925762c1895b873e164a344c689056125660ab81f492af02f448f824092ab062c1034953864e0db41a346b787760dc41a6461b8d6e0fda2a3c5470a96165430d843091970c7412b833b119610ba4a8c419083621f24a7c397067123de2a28338919f1654362c8f70671194e329805a8c37233c36241b98372186a30ec4bb0b21185e37686168bcf179c30e494388f215ea2fac5f500b518f64a1880e8bcb179431e494d890215ea4a5c3071293016c34586ef0be5251e2af8578928b22340bb463b8dda18ea4a1c8fb0f210b6e16d84409283123421e493f813624ba446c88d0c7524f617e83f69277118c2bd46838d060ac249cc1150475227e0ec803d02ee02fc30cc63d0dc6186234ac89f0d2924de09180b8926b104c25f8430926710cc2a4833a9263095c464492f822e24b601e80be9257157443349298aba249e2398578924b053c0bb46858d52176615885d90d09248e240857890ff107c43f859e924309ac21f491f911a185a48ec48905fa0a4a48dc41d0ada09f4247845c9233224c11c49178862150c2c84915824622d42c8490f8766243a34ec7030d39244e02d82290bf21b6432b491184da0d12487c3290695243620e8267091e10fa485c5091213133c29749078ab615da482c3dd065a0d7a481c3df0b692406266841f08751d7e480875f0ed524062bd84870ead1d7e2bd89010ebe15dc23185590ab615742af876f0ed21d8c285827d08ae10743b384810ead24062bd848b0ead23fe18b80688cff156c2ba45cf8b9e19fc15843838de21742099c57d0b2104be097805f0265040e081838307d516b618e835a8b5716b429d85aa91fb15042a385a891f7122c2bd48f9906e171441848f78df21a5e376869691eb099c21d48f3884210f2478c6810561178612085770cba14fc2f08695067523be3ea84d90fb123b62e088eb87c215a42dc48e9879e16a2473c55f0aed239645686f291c7107421d44e789ce10f2470c55d0abe1e2413e87828c4f1bdc31348df895e0e242cf48dd85b20b5c2cf48db8aba157c3a7827d0e91236628585b691af09f42b6836491ab15f4263859091a7160c2c948d18a8a164a22ac4550b7919360cf864d0b21233e37186fa919b099c21f48cb8d8a1b8c34c41b98d7a1bf207ec1b901fa01a2315c5e70c55193637d86e30c991b0637b86c08bc7178c35b48c9863a0cea463c3990679187e30586f10c3d192637b8648912f225c36046438de2190a3f1c7e300292316236857490271c84409806891870cac04946c38dda1b0a3d7c7af0e2a0052460c7010479182637786088d6722b435948bf884e155a45ec4f909e622ee02d82b10bea22e63788680867f155419f843e916f0eec1a348b591260902459c3f31163198c35dc6bd0d751bd61f986f50dee1ad2451c8910db91c0645187008d9b1bb436648af873204741f948ad8e061c02455c4f70a3d22a608a8240914f0c9c1b148a58e0a1bb435048a38e06196a450c32706bd227e37b86148dcf0e942c945fd8dce153a2efc05b0bbe17f244ec39f07e5226e26e843c9107220c19c48958246225244cc8930475225e37b865c912b08ec2c988938cba224637b86f4911f0c6420546c98e061b22446c6ed0cbd222e07080dd008e030c06088898006016c2e886f10be9221e07080dd009a030c2f885d58006174e2ea85d2910b1b8c36246658bce1992441c65d11031bdc34a487f875e0ef415f487d80060ac42e986eb0d0521ee1dc859e90f3160c2c846538be61bbc3294877825604a403442bb857600521cec2fb073a0fda43ac2670689) (ReplayFast.packedGroup 6 0xb9417483f485970ce4165833a8757176435483aa86fb0c7c06283930bf60df24dac24704860cea49fc10f043a08ea3f6c1cb043608e23f1c7dd0b7e1f62308c10f01ee02e22fdc31f06f20ce21c1c3830081028e2c480f701450b262f985f50cd21744190833906760b2c12f429b85d60ba42d242258b12089427d85a680b7016c3c642278efe002400980110ced059610f88f080b7016c43740a3844e16a202dc7c10ea620e402d816510d2084c10a87db0f561db40e681150482197432f86490c2e026c41288230e661fd42cf84af09b2133c26f885b0e3e05441bb819f03361f84024804702fa05ec0bf86890bba177c05180b882cb016c3e087531072208c39987f50b3e084c10a84af0fb61eac3b681d9022a026c120865d0cbe198431386490d8218ec301816510b611f40a8851f0fc2067c0cd843102e206c4024817d02fe104c0ae888b0c660e4c33341658fb6076408a82410cc61aec33086031376026c2cf84af104a1394269871f02ca218c23888e90a3e21c427885b507920f7c3f1885082cb1f6c0ec82410cbe185c496880b0cc2180c32e86490cb622b44dd87ab0a2e1cd4412841d091e155c1968381108a02fc01a816510e216e42da822f12f213c40f3851f0a4605ac17a819f0086021a0b2c21f0b12269c2b185a710a213c4204840b0536115a02dc7db0f821d4c41c805b10d217142df885110e2084c3d581cd136a196c32e865f0cc622b431386170d76269c4de812301360e6449f89370fda037407083f70182030c024830700821844348405b8ea61f04411873310721fd40ec816510b611f410987ab136a12fc0a8865d0cbe198433186490d8218ec301819f033610c421b81710a4e0b24037817d02f6152c2a4841304b6057431986370bde174402d804b012a17ea463c5631089166621881710822055c22c416583b21d4c3e088230e6620e43fa82130f5626d432d865d0cbe189c30b89b70292166410a876d022a026c496880b091e218c47488710b8221443f68399017e222c0b2817b043613e40da459990721d4c0ec89b50cba22042cc8215087a110c3b6841d04a6026c43188e910e217044638850936f07644da865f0c761fa440589b9091e218c4db89bd842a1db24ddc56b0ade21c447488629373166410a876d136e218c20e843c936f026c08a81d9136a197c31d865d0c4e208c39987f508e223a40bb817110e200e40ad81590b8221441cc888a936b1d04120821f024621c42e088509367087c49c49b1833e066c025817f0b9e17b23e6c157014207d22fdc0c3014617ea3ccc7cd0f3126be3d489ad89b2167a4d5c027004a02ea178c2f106c926a611082230bb5269e2c4821f0ff126960a884309347128c179497f824604543b249518cba24d6440890a923b1a7430942f1815e0bc41af490b81360e6419c48f18b121fda452c5a5114a0d5a474c589043e1fee11c87010fed1fe62b188e88fef158427b85a68fe7176c33882448fdf194436f471f80121c7a3f6c039024202fa3f4c03d091205da09fc17d083604fa3f3c03702e51f8e1cc83f28fc3073c022819e8ebb00243ae47c786420ce23ccc0130022002435e477982ee18fc33e45b186c20d942d8855508ad1d7600880130cb11d060e682388e4300f448e471f80260044369471d83a2149a38cc15112691c4e0ea852680f7011417f807a8e1b05440bb47038ace143c22b46f7873e047406e46f1909612043c246ef8632170c20746b18bbe1ac2376c50f084612b2375c36106c615b413d46e9883e155a185c26106160edc171455185ba0b641a5445f882e17f222dc45b0aa2117a371c24b0695005639880148dc31c9c37046d98e6e1b6236ac7090da91b4e39a86d28d7b1c5c35e46af8e421f8a353c7250d5d1a8e39686a68d0f1c34351467b8e561a1a33cc7390cf519de38786788cb31c4c33b42bf8e3e0afa141c71d0cb10936019824c85030bbc141427f85de09fa13dc2ef05010916173824484f30b9c13c4245848a09ea13cc24504f10afe38c82be8027004c15f400980120afa008c011057d00563f980148dc31fa400a46d98ff2005236ac74100291b4e3fb80148d7b1f1c00a46af8fce0052353c7ef00291a8e3ae80148d0f1fb400a467b8ff6005233cc779002919de3cc80148cb31f8400a42b985720052126c24d0029093e127801485670acc00a424b84960052128c2510029177632c85dc8c4b196431246118cb218422f5c6590bd50ac635782b080b71abc02d40038d5e000a2ebc6d90bad18d637586348c1b1bac30646718dd619c2333c6f111e1174637885d08bdf1bc42f745f38dde17ca320c6ef0c810236333808c8c7f199c31f464f8cce193a328c6ed0ced153e37b854e8bff1bdc2ff45f78dee17da2fdc6bd0bf501ee35e807a8c5f1af435146058d7a19ea301c6e30dc11806371867889431c0c250437d8e060df20dac703036904fe381813e8a9f1ba42a744a18da612822ffc6d509410df6353837c85631a1c15841b58ca206d209fc62f027d0236302808c8bf7180c04645f78c02023203dc5ff00f5016e2fd805a8be717cc02d45db8bee016a001c5db0005175e2eb80028bbb177400142ed85da25fa44fc489113d140e175850290ff09244a84515890a15ea282c25110fd0fae2df890a87b70bac282415d80520572183c2e5060d)) (q (ReplayFast.packedGroup 6 0xc9c2ab46b98cbe08da30cc483007a05dc30c80bc8c03180435c47e983b21fa24a2c9450481006e00d804c93a3044411d49ab8c061982465c8930b2107060e081c30b6d0a3e12b84130aca09dc46588c90d261a643648601089214641474997860a1482079c0dd01c203cc02685ef0be9260e29f890a930300dc04c80be91130c8c192887c8623029c052888883c7078c1888982927f099c45e843e91b70f8445048d78b8608b42b58996917b15541a448a9916a165a44ac6a1098e221437d85908b4b158c1e785a48a3b1644451851c8d43131c4d245c9885e152419b449d83fa022c0fd81fd093a031c31286888b8f026c08a892c8a9f02b419788d686070764454410b8182042c06e42fb8a4e147c18182fb117906de1cb8894815f15ec2318481091611d424380af0f761ef43df87b1036e241c3e241b7883a1a8413e88e70f6d02be2bd848708ea122c240846313f615ec24384750916120423188db00b615ec2318481091611d4243854f015e171c0db85c913f215da2e4c0af0b1a17242bb889b8ab2156c2af892b0e7220b44078849083a0c4c1b7891b04fa057c22b82a7120a0a8c28380210496098c008472d920e219a0dbc48708ea122c2408463127e1cb42bb84630ab2157c4f781b712fa276c42041b7883a142c0db86a11302278c26d84cd05de274440085cf07be0044004824c8e5b118c44d8993083a108420f897d109a1cb440e826b04c6173c12583df0021171e2318481091611d424380af0a9e27d44f58576815f153c40480af109e241c43689db11ce210a2a7c577120e14fc2af854f0faa1f243eb87d90b8e1f722a7c3970b06164c37e86bb13561be434b86ff0bce19943f6854e93f720cc41b8835083a1ffc483883b0aee1a842af827d105d27e62ad855f13f1236e3a687430e9e1d4420e88db120e1d5246dc6a111b615da0dbc567083a142c22c852f0a620c640db81e493f32154407884906260dbc20749eb8abe156c40d872b10ae1bc442f89eb107d27d64838684927f02bc2d0868511ce27d22e3c5c70fa1153e4eb893f0246153c4e3894893ef073448a49f58b8627be41e8803109a171e13e8968815f163439888210b96171c42c880910c215dc2af89ef108605841f0836f04fa101c1b08315015d27ce20e889a8a9f048c1cb83f7066e0b0c18340ed81da03dc1f9441783d6105c2a749f18b061b9a281c1ad0a0527be4048843123621820aac5cd02a927b628485b48eb71a0c20b85d48e171c2c3ad88ba93d7142c4e849db87c2276a4f4c1cd13cf048c12049e58396088411c46438c8617d24f1c56f084a057c22c49e1807a097a057c0af00d11f3e3e781fa93bf0c7c19b49dd89fe169a4ebc1d7023e09023b5c76b04221ea23b2c76504221e92342c8591096170c42f43a98d0a0ea24e7c0f103f927361f685ca93570b9417483f092a3091c12183368fd7105c4e64797883a123c21e4729935626d445d47118f3a1c443cb88ba89cf20643f587291175016e02d80d70af61e0439d878f13ae139c3c589070eea1e444d6859f0f0e085426f84cf08ce1d5c1138789022a142c2b385b50b6e0f941ef82190f061e1411d831d12a1139e231848508f211b43bd87870f12107427387710eea075448387910b3e085426984e50eae089c4e785770f0a157c1ef878313b70dbc20449d78eea1e3c4eb85bf120e1e424ecc1d50ee1275e3c7878b120e1e442e08785042608543b8875703aa273a492c32d0aad18c601b892482ab18c40aa49d5823e176a258c4b10179274e0f585fc93a30f8444789790b7523e601b815302ed035e02d80d711f2120442e847510ca1074243886b0916203423189d1120e21ca4e8c6a104fa26be473884691f315ec02d482982ee04dc0ba44bd82ba05d2258c7cd02e910b60cd819d029e012a190c4bd096210b434485dd0642025c19d47cf83da17523dac94906091b6641480130012004436c40d780b6035c3a387b50af612042438833135a20da3dac7b50af6118c240848b08ea121c41987ff106a20dc47c841d0b7e1f3c41d821f0246156c2c4823b0cb622b44d385a7105e13c44d048ef824608ea3f1c9b7106d035e02d87e301ae15ec24084870e9a26b43a840d78fc6016c06b89b70f7e26b44a687ba81af241c06b47a7861a102a089c039022602fa3b3c4d909ca178641080130012004400a40d7936e035c04d857b0902167c10a876681af26dc06b45cf8626102a06bc59f042608542bd84810ece23bc2cf84810f4e122c2578115135e09042bb85e1139e196c32e865f0a8214ec29f855f048603f432488810c2e0df41658339017e00dc0b5825f0cd2067c0cd80d702fe07f42e78219102e20ac47588148f4f1ea426c87a6935f07344d787a6939f045412089358aee197429f89348ecf1dac26c8766939b052c2184959843225624e2c039023e02fa3f1c05b0fc6241c4e249cb823a08ea1d5c5fb06720b2c1d549c58eaa16fc4db87508fc7016c4e287e29393087c3a0438b87160fca4e3c027004a02f24e2c09b13751f8e02d89070fc626dc4e1886d0b8a21524e1c5c10b7e213a4e0c2e505d614924dfc2c505860cf23f1c9bf0d3619942f3857b090e1f8c09180bf02da09024dfc5770a7e242c4ddc2150ebd26e612782510aad26de243857a88bf1a242e785dd0cd207ac22f825e8d53) (ReplayFast.packedGroup 6 0x4642ed47f385ce1fca4e7c11107e5231e26c89408e03272c30dc701134d08ae2b78161045607d2081c32f015a024c0818a28893b273c24e45a3824614ec1cb81b70b461bd222ec69705ea186a212c42508b920964638870900312bc53c8800805300a44124a9d89aa11024d8c39113612a6e137844095331eac27184d10e3d2a5e26d84cd0e3d2a5651b87969527002400880130cf528fe29d8a3e952314ec2a081fd03f6030c06280c10baa0602042c52f010a14c2547c3b70e3d11760af845c951b1ba41364a8b91620902471c4af11c514960ec852492b308e44ac816e9513290438f4a878a1e108c230461f81e2187a420ca870aba157c4204a87908a15944314a85868e0a5c1a54a83845a07d2502c36b04da2812471c25311c529fe1de8a7e8d4f002400880130d4d20162458481100909b6137826d057e2a060088013049529fe272859e94fb10842ab4a7b8a121c7a510c50b144129e6420884314eb0c4c53a482f905e20d253bc3bd075e1c7a53ac50b092214ba41bc48713de213a417c82f106e29ce13e896894e309a41a64a6f8916121c4044a6d8b7e26b2535c85f113621b21f3c9790b7216dc1f38a698a1a01a2516c1d513cd0d0e1a1844292b714ec4ad48ff864e28b2177c2ef11fd0026177800880230bbc008401385de004a040c2ef010125e6177897883c30bbc0f0450585de1412034c2ef00d121de177887694cf10742ab4a6587660f0c38f451d8976147216ac79f092209f445082d506fe1c7a516c36d10e9246e29e84bf11e311f44d2461f8116031c30f80409183124418982a29157246c0f9898a8237218c4228a5d1072202c08d8556905b099c1a642c587e60b141fa477f8c1a010208dc55504fa0db4450811b06fe1c2a0eec12503ba0902177c2ef0efd181e13b83568baf094c21b44c189820e9c2cb409f8bae181c04f4825945a0572177c825136e0bba410c8c111e1206e23188aa85df2084412877f0aee15ec177848110352076231857485df0bbc2ad855d105a25a440e4a598472224c46a4a318f1626744344a1991021b042174a0b90b621a425d886e8ff315f43fc49c1897610da4dac2690691222629d85908f8f21c442885c310d11d8612b84f7098e286431c470d812e1f1a36cc257085d1ae626684408c1f17e430780408d2b23bc505865a8c5b136c26686d8824f18b409345ad8c761ae227bc4830e190fc62538206875722f421d42878766167a0f4c9b5075506ce04d869480ef0e5c2be85930de622b42d2869d063a158c1e783570df21a5c19b86fd0d760a1c3fc81b30b5a03d4175802707e60fc403b85db0ce2091416185f30d1613dc18341e783ce01840f4445f8486117a164c9b505910bee4e082fa87570ba41d5458b8d5228c212cc24304b113ee17584fa8623009c188437d8b160df2385c555068d173612185cc8b63159c2d84247848e2222147c46f051d0bc63b0870a823715c4178407b823601ea101c1eb040504fe0f5813e944315a45104941883a2502514c57114b11e7e2488a288ecf134c3b3470388461c0a3aec79f0eb91c7e412871e850300cc140427b806609ea101c58302fa080a531c47103b205c234ac3a50d292986133834894bf247c05c4a5d90720c9c422429d86d20a741b1427f806609fa52dc8910b2d296619780ad06d1295e5198a0e84b3095412c887c94ab08b42db4a538666155a2e4c5950df21a5c36185c894a316dc2da810707d125de440889112ed293e195834a9487130c099408f811e290a526c561044214042d349f9823a0e644fc4a4b81360e94362427385b209ca16bc3c905ad29262098465086127e64fc83f2948f08343e0821f0fb52916091892c9487040405841818d0606042ed4a4187be16e251fc3970b2528f6010827294770e7c37a49338afa256a452c8810d8224ca317c2770ac60f3c31785430a92229251cc36b07720d1a51bc82509a6139438f4a35904a137c267871e924b15a449242db85c20b6a519c57f096a1642217c33b0a9210ba3adc4150eb528461ca8a108b9b1734334825c946306ac1fb83f300f203e42ed4a2f8af61f02516c6350bb528ae2b4835e91b316fc2b388d893e712344f94a298a0e108c4d04a258a0e108c22c47bb8f82288c2ae855f0ab61ef43db87c5144e1efc2858a25083a1eea512c4630f8226845124a27944e1f023ddc7bb09021dca513c4870ee528963d8848b0ee5288e2bb87c091ff14dc50f88fe92d312344b44a2187c2170c2da4a1f8a16159c2da81070b6d28762ae8a1b88ea15d250cc89111020cdc2a28594929f15fc25c859091a32244440839711a2253a27ec4fd1175285e38088ee86131aac18445b184fa16c250ac39707e51ace2d486b307e51fbe04b809d0ba10a5629387ef0529284e4488638942316042c94a0f8b261644168838d0d0528360eb812504810d6e053835a89f713ec27a88ba8deb1bd42c94a0b915a258244ec23b123e02f208bc117113927e64fc86b494130bf41fa45ed8be617b402545878b0a161a503c31d06ad281619383448b0f161c45d4a038846155a500c3b3068d27fe2a4843493fb09dc224452585fa122429249fb897e147a4fcc881067127d6091823e8c5f112436786cd0c5e1c141ab85450b4927ae18e833906ae220434f4695822a0ce434a80b8923b0d6c48e80b893b7))) (q (q (ReplayFast.packedGroup 6 0x21bc11a85870fe508d640587530f1a00f442d848310de08d43f9843b82a2178a11ac753007a08d421d88d5142613da27ec241039a1fca1a9c20b0ed9096601e84830476227433280a504b20d4a21dc7ab07eb04541e5c2110ed902a62f9868b0151083e3b6820f0f550bfe26d843a85ef0f3c13b847707960fd431782f705fe13f220cc4190891241619389050dd22812300c3970de9178e0e6894487970f2c1c685e287eb0fd4300829286af15f41e78a3a86470de4191835692df131c4fb48e9875a2a3a452c5c5135904660eb8118912f299c13d4895884a1b4a43dc41f099a23d23daca010b8a28d443d463388fa054425f8741112e10da2c3c1cd14b113ee2358894836b05ec0ad8501036910be078808b0b1d0e2e08a830313b20902059c90701661e3206bc36f04f502ce0ec838b0f6a02cc29f855b01ae10bc42889f50cba220427ac90b137910be1c582150166156c2d087b5071620942b0886301ae08343e085590eda24e4471865d10161b0413e836f120a2a5442d891b03d3084c3d540d78166156c523838a816715dc1c589bd139e10bc4b780b30f8216242b780770f6a24e4471865b101622b413e836f0b52169c1e484f113160d7c2aa81f308c102ce3e085890ade11143fa87350e6601dc1f687b503b20e2c2c68335108a0c7427d876d0782035c0848877047e069c0b0865b0cba197c34e88ad0c2e18ec2d485a707aa13c427a8587016610742308abb08b102ce44087f50e66216c0f4847d082e02cc3f786330979161e4ba80bd007a00e401544fb8f6a16240ec81151272026c359865b0cba197c05388ad0c4e220430b82250b52169c08983d30b0e13ec19e82cf01c110be0ec886312de23a43e04321813611f412b85c7114a18540a5815311021b0419d842f063e0c824e7c21f12de290c3e0496f841a0e2a410c009002626e21c5c51712de156c3c6851712de156c437853b0f6a20843b6838b0f82087c4e78ab08717145c4b7855b10de0e2c4e787f384121eaa1c5c7b50a2e25bc2ad838b10dd161e1c983a30b0d1ed655c867f0ea50486172812085ab0db416a475b8aba1d6a2c3caaf0b0d048601287b480eb048403a44558ad6115216ac56d05a91d6e2358574849309243ad43e78ad60f9a380c21f0e0100ae01587f294eb170c53a432f8ae20cba53fc5c114fd2a0e2b58a8286cf159c1b34a878ace2a1a212c56f084918b626c862c9577123c13f4ab98ea6121c39d4aa78ade218a521ca270ae9046608c82408c23045404d80b88bf718442fd8728939f075448c8a4292df273c3c7886f12de21aa4e7cab9139e2a9c4b78aba8f9b1f3405e4abb8afa20840ec876d071608e432e889114862ac610887aa871715f4410876d043e0e2a553c73b12de1d4a038c02500e1297e3d58a2384121f0248fc4a5085105a6087816891c7171c48f89b28e0f1a6c37f88c911c604ca1a9c67d0e0e0a441a9896093cb054c2ea41b9822a026c0dc86e693ab043c4ea44bd905212f2452c47d04ae1fa4452863881e704541d280f30b8d269601e81748f6b00e401e87b4837306e405c42c5822a0b1244ac4131129208618187fb91261b9a064c1d90ff502ae10f8820812702ac0648092926f28d438f8933877a167a472c5890c1f08343e0447388e611dc3c642c98722164a145c41308d626920b4c11f0be901de000857710a1000655380770002297c10a828b059101de10f8a230002083452f40018c1e2aec000860f0446088448388230f1a048c1cb8077131a1bfc37c86650bce1a5c4eb89e70e1a05a4329c58f0179183e48387528b1f009c3074585813a194a197c32f015a0d8a163c8e50b1d00062c28abd154e273c09189e50442088c558809b14be24cc48388d10df2208c3fa865d0c2a1ad434b89a9141a0c0c4c085c7126e19ac30682c700012ac610f857712c71db41c5c20b0f810b1e2ef8691072e15f41c583f7058e22ec18384b504ae2ac42c742c7898a0b1c4b14abd8b0a2a9c55d890710dd2aee2be81b6957315dc4344a5f8aee21ba4e7c5770f1926fe05a816e8d67297c11f45858b0a241c4284585954e0854164828b0aee291a145c3990136048c14542c9920e1db2145c9cb00ea198c35d812305920a2a03ac65f0cc6185c35d8075017d0b261e889cf0d661ad444088f685170fdc1c5865b0cba197c45688810c2e271c55780bf067a23dc4df824305160b242c249ff83b21e324eec9070f190b1e16182c713fd1616183868d0d16199c2f9858513b92ade0e684f693cb15dc39940f38136185430b86271102197c070833d048208ec4f289d7003e0b3c0e680f2954f15dc3a942c98b4e2adc2d442c5874a2a9a000c2c9000201041e788c9058a097a329c037017d077e32981de956f0f4427d4ab58ba217a401f4ab387a223f2500c32914012ac637c89ff8d861a5c4ff83368e2711ec25f82fd0e25273e1e889ce955f0bac17485aa955b04741cf8aa6955709ac221458789f6161c2d34aa9936e21aa03ac07507ed2a9e44c898c954b25f44318477101529e60ab845a9353279453c823b13520902551c41308d61a821e6c26709260a8a1c5c3cd071504de09b844c8dc709dc1484127849e1b8a038c071024d2a8626c8493087928ee08e8a3a953f0734120464381fa17f40fe8201082a086c32181829353075c4d44a79821a) (ReplayFast.packedGroup 6 0x26cc32e8891131a0e9c3fa88231466284415886450d0619ac32f863b0d82196c45680fd029621a400083350afa1ccc001828508c6124447c88630826293406a414b83b224640a54203816a1fca0b3c21f144502d643780b50b0e1e3205ac86f11aa1bfc3328753043e1f043c681cd0482027608a8352800321bc3a98839000221bc05a8839041e1d4c162876d15621e340b387c1041e000c059886909261d0432d865d115a224409984af013a0dbc0da854f065e218c1e4856112c106d64798aab0da502763fa88230e821974448898d072204cc17b86250cb622b407e8753058a1ccc2d08845104a25841ea81b5012e027406382030bb906d63a0865b115a168441289610ea6211432e8891131a0e844a7865f0c2e220433281cd000602cc434849310461c1c4e285fb036a218a0b3c7530afa059a107c57d0ea6087c3e081678f1a082c3b681150dce1bfc33284fc816b20e44378753000220e442d886f016a059c41c885b04461e320b3c00306de0d3c41c80b310d20c4c42d821f04421f040c188630f1a104c2b0857d10461ccc00182850ea611ac27d820f022a1b9c04d83a50de61bfc36486650bce18ac4eb824113520374338842f04f202dc0b3844c830709f42a78491084a0a8c15386d304ca28f205ac86f0f1a211418e87530afa088c05a8aa709f6292c0c142238ea60b143b685871561060e558876c816b16844128845063a1d4c2be8003050a087c11182210f82292c10781cd09f623540a886f30dfe1a74332863f13ae09040158975014202d44ac416f83aa1e2a0a5c57d0c39035612e84330296060c3e740c18eae08443b840038ea6202c0b7885101aa000c1a788230e661fd41068a47042608543e087ab0eda1e344e5865b01fa22b4060865f0c2e198c2c48123007a0734496898100f6255c04a81988183162406083d111fa07f20ccc58f008205ec30581fb03d61742079c03d01e505be06a8003069e05bc41c8a5d147105be06a82150eda08343e0880b0ea6238c3c6413d843e04f2001c1990f82211406a800310a21c044de400381aa08543b682130f561e340cc87c1043e16242d088250ea6045411d865b115a169c278865f0c76185c06a82351016211413f87330fea00f40e685c7130205bc44e8839014a0ee4001863706a2229443443518b121fdc112848909790b460e6878c846b035440587530f1a216c0cc87c1043e00f410982150f561db408a80f28333083406a413d942e269a079c1cd0b5a13da06ac0f30f8208d406a813d0f560f2c10f875312721974448832710de2ab44c6885107120d4209ec23501aa21bc07987c110161e3409e87531046272432f86170cba224432d88ad01fa0c9c1a7821f007a15f43fa894f026626341688389068e0dac4288123148a283c1c6889d0112183424e413d81e61f043c6821f0331035611a833510de03cc3e0880b0ea61e3401e88230e661fd42d08845104a09fc1bc87ab07961d4c10f803d0afa208c39987f5022a24e444e865b0cba197c05280fd115a224430b89610b4e260405f83d30afa04cc4c682d10936035434481ff03fa04f42ee4379843e15f40e689c90cb6197432f88ad0c92224430b863b134e25842d383d309e205bc1bc8133131a253c16883a8846b21bc07987c10ea61e3440588230e661fd441c88e30eda08d41a78ab10afa087c0db88e31392196c32e865f01fa22b44488617026626344a782d107221a2433386ab080e043c0b483d702f623f40fd4407807a2274258861f040508d607987c10ea61e34405883911c61db42d08845104a09fc1b98ab10ea621bc2be80f30f82087c3c681b710a202cc434880b007a08d441187330fea07344e4865b0cba197c45688910c2e18ec4b085a7026626344a783c907a613c416882f7071205bc33384b1021205a42048407149a14b44318aa712d912c64968585012e1772079c78d01e61fcc1a981998ea6045443787410cbe18ec30b865d112219240e6880b007a208c39987f51302227405f808903310de60e681151302255c05f80a50bba0bdc2cb83a701b21a2424f819c85ef132c25c868882df0524414816f08c629e455240f38f1a03cc11a8221044608644058753007a21bc10487ab039a0de4428812313ce196c32f8663115a185c31d86bb05ee15c419384b114ce2a9217bc57d1016208c39987f50b422114412827f079e0bdc2d28a0910c62a9c2788869083a19521bcc23504121eac105876d06f215c419385a30dd223a22d1c36b064e225c4824379839a202c3a98845007a21bc41187330fea04544ab8241014a197432f86491122185c31d80bf13020666099898d129e284426580d90d1217740a4816f02760662000c8510b460002079c80b0ea620e4437878d10461ccc079835284b30e4418f86c4846b202c3a9878d007a0de4428812310de216c2be88230fea08d43e0821f04b22ab4477889d069e196c32e865f01fa22b4448861714ae04cc4c68a450c1a13141c68089093b1274559804087eb25bc55843798f1a08d43e0821f10b621bc3a985870f56202c2f1883907ea08ec32e8891131a0e2412c832706a30dac1a3425990461ccc3a985a1108a209401e821f0afa08ec44e865b0cba22b44488961146626341bc8351082e09622f1c2350f82087c42d886f0ea6161c3d5880b11c60f2a11ac78d10b6)) (q (ReplayFast.packedGroup 6 0x4ce1f687350f8e21a42dc85b71482142c286850907c6218c43b871f00d20c341df8051081e0dcc3c684fb10b6136c13182e2823f1eac1f688230e6616341a788eb040606d42e184f1098607542c886ff0df6199430185230a3e1e344eb894908e211f4244886310b6202c182850f0f2e0b0427740bb8b06164437c86970dfe193c08f81690bde04cc0ce80bb003904ce2c1817f02fa1fbc099409d813a208c04e82190446205c09186a90d6a224451f85768447000c41588e7102a0abc15682a900b2015c02a82eb05ca23ac2e1881f04460824388422383aa130c29186dd04432244444857683071d7c3b640f58de215ea04ec09d01ea04540c1420f90aa068e2bb857b08c61e4424388fb090229aa0b2c5770af6157423187850de223ec41b414b8fca1c8c45d41218742068a04ec09d01e9012e18e86ff0df2179c3278697033a066c0a8814f0292012c05dc3a1059e0cda025c04b0be219ac2ea8097014a23244f080ba803b06740cd801d009503d60dc83a5013605940dc81f7000606ac0a580f50241080e42888450ad21eca0dcc18306a506d63e381ad91d621120d1c4cb0b2d060e105875e82cf14ec2bb416584821974440889111ee1b9a0a5c1b90a8a06ca090c3a5013608a432b81210c2a271c05f80730bf104f646886b5142904ce12c82cb1175049e1ec82ab060d048644881031102164c2cb897712a215fc16685d88237170c47541038b020b2206ac29b0afa209a05ac3af114902ce1c889de8147028c3a640ab8016001436a40a38002156c2ba807789021cea022c7b704161d8a001c9070003000c000804500ee02ac13382150eda028c26c8493088502ae13383b906e2068c43a8329146e110203bc001137a01dc4288753022a02ac4288001008a0cd400182850ea61684523820d04761f0432d8589027a22b44228a5d0ae2046c2b085a907920cbc1a38a650aae109c4da86d281570004022800306da2114380860e8147214443485a1000227fc3a98115008a0cd40018285041a028c3e08845015615c408d40a38002291c106823d0c361f0203bc001008a000c1b880770f6a21a203bc9ff000207a43a9811510b602d411f865b115a000c000804506e20ee419a820d0f82059403b8aa70ac61c2c52e855680ef1d4c08a80b5047e196c4568003000201141b883b907da0cd439a8589044a059411185a910c62a9c27883c90e16155c051832b07aa01dc4f18a71024d028e110884480ef12fc08a823b0cc2180c23185270f1a0544319894505860482022c003107202cc43480450926000426c85a101461db406a80770ac2209443181b504fa040a06ac3c11149028e0018839016621a40228493000213643a985a101aa214403b853f0ac220940518863079206d413e8a2881ab00040228003107202cc43484d90b8a14145504045800226f406a8839016621a40018753022a026c022885100ee0e6429f816708ba0ce2022c7530006000441c80b310d2035405a820d0f82084c3d5814b0626059c472809b022a216c4118133108a060c43181ad07120ef41d7871f09320b4411b865b0cba197c45686271102185c2d780e102160df4280804500921ca20d6c5c5080a0f7451a859e82970c4c2e2811502961974168823682cf16842b088250306218a0a5c8810c4e0fb404d88230fea0f242028389077a0ebc4c2810b01ba038438f80c50092126445c4133800223941068213042a1f043d5876d0f1a1d4c04d8115063a208c39987f500060a140e682370cb6197432f8881082e185c19d82cb06fa18444e28585014a0c4422f824902f612dc27f85fe81ab216c41c8001016a26f400080030ea6045404d823b0cb6197432f88810c2e02fc05c80d510a2260c03b40d5910222b404d88230e661fd414285a106de239442288250b4e083418e8985119202943e082cb0726096c22f841709fe0c4401c878c816b291c00040a3813627e2000c001000602d4133886f0146214419a875302660354477865b115a1fe452e834881ab1d4c0018001016a04cc3c6826710de028c428821f0f8208243d581cd13ce197433088910c060354434849304161db41cf8597095e0eaa099c00110de1d4c0518851000616841b68845104a0f3c34a821f0f820d4c05188510002000c1b6884506ae21ba05ac85b016a1eac43780a310a204cc55683ca826702d40b387aa81930b5443140a390de028c00180010afa052c3c6813310d2032448688628267068c1b8831309260f3447a8133099a23a20d1c3710aaa107c47488748297087c3e0886f0146000c00083710ea6059c10587ab0eda04543c681cd0482197433088910c060354434831309260f34099887b11d104ce47f890d050103562618597071221d42aa890d119a206c43140a390b61e344378001016a1eac0b382030f82052c0018371066a15f441187330fea0a143a982110eda04544d9865b0cba197c07e88ad0d82224430b898d142228cc1d3868305621a243358645044604cc0d6850303ae1584209846b0bbe03540518037013202da099c00310de15f4000833506e202d43d5816704061f043a982110eda26cc32d88ad044613c432e8891026612bc4c68389029621a4189820f0a6606840d1830b0e160d1c19484ad0e3d088e2d085a70b5615642b08563104a0f24431822194ba261a107c86f0ea6) (q (ReplayFast.packedGroup 6 0x5a619a83731016103c01e83890ec102760e6858300b608dc32e88910b2a0e8404e40b3899a107c2ab84ad0666003c0c4406180b6160c0db8851063201ac2e18517069e07343b687330fea208c0018335056e0b041df86ef06e6018442d84c702a2027408780b30b2a0e440b4817b0336191c32580fd0d8607ec0ff854b03da07ac21a825b0ba505a608784c7039a160c0b485df117617bc36d841502fe10b4323864b09421b0c55183da8167054426387330fea208c37f86f90096193c34b817f02f6067c0d185ed04b602ca04ec1cd0b06016c11b865d0cbe192444886170b0a26c42ca406189b6124c297405180b61db410587c10b0606dc42885c30e6a15ac52080510b76027453d405180b61db410587c10b0606dc42882110f561e3417b831d069e0f8c0308050860f1a7c31c89bf06b101462e1856b14820cd42db850b0a120704028871e80c3016c3e08583036e21442b5873500c202ea17bc05b0b0606dc42887330fea208c39a8003108a0f843a0865b0cba197c07e88910c2e040c4a781210b22164c34484c3071221a43e386811016101c084888f07cd0aae2e182aa85ab1e4c11087be859b22642c8416582ca26ba164c48b08ea1204406886510ba29d428589030c590b162bd88fb143a118c4f786f082cf016c0b3420f841e00bc019836106de23ec38d42b18e1e083e117856b041e25e2155c735041f21dc44783b1041d08d62e78373081108860ea84c30472088432e420f8b6a142413183bf0f4d059e0b381b680df21bc468885080b7016c001887111ce016c001806f10e620ac438820f02460aac3b78399041a1f1410d82348557016c001806f042a21ca144c31b1105083e02d8003041e21c211fc1150136037211ac2250d3608fa112c09b0bce02fc04d81150bce18ac30880dd01c201b42174203877a13ac2cf4165936e0892048c4290aad016e02d809102c907062b585b9046a07d20a1c14303e9024647382030122170442889ff13ce1974440831d09e902461018219069e27fc2b5831d0b720f2410687c10436087410a876d022a026c0e0885107c6084c3d58133014202c4308891d0122185442085570d8210743c6891b10b504ce00189ff133215ac09981f48383279c458826482671e340e081570b6e08543b684f10b721ccc411833514820f8c034806b0bbe1a4410987ab05121c7c1b384a90266058a144c3ed0e661fd441182c1077a29fc2cf885b095e09e423e83210c760c1436f852084c70afc1444203869e086419a8263014221a42b5831d069e16fc46c82150b7221043b683c90405098e2b581f510d216fc46c85b9046b07040a1c163001e050c2ab83810665080e08a809b1239059602d88e7040504fe0a18133801e294a02dc219046a016c0998263108504ce2b585bf0b7216dc1e48509108a08543b18133107a04fc45741338b7e2904353811389be24ca02dc23502660864476805b042a25fa02dc2190436044c476856903ee01bc19a8215025e016c1c4859b0b720f2409f83f302c904fe35a8881027e1d7a14dc78b08c611d45188a6f10c2107c28789a085130044410413f847e0592089c8ed027e27fc428882313ce048c32e865f0c4e185c3c682150eda026c1cc861101ba044c217427988fa05440b842658b720f2445789bc827f000c47685691332214441187f50e6621a409185bf11b20f9c2dc886300d601841f28a350b3e085410983890eda1eac04d878d04ca028430886130c2a189c445814902b204fa132c09b07121ccc3fa882303ea058c09a81431116155c314831b0d2e242a11ac06f040608d40378847044b0894435423d84462192101c06f10dd04ce1018133047a080a131c783136e211211ec20d0479096642889b70f0908f6037823c847f242c29f8576847b21bc11ac9b70f1d080e037820310d608343df422987320372101c06f0432080c11487c30f82236411187bc84530834037886f044b1e3c2bd88fb08ea1204406886514e62172101c847041a1eda0a5c8150295068e3fa873310461c7c16088ba827b1bfc33285e7048202f40b6857a823f239c3c1409d861a0efc2dd840b0a1a21da037c09d000601bc08f882b0f8a160c10d821d034615dc2bd88550a7e157c0918397027a28fc36286ff0f22025c33285e7141a05b4329411f80de163410c856b023e160c10d821d040608942e585b9079208a447381648453048c30042258b06145c2bb855f0aee15ec0b2853f147e048c1cb813d0dfe1be437e86f50bce1a5c35d82e9138e0cdc1fb82c3051201e44a542238aba15da101c203044615dc2af8843136e1e0a111c20307c215dc2bd855d044a26dc24284790f121dec1118786844b2184518878b14de088e1b788aa840715ac2e188eb0b6e142c0dac8410aed047e04e811e827b279c2bb865d112228fa099ca27145d047e3dd8a2e8177170c2dc85b707c629a2037c00300de21c2028c73500d2028404781b30eda21dc1df805101d501be04e87c1043a086c10c87c100061ccc41180bb0eda045404d89f1074a1bfc37c86fd0cca18ac34b86bb01c203744c280c5023e214409e83f707b201bc358411f87da06d4181878c81771f042c180bb10a20e5c2c986ff0cca1e344f48ab081771f0410880d30ad6208c39987f50b06000c19a87ab023e211418e8133098607542c880bb1169) (ReplayFast.packedGroup 6 0x145c17981a7026502be015805100c2145c2b5809b022a016c1f088ed0b6a08bc17984a30952167c1c48213012f15ac3d581d5046e0a242ab406180c226dc039878e80c3026c08a805b10de0e9411d80af0cba160c44087c1130a08b40d640518ad600ac04d8051012e018405988430abe02d4089810307120ebc4a385e108c6143c38185b504ea0f244f5410380c215ac0288097016a044c08d80b31086167c08185b50946084c2f08377095e1cc44bc806b045a1efc421855f063a207c39787f10056026c08a805b0f5213b4215878b039a08dc32e865f0c92220430b88c90596184405f85c70b0a15e4053825f02d619ac0c0819a8207157c1ef87670205046e52083670bc1044e028809700c202cc421855f14fe040e5188578818315ac03489790a2616da05ac0b3108621844a384750f1502ce2b5802b022a034c1f088ed0b6a08c411680b30a1e02d42f083af01770cb41c380cd1452114c49240b591da1cc44bc83e100b629fc1de8203061e216420287a906de2024079878a816723b4117856b07c216d443082f30aba0a6c2bc4061812e15ac01580d3066a044c03080b311b2142c117822d0b6a0f7c08184cf0846031c2cf8a7507f609fc29a8461034204fc0c440b38056034c04b8061022601442b5809b022a016c19a8841050202ec18c80c102060ebc05a83df0b3e101444785b50a520dcc03f82a504a602cc2ab831b06761a6c33285e7046e02fc2bc816d0f12119c3c341038ad6098a05dc061022615ac0258063025a02ec4f68235075e0afa05dc11307be0afc26780c107f6167a030c1130ad60f844f6826311da08b41188060812f00ac028807310d615ac04b88470abe1e3c1648572809715ac0254097805601cc510823c80e7045402d85770a7602ba028c56b0056026c069886900e601441ef896b0175014601580d3012e211404d811500b628d449b80510b3e142418c83890a6a071c06bc2370cba22044c240bb812e0a0443188450e6a15ac19a83af016a0f7c520859f046a216c2da8979095e1384294852b00fe1eac2028373054a094c4648699110a0a2c3c640978226035c2b583e111da27b4118893700c30ebc030407380b600ac08a886f074a026c43480bb108a261434d8665046e071c18e87350ad601cc28585b7045a25e43e083190b0614d425788ce80e700ac08a886f074a026c43480bb108a261434d862b01c2179c05f801700b6199411b8073047e0c740d980a50d261fd441187331082218c04b80d70f82160c06288cf032e0b4c443887f13a5035e2b588d7045a2a2204bc86310d202ec420802b022a21bc1d2809b108a261434d862b01c2179c05f801700b6199411b8073047e0c740d980a50d261fd441187330582025c3e08583018a233c43f81970bfa07ac443409790d202ec420802b10de0e9404d8845130a1a4c34e831d066a08b404b40bb8e6a0f9c18c88eb045a28842b583e113da21bc01580d70e3e0cb4081854d0366028405d8368820721bc3e0858300d60d3c1d287f510461ccc08a805b020608dc08d84af0b2a1bcc37f80fd044a06a40fd411b838e14e40f881208207160c1d2809b022a197408d862711220384169859480c30cb451083e100c20e1c13d8a290199035e475822d0f821cd41f3806b069e00ac43783a50fea208c399809b022a016c16080d70a9a07ac19c869b0cca179c3158225046e02fc07081c9002e221a06bc2c110de23ac11687c10b061cd41f3806b045e15ac1f089ed069e00ac1d287f510461ccc04d811501a6016c06b82dd05be046c11b81c7042e051418d8103067105162ab81a5028a0642090c369053a09ea08dc583074a026c02d865b0cba197c07e86270c2e07ec08586111102043e19c870d063e1dfc0c0410985a21eaa06bc86f11d608b43e085830e6a0f9c18c8a2110c60f841d2809b01a6016c030888f1016020403e80d705c6094c10b833d02071a4c4c781a481af12bc26d885b04ae11a42e440c7899e1bb2060c81d07d502ee06b8362816710e41398007123d02be3fd823a805700ac10a876d137600aa04ec47f04ae1b6446f833c812f15ac2dc82d7038101862e186d680a315ac39a804b92f202ea022c4710e3100ae015886f02ca1e3c015c02b0ebe00ac02588e700b626dc108816700a220f402287a31086170c2c187410cba22442c88a1d11f62002028c9b70422082c0b3856b00a21d943b585c307c2083c2dc405180b626dc0b38335039a1d0432d865d0cbe03f444886170206253c0908577143a23ec2a0853b1112164c2578389015e04244e3858500a207ec0fe817d0c3e1acc04b8061103e1fc443e40618cba22442bb853b0b260e2447d8a1d058a170c1f0820f0d0216ec285880680a31ee416a87bd14ea1ec2025c02b11ce00ac02580c100b608843c5404b8056059c3c285c300960ac41f087828097046c3c1402b80b61db410582110f821eac2c1878d005621a426188cb0e8100ae3b6820b0f8208443d5878d05ee0d3c0e6805b0b0606dc42887330fea208c39a856b066a170c028822f12f221dc03582ab06320f241ef85b300c2098c24c80b310b6131c0a8809d021e05a4142802b0b2a0e441d085d91176188c0bd819b0c8e03f40fd81ff03da031a015c4c702a20274087831d039a1be4448804b0d8605f40bd8aa313aa00ac31a815d060d))))) (q (q (q (ReplayFast.packedGroup 6 0x1d61e283b50ad601d4374826280eb15ac1da83c50af6024c04e80750126026c45f8262813b25f44da836d0369026e35184670cf5024e501826280eb039c1e283b50776024c4618075015a0fa204bc58309f5024607d80b080e71f443ba80730fa9022e2bb857b0abe2384240883e810f25f42bd40738abe248a030c56b042a084407180e9068e0d2c1ba8253150a09a414f826100e61c0c04380ff0262155c02e84110496230c0f9845b0a16022c3c7873b0ee21dd43c2878d00c21e2a045c09701160244554886e8117022c42d40978f5226dc3d5409192e6054421a86c70cca022c3ed875313d22142045c99d0af5021e1a5838700ea0afc125407386960d1c1ba826104d215ac043809300e60e1c03a40878d4619ec33b875b0da501d62b588c3002207c42ab84a90b7901ce1f482bd012101be195832901a101b6193836b116d01860ea84c30aee14ec48a405b8766089a029c26d05fd014626c834314d900fe261803f145901361b588da804303b42c740178006005c0298873009a016c0108855024608ec49a82150edd008600b8003009a014c4398791136e0144495886d0042231c42f40218006005c0298873009a1ce402d85c5042a1dbc08a809b0aee08ec2af892b0cba212401088810d82027440740538006005c3c8806100a6217a030c94d00990086248831306de09f42a788c1054e1094010824a80a7014c1428017000601343c889b710da059c42a849311360142029c017000618f402640518aee0136001801710e10116414817502b60c4201fc8930b2d00d623f857a805712ec4544019916608ea00bc02b0136045402d8019002e01cc2bb823b0a7e15742af865d0cbe24d444086170676184405f857b0142118c146803500a209644e140358b822194423880d06de16c200bc01900561fd441187350e66026c08a80d300b608ec32d865d0cbe198c07e86271102011430b86bb10d201340978851007e184405f88af073a0e6403a82290142022c07b80350792038449e83f7067a23dc1bd8043002e202c17a825300a6018411689790f82021c0f38193110e07ac4c2810f03f501862b581f50b7a115422882a480a721a44ff82f50476197431380e1002e010c01a86610c06197c31d865b0d9203f43fa88230e6a1ccc431887f0f1a11c417d851900a608b44bc87c1010e079c0c9888702b207ac531813903f5014e2b581f50b7a08340ab81c30f82112c0b181351521013604d805b022a08ec32e804510d222442e0886f074a27c42cb87c109861fca022c5bf0b8601ba00cc02b022a016c00c8045009a08ec49a8258809b00ac00c804500a20134029865d0cbe24d436086170c761c9c2b5806111b2142c50f822f12f21e142e3880305de124418b81c703c214bc3d284af09b2212c37881510b31013608a805b009a213a030c02b00a624d4426855d0af211d43c240538056045402d823a80a301cc08a805b10a6013649a823a808b00ac0698019025e026c08a805b0e6a21441cc803f0ad6011428b823b0cba197c33186270c2e1aec07080bf07ee010c132803505ea25e4043821303cd0116015801910a20e6404d811500b60134422804501ad0136434802b003200fc42883990fea208c39a87330136045402d834f07ce01ac02282370cb6197432f80fd0c4e220430b822901c223dc19e861101e2022c167801f0082182c2f7804d0332183a022c02b003200fc1098108807f214404d805b00de19744e540198056026c08a805b00a201144db823b0aee197432f853f0abe189c440861706760b2c30880bf0af60064242847904be19a433686090bd600fc029806d0082022c06d4045808a00ac028806101360454069805b015e211418e8097071227fc4418236812f016c015811500a2018402287350a2e15ac2cf80970b7216d44bc850f01661c7c4ff82370cbe185c10984ed0f1a10742e3855710160cc42478315087e10141358297112902ce015805100c229fc059409780560144030859f00b6034c08a809b008a02bc42284450fea208c39a83c907be0f8c51b80c110b601ac059871f0932108c26b80970f560e4c1d181d50cce08dc33785e90cb6197432f869d11021b0430b88c9126202fc12d8245007e246c50340b390b600ac02880610b3e12bc02d80d3022a026c02280af108a208c39982c104061eac0ea82370cba197c44086c10c2e261446486110726096c052824911e21e32057c56b07c216d42878a770ad60f842da850f0e6a23b44bc822d046202bc05d871e815f167c25783e114fe080c187885b0f5610140ea836f046e202c32e847b04ae2862022c02b00a2026c08a805b015e2114022838913fe035a022c0b3045e02bc420884510c600ac02880610a2e15ac2cf84af008a02d44d185b4816b12bc39a897900d60c743fa88230e660fb4015809b022a016c1e483df123a28dc38f80a710b6126426b84a508ca0a3c3d5809703aa0e4c1d182371176199c33084f90d1a180c4cb40458e6a02cc4bc806b045e02bc422831d1082218c3fa87330056014403085170ad6026c08a805b056e29fc10182f310b61eac2da828f03aa0f2411b891d0cba197c05288810d82185c4648045149202fc12d814d156902ce0578845063a2104015805100c215ac04d8115066a16dc2dc83c9123a028405380b30a22050a059c56b0b6e) (ReplayFast.packedGroup 6 0x14dc071413f921a038a09ec16101c504e60af80e2826709f407141318a26038a097c50f01c5049e28380e28243159c071411b8ada038a089c4450929043e2b780e28213123c07140fd8922038a055c44502c5019622282f280c71184071405d88b2038a028c45701c5013628580e28097108c0714033883a038a018c44504f500be24680e2801b111424b400b883e2a72002c0fd021207dc0328063006200bc00285a100990016006800500161af4019804b0d5d00ce38780330e6a0034002800b0cf202ac395805d08c6121c4bd893f00a21cc2055c735090201762bd8734809b08cc0fa404b802e1c22019c0330e4a239c39a40338e6e04240fb806500c601740198031001a0014017800b03ea02ac10c87350d7a08cc00b8813009a0054370804b0d0d0426032806300ba1c54017803115061ce4006800b000a000c35e41038ab215da07ec7350ade038c50e870e81f72a2c49e40f783b2279a077c5bf0b3d03a6261871c81cf074431840e38fae039c43180e310c61e24077856b01d2213407e80fb0aaa0c9c42080f681f71ba407d40fd86e223ec40340fb868e0d241d6826c81f30d2c2a8827081ef15d423188cd12f903c625785d681c7038c3c440ef8e5a218a074c863120e1f5c43380e910ce1d3c00b883510c61e244db88610af6118c4be848110ae13640288267117a23d2074c7d710c621943a78017106a008400a876880430084025c04b1395039e41a80170e9d01c631f8665047205c40bb80ef035e01c2072c8910d82054402140e3929a215a070c9070fba15dc2ae855f0fae1f4447d857b0f921204243827d0faa25a43ec40db8ace280a059c39f0165035e1348261150103463ba87db0fae1d6c3ea40c18992067c1678436817f13e40ad844e8177142c52a40b588ee2692059c4c30b2d0276335868e812315b44ed408b89e61062043c11d048101e60f685f680eb08140de818880db074413c406189061a82010c0210326012c4f381ab073e241c09185770af6239c29d895b14761bfc37e82e901f2179c35d89c707ee01e428d81df0bf217cc47d86ad0d16049a010c04b13ce06ac1cf8907024600840e9857711ce150429d895b14761bcc37f82e901f203f42f3862b138e17e448986ad07b20dec100819501bd008602589e703561e7402589e7073e048c2bb857b11ce256c37f86fd0bce1aec1fb877100f205b409e8021012a02fa025c65d1122256c2bb4043898e245a00ac215002a1d4c3fa88230e6a1f6c3c6856b066a010c108820b01161eac21081cd0aae0c6c1938a5d0176218c420804b04a6099c4058aa5007a09dc14886730cfa1a7431f835d0c6205d4050804502ae01ac4bc81f48097010c108820b042a005439a808b0ad601d42108557064e02ec1948441009602d404e80c0809708bc0f78147094e0632021c215002a1f6c43787530f1a216c02182110f560734263820b0f82160c4b788510d6e202c01e84f70c7222442c84043842a005442d87db10de1cd43c6825300da010c0258a0b10d22ac423e81d902a2270436386c30cca193c37c820b0e82066c30e81f90f81010e030806d04a6085400a886f10b61f6c3a9878d00ea15ac02f82110f5607340a884c704161f042c1804301d601bc1a3855706e210444058435007a1b1c31f84f68087010c326407382a2131c4b789e90a861974360843480db085400a885110b61d4c43787db0f1a082c0394061842a005442d875310de1f6c3c6806100da082c42880738f82160c1fa4061842a005439a80750ad601cc007832b068e01841ff812b080625e42dc4073842a005442d875310de1cd43ed878d0ad6024410582110f821eac2c1896f10a204ac43b897903ea070c2de84010b6d00562b580730422082c00a84210166155c19383290176030404e8086816b110405a843e813b099c35b809c818315ac03a855706520c9c1368263088210fc26d80b50d6e172c2db85b91346019c1f440bb884215ac486815f04fe051c5438461037e063205ac95f092e170c29485b6816701cc00a84210422082c11781ef028e0634253893b11e50056039821104161684045800b000a00cc39b870f13321c5c32c87af04321d042c1865d1122164450e84c30d4625a400a408b80ea15ac045834b068e1ba4133826f049609b406588c3070e02b41ef83748117082c03a856b0aaa0c9c1958329137209bc1a680bb0d6e02cc0458979009e02d205dc26f087e15ac1ba809d0542098c16d802281671554137843f00ea0d34194820b0ad61adc04580b5009e0b6c02580090166125a05ac0eb004604ac01640b38a1e0d9c1fe85bc811701bc072805f005a008a039c07300da022c04b811e811701b42b586b704c20dc445b83290116098a039c073064e01d41a3836d012e1e1c057c0350ef5026e0e6816e812f20142bd4073842201cc2bb853b0abe20f441f88470f461e0c4b78748811715ec2bb808b08c61c0c42040758ad60f1c1dd83b5078a01d42aa83270682098c04b809b013b15ac22084cd0946172c528409b8af615dc2af883f09021e0a04bc389078e0eec1e2820b042201d42aa83410ad60ed413187c10fb61e3442887ab10de160c3a9803f12de21a435c885a80eb084410583c5076a0f1c03a809b0f8215ac38f8a030f1a1eac4378863012e216a04dc075078a0ed42b586e90e3d)) (q (ReplayFast.packedGroup 6 0x13ba07ac57f0b0203d207cc4470a49038e0e98142811f02c4047806712a9015e02b879b0f5623ec3b840078ad6155c0df81b704ca001c0b784390695001e003842101f1015e02b87a10f56038c13c855d0abe1e8c193836d02d109a61a38269069909e62bb87aa81c71dc43d580570f421cf40718759002a05d2071c7710f5a1e5402b87a10e7a09e43d187ab004209ec07189b70f5109ee50e87aa84f3239c3d54169821e0d1c1e183b302d21d7213ac27706460d7411481ad014e0c22080c101070d09ce0fe824680b301641c3427184fe018a110c37f044109460fe83270ad209420cac32b032906060c085b881e303c42cf4269865609a40ca4205836a07e4102426b83f214ba0a9c1530fcd09960df859e813b180c4428437013a149a130c78110721f8c125c24b1071095e44680b48497095c125874684bf07c40d2424b90721e040ba824b04be145c473882e84bf1e04419894d1071096e06180c50489096610e89d084af157450d878084a307ac1af424f82ee14d2125c8fb0ffd05d648381750aee157c2bd88fb1092118c240880f06da24fc42f4175920e092c41d411b865207fc43a40e3864e046c099817501fa038a06ec0c3012a0372125c0170fb9069609081a48493097433580f4848f1c2c04840718baa035202ac05500e100a602a8028808b0154022424580aa21f2054c055015108fe02a858e846b0154321422b80aa091a101c055062106be02a88ba835b015433341a980aa1a220a6c0550be9052e02a85f281eb015434140d580aa176a000c0010fb5020600880130012024a02cc3850aad015e39e80170f2901560d688230102053441382af055a0aa402c805700aa0ba42bb853b0ab620ac00a82f114761f2a040c14d104e020441182af055a0aa402c805700aa0bac17280d51056074c40f8249047e03d429d855d0abe052c1938235024e147440c4127864e036c01981a881eb020406a882b03a6207c11f85751045035607a8823055e0ab4154805900ae01543be848101aa139a07ac67f1045020641180f510320204240877c81c707e40da82030266058c00282a281030204071857281eb020441180f50ffa08f450e877c81eb0914071c2af055a0aa402c805700aa156c2af822b1055020609387fd01c60924040882303ce03d441581a7035e27b40908569044a20520d3c32903fe0d1a093c08101c609240f381f904ce124c105890103fe06ba07ac67f0efa035623a848b047a1ff2040c8231032049c2098249029a0abc15682a900b2015c02a855d08ce069c366870501aa20ac04087fd044a00c40a58327145502060a681270aba20642338413034e1b3438280d510561b2c36080e30492079c41381f9041603d40ff81af0a1216ec04089890f3a2a8c3be4127829a209c071824903ce092c07e81f91046082c07a838903fe06bc1768163024e020440a852f0b76157c257882b0afa0b1c06a424b8ffa2064124882308fe0abc15682a900b2015c02a824b0296046c1278327068d093e071824903ce07fc0d789ed0cfe20aa0f3c1e703c2082a125c24b104509260fe81b51046205412487fc8497157c4c842498abe09162b9848b0ef9038e40f80e3104620542af823f0ae508f6084823c847f08fc40c8479104508fe231823d0ffa12243be423d836a24fa071c81f01c61f2a11ac34503c207fc06d81ae81c7208c19382351056038c33f88c5090a08f408d81750ff908d641181fd0ad2228411a823d88da121409987fc846b15ec4114083841e020c10542338ad207ac4f641ad835a1f2a0a6c77d104615ec0a68475104508ae0f5814a829b1d143be814d0ffa208c157805500b2015c15482ad0f96084c3ce89b70456207c0a8815f09cd08ae17382e5091600f40e6877905250536411810f127605344838822829b1f2c0d6882b104608ac15782ad0552016402b805511ce052c0998327114205341a3837f000a0d22115c36d11ce2052029c2b500a508a62b28606844b159449340bf88e202fa110c3ed07d103d620680f4841f102407a420b880a03d2102c40f01e904a609480f484070f7407a4201875e03d20ffc3ad01e907f61b580f483f70c6407a41f9862603d20fbc3fb01e907ce1f180f483e30f7c07a41eb87c203d20f3c30d01e907861db80f483bf0ef407a41d38b8603d20e4c3bb01e904ae09580f483830fe407a41bf877203d20dec5c501e906de2e080f4836b0dc407a41b3824e24220d7c0130022002414141ad8e8a005c40841a785ce0bac22440f590a2088c42880f50f0a21440d3874b0fa6005c09f88308357124c466409d8586097404e8304835324941364199884206620d3c8fb1005057e26c815e834b01342da41a38096049c25641a1821e155a086c21d021a08ea06bc5b7010a0602002c00501ad06660028250832f001415d4195800a093a0c8c0050dd502060028080830300144bc4177800a0782034c00500d1009e013838282eb0db41af40938da6001412782b3057215dc2ac855d0125038e2ad8000817702ec07140938126038a048c09101c5036e06d80e281a311140684171888a268a063c0c701c505be222891e82db1114552416b8456038a0b4ca0301c5059e222884082cb27cc07141638f3e038a0b0ca2501c5057e4a080e282bb2364071415792d2038a0a6c70301c50516222897c8287) (ReplayFast.packedGroup 6 0x3de4eb85e503b203dc23e87e911f20272070c1b70275035e06b80e1024a06ac0b68157012209fa092c0e1024a1d4c23185550066107c0b6805304ce0d2c1c48a6510de1f6c4f4865d1122165c257844281c321a40708471027d049623181650552099c0b6401d83aa08e410d808703ba09640d784b30039044610a8182803b09040888a0d0fda04940d785ef02fe00720d1c22d0275064e01e892d017a022411f418183a604ea029c11b036a099c0fc8493079a240400480530aaa03420bac1eb027505763ed803d156e039431c4145827621a43e3825f1531044e434805f02761f1c0fd80570a72044c02641418e9a11f43a8413793361b4a093c4211199004e009809081df0a9c54d40e39016120c42d40e19016122443440d781c2035c3ed40e181ae05d439f40db876a060a06bc003027503460f08910818f106c09b40bb8a2e00043e34007800e04ec051c9070001016e23384750f0d001e003805b03be03ba03ac775002e1e0202dc07500b6020203ac007040203ba003c00700b606f426f80bb01461e640f880748177137c003805b01022804057c0af04c101d60418074800f016c00381f10176137c04040bb800e070407740758ad60602003c007037a069403a80d0800f001c057c017051d001e02d81bd000e0a1c1304007837a069402d84df010209840da8329000d028e10081df0f3101d602d81bd05020954127405b837a142414b84cf056208cc02d83eb08c601d4063816704c20a3c00b85790fb501d62b581f3037a1424267805b00ae0ac411982bd0b6e01d4007829c80b7133c0fb80ee806b1f6c0708774802b00544ee813a802b1e3c3ba873b0f1a005c010801480331e343ba80e301761e0400c8773041a1e3c02d80a3006a1dea051c1410369016e02d80190ee608343c7820901c602ec39d80210af61e04231805d127e1e1a02dc77b01761e0401ac0350f0e016c0198091023d016e494877a803302ec3c0801900b6084c0df80af02ba028c02d8213003202ec3c0878b01ae1dec2bd805d08da08f43c340af803202ec3c081b50ef602bc06bc5150f1502be00c80bb0f0207f43c1855f00b606fc10980a3837a26b43c3805d0af1016e071805b014624e439d40a38f1e006405d87810cba224446985770712157c13c878280b7047c10f813b003202ec3c081fd04a215dc193855d11c2036c3bd80350f0e00cc09389250882064c113401981c600640a0878e8033000c09d805b0f0e02bc2bd82850f0e118c23384790f1616fc00c405b800604ec05d878101ae0d3c2bd84630146099c02d878b08da04fa02dca6d09b20934480805a81af000c09d80bb0f021e0c0b0877b0af6121423181450f1616fc26c80d682c30c9c1b68a6082bb15742af82470f050506010873a81c7038c483813a81c702ec00ac781002a060a05dc775002e1cea051c27f0ef611fc0a284850f0e055c3c5405d88f211fc233878b0ef6043c051878f120e04ec0e980bb056601743b981c704fa1bfc332823904320a2c08f40a388f21e2c23f846708c610ac0de801880bb07e40714019842a060c3ba810f0ef6006412580a30426167c10683c30766089c02581a302c2050402e40a3821e1e3426784df04c60ecc4a9811e8033043c3bd80a3003204ec0fc80d7034a06cc26f81f104c500661cc81b1027605740d2877504320f2408e80188363028c3ba41858392060a0a5c1d109860ad209dc2af0ea9042e4d5897080db074404386610c06197c31d865d0d821924313801702a211f425f871311f2030421b806d0536066c3f0825d036204ec24f86690b9a0924320814b012a0e3c0858184856b12244b842b388ce11e4026878a856306dc13240b9814a025405c41ad8cca193c11b87e1033e066c10e821b029a01240bf81ac855f21c40ba8790815b02b41b24287850e093404042ad88ee27f20c3c427030e12b212ac4e503be167a127c2010f3106ee0dd88328057076401540a9814e095405441bb83761f520c9c2d905ba0d1202ec19300b9023e0c9808e8287064c0a14057849e015a0b2c16500ad01d60c9807483db07b402b42ab83260e2a154c99300ad05de0bb8056830f061c02b42a789aa015a152c19309d907960c981e48317064c0c5418d83260632151c4e900ad063e0c9818e842f064c10b42a189a2015a14fc4e300ad082610480568423084402b4065838a019214ec333117d07b62138620811b07b40618095064a0234352835c853707444fd42978ad616d2147c753051b01dc2bb41e383c6015a145c1d303d616ea099c109124101de2bd807715721d4203bc55f0e92157403b81330e86122c39d40778ab61d542ae815700ee1d32144c03303410a0e19481a0850306f44d6400b8016015a109c21300ad095e26e805684531a74114424d878603ba064c481100a04cc41f401386da032438540118e8612243a8400980260024008824c8377005c3a641a9898603a4451859681f7048c0ec80fa82b7072c0ad82570fd906261cf811d115104d60d481350bb901764b281890376017213ec4c710f1065e0fe88a0824b0444092814c81af048402680d682d315542a9832706560ca421e844104da099c137819704fe003409c8169133509ee180852684f30c9c0fe83468467074c119411b836a046a051c017014505a62558062828700cc21f8441005e))) (q (q (ReplayFast.packedGroup 6 0x140018035003e006c0e684c70311006e0028021073e048c001802b0e661fd443481b704121f044ae86ff0dfa199435d893913ae04343f68219003600a4235804d02760f2408b401b829a17bc4ae86ff0c560e7c25a84c5035e031406f801b0ded00a6091839f12ba1bfc31580dd0cca1fb4010873313ae043406a86f90d861fd43f589e512ba1be436187eb0dfe199408689d70de6160c010839f0e661fd421880290a8e14f42a480c30469007e01c8035000625340028123002e000c108896f039a054426389e900e6150c45487f50cba0e6c32486c101ea067c030866b003e0972014c5830246245443c82cd0396075c37f86f9043a035431f86c30fd610c42ea84130052054a021c34b00de03aa01cc73b000625343a9403783c207fc38f4005800a1e3400180370302250c3c54037800a1e34021873b00ea000c4a1878b00f6047a002c0430006017404b8335000a0a3c08a803900ae00dc0258003066a0a3c08a803700ce001c0df82790902251c421406780061204435807b042d015e01c800500ae03840c08aa880af00e400280970086084c4db886b00f6211c02b81c9030601f40414057800a084c01c89b700ae21aa025c0e1030221aa01cc04300ba00141478115012e000c19a809d00720274147886f015e08343e08265037e06dc19a80030a2e012c03584a302e201941528067038607140ba88dd03ea293c058406b8e661fd40e7806b1089012e28b8265041a1f040df87330fea0cd40018273108a01ac25182a511ba01e4025880a80f312fc0e68151022a1fa407986190c72086c44f864901321f840cd817d040501ae25f847d039a05440db8115045a07dc10c81dd046e03cc034865d0cbe01ac32486c10c76066c060843701ce05f40bd817f0b9a096c1158203012a01e204ec21310dd00e63e38037897e11f40e681510876090401c803d006e0274330400580062534021805d012e000c0648753022a1f1c05481cd10d201ec0db80e308262a8c35f86c70d92199411b821903ee13c40e4800481c7010c02e800301921f1c43480a90b1a01340d980d281531f1c021805d0ea604543998097000621a403d884501c6104c02b84f1039201f4235880b01ee06ac0e581d70da21b3c2f38605015101f60da81f900fa03fa054c03d04ee1b8c05e80a90525015e0db805703ed03de3e3886900f621143a9811501ee08640ee81df046e01a432d81fb0d92015c27881c9038e06ac40581b501ff079c092820a80af077c0ee806903f6015c0ab810081ef1f1c434807b036e1d4c08a81f709e2072400286d10bce18fc072880b040201f60ab816500f9039601e87cd0169001642281ab101606d40d38081000a07841a640e38f8e21a40db8145009a089c0fb81dd03be05dc0898068819311f425d87530606197444880e510f2297a05dc4f1036502be0038868812f02bc02e40838426203202ac1d100a901f610281f901fe04b40ab807d00ae07240408005053e0b8a03dc17503220c9c0fe81e7012e02040ff807b041e020c09640978392073a02bc05703c6020202ec003129a1f6a02dc1eb0459010e00180430eea1cec03a818504f21e343c1855f00ba0842021c003129a04444378211008602ec082875304c2061402d800301c60574405405b840a04a4095806903a208b2021c7db0422010c3a9800312c6131c0a888790dfe1bec33280f710d1010e00180170282010a02ac1df03e5010e0a881cd00aa1b1c37f804280ab199402a82408007000c3ea404b836a0d32001c85b0376000c12287868007000c0ff81e11526040c4838173064e155c025899509521a140e740038f0e025c1c480c90e9a047454f86630d76008442e80030af60fcc0db899d00b60f240e08232812f03243a681bb0f0e216c11e82470712061406d821f007e287454988590aee025c0b1823e848f216c3c381bb048b025c2bb8953047f157c41f423d82222172064c0c9042105ce473883e81931d3442d817300421e1c0dd823d107e08fc2ad8197019215ea11fc57710b508f6473885a82e7084c42e415981720912020c0410baa09dc0ac80c702e508e62498267055108ce0268214821707540858a2c846301340fb4207840e017c067422f802e098202ec05d0ae908b60db81df03ed085e4a38846839f05d40de8214832f05d40de8196836706dc10b41058ea6005c3ed4101830206dc10a407b820a040201dc03b039e01ea078c3b301e2243a0c8c32703fa06f40ba81b30321089e07e826a844b055c0324217834607da0d8c1a30275019610a80650401022e13b869d0d92022c0d840578542015a0c1c2250099034e0698216825b034c09640cf81a6033a066c0d3019903ae0758182842308440c141298252060a095c12b0305013e0278182843f0f140c140cb8196060a09dc5bd027508562da813a840316e409d41f78b6e04ea0f9c5bb027507c60f9813a825f04bc09d41eb8a2204ea0efc22f02750776118813a83a70f9409d4131826204ea0e8c50d02750726284813a809b013409d41c78b6604ea0e0c5bf02750486090813a837b15a409d41b78ad604ea0d9c36d114d06c62b28274811b029404641ab8aca0ab202ec48100b9032623a80c8826700cc09940ef883e03ba071c80501c506961c4859682db00cc11e827082cb0784040415783e204ea092c1ff0101) (ReplayFast.packedGroup 6 0x3e1178752800b01343a980110016013401a87f5000a003c405878d08e6073400a886f003621a4516865f0cc218ec3288603016a03e4390401b809a028c0e0804314ca01240db89db00510056008803d006a002c0e68123073e27a44ab89450cbe198c0a4814f0c2e18ec35d803b125e03b40228089004d003e01a800b000a013401c800f10d228b432e8891016621bc02680a3121e01cc0db8097003a0d2a007c039000a013401a800b00ba02443c6807b01260d2c532886f13d21974448800f095e0092002c011006a002c0268111000a005443788691016130c237810a802b00440268035022221bc005800510d2130c0ea87f50e6600e40578167108a1e3406089e9007e196c3308389071a1a74301834b01d20bec18d83ef06b500160088035009a1fd43998123066a002c002880b0f1a11cc0e689e9007a197c4a289570c2e05240a7801b1489001601c805d012201ec049800480170044026803501461d4c39987f5045e08443c68115018200bc01980311016065c01e8167108a09dc10487c1011a002c434830303b2196c32f89450d92185c0638981003d002e051804d0ea600d4117802f036e011c005804b0056027c0e48186801700bc01a804d0ea608bc020800b006e0052020c011014601343a98035045e00bc019880b0f1a00c40cb8845036e00f4060825300ae1b8c0ca867300fa155c3648157082206ac2788100805f013401a8753045e08243e0821310de08443c680c10fea1ccc017880b0022056c01e8583073e04544ae8a3b0de61bfc37e86c90cca179c315863f0d760464120823b021a260405e819301ba162c1aa8041002100be02680350ea608bc109886f04220e7c3c680d100722734434800b0606197433188910d76165c08b84af079201b40174009814606f41938197019201ac004404f802219942f3863f046e086407240418c1a0102026c2230021010e0e0806e800b00141a54033807202540da800b117a027a017c01101460192016c1c90201004e00880a300a2104400981aa804b017401c804c804707fc1c3402180220af4112401d80d6299200bc1b5030a020a00ac34b0aa60d2c2aa8329032a02a4062805b04c500460088015020a20e200ac01104c200d400b828c8023005400887f5010a1f7c47d8776802b043c019801500b201841418262802b0334043809680230044042878f101a23ec4374011814600540178085021e00cc0088139028e05e400e80230fb61e343a980c110d2202c0ec84c3007a042c01081150606197432f86610c92224430b8603033a165c28f80d909e202dc05d80a10321008e017808501620062010c18504f206e405d8131025e063200ec1ed013d005601982828023028c017808500221ccc3ed878d0ea60304434880b002a00740114015805e043c019821100ce0e7c07d4011814600bc042801500ee1cec0088574802b00bc01080150047010c019810f005600bc04280d3004a068c0d0832b012e065402b8023025e0fc40d881f1019d008e040808f05c205ac011818b040e00b2021c1b9019a065402b8033021e0614042827904fe010c03a804f013204bc031813d03de01a40f8813a8087015c011802d00fe017c0214015810a0054058ca6f0af50086017810f0066084401080678056027c033809700d5027e03c808100b60142010c021010b0214058809f032a0332000c1990001034611c8000819b0a2400040c981a20002062c0ef0001014e0298000818704dc00040c181ae000205dc16d000102c60938000815f058400040ad952e0002054ca9b0001002e0058000803f007c0aa409f8266000204eca7d000102660a18000812f05a4000409582360002049c33f000102464808000810f057c000403380660002042c1090001020e416800080fb2a34000407b927e000203cc26d000101d616d800080e728dc000406f935a0002036c99f000101ae374800080cf0a9c000406189a6000202ec4930001016e151800080b31394000405784de0002028c441000101362218000809710840004049883e0002023c257000100e61338000803b0bf40a581a90dca0e7c1cd838d0cca193c00e8962805f00040908033005e01340288091027e09fa015c15703fe0ca402c402180421f6401085150f91009600080330121007e21580008037022404f400383b609ea000c003120e000400140138176034a007c39f0b2d001610f80db0101000e00c8005129a000a002c28f0036001400187db002e048c13080250fea1ccc00f811110d208340db801300560c9c4b380390b3e28d40b781d3001e08041c381dd019900e61938967036e007c43481e914ca16740e4805b084e07dc10a8219020e03cc034880b010a0db41a489b5053202b4049402b800611ac10687c103d205440e680050052167c2578a3506ee00e40784029836e299402581c903ba07da009c7db0246005c1308111003e07a4434820d0f8205440e687330fea00ac10c80f3046e202c32e865f0052004c3248617095e28d4422819f03360ddc023804902fe05f40ac4025851e1f6c00281230036000c23e81d900ae054425f8111010e10ec32e80250d8201b4121843680af084c00d404b94ca08840e48214807306b4363402b824208c2014c04d01fa08b404281e50a61007e0e088688037001400a801b00062534437401b8072)) (q (ReplayFast.packedGroup 3 0x55c015801b0046015c065800080270044051804d0012202c0028031032e21142c68019036e00f401a800b039a03043e38869002a0454027867d0da21b8c129801b015a004a00dc005065207fc1a540158022028c0db8277000a01340c281b9002a02b400b8555063601441298079052200b433983c90451005e03e834a802b00440028185014606dc005804d057a0ca40ab809d0696008c02a818f00ae032c05580c28013004402687f50e6600d4005800500a6005c04a81b510d2045415580090f1a026c261865d0cbe198442280c11122185c30180b90a3e06942608597130213cc1348395026900160268035000a) (q (ReplayFast.packedGroup 2 0x211413b81670fea1ccc00c803d036e000408a804f12ae251436886e5014e02940a4814f017e000c03840018022028c0268009101600140188197108a00640db80130a2e003401e846f0016130c01a81d504ee059c3fa81850002005c18d8093069a094c14882950ce619d417c808b14b5000600280a30652) (ReplayFast.packedGroup 1 0x1a804d001e0014000804d014621bc070800704ca01cc0db8020800301343a98011009a0024405801308de002c261803503aa028c0028031032e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h44 h58 h64 h90 h91 h92 h94 h122 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4106,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1472 u30 30),Z2471,Z3403⟩,⟨(R u71 Z368 71),Z1814,Z2662,Z3663⟩,⟨(R u71 Z742 71),Z2030,Z2824,Z3880⟩,⟨Z1038,(R u101 Z2313 101),(R u57 Z3111 57),(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4125,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1562,(R u121 Z2523 121),Z3445⟩,⟨Z493,Z1864,Z2722,Z3719⟩,⟨Z776,(R u57 Z2074 57),Z2882,Z3922⟩,⟨(R u94 Z1104 94),Z2346,Z3211,Z4008⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4142,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2592 u82 82) u122 122),Z3517⟩,⟨Z602,Z1905,Z2767,Z3776⟩,⟨(R u65 Z849 65),Z2148,(R u57 Z2922 57),(R Z3947 u76 76)⟩,⟨(R u71 Z1172 71),Z2371,Z3293,(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4158,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1749,Z2646,Z3617⟩,⟨(R Z678 u30 30),(R u101 Z1941 101),Z2794,Z3829⟩,⟨(R u91 Z961 91),Z2218,(R u57 Z3010 57),Z3969⟩,⟨Z1212,Z2414,Z3331,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4110,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 (R u90 Z1531 90) 94),Z2484,Z3422⟩,⟨(R u1 Z389 1),Z1830,Z2666,Z3670⟩,⟨Z758,Z2035,Z2834,(R Z3896 u76 76)⟩,⟨(R Z1070 u69 69),Z2329,(R u57 Z3118 57),(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4129,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1579 u27 27),Z2537,Z3454⟩,⟨(R Z519 u27 27),(R u37 Z1873 37),(R u101 Z2738 101),Z3746⟩,⟨Z788,(R u121 Z2096 121),Z2886,Z3927⟩,⟨(R u7 Z1132 7),Z2351,(R Z3234 u64 64),Z4013⟩⟩,⟨⟨⟨Z267,Z4146,Z267,Z267⟩,(R u37 (R u1 Z1678 1) 37),Z2615,Z3528⟩,⟨Z626,(R u37 Z1909 37),Z2772,Z3784⟩,⟨Z865,(R (R Z2167 u74 74) u122 122),(R u57 Z2926 57),(R Z3952 u76 76)⟩,⟨Z1184,Z2382,(R (R Z3313 u96 96) u124 124),(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4162 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1753,Z2650,Z3632⟩,⟨(R u94 Z694 94),(R u37 (R u7 Z1973 7) 37),Z2798,Z3835⟩,⟨Z982,Z2222,(R u121 Z3037 121),Z3975⟩,⟨(R (R Z1234 u84 84) u96 96),Z2430,Z3352,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 (R u90 Z1543 90) 94),Z2488,Z3430⟩,⟨(R u65 Z428 65),(R Z1842 u44 44),Z2679,Z3696⟩,⟨Z768,Z2053,Z2847,Z3901⟩,⟨(R Z1075 u69 69),Z2335,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3998 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4133,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z1598 91),(R Z2563 u58 58),Z3488⟩,⟨(R Z541 u76 76),(R u37 (R Z1888 u5 5) 37),Z2754,Z3757⟩,⟨(R (R Z809 u76 76) u96 96),(R u121 Z2109 121),Z2907,Z3932⟩,⟨(R u7 Z1148 7),Z2359,Z3245,Z4053⟩⟩,⟨⟨⟨Z288,(R Z4150 u124 124),Z288,Z288⟩,(R u101 (R u65 Z1704 65) 101),Z2627,Z3536⟩,⟨(R Z651 u69 69),(R u37 Z1913 37),Z2783,Z3792⟩,⟨Z877,Z2183,(R u121 Z2936 121),(R Z3956 u76 76)⟩,⟨Z1195,Z2392,Z3319,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4166 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1761,Z2654,Z3645⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z1999 71) 101),Z2806,Z3868⟩,⟨(R Z992 u28 28),Z2260,(R u121 (R u91 Z3041 91) 121),(R Z3980 u84 84)⟩,⟨(R u92 (R u91 Z1373 91) 92),(R (R Z2456 u44 44) u64 64),Z3375,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4120,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1553,(R u57 Z2499 57),Z3436⟩,⟨Z451,Z1847,Z2700,Z3712⟩,⟨Z772,Z2057,Z2862,Z3914⟩,⟨(R Z1097 u30 30),Z2342,(R u94 Z3199 94),Z4004⟩⟩,⟨⟨⟨Z158,(R Z4137 u124 124),Z158,Z158⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2573,Z3509⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1898 101),Z2762,Z3761⟩,⟨(R u1 Z817 1),(R (R Z2140 u44 44) u58 58),Z2911,Z3938⟩,⟨(R u71 Z1163 71),Z2367,(R Z3260 u125 125),Z4058⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4154,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1728,Z2642,Z3613⟩,⟨Z670,(R u101 Z1937 101),Z2790,Z3823⟩,⟨Z921,(R Z2192 u44 44),Z2999,Z3961⟩,⟨Z1200,Z2406,Z3324,(R Z4075 u96 96)⟩⟩,⟨⟨(R u7 Z344 7),Z1787,Z2658,Z3656⟩,⟨(R u7 Z725 7),Z2023,Z2813,Z3876⟩,⟨Z1023,(R u37 Z2278 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188),(R Z3986 u84 84)⟩,⟨Z1462,Z2462,Z3386,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4107,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1473,Z2480,Z3408⟩,⟨(R u71 Z369 71),Z1817,Z2663,Z3665⟩,⟨(R u71 Z746 71),Z2031,Z2829,Z3881⟩,⟨(R Z1046 u5 5),(R u101 Z2317 101),(R u57 Z3112 57),(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4126 u124 124),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z1563,(R u121 Z2525 121),Z3446⟩,⟨Z494,Z1865,(R u101 Z2729 101),Z3722⟩,⟨Z777,(R u57 Z2076 57),(R Z2883 u64 64),Z3923⟩,⟨(R u94 Z1116 94),Z2347,Z3230,Z4009⟩⟩,⟨⟨⟨Z247,Z4143,Z247,Z247⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2593 u82 82) u122 122),Z3519⟩,⟨Z605,(R u37 Z1906 37),Z2768,Z3778⟩,⟨(R u65 Z853 65),Z2154,(R u57 Z2923 57),(R Z3948 u76 76)⟩,⟨(R u71 Z1174 71),Z2372,Z3298,Z4063⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4159 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1750,Z2647,Z3618⟩,⟨(R u94 Z681 94),Z1957,Z2795,Z3830⟩,⟨(R Z966 u84 84),Z2219,(R u57 Z3011 57),Z3972⟩,⟨Z1224,Z2418,Z3333,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4111 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 (R u90 Z1532 90) 94),Z2485,Z3424⟩,⟨(R u1 Z398 1),Z1831,Z2667,Z3689⟩,⟨Z759,Z2048,Z2837,Z3897⟩,⟨(R Z1072 u69 69),Z2330,(R u57 Z3124 57),(R Z3995 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4130,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u91 Z1590 91),Z2541,Z3458⟩,⟨(R u91 Z531 91),(R u37 Z1875 37),(R u101 Z2742 101),Z3752⟩,⟨Z799,(R u121 Z2100 121),Z2888,Z3928⟩,⟨(R u7 Z1137 7),Z2353,(R Z3235 u64 64),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4147,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2616,Z3530⟩,⟨Z632,(R u37 Z1910 37),Z2773,Z3786⟩,⟨Z868,(R (R Z2168 u74 74) u122 122),(R u57 Z2927 57),(R Z3953 u76 76)⟩,⟨Z1187,Z2383,(R (R Z3316 u96 96) u124 124),(R Z4068 u96 96)⟩⟩,⟨⟨⟨Z334,Z4163,Z334,Z334⟩,Z1754,Z2651,Z3635⟩,⟨(R Z700 u74 74),(R u37 (R u7 Z1974 7) 37),Z2799,Z3854⟩,⟨Z986,Z2250,(R u121 (R u91 Z3038 91) 121),Z3976⟩,⟨(R u57 Z1253 57),Z2432,Z3359,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4115,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u94 (R u90 Z1544 90) 94),(R u57 Z2490 57),Z3432⟩,⟨(R (R Z436 u74 74) u89 89),(R Z1843 u44 44),Z2685,Z3707⟩,⟨Z769,Z2054,Z2850,Z3902⟩,⟨Z1076,Z2336,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4134,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1603 u96 96),(R Z2565 u58 58),Z3500⟩,⟨Z548,(R u101 Z1890 101),Z2757,Z3758⟩,⟨(R (R Z810 u76 76) u96 96),Z2112,Z2908,(R Z3933 u124 124)⟩,⟨(R u7 Z1149 7),Z2361,Z3257,Z4055⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4151,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1712,Z2632,Z3545⟩,⟨Z652,(R u37 Z1915 37),Z2784,Z3801⟩,⟨Z880,Z2188,(R u121 Z2937 121),(R (R Z3957 u76 76) u124 124)⟩,⟨Z1196,Z2394,Z3321,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4167,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1763,Z2655,Z3652⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z2000 71) 101),Z2807,Z3873⟩,⟨(R Z994 u28 28),(R (R Z2273 u76 76) u124 124),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),(R Z3983 u84 84)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R (R Z2458 u44 44) u64 64),Z3382,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4121,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1555,(R u57 Z2503 57),Z3437⟩,⟨Z453,Z1849,(R u37 Z2703 37),Z3715⟩,⟨Z773,Z2064,Z2878,Z3916⟩,⟨(R Z1098 u30 30),Z2343,(R u94 Z3200 94),Z4005⟩⟩,⟨⟨⟨Z160,Z4139,Z160,Z160⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2588 u122 122),Z3510⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1899 101),Z2764,Z3762⟩,⟨(R u1 Z823 1),(R (R Z2141 u44 44) u58 58),(R u57 Z2919 57),(R (R Z3940 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z2368,(R Z3261 u125 125),Z4059⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4155 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1732,Z2643,Z3614⟩,⟨(R Z673 u30 30),(R u101 Z1938 101),Z2791,Z3825⟩,⟨Z924,(R Z2193 u44 44),(R u57 Z3000 57),Z3966⟩,⟨Z1201,Z2408,Z3325,(R (R Z4076 u96 96) u124 124)⟩⟩,⟨⟨Z360,Z1788,Z2659,Z3658⟩,⟨(R u71 Z736 71),Z2025,Z2815,Z3877⟩,⟨Z1025,(R u37 Z2291 37),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z3987 u84 84)⟩,⟨(R Z1469 u30 30),Z2463,Z3388,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4108,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u94 Z1475 94),Z2482,Z3410⟩,⟨(R u71 Z370 71),Z1818,Z2664,Z3666⟩,⟨(R u71 Z749 71),Z2033,Z2831,Z3883⟩,⟨(R Z1049 u5 5),(R u101 Z2320 101),(R u57 Z3116 57),(R Z3992 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4127 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1568,(R u121 Z2529 121),Z3449⟩,⟨Z497,Z1867,(R u101 Z2732 101),Z3724⟩,⟨Z778,(R u57 Z2080 57),(R Z2884 u64 64),Z3924⟩,⟨(R Z1125 u82 82),Z2348,(R Z3232 u64 64),Z4010⟩⟩,⟨⟨⟨Z261,(R Z4144 u124 124),Z261,Z261⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3524⟩,⟨Z609,(R u37 Z1907 37),Z2770,Z3780⟩,⟨(R u65 Z856 65),(R Z2164 u122 122),(R u57 Z2924 57),(R Z3949 u76 76)⟩,⟨(R u71 Z1175 71),Z2373,Z3304,Z4064⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4160,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1751,Z2648,Z3619⟩,⟨(R u94 Z686 94),(R u37 (R u7 Z1962 7) 37),Z2796,Z3832⟩,⟨Z973,Z2220,(R u57 Z3013 57),Z3973⟩,⟨(R (R Z1229 u84 84) u96 96),Z2420,Z3335,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4112,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 (R u90 Z1533 90) 94),Z2486,Z3425⟩,⟨Z410,Z1834,Z2674,Z3690⟩,⟨Z761,Z2051,Z2841,Z3898⟩,⟨(R Z1073 u69 69),Z2332,Z3158,(R (R Z3996 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4131,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u91 Z1592 91),Z2560,Z3469⟩,⟨(R u91 Z535 91),(R u37 Z1879 37),(R Z2748 u125 125),Z3754⟩,⟨(R (R Z805 u76 76) u96 96),(R u121 Z2102 121),Z2902,Z3930⟩,⟨(R u7 Z1139 7),Z2356,(R Z3236 u64 64),Z4015⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4148,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),Z2618,Z3531⟩,⟨(R Z646 u69 69),(R u37 Z1911 37),Z2780,Z3787⟩,⟨Z871,(R (R Z2169 u74 74) u122 122),(R u57 Z2928 57),(R Z3954 u76 76)⟩,⟨Z1193,Z2385,Z3317,(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4164,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1755,Z2652,Z3641⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z1988 71) 101),Z2802,Z3861⟩,⟨Z989,Z2251,(R u121 Z3039 121),(R Z3977 u124 124)⟩,⟨(R u57 Z1254 57),Z2435,Z3372,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u94 (R u90 Z1545 90) 94),(R u57 Z2493 57),Z3433⟩,⟨Z441,(R Z1844 u44 44),(R (R Z2697 u84 84) u124 124),Z3708⟩,⟨Z770,Z2055,Z2855,Z3908⟩,⟨Z1079,Z2339,(R (R Z3183 u30 30) u58 58),(R Z4002 u96 96)⟩⟩,⟨⟨⟨Z141,Z4135,Z141,Z141⟩,Z1614,(R Z2566 u58 58),Z3501⟩,⟨Z551,(R u101 Z1891 101),Z2758,Z3759⟩,⟨Z811,Z2117,Z2909,(R Z3934 u124 124)⟩,⟨Z1151,Z2362,(R Z3258 u125 125),Z4056⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4152,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1724,Z2639,Z3589⟩,⟨Z659,(R u101 Z1933 101),Z2786,Z3803⟩,⟨(R Z889 u26 26),Z2189,(R u121 Z2942 121),(R Z3959 u76 76)⟩,⟨Z1197,Z2401,Z3322,(R Z4073 u96 96)⟩⟩,⟨⟨(R u7 Z341 7),Z1765,Z2656,Z3653⟩,⟨(R u7 Z722 7),Z2011,Z2808,Z3874⟩,⟨(R Z995 u28 28),(R (R Z2274 u76 76) u124 124),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),(R (R Z3984 u84 84) u96 96)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z2460 u44 44) u64 64),Z3384,(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4123,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1556,(R u121 Z2516 121),Z3439⟩,⟨Z455,Z1852,(R u37 Z2710 37),Z3716⟩,⟨Z774,(R u57 Z2067 57),(R Z2880 u64 64),Z3919⟩,⟨(R Z1100 u30 30),Z2344,(R u94 Z3204 94),Z4006⟩⟩,⟨⟨⟨Z161,Z4140,Z161,Z161⟩,(R (R Z1630 u30 30) u64 64),(R (R Z2589 u82 82) u122 122),Z3512⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1901 101),Z2765,Z3763⟩,⟨(R u1 Z828 1),(R (R Z2143 u44 44) u58 58),(R u57 Z2920 57),(R Z3941 u76 76)⟩,⟨(R u71 Z1169 71),Z2369,(R Z3263 u125 125),Z4060⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4156,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1734,Z2644,Z3615⟩,⟨(R Z675 u30 30),(R u101 Z1939 101),Z2792,Z3827⟩,⟨(R Z943 u27 27),(R Z2194 u44 44),(R u57 Z3001 57),Z3967⟩,⟨Z1202,Z2409,Z3327,(R Z4078 u96 96)⟩⟩,⟨⟨(R u71 Z362 71),Z1799,Z2660,Z3660⟩,⟨(R u71 Z739 71),Z2028,Z2817,Z3878⟩,⟨Z1028,Z2299,(R u57 Z3106 57),(R Z3988 u84 84)⟩,⟨(R Z1470 u30 30),Z2467,Z3390,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4109,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1499 u89 89) u125 125),Z2483,Z3417⟩,⟨Z386,Z1819,Z2665,Z3668⟩,⟨(R u71 Z751 71),Z2034,Z2833,Z3886⟩,⟨Z1056,(R Z2325 u125 125),(R u57 Z3117 57),(R Z3993 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4128,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1569,(R u121 Z2532 121),Z3452⟩,⟨Z500,Z1869,(R u101 Z2736 101),Z3733⟩,⟨Z780,(R u121 Z2093 121),(R Z2885 u64 64),Z3926⟩,⟨Z1129,Z2349,(R Z3233 u64 64),Z4011⟩⟩,⟨⟨⟨Z264,Z4145,Z264,Z264⟩,(R u37 (R u1 Z1677 1) 37),Z2613,Z3527⟩,⟨(R Z621 u5 5),(R u37 Z1908 37),Z2771,Z3783⟩,⟨(R (R Z859 u82 82) u89 89),(R (R Z2166 u74 74) u122 122),(R u57 Z2925 57),(R Z3951 u76 76)⟩,⟨Z1182,Z2374,(R (R Z3312 u96 96) u124 124),(R Z4066 u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4161,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1752,Z2649,Z3620⟩,⟨(R u94 Z688 94),(R u37 (R u7 Z1971 7) 37),Z2797,Z3833⟩,⟨Z976,Z2221,(R u121 Z3036 121),Z3974⟩,⟨(R (R Z1230 u84 84) u96 96),Z2427,Z3339,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4113,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 Z1534 94),Z2487,Z3427⟩,⟨(R u65 Z424 65),(R Z1839 u44 44),Z2676,Z3691⟩,⟨Z764,Z2052,Z2843,(R Z3900 u84 84)⟩,⟨(R Z1074 u69 69),Z2333,(R (R Z3179 u58 58) u64 64),(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4132,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u91 Z1597 91),(R Z2562 u58 58),Z3477⟩,⟨(R u91 Z538 91),(R u37 Z1880 37),Z2753,Z3756⟩,⟨(R (R Z807 u76 76) u96 96),(R u121 Z2106 121),Z2906,Z3931⟩,⟨(R u7 Z1146 7),Z2358,Z3237,Z4052⟩⟩,⟨⟨⟨Z284,Z4149,Z284,Z284⟩,(R u101 (R u65 Z1703 65) 101),Z2619,Z3534⟩,⟨(R Z647 u69 69),(R u37 Z1912 37),Z2781,Z3791⟩,⟨Z876,Z2170,(R (R u57 Z2929 57) u58 58),(R Z3955 u76 76)⟩,⟨Z1194,Z2388,Z3318,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4165 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1758,Z2653,Z3644⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1997 71) 101),Z2803,Z3866⟩,⟨(R Z991 u28 28),Z2254,(R u121 (R u91 Z3040 91) 121),Z3979⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2437,Z3373,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4118,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u94 Z1550 94) u96 96),(R u57 Z2497 57),Z3434⟩,⟨Z444,Z1846,(R (R Z2698 u84 84) u124 124),Z3710⟩,⟨Z771,Z2056,Z2859,(R Z3910 u96 96)⟩,⟨Z1092,Z2341,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨Z155,Z4136,Z155,Z155⟩,(R (R Z1627 u28 28) u30 30),(R Z2567 u58 58),Z3505⟩,⟨(R Z567 u28 28),(R u101 Z1892 101),Z2760,Z3760⟩,⟨(R u1 Z814 1),(R (R Z2138 u44 44) u58 58),Z2910,Z3936⟩,⟨(R u71 Z1161 71),Z2366,(R Z3259 u125 125),Z4057⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4153,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1726,Z2641,Z3610⟩,⟨Z661,(R u101 Z1936 101),Z2788,Z3820⟩,⟨Z917,(R Z2191 u44 44),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R Z3960 u84 84)⟩,⟨Z1199,Z2404,Z3323,(R Z4074 u96 96)⟩⟩,⟨⟨(R u7 Z343 7),Z1773,Z2657,Z3654⟩,⟨(R u7 Z723 7),Z2022,Z2811,Z3875⟩,⟨(R Z996 u28 28),Z2276,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z3985 u84 84)⟩,⟨Z1447,(R (R Z2461 u44 44) u64 64),Z3385,(R Z4098 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4124,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1557,(R u121 Z2519 121),Z3443⟩,⟨(R Z465 u26 26),Z1858,(R u37 Z2716 37),Z3718⟩,⟨Z775,(R u57 Z2070 57),(R Z2881 u64 64),Z3920⟩,⟨(R Z1102 u30 30),Z2345,(R (R Z3205 u122 122) u125 125),Z4007⟩⟩,⟨⟨⟨Z164,Z4141,Z164,Z164⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2591 u82 82) u122 122),Z3515⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),Z2766,Z3775⟩,⟨Z833,Z2145,(R u57 Z2921 57),(R (R Z3945 u76 76) u96 96)⟩,⟨(R u71 Z1171 71),Z2370,Z3292,Z4061⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4157,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1735,Z2645,Z3616⟩,⟨(R Z676 u30 30),(R u101 Z1940 101),Z2793,Z3828⟩,⟨(R u91 Z958 91),Z2217,(R u57 Z3002 57),Z3968⟩,⟨Z1205,Z2411,Z3328,Z4079⟩⟩,⟨⟨(R u71 Z365 71),Z1813,Z2661,Z3661⟩,⟨(R u71 Z740 71),Z2029,Z2821,Z3879⟩,⟨Z1032,(R u101 Z2304 101),(R u57 Z3110 57),(R Z3989 u84 84)⟩,⟨(R Z1471 u30 30),Z2468,Z3397,Z4105⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
