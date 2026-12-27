import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 155653) (lf 10994736874783114616866) (lf 117112082825364) (lf 3227943)) (node (lf 3288604689) (lf 3959857203) (lf 125909316706469) (lf 1245191)) (node (lf 720660063086346376) (lf 16980074677) (lf 9298240007368016167084) (lf 102265856147496)) (node (lf 15235113123) (lf 1630403) (lf 17114816747) (lf 139650460008506))) (node (node (lf 4630683653) (lf 15906218149) (lf 14832853147) (lf 3424567)) (node (lf 10403094675) (lf 1482805) (lf 1108016365720617126) (lf 1695879)) (node (lf 15944730714125) (lf 1135009372759752860) (lf 140203773485287) (lf 105564659515436)) (node (lf 125905692565667) (lf 14027382981) (lf 2089087) (lf 1753283))) (node (node (lf 1237127) (lf 16040583343) (lf 121510330736797) (lf 3342667)) (node (lf 86321931657349) (lf 7010591510958326464662) (lf 15906726059) (lf 11543969836)) (node (lf 12819112095) (lf 140200686117051) (lf 1153054011731607728) (lf 12080242740)) (node (lf 56628540137507) (lf 1925339) (lf 141304291885248) (lf 15435874383))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 1144036915261587614) (lf 3359091)) (node (lf 118208171548823) (lf 833265998702641304) (lf 132507057873125) (lf 92369446043676)) (node (lf 88521223381137) (lf 35738356162593) (lf 1126035161941164210) (lf 14362787894)) (node (lf 26940786663461) (lf 1695943) (lf 3211535) (lf 16107880560)))) (node (node (node (lf 1204357) (lf 129205167022243) (lf 1108007568553951430) (lf 3195179)) (node (lf 10805715081) (lf 3691405331) (lf 125909249589412) (lf 11275395112)) (node (lf 828750302635262088) (lf 12953493677) (lf 9298240007367613317292) (lf 11274936360)) (node (lf 29140078338083) (lf 1459208065340948484) (lf 16846119099) (lf 13893107776))) (node (node (lf 11074084997) (lf 4228259887) (lf 16846119067) (lf 3522875)) (node (lf 12013723795) (lf 12416622757) (lf 6913040425) (lf 1753223)) (node (lf 14832345243) (lf 35738356244527) (lf 9372026984762365821102) (lf 14228488236)) (node (lf 125905692598437) (lf 13289160840) (lf 1720444884026638398) (lf 15436636262))) (node (node (lf 1188959098322862084) (lf 35737416622121) (lf 1135028616763703452) (lf 3318163)) (node (lf 117108257235077) (lf 9076653869361651826838) (lf 9224444023324234498218) (lf 12886147136)) (node (lf 14966579355) (lf 140200686117039) (lf 811059) (lf 125356405981236)) (node (lf 127004935774371) (lf 100344827939109294114897932) (lf 3227907) (lf 16912449615))) (node (node (lf 647185) (lf 132504104607917) (lf 761889) (lf 3219847)) (node (lf 118209782210711) (lf 11585104749883086422042) (lf 130307900350637) (lf 105563585773596)) (node (lf 864779649745649808) (lf 175926222913568) (lf 16577781975) (lf 138550679928886)) (node (lf 10920688686960707141640) (lf 16174948557) (lf 3227925) (lf 131956697071716)))) (node (node (node (lf 1335431) (lf 1417261) (lf 1108007568553853078) (lf 3375413)) (node (lf 14027071633) (lf 12148170915) (lf 7449927719) (lf 12080701492)) (node (lf 10404368998033204142098) (lf 16980123821) (lf 69826438291503) (lf 125355600674856)) (node (lf 55528894308389) (lf 15369674949) (lf 208915598884972) (lf 126456722931776))) (node (node (lf 11074183301) (lf 11879702699) (lf 68725718605853) (lf 3440961)) (node (lf 29139004465171) (lf 1396149973036711974) (lf 827433) (lf 15436144742)) (node (lf 1302559) (lf 35738356211743) (lf 132507192107217) (lf 131952938975276)) (node (lf 125906229502117) (lf 745551) (lf 9445881521099734106334) (lf 17046683715))) (node (node (lf 10268778629) (lf 62126769446957) (lf 8523604059) (lf 3539297)) (node (lf 117110136283269) (lf 101717107974297) (lf 68726792478765) (lf 1695896)) (node (lf 1318945) (lf 140200551866551) (lf 2023635) (lf 139650057355316)) (node (lf 127005338427555) (lf 14832738501) (lf 3350935) (lf 1753300))) (node (node (lf 1302673) (lf 132503030800529) (lf 15369789603) (lf 3441021)) (node (lf 84122774184073) (lf 12550824091) (lf 132507057823917) (lf 14362574876)) (node (lf 2886000675) (lf 12953526449) (lf 8389615723) (lf 12482895930)) (node (lf 828759099802173604) (lf 14430150867) (lf 3195163) (lf 138553901154406)))) (node (node (node (lf 873787397950718084) (lf 26941055082509) (lf 6376087579) (lf 3506485)) (node (lf 1543675923) (lf 12282388627) (lf 1108016365720846534) (lf 12483354682)) (node (lf 102814874558611) (lf 16980025501) (lf 132507192090799) (lf 139649252048936)) (node (lf 88255274378863047984037892) (lf 125908377182341) (lf 16980599005) (lf 1597519))) (node (node (lf 73735) (lf 12819226795) (lf 12839492372788972978204) (lf 3227973)) (node (lf 99516071190675) (lf 105015777091735) (lf 7449960491) (lf 17046683655)) (node (lf 4228112407) (lf 69823216705591) (lf 141303419347121) (lf 102266661453876)) (node (lf 8412490009117514285188) (lf 1794253) (lf 141304359002353) (lf 1753167))) (node (node (lf 11342585993) (lf 91882494582086001678942224) (lf 122610245099679) (lf 3211631)) (node (lf 1252017190627065862) (lf 106115288703145) (lf 68726792429645) (lf 15436284006)) (node (lf 4362346525) (lf 140200551833759) (lf 2056371) (lf 13087719478)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 3547567) (lf 16913170556))) (node (node (lf 1433759) (lf 8855301943827497320592) (lf 8634112179769926238370) (lf 3383707)) (node (lf 101715094462601) (lf 12953542813) (lf 139104127590605) (lf 139648446742556)) (node (lf 15235063971) (lf 565315) (lf 17114833147) (lf 125356808634426)) (node (lf 828759099802157192) (lf 14430134419) (lf 3490077) (lf 139654889193596))))) (node (node (node (node (lf 286739) (lf 102815948431523) (lf 990909030104334484) (lf 3326247)) (node (lf 5436219409) (lf 3557187619) (lf 130307497435301) (lf 1245319)) (node (lf 828750302635278484) (lf 12550774941) (lf 8855504637150434525356) (lf 105564391079976)) (node (lf 8338730055520019054755) (lf 1728707) (lf 17114816731) (lf 12885450816))) (node (node (lf 4630814725) (lf 8707655931444491223180) (lf 14967070931) (lf 3522871)) (node (lf 12013707411) (lf 169328347856932) (lf 9076870067985174806694) (lf 1736711)) (node (lf 10478164982626875818004) (lf 1135012671294636188) (lf 131407411994799) (lf 11543273516)) (node (lf 125906229436579) (lf 13356277897) (lf 1720444884832075870) (lf 15301640259))) (node (node (lf 1368199) (lf 8781505959783715651750) (lf 139103053717661) (lf 3539277)) (node (lf 99516339658901) (lf 9076653869361651925158) (lf 16040943843) (lf 12080840756)) (node (lf 14966595743) (lf 106115691372719) (lf 1153054011597390000) (lf 13893009460)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 141304157569216) (lf 15436734566))) (node (node (lf 774704907479523460) (lf 106114751766697) (lf 778333) (lf 3252619)) (node (lf 118209782161559) (lf 11584834533905444192282) (lf 139104396091627) (lf 94568469331996)) (node (lf 106113677893785) (lf 1441187619047604256) (lf 17114783975) (lf 125356540198966)) (node (lf 2751782949) (lf 1827023) (lf 3244303) (lf 16913186940)))) (node (node (node (lf 1335429) (lf 837765199746654370) (lf 999917328870719638) (lf 3244331)) (node (lf 11879456905) (lf 3959840803) (lf 1062975421309026468) (lf 11543085063)) (node (lf 1269787) (lf 12953493661) (lf 1957999) (lf 13892911144)) (node (lf 55528894275619) (lf 14295867589) (lf 9372081034554964132026) (lf 14228652096))) (node (node (lf 13221568645) (lf 7449485359) (lf 9224371956933029675162) (lf 3350935)) (node (lf 14161207443) (lf 12148056213) (lf 925799) (lf 15301640199)) (node (lf 14832378013) (lf 35738356244511) (lf 9372022478413690945710) (lf 14362705964)) (node (lf 99517145063557) (lf 13960265864) (lf 141304358887647) (lf 16107724912))) (node (node (lf 92918464454789) (lf 62126769446959) (lf 1135028616763637916) (lf 3408225)) (node (lf 117110136316053) (lf 9076653868811560468630) (lf 1941613) (lf 1245251)) (node (lf 12819095703) (lf 140200686117023) (lf 1666398938913718322) (lf 126455917625396)) (node (lf 100617059377319) (lf 14027432133) (lf 3252619) (lf 16913129596))) (node (node (lf 647199) (lf 132503030833297) (lf 1585318752055590944) (lf 3375485)) (node (lf 6715326495144419672198) (lf 12819325107) (lf 139104127639725) (lf 13087506460)) (node (lf 1335331) (lf 12953575601) (lf 16577781943) (lf 139650191573046)) (node (lf 97318121824393) (lf 14027432081) (lf 3211543) (lf 138553766936676)))) (node (node (node (lf 1335443) (lf 26941055131685) (lf 9076798001593970114710) (lf 3391797)) (node (lf 14027202705) (lf 12148170899) (lf 131407143526599) (lf 12214255623)) (node (lf 10404369013426501148690) (lf 16980123805) (lf 110620845065368920025317422) (lf 126455112319016)) (node (lf 29140078338053) (lf 14295801989) (lf 208915598884956) (lf 131954281152576))) (node (node (lf 13221666949) (lf 11879702695) (lf 8389369933) (lf 3506497)) (node (lf 29139004465157) (lf 1396149973036711958) (lf 925737) (lf 16107233392)) (node (lf 2214846491) (lf 69823350956087) (lf 132507192107185) (lf 138550008840236)) (node (lf 125905692565637) (lf 876623) (lf 9445881521099734106302) (lf 17047249022))) (node (node (lf 11342520453) (lf 35737416572945) (lf 8523603999) (lf 3424613)) (node (lf 6641530511650192507012) (lf 106115288719529) (lf 68727060930661) (lf 1736856)) (node (lf 35736342749213) (lf 140200551866543) (lf 2023603) (lf 102266795671606)) (node (lf 127005875298467) (lf 15906480325) (lf 3449251) (lf 15302557796))) (node (node (lf 1433745) (lf 132504104607889) (lf 15772475619) (lf 3506557)) (node (lf 101715094462613) (lf 9224227823600260169882) (lf 139104396091597) (lf 125354795368476)) (node (lf 11208532131) (lf 12953460897) (lf 8389615707) (lf 13893058618)) (node (lf 792726454291169416) (lf 14698586323) (lf 3244315) (lf 139653412798566)))) (node (node (node (lf 1089541) (lf 11879686315) (lf 14967087323) (lf 3522869)) (node (lf 1812111379) (lf 12550824099) (lf 1108016365720846502) (lf 12886007872)) (node (lf 102815008776339) (lf 16979959965) (lf 140203907735783) (lf 98967589650476)) (node (lf 95119098552483) (lf 8412670172895966150788) (lf 17249050845) (lf 1736771))) (node (node (lf 188423) (lf 16040452267) (lf 139103053766869) (lf 3195211)) (node (lf 117108257235091) (lf 101717107859607) (lf 16040960235) (lf 17046757502)) (node (lf 6375596055) (lf 69823216705583) (lf 1153054011731837136) (lf 105565196386356)) (node (lf 8412526040113556504708) (lf 1925325) (lf 141304359002305) (lf 1753295))) (node (node (lf 11342651529) (lf 97318524526761) (lf 140202699579551) (lf 3285391)) (node (lf 100615582834835) (lf 106115288703129) (lf 68726792429613) (lf 16107372656)) (node (lf 4362346513) (lf 7084410014100092207262) (lf 1859795) (lf 12214460470)) (node (lf 8486322021408760414342) (lf 778319) (lf 3383707) (lf 17047388286))) (node (node (lf 927837191354318982) (lf 8855301943827363070096) (lf 1876069) (lf 3408255)) (node (lf 88520954912905) (lf 16980123835) (lf 139104127590573) (lf 94569274638376)) (node (lf 11476983971) (lf 680003) (lf 16980599019) (lf 126456320278586)) (node (lf 1400875) (lf 14698569875) (lf 3522845) (lf 1400875))))) (node (node (node (node (lf 9518817198302440767492) (lf 129205167038635) (lf 120960574849172) (lf 3457321)) (node (lf 10805715085) (lf 3557187603) (lf 129757741859012) (lf 10470088732)) (node (lf 828746454143238280) (lf 16980074669) (lf 9298240007368015970476) (lf 11274838056)) (node (lf 1351717) (lf 1859779) (lf 17114816699) (lf 13087801408))) (node (node (lf 9463472261) (lf 3288719403) (lf 16846151899) (lf 3359035)) (node (lf 14161191059) (lf 169328347856916) (lf 7584145509) (lf 1736839)) (node (lf 10478164982626875817996) (lf 1564735) (lf 140203773485231) (lf 13087637548)) (node (lf 99517413531813) (lf 13960265924) (lf 1720444884832075838) (lf 15302418532))) (node (node (lf 1630343) (lf 1450033) (lf 139103053652125) (lf 3244381)) (node (lf 117108525703317) (lf 9076653869361651925142) (lf 16040943787) (lf 12215058486)) (node (lf 10671579287) (lf 106115691372703) (lf 1007715) (lf 14228553780)) (node (lf 96218610196643) (lf 6241755205) (lf 3162371) (lf 16107044943))) (node (node (lf 918820095555379332) (lf 97318390276241) (lf 778321) (lf 3449251)) (node (lf 100615985488019) (lf 11585104751532957909034) (lf 132507057873069) (lf 98966515908636)) (node (lf 106113677861009) (lf 175926223028272) (lf 17114783959) (lf 126456051843126)) (node (lf 3288670247) (lf 1958095) (lf 3326223) (lf 17047404670)))) (node (node (node (lf 1597573) (lf 1053937981860438178) (lf 1108007568553951382) (lf 3309867)) (node (lf 14026940553) (lf 12282405043) (lf 129757741613220) (lf 11543830572)) (node (lf 32437539397651) (lf 16980123829) (lf 69826572574827) (lf 14228455464)) (node (lf 29140078370853) (lf 15369609413) (lf 2072701) (lf 14362869824))) (node (node (lf 11074117765) (lf 7449468971) (lf 1810525) (lf 3375425)) (node (lf 7748434236364146507923) (lf 828761849185206420) (lf 843817) (lf 15301927012)) (node (lf 14832345237) (lf 69823350956091) (lf 1974385) (lf 125355869110316)) (node (lf 125906229469349) (lf 13960249480) (lf 141304358756543) (lf 16912449603))) (node (node (lf 9731907717) (lf 35737416605737) (lf 1135028616360984732) (lf 3490145)) (node (lf 117108525670533) (lf 106115288719541) (lf 68727060930667) (lf 1597592)) (node (lf 14966579351) (lf 105015911309487) (lf 2056439) (lf 131953475846196)) (node (lf 127005338443943) (lf 14832771277) (lf 3260675) (lf 17046683727))) (node (node (lf 647215) (lf 106114751733905) (lf 15504023779) (lf 3391869)) (node (lf 7895918115861830975622) (lf 12819325099) (lf 139104396091621) (lf 10469629980)) (node (lf 2617548835) (lf 17248559295) (lf 16577650871) (lf 105565599039546)) (node (lf 101716168335497) (lf 16174948497) (lf 3227927) (lf 139653278580836)))) (node (node (node (lf 1597587) (lf 59926672416811) (lf 1794139) (lf 3424565)) (node (lf 7674638256168252833928) (lf 12550856883) (lf 135805726941383) (lf 12214919222)) (node (lf 87421711769747) (lf 12148121757) (lf 132507192090855) (lf 131952670539816)) (node (lf 55528894341157) (lf 15369543813) (lf 208915598770268) (lf 138551351017536))) (node (node (lf 13221798021) (lf 12819243183) (lf 8389369885) (lf 3522881)) (node (lf 1243008891726479364) (lf 1396146124410372118) (lf 1925227) (lf 16912449543)) (node (lf 2214846487) (lf 69823350956079) (lf 141303419363537) (lf 139649520484396)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 9445881521099733975230) (lf 1736783))) (node (node (lf 92919001391241) (lf 62126769446953) (lf 12913288357382577569822) (lf 3457381)) (node (lf 7822230220957683957892) (lf 106115288719513) (lf 68727060930637) (lf 1753240)) (node (lf 4362346527) (lf 140200551866527) (lf 2056419) (lf 105565330604086)) (node (lf 127005875364007) (lf 13758931085) (lf 3482023) (lf 15436775526))) (node (node (lf 1302663) (lf 7084346957107568115856) (lf 15504007331) (lf 3539325)) (node (lf 88520954929289) (lf 12953542837) (lf 139104396091565) (lf 126454307012636)) (node (lf 11476967587) (lf 17248559265) (lf 8389615675) (lf 14228602938)) (node (lf 828755251310133384) (lf 14295916691) (lf 3326235) (lf 138554572243056)))) (node (node (node (lf 2483134469) (lf 15906250925) (lf 14832853203) (lf 3359031)) (node (lf 1812127763) (lf 12550824083) (lf 1071983720075411622) (lf 1597575)) (node (lf 981886983952629915) (lf 864793395117523100) (lf 132507192058031) (lf 100067101294636)) (node (lf 99517145063587) (lf 15503909063) (lf 16980484317) (lf 1736899))) (node (node (lf 319495) (lf 12819226791) (lf 121510733455517) (lf 3244363)) (node (lf 117108525670547) (lf 105015642841255) (lf 15906726115) (lf 10470227996)) (node (lf 6375858207) (lf 69823216705567) (lf 1153054011731837104) (lf 12080144436)) (node (lf 1368103) (lf 1794243) (lf 141304358904001) (lf 15301640271))) (node (node (lf 6198790635083801870468) (lf 106114751783081) (lf 1004422578034032798) (lf 3342703)) (node (lf 118207768879251) (lf 101716973658265) (lf 68726792233005) (lf 16912679036)) (node (lf 88521357631641) (lf 9371810785588751483038) (lf 1859763) (lf 13893025846)) (node (lf 8486322024707295297670) (lf 909391) (lf 3227913) (lf 15302574180))) (node (node (lf 1187857) (lf 1466419) (lf 7315693605) (lf 3441023)) (node (lf 101715094446217) (lf 12550840493) (lf 130307497500845) (lf 98967321215016)) (node (lf 12013854883) (lf 811075) (lf 16980599003) (lf 131953878499386)) (node (lf 32438613270563) (lf 120960574963908) (lf 3178789) (lf 32438613270563))))) (node (node (node (node (lf 1106053) (lf 129205167055019) (lf 122609976533143) (lf 3522857)) (node (lf 11879456909) (lf 3959873587) (lf 129757741858980) (lf 11274616839)) (node (lf 828750302635278472) (lf 16980074653) (lf 9298226494919463764140) (lf 13087604776)) (node (lf 29139809902627) (lf 1613893) (lf 16846250171) (lf 12885549120))) (node (node (lf 10000343173) (lf 3288719399) (lf 14967070875) (lf 3391803)) (node (lf 10403111059) (lf 169328347742228) (lf 843877) (lf 1753095)) (node (lf 10478164982626875768844) (lf 35738356244535) (lf 140203773452463) (lf 13892943916)) (node (lf 95119098552453) (lf 114362498449544) (lf 1720444884831944766) (lf 15435874371))) (node (node (lf 1122313) (lf 35737416622125) (lf 995415378645057692) (lf 3211615)) (node (lf 99516071190661) (lf 9076626847213796245654) (lf 15772442795) (lf 12483493946)) (node (lf 12819095707) (lf 140200686117047) (lf 1007667) (lf 14362771508)) (node (lf 100616656707747) (lf 7315628109) (lf 3195139) (lf 16107823216))) (node (node (lf 918828892453707908) (lf 132503030833321) (lf 778273) (lf 3187075)) (node (lf 118209782145171) (lf 11585104751532957909018) (lf 139104127639781) (lf 100066027552796)) (node (lf 725166411895472272) (lf 175926223028256) (lf 17114783927) (lf 131953610063926)) (node (lf 3288670245) (lf 1712209) (lf 3178773) (lf 126459138850916)))) (node (node (node (lf 1204359) (lf 1053944578930204834) (lf 1108003719927611542) (lf 3178801)) (node (lf 11879587985) (lf 12550840499) (lf 1892455) (lf 12080021511)) (node (lf 50031738724379) (lf 12953428125) (lf 69826572574823) (lf 14362673192)) (node (lf 29139809902597) (lf 13758931077) (lf 1711436586065690716) (lf 125357211287616))) (node (node (lf 13221601413) (lf 7449468967) (lf 8389369947) (lf 3408193)) (node (lf 1220629) (lf 1499191) (lf 925797) (lf 15435874311)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 141303419363565) (lf 126455380754476)) (node (lf 125905424130181) (lf 647245) (lf 140203773386943) (lf 16913031292))) (node (node (lf 92919001325701) (lf 35737416605713) (lf 1826911) (lf 3514795)) (node (lf 117110136348821) (lf 101717107974313) (lf 68726792478821) (lf 1245263)) (node (lf 14966841503) (lf 105015911309471) (lf 2023651) (lf 138550545711156)) (node (lf 127005875314855) (lf 15906513101) (lf 3293443) (lf 17047347326))) (node (node (lf 9961593105864873607174) (lf 132504104607913) (lf 15772459235) (lf 3416479)) (node (lf 7896026205551422750854) (lf 12819325083) (lf 132507057823949) (lf 14228357148)) (node (lf 2885984291) (lf 141300197744817) (lf 8523849851) (lf 12482797626)) (node (lf 6789194545579406164104) (lf 1080978823360118928) (lf 3277079) (lf 131956831289446)))) (node (node (node (lf 1597603) (lf 59926403964965) (lf 6241869851) (lf 3473717)) (node (lf 1204243) (lf 12282388643) (lf 131407143297191) (lf 12482723847)) (node (lf 120407194837147) (lf 16980025517) (lf 140203907735787) (lf 138549740404776)) (node (lf 55528894275589) (lf 125908377247941) (lf 16980599021) (lf 139650862661696))) (node (node (lf 7231862348606289805445) (lf 11745452199) (lf 68725718491165) (lf 3547567)) (node (lf 86321931657363) (lf 1396149973036613654) (lf 7315742763) (lf 16912539772)) (node (lf 2080595991) (lf 69823350956063) (lf 141303419363505) (lf 100067638165556)) (node (lf 6641602578041397330052) (lf 1679555) (lf 9408965512754617893054) (lf 1736911))) (node (node (lf 10268844169) (lf 62126769446929) (lf 140202699612375) (lf 3309933)) (node (lf 1237015) (lf 101717107875993) (lf 68727060930605) (lf 15302066276)) (node (lf 35736342732817) (lf 140200551833775) (lf 2056403) (lf 12214362166)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 3514795) (lf 16107864176))) (node (node (lf 1433735) (lf 8855301943827497320616) (lf 15772442787) (lf 3359103)) (node (lf 101715631349911) (lf 12953542829) (lf 132507057627309) (lf 138548935098396)) (node (lf 12013838499) (lf 9445602264933327044768) (lf 8523833403) (lf 14362820666)) (node (lf 828759099802173576) (lf 14698602707) (lf 3391773) (lf 139654083887216)))) (node (node (node (lf 2483200005) (lf 11611185293) (lf 16846135515) (lf 3408183)) (node (lf 10134659219) (lf 6863008549520194945170) (lf 1108012517094375590) (lf 1105999)) (node (lf 1286173) (lf 1135012671697289372) (lf 140203907735727) (lf 102266124582956)) (node (lf 125905424130211) (lf 8486466157489704943750) (lf 1153060609606910172) (lf 1753155))) (node (node (lf 1122439) (lf 16040452263) (lf 139103053717709) (lf 3293515)) (node (lf 117110136283283) (lf 105015642742935) (lf 16846266603) (lf 11275534376)) (node (lf 10805829783) (lf 106115691405495) (lf 1085498367919390896) (lf 13087703092)) (node (lf 56628540153895) (lf 1925315) (lf 141304224686273) (lf 15302516836))) (node (node (lf 86321394720901) (lf 132503030849705) (lf 1144036915530023070) (lf 3482023)) (node (lf 100615985504407) (lf 106115288604825) (lf 110016382146554406048989228) (lf 17046896766)) (node (lf 106113677910169) (lf 1581121) (lf 1728691) (lf 14228570166)) (node (lf 1384489) (lf 1712335) (lf 3162383) (lf 15436791910))) (node (node (lf 3288473613) (lf 3691421747) (lf 13134568224772871192612) (lf 3539327)) (node (lf 6789122479188201341064) (lf 12550840477) (lf 139104127393965) (lf 100066832859176)) (node (lf 15235080355) (lf 1614019) (lf 16980598971) (lf 138550948364346)) (node (lf 58827831877675) (lf 120960574963860) (lf 3227941) (lf 58827831877675))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18dc31446258cf2189243bc08f10ed17f623881828be7039c16245c5800a06642e286670bf9176e22785da8a9719e42a5406180ae01822e4c0050b9217ca4bcc40d0ab6126a4bbc44f081125d62b680e9058925ce20f841b0b6925c62c9896f90420a9a332c7730cc925b628b85b292d7129c3c7496989e212320bec17d0ac1259e0de81f692cb16f428d853c92c702bc080441189e206a4246440b8816154420849618ade164a4adc569073a1042023c047020101861f68060928f15bc13f8946929f253c4ad439b86fe0e6a4afc51b0a81257606e840c91530b1416180df115118562b7861492b715042a183d709760f0a20ec41d083610224acc3d1079a0e924abc569073a11b424c8411106b142c41a4955868a0d0c03d4953832a0634388495184fe20aa4a7c37f07020e92435c26d10d525361ab835900f5252e071810690c7016c431494987ca0f7c2a0444d839a149c24d4449889a0ee422448ff80a623fa4a3c6150549251623689388ccb1a6403d46158c2a19942c9494381ae113c20644c5898a08324a0c203030524fe138805903ed24f62b785a68c73198c31c493b80b607da2eec6630bb924e62b1851b093124de2b184750ac124d62a6893389e6167a439c2d310e524c6207841107ee117a497c575125b10d42c946418c820ed2495c65f06cd24a60de82ca924f09fc15a492588860ffa491c43b085521d616382c5047a21d2490c3250595247e156855f0801247602d83a8923709fc151441381ae113c2094807900e01ba408c62f06cd17862f0806e8c0b15e440887da8bab1754302491981ba02b248bc1cf0585245607382c68c7b18f41da491381c6103a488c0e30589243e07182d7058922ce137854281eb03d40f748118af21ecc3e788b30af6155c408490d81c62242485c1c7058524261ca8488920f038c163490588da15a442f4903807600f415a45458a8a164247dc43b11f524060b2826d05be0dda47fc1af03e923f60a1808f00f5179e00280b50b8a199c2f348fb87e6100a47cc46d110523de0d78399091123d628b84e30a7523ce28a8473093123c606f807a91df0ccc1b248ed9042235a475c3f307f923a60cf84868cef19dc33c861091cf097c03d488b89221692436c4e10dd711bc24246858dd61a1437786bd0de20fc443686f5095a129c37086f3111623961c888e381921002436c3f10dd61a141ce856911220374470801908ea127c0e481730dc221b425886f291c301441c983a891bf146c0e7849a9023204446f48958af2225246fc38b07f92376139826100f5236e1f6807a91b319a42e348d78ade1642332c6650ce123561ce88910ab6127a469c57705c923462a385a6919f0ce415948cd8a8e164a465c391090923261ce8412918f0464427463b88e2121a2fcc63b0769175e2eb85f8918b06b415648c38ace0b12460c35306aa01ea45fc78f09da1e4a45ec0c5088622ee1f883fe91730d4416245db8bb619dc2d348b783960d3416048b58ab60ffa459c57b0afa0f0a458c349069601ea457c1f702e607e2456c33f058922ae0e382c69153072c03d48a7833e07d2452c46d0909228e27d84868bef19bc2fb48a186d2215c153489f89da121a44ec1a504ce07e244dc56706b20b1244cc1cf03e9225e2bc859e912b146c2d948938b0a0bca448c39d0ad2103a447c56f111b136c2c8488b872221b40cf8019111302ec443c3f5080122162ba859291070e442444881838e0a5c163487f868e159c2d9487d80320dfc1c083a890e7072c439834310f7154c1644879838e0a5c1604877846a21d60a0807a90e70d0c160487184ba072c0fb45fb87be0f841d545d98bb217ea437c1cd00f521b61c88851091121ae12e807a90d307e40fb81730375219e1f983fe90cb10d409348518ab611c4428840090c70e741d548618aca103242fc39d093d17c62f586690be1217605f884e90b7216c13182670f25216e390826f0e6121660d481f290af184c317485581760412304c6690c11214e16e82df0e751e763ce801890a302ec00c484f87ea02b2329c6650ca52136065810490970b6c16e870290930b740d681f486c70c9c1b1484788ee1582422c06f076a1784334863a90870f04225484185860b1c0a580ec8cdb197c159448389061002327c81b06d11936327864c8c9719b4337864a907f0fc4207482f905e19da41ec59b07fd188e2ec8622907719e433b48398afe158241bc46d093520d622785a290670fc420648318cfa18863328620905f19e4316461b8bb2186a416c3f10811202e05d83f507fd19861a3880a8a9719842a545e584de057c1bb45d180de17442f2482b831a0a8a030c061012920a60ca82a2904f05ec0ee480b85be202a10ac2e50b2208541b2480b869609bc03d80551015209627881b1090d208e0c882a29043174c338481f85020a9240ec367103718bc40cc66f0cd9205e1fd856086c709340df83630562197e316861d8cf218722e5c0050b93172c2e446558cbe195240ac2810545204e13f82a48c6b176431a4811887610fc1e1480f800a0ed42e486630c79203616e82ac901707dc0fc817303b9174e2e98614901315d42c846138cde184a403c5df0cce183a402c1cf03ed0efe1df801890071f44400c39107f91ffe3fe87e709561fa23fec4af094e1fba3b3c763095e1d9a3fdc25106c9) (ReplayFast.packedGroup 6 0x158c44a48638eee218c3634a1580b60eaa509c18b032e1c1c2e38a1181620a924e6c51508e625f2209c569093a127c285851b0ab61e0419989cd082616a2507c26f05b207c2506c51508e6126a505c46d120a26ec4be48db92be1e9446d4a09873a271a3d2c51b0ac616c40a785b28c1f099c29e406f865e0cc42e8806f0c1e1e94217843313f2190412c85718ae213442c847a580de183c2c985950ae215cc3d2884509ba09624b3c96705691e9626a87a493f70a944fd859283c309fc31a861b0c4607841b24919893e12640de850b12321a82503c0c5080928162a88400940710bc500c5730b25078615881e1054527fe1b2836913a60cbc0ad884493fb094c0ad836893f702bc21683fe93ef02bc15344cd899a27da4fcc24b0f4a21144fbc5710b2127d6013803103e927ce20682c7047a053c1ae49f1852e15ac0e982ca93df103c204814d13db027c07549318816103c498855f029e25d24f5c73903221de24f4c3f107f9279e239856093cb0324200802b0209278e21d83fe91c70e4c47149e182b211aa411c27f1045277e051856093bb0e64018848c93b70f4424649d988da127a4ebc55f07fd275616886d493a70cc42f7c15506cd173615a82b10b9a04e42f780d893a30fa41ec48e784e2239a4e7c27f06660aca456c2951159195e0c786568f5302a407746b38d660f443d449cd86660acc4e5c5470b4923c616a895505860b140ea88f093930a3416882c6938f15b4071883e938b0a5c14c837e93870e4435b84888c9f193c2ca49c18a4a16ca4dfc59110420a8a4dec821110926ee11f81d682230b9417384b7022217d432049b981ce0fe444849b787f60a4c2b049b5874214ea4d9c46d104926c6227893c82670cac09983668cb3182432c8454826704cc17349af8fc224143f749ad84920cd41b249ab8ad611d40e9849a8caf17840c385c689bf0ce42d243b589be0ed432b48c3868e230a4d4c2930ccd232648186928f9711b424347b78ad22322337c7cb002e003400a866e8d3f1edc34f49a789da167a4a7c9a3129d26963c484f30f2513fe27a84ff0f8d268e27684f90f8f1f1c00b800d002a00624a7c7e90f7e13cc00b800d129d13ee27a84fa93431cc4276872c92530c94494499f85020b9a4cec15906cd266e19687ae9327264c143875689f713ec3f4499987060e142b049858ad226124cbc24906520d924cac9950f2e16e43c949958b7616fc3fb499386f60df42a5433d8aee114c19e498f8e16263a4c8c32d0b4d263e0068017002a18aa417c82f06cd0cf619e85a6931b0e34242492390ae0a8a34fc00d0d3d1e263c489229317207c196885706cd03a6074840e93130cd419b85ce929313e427387438e8625223aec75d002e003400a866681d303a422f8408815702ac2b041d9847a07624c3c499093e08fc2944985873a11b44828499047e14a40eb84bb02e6121a287c50f0b49260e0bc85609303051c0a7842a92c71c9c39884f3119f0034467494f802a18fa4a4c017002a003432d4923802e00540068662923320c42d248fd8c5e184c415460d89720016002860d0401233e00a80170c4d17c608885f101b1224e1ce84990f67156c20447af849a0d9234fc0170d3d1eae2b1852109311ea62ab83fe8f4b092c26688448f4306f415a80d703db04040f681028f3b035c4b147998c26187a3c2c46f0ac11d6614a835111251cfe14e829b0779025602b83ed01291c9605d89188e0f0a0c14285ca8d9b0f5c1e984028d6f156c20046b38aae1002356c55f08051a9613f82b28d4309fc158449d893a153c250469f802a1a22346c02f00c919861a4866086c70a1c1b140198d660062337c6b70cdd19a634186688ccf1a5433346638d36198a32dc6910cb51a26352879c8c931aa432446438d62190a31fc6ad0c7d18de35d86368c571a2431546278d1a189a34ec57d119d0f0e35083c28c0f1a7c3034381808a0e02295c0430a550e7e1f0839e87871a741e14017802e0f0a006c00d0785005600a83c280331eac00c466f8f5e0062334c6cd0031199e3ac80188cc71e1400c465b8e7e0062324c7a10031190e3d480188c7f1e9400c46378f660062315c7070031189e39280188c0f1e6400c43bd877a00621c0c38100310e0e1c18018876f0edc00c437f86fe00621c2c3850031180e31586028beb18ac2fa43b58c920ed2002c6490009173632d85cc8c03198c30045ff8cc617fa2f6c6630bd917a633185e88bf319a42fc45c78cd2171a037c66700dd178e31b86068bbf19bc31343c98c860f221dac63f076901be2ef806e8b9f178c03740058b9e00122e6c5cd000922a616b88a891eb25244a74851870a214246ac56911a9179616f85e4889b158c22648cf87e6248a45bc5b911e921c614a88b690930a1c467482785a621c2289c05b1091070e01e81c288ab0f74289438987b61152024c379071100e601c804881b300ec06c43ef87c623f202ec03f00b90f7e1ef83ee81db010407640ef808203ba075c04101d514ae11b882683b3010c0ec41d78086075a0eec04303b9117e1f1845e8a530f942944479870a11e222ec3e308b911861f18460873f0e041cf44c587ca14aa0edc04303b508ee11d84c492ff0d1c2de837692fb15a41ce8498923b0e7448e497b81b2236600288d90bd5171e2e380048cf312c425987e88c53)) (q (ReplayFast.packedGroup 6 0xf8443542c987c20b221fdc3e107f5289e1f08a2691b70f8446d493187c224c250ec3e1143921be1f0886e912b0f8444a48e787c2239a006c3e1001900561f08014802f0f8400b495587c2255243bc3e110ed25361f0894c91830f8446048b187c222c2454c3e1115121d61f0887491bb0f8446e466187c2198203dc3e100f50fae23684f111950136026838f07d60eb255ac3fd00660ffa559c08d012607da558c4250ac1185630a82a2840b11cc2c3820485772a941ce883f0576127a557c4fb0e6613c43fa492392460da2556c04510f92aae1c884048def1f6437b8441087a19ba554c32d06cd2a9e14a82c6954b11d42ad839d112220b4074804108362942551c32706c9243e0ac836889ab15b414a890e84af056c12b836885d30804174443789aa10dc2ca4a7f94fe0a9a550c39107e2032c2004a9f834606d454ec3f507052a0e14682d10559244606d82c68f7f15b448847b38a9e060a2fdc3271339128e3d984a28ba3056c2e843e5850e2a0a1f0c5fb07c20f923ddc5a10b810f9625887be87c317ec1f083e5095a1eea368c24d0da12a6e04c82b48f87093c42247bb8f8611b424c85690f752a6613f833305612a5e2368918952b06b4507470b8c3620522fdc5fb0e151b46477881b11ad17ee2fd805b0da12a4e5248a5500f52a4633c8714951f1d2425886fc951b215c4094a8b8fce06443a54a898ad6074c4f880f305852a1e38684b10fa5250e4a185a6928307244a04a85872603342004a8386720ac2540c6131032233415248438776210a3aec43b087e1d7253fc0b30e0d29f61cc86ac94f715041e7853c94f3174c338888e93530a444d4496d8b0225b253bc4e1090d29d64e6876494e7110421e875c92bb0fe44ae4a718fda0ccc3b14a6f8866165211cca490586060c11c835c94db063c0c385ca94d713bc270866e94d30b541624941853611d40cd8940840b081427285150991299e2c384c105e529962ad848494c71adc2424a6191960e4435b4a238c0a142621d859e8a03065439a427b8a020eec284427784ee01cc13d49f984ae27e241ac56910690f8e1f18a22946706bc5194a2d85a628b2528c55b14a1289e0078a2690df16e443740e98ada03a243aca4310e928ae2de8a2a9483159c52049138ada244a4d1c46d13192686277898c8e4b0fe4392496389fe258a3bec56d0ef9233e27688a489ff13ac27f47ab89ce268a27dc4fb13411c9e23987aa8d1b1c9c46743d587aa1a321cfc045073d28ee1b283690652056c2e747cf8f9e003451d4a5f818e06ac1564a5d943e03ba495c92b0d41296e265859494b320842ca4a578722100251dc7cf002e005431b4a33872a28ec519848c84db09b45004a2d8ad6073c1ce8a2d093e09b412e8a56945b073c42f855d0a9e073c51646eb87221baa52bc55d14ad2106521884094af25544ba807a94ab0a540e5834d0585294e23a838494a30ff41ff8033013e0e12527c55f0811012e136804b03f12936005802713ea00cc0fc8489046611b40ee4a4b88ea072424d4a49858e052c16145a38ade168a523c3f5148a157c1564a45833a06ac1c14a438082010c1634a4183960d5c1614a3f83e200a40fb4a3d834e07e2485c297121528ee0298395074d28e60c485ca945b28b416181f700b2255241ac39d12fa20d42044511866a14442d24a3780a628d60d781f894670f3c1ef4a318ba2133c26c8640945f0ffc1fe80bf06fd28b601f804303ed28ae1a48a298a3e16ca513c29912aa288403d43e387ca0f8c2d84a2380f622c41bb81430b69131625d84c4944303941624a1b80b607e2500c05903f124b614b81d3058d24560818027020d00ae015839a91e30a5c1c0408b83e2022c0fa487b8ade24b23bec29912291dce23681af033e0e0424f469986a20c7a160c87b058112862b4839d09410fee00b869881430fec050842a8d33005400683c3053e2662164c2df04da09744aa807b01be0b22209c0db10a9059e500877f11e2104c3b6811f0ee61a6425384af0ef61df42df826f02ce1d4c36382df00b6286c0fb8611037a073430e86a1064a24042f2807a82cf09bc16981cf0ad6201449f805b12aa0ddc164813f02cd17262e48112940310d447884130eda129c257877b0efa09bc50086750c361b1c50dc26f05be016c0fc8805030a246c3a94a018b2a164c265856f12ca1e02431c56310c510c62188a0091e312c438048958ad623c243fc51710fd21be2bc87a50ac6225446e834911b5218e29383490b65104e3ba87730d32104c0c28191032a1c0438f84a70ef61b1c02d84af10c61ddc3be83ed073a15a4133882d107e07cc0a6886e91330b5c44c4665837a07ca209ca1b023e1b1c257877d094e1dec258870114462884308883b0c3a1ddc431839d07da271c3328753039a104a510c05b0c22187434c8a250ea609fc51080bb019221f40e4877701c22352512c2d701be041a511c4a70ef6288c2588701095e1df4253877b06be05a41f688629447050c3bb839d0ad220b2510c6990ee6016c50e875302021e8406b82b3064a0ccc3c0851b0ac6126c2508555116a0e742db841b029a117250fc109027e041250ec2d7039e07dc0848105027e239a50dc7730d320a8c13e827f0ea61b1c25884a7095e1c043bd877d05ae073c02d856b058e07dc06f88e6943318042e74a178b72) (q (ReplayFast.packedGroup 6 0xaec3ee83eb0fc1248605d80c90ada038c41f83f10702103422789ab15122484192882e92af1fc44ab8a6c93eb1f443ea80e313e926b64d685110fa22bae3ef84b109662b643ee49ad808e02bc288856d01c626b406280c9017620fc1f88aff070210342278aeb15f21a144ce862d0c5e20ec30985a711a215dc152873895f30c941968a890ef52bae41c847508e2284625887e6935b14444d687d4808f011c38780470a222c8c3894047808e0a3416880890fa20ab42f1c4b10fba0e440da81a308020fd43244047808e144450887d10eee178c3a384b10966266c3ee87e107d61caa508c51101c6178c2598a0913eb15b454387d711220e744e68b01079d26b625989f4808f0a5402382d1060202245a342bb96862d1439540478a22011c15d8a10925328243a342bb823e0a542f184b1096624a44d682bb16861f743f0867507d618d457c42bb8ad60aec04449ad8fb226b4536c67510f524a625889290ad612cc14a8089057627d64fa8a8694231d2c3a3856b01c61d141ce883e935b186c31a87b50d461e6c2ed49578c3618d435787a70f82176a023c2950a22178c2b580470e8e022415d8744808f14442f18685096212cc18380470fa21f743f0846d14c20e444d084e1080a10f45734047852a0c0c044856b0576038c2b587290fb22a1c023856f0cfe255a494c7d115d61f722f1c7df12521f52023c5e30c6a011a2edc5db131329b41428a108bb726b4597836713120da2288c5110bb52cd62b680e31262022459f810493e702243c64511966a2d042888b3b015e032c06280c913e61bc40ac8b3d8eee262c3a349f38ada038c1f88aff13e60b1259acb410a22123c59e82950ada038c1f88aa7058a2cd4206817f069e117c5a5c5890ac12d262bf82950ada038c1f88aa7148626640bf8838968f0bfc17e86f10e562d0c0ac8b458cea18d45994b438fc621ec3784b41895a1c3259fc05111e102262b680e3020a040c04488748a2314442edc4ad0e0514461688511167603cc59f87450e7203142bb832d0dca1d1c4ce856d07e218b42ed840c967f02bc25687010e1a262c06281590dc124a6071892896772cec0718b3d895a1c3a59dc4ad0e1a1c3c494c56d107e0fc420683ff0802106c1d1845f02860402288c2d10a2212b437e4511852a12b438487050d0e1c3428880af01e6031406480bb0dc218ac008870f0ada0fc449488390e2e10d41a682cb094e05cc4418710925311c4383c4a70e211446256870d0e1e0fc42538a570e21011e126818d166624a40a8804684a7094c2e7434d82b20c941a7834d06ce01ec316862f00fa20ec2fb8613024e0a94153801d0a8e2344383851108a6173a596c46706cd2bfe2af88f1122528ce5968aa884cb066c0f7825b04ca01ea0a0c14115fe0d7201bc395006e28cc4738a3696730d3c43c4b37809e030458680ff02ba01ea586c05502c203fa4e4c15d161926462bb899083b307644e44b35852a2a9c0ec82c495f31bc43958159166500fe01f8af8966709341b44b3186ce0564377498984a62622597c15302ae173a536ca6d14ff29fc1514b29818a2ca2496c56b12592cb642b8814965702dc0608648965302dc0608688918f0a5406d88c69337063440a885713352c9e2bd89e6960311d458048ab85ae038c4e3805b10aa041406488f11156190a592c11901592bb607189c713ca0e0247fc1cf11fe2bb2591ca090e192c8621f8b10963f038c4e3891511e12c460068017162126e62c08583002d0136071839d121a26e4482895b0e4e0fdc02181d503a6116c1c1807b009a00324fac90d137224141fb804303a61eac1c1839514c9276616b81cf13ea276447882c6963b0b5c0e782c092bf0fb44af4b1b84e6150a164c1cf059207da58cc58308ae16da1ccc3990366122a58bc16502be01ea456c0e311592c562c184570b612c4e06e8104914706a44514b11802a19a2587c32f04960d92586c16100f52c2e04d85e69613003400a80170c7d2c1e21e8ae2960b239c402426b8886281a030c26b02c20182049c53b012614f2581c58315c52c060e9849e92eb01ec4a68974914f290c4a688a880bf071c4534037835e017c01b4aff80e605a257eca43129a0b0c16281d501be01ea57dc05715ed2be602b807a95ef058408449f5809e0b5c0e782c1058e2bc44fa887701fd2bd60278915020a21dc01881ee9243142c24b89210b5124a61b2892903d12bce273848a95e315740e7849f147e23c23c2c5810f092bbe23688f70ac22bb60e788f113b12bae2368391119623ec27384f915cd2a96571848890bf2a9442f48f1853223c2574c01500312b9e0068015002e1922572c00d036d0f3e4828043073a11b41fb83f907061a7c1ca89a3079e122401483a695c70e641cb8ae187862b7e00a801706fd2b7600a8017001a190a56dc43f09f2225a56cc39108da233c46587e10f560fc421d880095af11c42b04ad5872e13f424648b9852a22e2568cad10fa92b4e28d853a95a31f443eb839d12892b3e49c8678959b0e4c2024acb8b0a0a542b049a58f26138c4d24ac98b72269a563c4f307d214ea562c041008a103a561c94d0b6a16cc22d851f00f52b06020804305812afe23681a909112af628d849a95771f64394831b0ddd2ae621f8788956f0e744bb4a9387e220021f0c3e1152528b61f08a2c90d7) (ReplayFast.packedGroup 6 0x1d1c25680cb0fbe0aec25887dc8577178c47c41e383c2151c01b83f103c60aec37f87170dfa0ccc06583ff085a295c38889610cd6129c30e883b09461c4a15dc1e30a8e078401b83f105760ccc25687af023e1df43a787f1019615a41ff840110860f44337841b073a10223bec159086a1df23d7c7af0d0a032c1f883ff08020f44256843d154212c433c8b09139a1f9a251c891073a128a3d7c6e5151e1c1e06286e187e2295a0f1c54703c2078c37e83f101960ffc21d843f131e100437087130ad22c9c1498291072618aa370caa10e0d078e01b854707e2078425681e309622a3c3f380cb0ad222441ce83ff01c220b421d845e83c712b41f881e311321d2a15dc3f10e6e26ec0f1c0cb14ad078601b81e305761c3c3b081e10fc50aee0f1870f0a8e078c2568aea83c700dc2a383f103c60aec37f8717066615bc3708a570e22129c3898569158a0e7444888e11232037452946e1815e031440986e10ba619c443d42bb87e20aec3d789cb03c30ccc4ad81e10cea118c4b049cb89621faa3d7c3331396295c0ac80af0f5d272e52b89c5818a1a1215dc6930eae1d6c3b482bb0dce031452b89bb89621d8a0f1c54707e200dc45e81e30dfe1b84199827f02b20d9c316862f0c3a184c4e7891b054a035c0c280af1122270c383871283c700dc4dd8333138a056449583670c5e184c0f1891a938b151c45e8684937712b43b284b111321d8a4c2c395091925e630f867b0d4a1a842d280d7037a142c4bc48318aee0f9441885a6902f0a7440b495b8666078433f893c91fb138c34f45478f16151c386422b844e08ac4e582b08f5f2a341b345478f5e2284199811f0a8e1f64598881b10f5151e01b85470fa11ebe37787d10e1a00dc47e88a112b60c6454387d9130a113c19984b30fae26cc49687290c5a1eba4c2c333127a19fc31a87af130a26cc394492d90761874496495b895a1f52496c39d12b6128e06b84a2924b068c0da864291fb1f4438688fd11422a1c25683330e8a1f643ea856f0ad20e7454b48fd8e1a00dc2a3c4ad0faa226454344a38ad20adc15981bd0a8e23442d2844f0a16128a450c0370ebd22661ce856908da26141f0889e903b154c5274183816e060a2e8c1550ba11df640e89608caf00ec01e82b683070a7406e81828a2323f43d743e1893e12641a6c17313750906199832d0ea5060e1fc8b24806f00dc0c182410fca016c16b856d01c6271c59a888106b909061208037030628243f242ed85060a142f34241806e1c6425687f2830700dc3ed4047932e195a021c28d05ae016c0218238806f011c02d8037051a011c16b8043030608e60658105055a297c020819d148a0dfc2004183924a011c16b803700861f4416b80e3166a24b4440851080ef071c485847104720bb40c140438172036c08240378482011c16b80370ad6010c3be83e10fa215ac16b80c5069a037c3a3805b15f62264084807b030a054452a8a330eed00de01b8077073e011c3e887df00b62a9c25387dc869b031416b810502062c3402788750abe27142004077808e0b5c2b680e3166a24b403b8043110202bc02d810702a20d743ea87450d461e6c3da86ef0fb2024421a898b0fa61dd41a68a6c86bb21540648380806f00dc120c0470f1a0b5c2b680e300b622041ae878a806f090445080369503073c2b587731131228602382d70ad6010c3be83e1839e15ac16b86f10e8e056402d889903ee06141228a3311421ddc057829507c2023c0844241808e00dc16b856b00861df40e7856b05ae1f440628443028222d42af849b14920b0c120807b00aa2bda3bec1cf0ad60b5c071892d0efa2c744408af5070101de16b8b35016e01da01bca89006e15b45404aad80b62a9a544c0370ada0e7c0238a8900b61f74553c39107512a2601b89258ada1f420a0c0c5124900de01b81411503129c3ef4141808e0b5c071805b006e22041ae8091894e1f5201bc04705ae010c01b8141073e1f7402d82d700be0eac1d4839510fa271406d8107012221d20a0c05b05ae038c59a888102821f4c1aec0e307e22154576414185ae016c0718107008629b40a0887706ba28dc42a8b4894db0b5c02d80e3020e0b14160855f15fe072c20683ef146d0d7616b805b01c6041c14a857f09aa21d443b8091146e07e41d680d5090202942b04037808e0b5c021805b150200dc3ee807785ae038c59a892d110203041c0403785ae016c540805f10fa29b4060839f143e00da021c041008601d403b8ac1154e0d72540c0db016e0412536cb35125a030405b8aac93eb11bc26449ad860a1c6a4abc3670c5a18bc41d861311a20a8a498c3ed075524b60718930902327dc20045db88762ae2288c0c70701011e02385110f2220442ed492183f6060a408ca090f19176e023878a857721ec33a86350c36176a023c04705762044065870c9023144415d8713008e02bc37e89210e2e1c3406280c901761b843158159086a0a5c5448a81064a2042490c2bb0dfa1444389856b008e02bc38680c5019202ec370862b02b20a5c23a898b0e0220e41f8870e8577011c28882bb05a202e406380cb0faa1f442b580e3126224b41c042bb808e02bc28889ad12ae12c425989f5018a03243428159167a2bfc15d89210e95255e14a84b1096627d40628685057624a6494874a8577056406289571242)))) (q (q (ReplayFast.packedGroup 6 0xa0c1f887ed0cca0cbc193878106061cd441485d30c6219c42d345f784fe1f941f882830fda12c42e485f70e321cd431983270f02129c3f98941123a224406e83930c6d18ce1f886328ccb0d9c316861d0c671a9406b8891094e1fca2fbc61f0c26206448d847d0b29172641484db14b10a0e14184530e31169e4e985710f8627fa229c6bb0fca0fc4472839110a2100424480bb033e18da141c5a705061cd435d87e507e223941c88851080202ec31b81a109110a0e13f882b0ba612c425686310ce21fb43f98b33072222942348a5a81e70074079875105061f6c22987e48a270e4428988f88b4f12c43f64513953e1002280c8cb14c21066064885081e700dc00e876b0f2e0a0c3ed85130df2169c3f283270f021be40ac86bb07e2016c47185010ba618c41b482450b9202ec43e88af01e622443f984a709561fb43fb819f083117261f884a308020e2c1c887cf0fda12bc25387f7139a1fca280c91b102602bc20083910fda0c1428045a7933a18b431787e50c3a184c1f886a51236204c06b8185015e22444e187f3094e1fb2289c01d0fb622f43f24283803a00dc3f28719095a1fcc25888990fd9094e31a861b06d2262412941e1803a1f6a0bfc3330c3a20ec4458a9882630a4c05c82ac812311bc579401d83c20244098801d08a61e32098c037003a1d54048873b02fe251c13f878d02620c9419c82830ed9108653c882885070fc434d840107fe238c1c8838b085a1e3c14183030896108420f873f0e4a0bcc101837e85071e5439081950c2904c63ca878d07e2251c20083ff07220e2c216878f0506144c181876d110a04c433545138f2a1e34374844b10f6106c335892d0f5d0a0e3908195050505fe00e817f0f19128e1f989e282ff02441f88037003a1d540f085a70a2602bc05d80c90cc6204c308861d1076016c25183390eda17240fa81c902fe1e44441896a8b930fc40cf81790f1e078c253895a89471a8425181bd0f2207d4253819f0f1d169e00e809107e2078428980bb019203cc33188910f2212ac253878f117e11c44744513803a02441f8840107fe10ec21f878907221e3c2538791095e27343c9428384fe0a8c30881318c3a20ec41c401d8122078401b801d026205043b087e306660b74065851300b621344b08041085a08e652383fe8283032c1f8840107fe11441e8812b0896106c527823905222074471838082630074048803702621d1c3b083330fc61df428985c90de2235c3ee80c509962982098c037003a04c43a786650e6d04c60488037003a07840a0833300b60a0c3be87ad0d6a04c2141c333050615bc2d342838d0a03141f883ff08021bdc1c887eb095e129c3fa89cd0fe105061f886950ed20504373843502b221ec3be86750ce60cdc19a86350c3619341b482830ec6295c1c888e5017621445228488850705643ad87570d260a0c25380830eca11ac2b48ab6828315bc1f880c514ae1d8c0a088b50b920904181871d111e19ac253883b106a1d922e4c51311ae258423e846908c6255a0a0c76314e6129c53a8766803b007404880cb03c20b741808453006e0504199805b109a042406b815106ce18b430e88490eed114e06583f10802293c11c855305222b14471837e84730b7402d823888a30b74065826b80b604220a0c76105ba0fc402d884d11c603744d48238803b00dc048801d0e6e1a4419981410dca05641b387470c5a0fc430e883b11c6128c3a584a70e920e444008851090a10ec4a44141803a024445e8746803b114400e809103c21a9c3cf805b02621a140a0826b0aa20fcc1fa839107260e2c32487dd15ce12bc25387e10fbe07245064451812222f41f8801d06661a140ac899d125618b4317803d0c3a20ec309891b1026061405784510946270c3d384a70f4511460f0805b0261007604881e1006e1d841f888bd0dce016c471801d04821d7405d866708a21d8c253866f0ec91146522828588e2220a141c5e10b9e284c53f401d933a18b4317883b0c261d7405782a5003a118c468401d933a18bc30982a5050a0a0c0ac898b054e18cc32685f70c5a20ec3ab8693113e11442298127024600742e4475d87e210041ff83910eba1d9c3b189cd105d227e4ab88d108d6061415283e7015e0eac4e1839d0ec620be2538764812300dc048875f0f161f64332c56f0666169e289859308c611a4417893c8a2719ac33a883b0c6a2cb449e433d809e0412048c8a103c21e2c19987d1067a0c6418086ef0eea15dc4ce862d0c3a20ec1f285a7037a113c289892d01221f4a19ec1e100b61e2c45083330f361a8c3a281310dde0c1c19e877482630ccc08f8159133a24ac316862f037a187430989cf1236204c06b8099030a007c0b680af0202171c0f985eb011e03640988168867b0cf4308862d102a2aa4551818508ce091433288308be3067c344441988e2227a19ec57704fe0ccc30e86251076273c173833d0b4e027420c85f094ab061448d4a5387ba0f6c2d44a45835e2912527c2dd0172037402d8104948b067c33349478f2a03144a384350dd1251e05789469287187441d89430d49272e1c8878e92b715a43c8483989461ebe25387908cdf15a415d454789621e3a0f0c03703c2151c3c68703095a1e44258878f141623e40b989048bc722f43c642bb88ea078e14d883883c3151c0f081e30e1e) (q (ReplayFast.packedGroup 6 0x1b1419986d50ad20fc441f89ef105a053422f80eb0836128c009876b0dba15bc48c40e98da6168407481cf0f2e1b52074c56b0d061b4c2d086bf0daa20b41f880e908362a4c25886d68d070e7436a44258da6168434186d50ad20fc41ce8891105a053422f84250836245c4ad82910ac11e5e2b5885e82af0ccc0ab4785850e18a431182b105ca06f4490454988762c8219dc43106ca0d9c0a989f8858f0a0441442a9851a0b3c462426589b6223c33a86710c36194c2a482a283c70b5c25386d90daa146c0e784a082f305e43818547015e099439d818502f21c0c15385d30ce2078c2598793095a1e4423683911196233c26588d70f29078e13281790e0600c436480bb018a198c23881a102ea0c8c30284b30f2e11ec3c98995117e288c56d89630f1105e613282a902f2066c01882c70026034c191831d003a1e341f8856503c508b619d82e5045a1692240c56315790aa601882a90cc50b1e06286c8855302ec364426581961b2211cc3b90782141a0dcc01d0d9104a60e3826481db159c46f403594ba0412014c0cf005200d420240e7836a04a201ac567051a039c52180cf055a00a401a81a30902231c1fa82a8806b033c14680e7055a00d418a8567148600a40768239037103b61c58567051a039c52180cf055a004c0bb817313060d644a682c707e22bec07642a988061e1458185608253068c1c140e78052033c45d89d481cb09344ab402981ca0fc44ea828d01ca155c1fa83f10256033c15685671486039c4cc802902121b52073c567148605dc0b9894d15f62102072c567051a033c072878514990396067828d0ace10f422080e7150a04a407282a9055904a607381290572211c21342b98c86129c31f41298b0226e40068b09094e190a073c9e7002a109c0068017161215541c084af127225e2072c129088210f414680cf01ca213c15c80e708b90aa6067840102520c54220843d0886159c185828d0552260c01a8a4314d60dfc0dc8015109e29042c080e700f615841cf89a90f6229d253bc0db020529d62e18a73898616c24c1c9b9130529b647c81a3036a0e0209fc13f01d929ae03a80e506fd279e2c089e68573159c146884f002a0ae42c08561098616da52fc583085526a622e8425078226a20bbc17302ee0b0a52cc13b0d49294e58b801c94a30a3416682c2949f0cbc1238364949b100458383fe81e713a40794a458a2e1a7a2f9c2990be525a61c4846a84b706a41c889688117022c12d81f090370c9c497881b133924b6571892c945f2214410881e91eb0f3447a4a2987ae1412509c195123528062bc8ac8842b15d430f861d0bbe206431682148cbf0d9c32f86a492c7145c26444ff89fe258c271873093ef0fdc22b840c93c701ec4608a28912f146c4738ab30a8111161f68542822f15941838897088a138c1fd875d07ee115c215851f0b6a045c1ad475384fe0a043a9494f8f56253c27187e893b306140c689690e5d26c6181872e935b13bc29d49a988f215824c9c3270ed111162798445112d109e1e18015114d05260a4842708b91a9e3dc86a692f316042c1800d13722ba2353c79f0d4e2112145c4dd0b2907f614581fd11a5251e1c6894692d711f446b489d85ba2272115c74b073a1d1a0abc8130c22174c30e883b0c62294c32b836506ce055c0a9822b028125862d0803786be00da44ec05b1139048e14682d10f7d042e08581228a93152423f408d956a0ff41c58ae0804f0e441d483a5011a017401480271385256e2ad8475122d255e128871490af215c5994949815e204a456c5570af615f4456494789de12324a0c42f09a313742688640925b13bc2424907920e0ffa48bcab5145d241e1fe8ab5017a0dfa47fc3330ef922662b786110c2620ec4d8889891d311bc53b44198722220c20c89c291a30324566475588da1f2c2428755118f00d41bf48b98c3627da456cae307f922ae05784a28cbb032400c460381a202fc3344455818e06d4156422f850e1874312883b07ca234c2d2822f0972070c22a86030cb91dbe3b785771325131e16786328303131c0c08478914f003400b899883870a1c2bb81c307c92286085812483c3091c0f04077833e01da1e7c3f1079d0b262b582c8913f15ac4ec48078ace201a3c0c56d0f0122662b4897880ef0a5c03b42c985a60b22418c3391061224e0038af4911715ac57748398ace2b0a417c1af149920760038b3684cb0044132480785ae229a3fcc56b15f91fde2a98af08f9f15b445540e5853203923e1c0bd118d1ec602c89308f5f0b7452f47ad8aa623fa3c0c2d511591db62b38aca8ed7010452843798ada0de23b3c56516311d762b28b148eaf159c45c47558ad62c023a8c47b155d1be62768a6a8def12cc35f46f180aa07ba373c30113591b960ab836884b7096c03d46bb8ada241a35cc4f90d191ad626588d683870b9408ac17103850396072811501591a6e4738a0100f51a560e381f08d2315a4449466f81c2041a332c055021118ee37983150e5918ce2b589168bef068c31d437987f2039c20642838526189a12cc37d06f211fc3d141e18ae21f0a0a0c80704b103ce2378486806f1b4c00ec01d01e6078401b875101960a0c3f687e5028212c438c42838dc21f9201bc1e1003a1e5c01b876b01e61fe43e687b10d7209fc2fb8435086610bc37c87e508d2) (ReplayFast.packedGroup 6 0x6ea085c04f1469029e3ea80a70dea1f9c36c80c512ae1f7c27083f11499029e3f386d90faa1ac41c880a709da1402053c0a70e260e44085811f00521d2c35887f1086a045c5308401080a13bc1f9844a822f02bc06482a710a2174c242867114b5042e01489d90e95029e014874b00c21e4435880a70b7e16f43f887f30ade10d42c986d90cea1f5420c87df0c360e441f881851021029e030879104de00a43a586b1014e1b6402d810b04fe0a043b2877b104e0cfc58b8376821701843c8826f014e1b6402d81f7037a28dc457864303f20614014874b0546184430e810b0eca0ad406b88550fa9042e02d86b1104e036c58b8106814f01843c882df0db1011e4fe804680c3029c03087650faa1f7c36c83f10f9e1c4c4a084b10e5e1f9c1268391121e100406286f4814f01843b280290e9618bc30987d50fbe1b641f887cf0e262504258872f0fce06341c8881080c300a43a587a70d5e09fc05380610c5a18bc30e86131026246c057801f030a1f544e186d90fce2a2c509818b0e261cbc133805b03e606f415882b5066202644bd40a786be029a030c2af00520d7c3f987d500c215e42dc810b0dea110c08b87de821701842dc85790faa05644ce8325064e1dec182872f16661c4c35886d90fbe15940c0805b0b6a145c22b8add0716217a030c7d500521d2c4e9827f0f821e9c35886af0fe20c7c37a890f086a05644ce86d900c22ccc12785c900de1f9c33a84190c362952030c6af0f8200a43a587f1132a1bd40ac87df065e0c9436c84350ef6161413f82af0a5a1cbc4cc80610216255c2418a11030a1c4c0a082a3034e066c03f86190c86175c14e88a10e49042e014874b015e032405d82a50c86186414d82030bae042c17944838e5e1b64122852d0f821abc4ab8a110e26050402d807d03e614ac11183d5075a10141f4844a863f1b644ca877b0faa00a43a587c10f4e1abc06289b10906270c3f38a1310420c7a241c0290e9609fc3e087a70d5e061415185d30ce21f7c1f8831f0fce120c4ab431f949e09fc26d85c908f210cc2d3402980520c7c18087f0863f1b643b687af0e5e0c7c3c8802905ba1c4c12687588edb0c7c3c88029051e1db43d7872f049a1c4c36c87d501960ab44ea87df00b6037442647af85fa00a23b6c0290eda0bf4397476d80521d663ac82ff0de91d6618f8791086a056436c864f0996136c3f387d501962982014c31f0f2200a43b2877b132a1fc419382870d6225e436c87df0faa032c2b288bd07e2128c37a8401133a0e441c5862d0fce187425782b30fde035c45b83a1107d1a66149885c88f315cc217858e863f1f7c18f87d50db20fc4065840107221ffa18fc30d0fe20c2c36c852d06121cbc17a877b00521d9435887d50fbe032c1f883ff0802210c1c883d10716141c3f3841f08360aa43f985bd0aca20b42da83a106d6150a154c575067212c4117866b111d07662ba856f0ef60d043f941818aca16ca014c7df0db200a4166828d0faa04a60658088805300a4053c5a112f100a63f981810052181436c87d5051a0b442b380cb055a029c38981d9124a2842053c2d1051a032c15685670d62201c3e78a47055206740388561135229cc23c40298db2029c37a80290fa9029e2b3831f0e2604a405387d48253159c18f8713023e0a34403805500e20b442b387af0262190c48581290d310c7e168828d03be28440ec8925138106062b387d5063e1c4c0c08a11036a068c36c81d90c8506060c082d10db106061468180863f1f5414682cf107a029c0c0c9e70559029e1678029035a06940ce81ab0c860fd418f87570eda029c0c08758907b0b3c3ea86b113ce291c41e49e781961b620ecc2d1051a004c06d81d9058927563d7819d0c85270615680cb0fa926e625987ee8de30b5c14b81c70de2201a20ac2d701b60a64586880680c316142b283250fde115c3b385b50a6a16e43f887d50fde0c943b3851f082a08442b287c10f4e1ac435789f701c603843b2807b007e0cc4197807d00c20eb437a8391086a05643f38a11028228c432749998aca139427b8add08ae1d9c29785b4932b1f043d386af03cb15d419381150cea164c4c1861d0c5a07924c1c575022a19d42c88593078e0c9c14382b30c5218b431282e7026e027420b881b022118a619385750b2607962348366822b0c9c14386350c4618a4551836705620b9409982270102079450c81148cb319641004979803a1b624b5c3d70909258e27084ef0019255e53087d492831c4c35887d50fbe12c41f887e709e223941c88851119524e62c989410b212486258878f0f161b24383878c9093016c0fa435d80b60b5c2b680e3138e22041ae8104908b0fdc20484570039012e0d7804a8fef1fdc31943f987f203742074139856a0ac409c80d882df12ac074c0e90db10016116801f11a60b9c2d284b902de026c002460d845a007c19c884907ca234c2d2809902da1832372c4cd086210dc42289f90dc91d4e3a982a287170e4c1c58ade922f16044e048df88322ab447b819f070123160de86a087870f0c00b800d002a0dfc1c183fc917f154421344df8aee137a42dc185032a216c0fc485f87d20eb2423c8211051210626b85948f2f0fb42a0468386061b02212c46d11f2200447b819f153903ae308866b12d60a8a074c6d30b421094361868301d2))) (q (ReplayFast.packedGroup 6 0x29fc0748675066e094c2e786350d7e095c48784a70db6093c36b825b0d811f9e1f487e691bf0e4424a40f5912a072c07a88728083237c02049a989320e744f7460d850215d44428a2f0c2a19ac30e8625107618324d1c0db0ead266611f81dc92230a64488499583b2232a4c3c28d059e0ab2166c28d059a0ab24bec19d0392283a4bdc291033a0b64156408782ca1992031c4ef071a0fa424689d10a8606d4043806292f321443b24975916203fa4b2c27d0c85257e1c88a9307e210b400384008593016c164495b85ae016c3f847f7839e0b4c137893f111a1fda1e6c3d1079a0eb201cc39100b61064556819f035e01d443e83f101761002000c039000204e24abc471070924ee16f893a92ab0764240494d83b215824a2c85d017e144a4a0c2db0da524de1ce83f8926713b42b5445585a20a3422a492584ca16c248ec4e70e5d24661c886b0922b15ec0ed849f099124362df826f09c6127c29e49078b7e24ca482c5170469054e195815306cd23e636c86af10de23ce44887f291cf129c24d82358b6616c429e8093029e21bc11a888b06b5237e3fb805511192376446837691b70b7c1b7886b0583037c160463385ae18ca46ac2d7039e2122467c0df00f5094e30d825313122cba463c0cb117509ee108827a91830fc424c8560822f10fc21d87c6800f001c08b48b7800e294a014c0070051039e00380e68717001c1c548b1800e2722454c007118d229e00388de914b001c4f14855800e2152045c0070115228600388a6913f001c4834843800e210a20cc00708311a6e003869a8eab001c3aa4513800e144a44cc007148d225e0038974912b001c58b47f1800e1fc241cc00710710b2600382c88f97001c3e547b7800e1eda435c00710d50f8e00383e28ecb001c3b24713800e1c4a354c0070d51190e00386429123001c473473f800e1cfa1bfc00706fd0e160038384877b001c1de487d800e21f21dfc007077d0e0e0038382876f001c1db488d800e255243bc00710ed222e003894c90df001c4604863800e22c242fc0071151214600388dc87df001c1f74495800e2142119c007092901ee003807a83af08cc0eb448f95fe038c16a8914884b19a41af85a10039087e247821e8053109401447f78fee00a242eca6d005103b60768028890312040144855912e00a2421c95b005120f64798028906f226401446918d2200a23aac755005120d65258028898f131c01446338c6600a2289c51300510aee15d802890232a0401443e187c200a2402ca0900511fe63fc8028809b013401447ff906e00a23d6c7ad00511ff656c80288fe7257c01447f1960a00a23f7cb1d00510f3e1e780288fcf2b4c01447df911600a23eacabf00511f3e48e802885930b2401447cb913e00a23e0cacf00510fae1f580288f6f28b40144205840a00a23d7c7b700511e9e41a80288f4b243401444a1894200a23b9c77300511e4643180288ef726cc014476d923200a23b2c8db00511d664be80288e97261c014472f914a00a2393c9f100511c9650580288e2728740144707939a00a237aca0d00511b6650b80288d63233c01446af8f4a00a2354c86f005119864a280288c87225401445d7934600a22b5c7cb005115a64b280288ac726ac014452b8e4e00a2226c44d0051149e49b80288a4723e4014452191aa00a228ec9050051146e448802883a3074401441d583aa00a20e6c1cd0051125e24b80288393072401441d383a600a21cec39d0051145628e80288a03149c01444c58a4200a224fc5150051124e2498028893b148c014447588ea00a20e7c1cf0051126e2b18028893315a40144495891e1982241c56b005111ce247852a83bb123c0ee446d893a00a2210c49b0051102e24f8028873f126401442b9891e1ffa132c51b0051080e24a802883b711cc01441d988da00a203ac48f073d011624781da80832014014401189c227d2007c4e10a75001e03a80450022001c020800f03b21aa41f8883f081622442b2845f08362a4c15c41d98022001c0078688814f065413240298052029c38940058aee0012014c42100521fc410187d5087610fc56e806189ce1baa014c7d500521d2c030877b040610b444286750c3620540c281d880c3120c26280610fde1b6425787e70faa1c1c3ef44c5840601842c68843089228a403087ef00521d2c36c8203085a1ac425781d90fce06141c8811714c1076603087ef0db21ac40ec448389060c0c36c858d040601843f786b10892076620c81d888430184210448380c206a4210c7fd0fcd0c7e0b182df04d5095612a890e8407080c3ea422f80b60b7c0fc420380c21fbc3ef8a9303b312bc3f340a793720186053806109621c4a030c1d90fe200a4030879104de029c23d86d905be0c443ea87df07e2016c471886883b31b6418f86f504061d94014874b045e09fc030879104de029c16f816308420ddc18781d9111a1cba18fc2030eca00a43a5827f00c21e4413780a7086a1b642e482df0e5e1084497831e884300a43a586750c360a8c19fc185143508be014874b04061d9413f81df014e01843c8852d0b7e16f43f887f30ade108439780eb045e0c7e17b877a845f0ce4117420384061b6210fc3ed00e61504262844484071ac4030879105a609bc053847b0052016c0fc88af104e2c5c1018095144a01ea101c21f005a) (q (ReplayFast.packedGroup 6 0xd2c34d45078082141c3868a9504de1b4c0d6810b112a04c40e286888a0f12b415444e585522d040208789035a09bc11786d28553010436982ab0e1a0aa410242ab83b206b416e8909109204c40e4868885530104272856b09961b4c16d813103b21224155875f061a1f6417a87750aea0aa41ca87db0d120ce446b82910f0a19d2272c041034606b415583d38e4a1f42155c21d0da60b6c020828d0c860c2c22a827302ca0f4c0d182ab14ee1a221e9c56b09de1bb2154c04103b2268415484e10d3e160c357879112f10aa61328661136a1cba020c7cd0bde08742eb80410f1625843ed849b0b1a2a1c36984e50fa21f3c38383d30a0d010636985d70b1a17bc3e987cd0a5a08743948a8704de010417a875f0eea0aa43ed82650ad229ec28384bd097e11343b245d78fb21a9c2eb86048d4f1f6435387db0baf25842eb46a78fb217bc3e6849b0d4e0c343e884570e12139210fc271043d17be25387d28baf0c343c5410f895e1f4a086c10d021e175a272c2650fce08d42c185810d3d12de28f807a86570cac2f743b5864e0a1c2ba862d0c5e189440c82e50862164c25584b7078e129c1da421d843a1ee427287d68f73210c3dc870c90ab1954369484386120812272c4b3095e12ac38687d3034a15aa10ec4e509e21f5c369821d107312cc386480f8aba0a4c14889090d1108760d8805b05ba08740fc44e589ca1f363e987c5895e1f5a272c4e50f8a1f6c3dc870d095a09943e4c75d0fa11f1618487888f73227436947b589320e7420e478992c21e2a3a0c3af134d1c2627988fc89ef0ce417c877489cb13dc272869e8cab159c37882d703f2013c02a868911160a6442f454589c213bc34f447f9236185c2e986550ce2151423f4615886a1852212c4830849081625982050fad161e0b9851d0fa1081636984ad03be2a1c0ec89a10fa21c1c1ce8499108a1a7a0bac1d9093e23a443684e10b0e1324102801302ea22a231bc6df0fb61f942568499126e0e7425888e10fda18dc29181730a391bb603380948dcb23a455246cf851a120c2b0400f893e003a353c49b124919ee255872f03c60e44223464189320fc43a0463d809218e426340359176202c01a45cb89662b420f2c5cb076500a601481e48c0f00a449c4115805204522fcc0291305011e01480468bc300a4372433b80520cea268c02909a1175e014880e83c300a40f04141805205022d3c0290b4d174601485d08b9f00a451d45a3805227fa037c02900dd04460148110876b00a41da4599805217e22c7c0290c8113e601485e0898f00a431e43b38052173a009c009002606da1d7c3af076510960e787fe875f0ebc2aa898c8847223453443af875e15f42bd84f90d3d0ff638683db89661f5a1d9c3af0afa15ec34f43b18f12005400b800d0849034e08f80d2875f166445641b9802e2b92036c423156100a601487b480d70a340d684c7039e0dac0f84069835a04c2014c7b9005201a42ad840107fa15742aa854f03721f140ed839d0a361fcc4ac809f114101a6014855b0a9e06e423a81db073a146c1ed876a809b0f744214029809a0ecc1d883af00da01ac03486a70d9e0e4c01487090372126419b89370392181a014c0290bad0f7624c839d0e0e0f6e20e838a869b0e4c2a883f507e60e0c1c5849f1069013636783b307620ebc036806b00d21a9c1f881b9066e1d641ce851b047e0ea4070803e805300a43e483db07ba06e40ec8391090a132c02687cd0ade168c33d88190b1e10b421a86cf140e1bb2026c3910372148c0ec83b307620ebc036806b00d21a9c36783370eb21f3c026834c8fe7106c21183fc8f8b0fc40dc84990e830e74204402983721f1401487408f8b1f1424c87b88f8b1ee43e287b50b420e741f8840f105a053436780cb0946117a3e2c7c50f690f2e1d583a9079600323e2c7cd0d9e032c25187b90f7b0e741f8852b071610020e1c339038508b62bb822c8f0f01c442a477d877224b207ac2df01e9010616f8040810f0b7c043477187d226b23adc073116d00762df801c8e970f5c4ed402980521ed200ec5b90039102e27388ca805300a4384840b0baf12c43de440b80521c240dc83910d6212cc3e241e389f2175a014c1e30372076436780290f6a0e44453843f0876247400a40298372078c01487b483c7078c3ad874b0f0e1df43b88327081617ec37686cf0f7222f43da440b837218b430e86a10d4a06f4205477d8e9606e400e87bd0efa1fcc25787c48fe71b642dc87f310dd1df625787c50db20d54448474b8e960bec3b8474b83c61d6c3de81b907b612bc3e286a904de1f3441881bd12761b3a0f1c1b903c60b2436741e38372073c3de801d0af212bc3e287b90b7220e40f1893e8817035c29087b8866f12641ce840a837306e425387bc837312b40dc8708866b09bc49d41b98d9e00e43da412d873e1d2c25d872e803b0074364801d025a1b7436f89610daa06e410cca9300c215220dcc25301d104b600e821903721b7c0748961025a094e25386d6825b1b541f88391152604b42004219803a1a1410c8253104226aa129c87b0dbd08660c2801d0d0a1b4c36f86cb0d021b3c364887b0efa0cd40ac80e902de19d419b8253094e1b6c31a85d90d7e1b5c487825b13861b04057821910c926ae00e86d30dbe1b2c34086cf0d921af443d877d066a) (ReplayFast.packedGroup 6 0x157c2a883f507e204fc1624075828a10aa02fc4ad090219e202ac0cb0a261f72004c2d7001215b407188810236015448983f90705015608d800905ae02b435d81cf06ba01d42b680e3011203ec02f805511020e04076895c8237002416b80ad00ea022407d805f10ee00c40fc40ed8ada038c08787570b5a054a056c05f0012038c16b82bd11262bfa03ac00901c60b5c02d810680bf002407187ef094e00241ae82d70f7e157457f835b0fa5015600482d70ada038c440808700aa017c33180c90f15017e0048055010e02ec3c5405585ae15b40718881010e015433182990111015607182d70679002605687dd094e002414b81c700be0b5c2b38a49015a1f744ad84af0fc1002603a800906fe0e4c3e8400980ea02b402f82d70532036c4d180ed100e226c02a8009077204743e880f18176213a004c00908260e6a076c0ed00bd01d602f8075100e157c14c82970c92238c3e8407580b60b5c03a81cf15660eb203ac05b00ea0ea2076cb2b082902b62ef87d080bf021c3c687e500be05cc3a3405f8fa2017c2ef87dc80bf017c257840a80bf021c3c687e50fa20b5c056805b015e017c3bb898b02a2129c51287f0815b016c253871280bf02b406f82d7019607bc078874700be1fc4076840b095e1f7202fc2d7094e017c3ee40ad85ae1d5c43880ad03de21e41a7807b00aa1d6c08340ad857e021c16b81050206015405681691672046a15fc2d710e21f0c0628b0d103a01ec59c8648823719240f7833c815b0a64438811b00f602b41a78551058909762bb832d133d046e08d887100f505ce021896081eb013c51e408780b60b5c413889502e60974043868901b6041a043c82701ea00c4043417381ea0b5c0b982bf115d0976164835d00ea0974413889505ae2384512887d10d622ba12ec0db01760b5c439889501fd07ae1df83bd076e112c1e140f585ae03d412e81eb020d07be05d80c90c9107ae16080f503de0b5c02a81eb11b9097616081cb03de0972160c1ef05ae172c15fc86b06d60b0212ec0df057e240403d40f584ba03d20f7c1ef0396021c44a81c705ae016c08380db01c6192406487d0810f225416b8087119e040a0f7c2d711b6016c0f74633883611722e5c2d703de03d402a88dc881713943eb85cb0fea1f8436d83f11526238c08b88df0815172e27285cb0c661f5a2e5c1850b961f5a319c6db12be1f822efc05b06ba2ab403a80ec8baf0fd41c14247849e091c1d945cb88321b6a272c7e109ca0fc43eb44e585722a440e4839d0932146c204814d0fae139419b8759047e01ec02c83a90726006406e86da89cb076c272876a839311d40e483368ad310641c881a10a8b1344200450781ae249a272c7b5073a25643e344d181761972233c039057111361fa877288931b1c34186bc86c72484374425d84ba22521adc1af12110ca64578998863b02fc06883b68633225408442ef80621002171c4970a7d0aae21a8594855306b44744279835a148a124c1d90911043e4a580e30eb621d2011c1ad05ba002c027810b08aa07d412f81dc8043008c01082a680d30b74034408f93a627f41d98249065e0d9201bc77502a625843ed808f0e1a00dc1ed408f806e1f5c02087450da6023c19283270ebe0b5c31987ad021d023e3eb835f0d461e6c25787d300b60764076844d0ebe00a43ec88a30e521fec316862f0c3a184c35086a5102a207c0de80d7030a02bc08081f3011e09e2076c7cb01b6204201bc03705521d7c07686d28553099424d835f0d461e6c01487d90af208d43e4870881db03b438685cb150d03b607681cf05ae15743c387f882a712b40a980630eea1c342f786ef055201043a286d300b60aac3ed832d0aee0b8c3af817f0c2218b440a8367030a07cc0de846710610b8e16b805f021607dc3448b290396036c4ba42ab8da6016c37782ab064e1d7c32a82d700be06bc3448b2908290aae369805b0dde01043a282ab102a18442e9861d0c620d9c0a882e31652067c37881f3118a1d7a171c10902020b5c06b86a50ebd0aae369805b00821d14351879b030a07cc32a81bd0ebe1a84495861f0c3a184c2ef88190c5a207c1b282ab157611a444242ab803e0a04109818916160b8a154c89104be091402087450da622c402d8a250ebe0c9c551862d0c5e187430986a50f3a207a0a9c06300821d143ba835f023e054c3178613102a12b40c286d30e1a0aa4133831c8553016c020874502b2286c0f982d7037a1d7c193892a82a7018c3ba84ad094e1c343e9890f048a054c0ac824f15520d9c39487db064e06a442a875e82a71dd40a9811f0a5a01041af86a302b20d9c1948141043b084418e406389561f5a020c0630fae12ac03187d71072010415586d280c71f44031875f051a13943ed82a9008212b438681ad059e290444b827110a9018e03186ef0552010425686d301861c340d6880f101a1b4a0a5c4d114dd018e02082ef0a8a052c08f84490fb213943ed87d10aca141c3c5821d10361dd42c28063148a08d2177c14b023e112427287db0fa2159415785070b061d741fb84570a3e297c2da814705de0d6a0a5c4e50fb61f442b282af0a0e1e2c1548041043a1ca427683af14020c6418086ef0eea05641b1870d035a1d2c11a84470a3e25cc1ad814b13ed141e4a08041055213943ed8507168206b413783770692))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc25584b30e921bf40ec835b039224dc32d435d8932129c2568745069f1d2401c86fc867b293c145c5a708660a2a182c2870672234a17fc58510de16da096c1d9025909a613480fa85ef10fc48342c185ee03ea15fc43513c10a0e18280fa846b10d40ac864e845b08ec10582370841080618880fa83fb05540ad84f883871abc24d82650a7a214411a410d8aee0b9c0fe810c830315f41e14137833e0a1207dc0fb0e51046e0e6893a81f7046c07d8731026e1caa0b9c41d117504de1f8871b0d82032c45d840107220f74253872c81f703ec360411187e226a4251815281f705cc38e80fb0e6a0444390811b0e360bd438f8339061a1ccc2b7833d0dc6032c43d872b0cd622ec41d850f0f6a054a07dc11b0e36044439081370d82032c1ba845101f61bea09bc1110e4204dc431834902361c6c08887210d8205c616d80cb00ae0c6209bc1370b061604346811b0e360dac359413782361c6c395856507e2060409b85b50986115c1c5836b080104de2b283f10ac20a0c068c39301a2100208dc1370e6a05c4399820102221c842dd835d0e620e442bc81c309661cbc24d852303b21bec08d82c107e6277c47d420182e21ccc09b873502221c8439684a7095e1aa43984171826e1cd410081710e5908060b9871d04fe0e4411681850546174c3388201085a16542658a63000e1b02116c4190d8104de09b87330b42070c116872d09621bec39583f102a607243da84a3156a0edc28d422d87221cbc08d843b04032a4c39541c382221c8425584a70e621cb42df835c82a712640a94137826e1cb40b9871d04fe055c25686fb00721b020abc1d90a46232c0c284cb11da0a8a09bc56f0b4205cc38e827f01d620ec39583f1094e12c424c86fb02a6146c0e487b50ed61e9a088c1730e3a04dc39981570e5a070c39a83330ade1ca4088827f01d6129c39583f10932250a0e1c1570e5a1ca40b8c6c10e5612bc0b887308223070c08882ff0e3d070e394872b02e61c740ab872d026e1ccc37184af0e621b0447f873502e3159425384b1073a24dc13286fb11c220d4313415782ae04dc39486c10e560e441f88a9311c6100446f80c512d6112a0abc72907e61b0439588010f6a00e4209413782221c7c394813702ae1cc400e86e682af1ca40b881370e56166c5494137826e05c4088871f0afe055c09b83070b3e10ec33d4157826e055c08d8171895e1cb20abc1370a5a0ee41e0843b07e62004281413782221c7c18386e302e61c7409b873502e213ec27f86e7096222ac0ab417182e61c7409b873506661cc4088871f060e1b8c2bf87230d16167c3738159133a10ec13f872b125618bc15f834f0c26055c15180b3016205b42e284a70e0d04de39881110e3e15fc2d0817114460afc28b81110e3e15fc1af835d026d05c6088871f0e6215fc27d84b10df6129c47c411182e61c742188327050e18b430e82b11076189408883b5078e1cd426f822d11a614340b882010c16180425981c2878f04440b9871d08620ed4257872d03b21a2c391809d0e660c9c143862d0c3a0ac40de82b301ae126c20b83c708422634262868c882f126c08d83c793ee1caa1dac1110d161c8c0b9871d086202743998327050e18b430e82b1037a20ec312835f0e620f1c39a85b904ca0ed427f875d0e550f1e14384df045a234c25c81710cb10ed62bc85b912aa099409bc8e70e5904460b9871d064e0a1c218862d0c3a1a2c391809d0e660ac441d84ab094e1244398872d09be1cd42dc835d0e51027619382870c5a1874159862f103218942ba85f905ce16442c98137013a0ed420b83c7022111de16e8a1a886305cc38e84310e661c8c3458029094e12b4360872d0df600e4394443182e61c742fd86e30e521b0445e872a8583067c16042ff85fe1c6a19ec0c509020b7c37d8431085a0cf2218c48105be1bec0628431067b10141c8833c8863120416f86fb018a058c21e84410d1a10c4080872b01c212b41ce86fb0a56117c4168a0509320e44254872c88631cac24080f9088210f434684430e660b6c38d82df0df6125421883f102e61c74391868b0c1a1cd4430845b08ed1256221873302e61c74391868b03061c7c30687350aca12b449b448189021cac06288ba89031cac0b180c5020603740708109087a1104346847780b6014401f86fb0c4e12b423b849d0eb110c617c871e885711c414d856085070a441414415803a1d02144c289153508ce2de823304de24042f284b70a79104e25686fa876f027c313439b875e25321b5c0cb0d810d763a08391087e10ec436868c869f12c425689950e590a5e14b8ad6859310dc164433d89621cb2164c4311312133426342c58b7a160443f42bf89fe1a3421f859e82e71ca415f8731058a1cb40b982c90e661d4400e8741087e10ec375868c859305cc15f8731058a1cb436082c9072210644368185000e298420084ef07e61a32164c6c1057e1cc4162872d085a0e4440088d110da12541f9877d0d190afe25982be858b12c415f42c1835e189a15fc6fb00121b0215ec39107e22a4c200842d015e28ba0f7c1d308ea0cda0b9c7290d821c6c14682d101960224395415387e204fe1ce851b105a053422f411b89ce1ae2087c43b11d503ee25884ad0a261cb2076c0e3138e15b41f889e5081a23c43df86bb021e08f40a7803e815b) (ReplayFast.packedGroup 6 0xa542a9850d078a21bc48b82770b720e64022850f89560b9a13bc8b1040e058428683c510de04ac060815d0782154c24e82ff08ba22ec48b85590aba13240b1850e808b011413b82428a1f0f042e189630bdd14360b187890a0b157c471449d9162146424e84ad0a0712ac11640cf819e1a1227fc3370e1d02d614680b50c8513d60b88945004d039e38686bf0196039c38884af094e08b438784b787e2231c1ee840081cf032c52b80e7083104a637f86bf0e1e0a3416881288797016c3838499073a10c442283ca8703013c1c04437885a10d44e2840486772c3c21b85e106620cea187c30f0d090f1636f83c50c6e1c62229c3950f9d10e61c88889114d10c624c84f4878b0f1425387e5058a1f6a1e2c7ed08a61f6a182c1cf03b2120c3ef88f7096d087e14085750861072e30981ca82972ccc527824d029507ee0fd830483330a4456b41718722032c443821e81cf0fd407340b580e605c2024c3c5009218f431c86450ae210e2001c199000602d227ec3f10a3506a613181a889eb016c0e4893710f913c6063804f021113ae0f4839e827704ec1c444e986620cbc13f8141108e01ba0a5c5d102950dae1b581f6845b0b9c38a41a18196180a07dc1a101f506a60d480fa81eb03d407d4211842208b2273c56901f506e610881b88027084400944df8faa03ea266c77b01f50fae1f580fa898f183c07d44b9842228a211cc2110471022e04580fa81e703cc07d4411882203ea12dc25b01f5129644e80fa88cf2b5407d4277842209da11dc2110475113642c80fa87c70844434421b843603ea033c21100cd0ece1088504873313ac07d426384c603ea0dbc211036d09d61088274841b0844106420b8422082a111c22301f50cae27e80fa841f0844107432184220c82191c4f501f5088611080fa834f069c07d419b833603ea0d9c1b301f5099e13380fa834b069407d430f861e03ea181c30301f50c5618a80fa86130c2407d431784220c8a173c2e70fae119c36d42e78db60b9c3eb411b912a0dcc08d42e7858a1f820c9c2a30312064c152857516160b9a188c40b0e990bbe1f889e910162ad41bf413d827a2962164c2c90ebe1b1418886ff00720bba188c4ad05910bbe253876285931d7c3b083f10d8a126428d893701c2238c33381e9059200fc0e8833685931b143b0875f058a1bfc1ce83a9072226ea162c499126e0e7402d81c911c221f2076c0090e1a1c3c1f880e313ca03b457f88c28587002438787810e010aa637485e30f1509b6370878c831f09fc0c78187054506ee083809f0211063e13f82a31026063c0dd41a184da068214cc55b11c6237a0d0c48b073206842eb854484db13a427e87c6849701043a2421f85b6032c48f80e7080108663f18a930fb107e63e987dd0fd622f437941cb90320b220ddc2890b9906c603b86c8815b1b4c0d886c903961b5c1c880ad03761b6a056c0ad0ded072e05684b10d7d02b610c80ac837716fc3a0886d0a9102b60d886c905a61b5c0dd888d1216087c12581cb144e19a40298393094a1b6c13785bf06ee07e405682ee84972234169890b05860a64334824b04de28fa10fc7b70da906ee0d886c90376087c36d84af0dad087e2df821f0fed06ee0d886c90dae06ec125c6db0daa12943db41bb85a60d1c4858311061a16ec2bc826f058a28ac4bf854907c609b405681bb00620ffa0d8c1b10da506d612b832b0b9e092c1d941b1836201dc36f8579036a1b6c25584af039e1b5c291844d0fbd06d603b86df0af216e40da86d7094e1b6435788f3111506d603b86df0b7215e41af84ed036a1d020d8c6bf0362094e37b86da836301dc36f84ad03621b52112c287064e15d404e8367154602040e182e5026608940a041c38c4a19ac31441b5920a15220d8c2650b721d742bc8707038613cc588416f836203ea074c1b5121101de07486d302de1b6c03b82a90a92138c375825285fb0bf407d42a981d21b4c36a89e90722094a142c31701f501de074807702ff12b435f40778dba1b4c2d0835f09721b5c0bf86c507221b541f8856d08020a1430182cf00ed0a1636e856f09721b5c0b786db0da60e4436a89e910da10441af86c3050a13bc588843d06450a1636a848d14ca10044f48185015e10b44b8417f82de1b6c25c86d70da615bc07482850d8609fc0bf86110cd6235c4fd839109962992142c1ad0552131c2778b1107e6295c1428602898f0e4424644b9894e03a225bc3f50bae1dcc142421984321b52254c4f101f50ed61f68057075906fe0048736835306a41174055896606fc0de838500aa14743f187fd0fa10e1625886790dae1f7424a8499066e11b41fc852108ea145431f80e100a2055e498807a80ab06fc25981bd09620e141da84a90daa055c3a380550fa1055e13f81570fa112a60df81bd0a391256258839d0fb9120613f86148863135c4df431b863603ea20bc1a101f5104e52b8aab0abe0fd41f983d711410f1e00b800d002a0e021dcc9bd10290ede41280fa870b0e143ee8679073a099423643b58fca14743f6438592aa26ba0a5c571029507a623a83848297181c2b9814b0b45000600081e886eb06a407d436b915e07721a7c7450d860d7425384ad069d0d763a386c306ba0dac3a6893704560dd454781c90cb623843a243758e0e07644d087450e861074549436b8d86)) (q (ReplayFast.packedGroup 6 0x4d609a8a8683cb0a9c17682a282db159403d845b05fd04d63e984a70da61f4c3e2835f04d902660ac8236810315bc19980690cea19fc2c98463127901a619986350c36188c47783671026246c35286a10102026400f8135044e05b40f240238e8a092c16e81ad00d2008c08585390ad501a63a281ad00d2092c34485f70a7211da136c3cb0fa103ae2b7854b01d503163428163018907ae3e982b9058a1f72062c2df018a09aa082c05b05be0c7c08280dd02a616343e983f101a225ec0f5423d80b6021c3b182df04de0cd450d88af037a061405c874907c6246c0188611020a187428340b980b606ac31f80b9162508ce1e287dd0b1a0c2c3e983f1019622ec20083d107ba112c256823904661c420a5c14b049a09443bc8679060208f2128c287095a2a8c193862d0c3a0acc06b87d309fa1f720a5c6ab0f461fac0a585d30c42254425687490cf217e43bc828f001e16143ee87d30aca0fc42b084ad0a4e01340d086b6829718c4338814a847b0abc35587a30e9209fc41585110ba60c9453884ad0c6219c436c814b0fd508de1818684845703dc04a42198a2a08f423641ef80aa188c1f241d787da2c6a0bcc4710346220a09fc43b082902d61858684804f208c3cc83e4801f12b425884b3016a003c01381d90722232c017813f0d621f8c3da8218827f1ff43fa402f929e1be43fa402783be0f1401384ad016a003c01780c109ea0e4443681d913420fac46584cb0a4606142b781b907e604fc2c886751172295a09fc52303b204bc157822b0e8e12641f0412f8a460e440ec83eb134221b409f83f302f21b0c36281a30d9e180c097417987e6148c0b8880111c61cdc20f81b709060a5a09fc74302e22c42017c52302f209b2007c0270f16003c25680b503b212cc0ef813f0fb21f5c35884ed126608041ca8587005d04fe00780b5096612b41e2856f03b21d1409f81d70ebe1f4424c839d0eda0ce43ba84f70d0a0b040c6848083af07bc3e8413f8fae077c0eb875f0da6081c3e8400f895a02d40ec84b303be0a843eb80e9001e04fc2fb83bd0526092c0eb875f09061b4c06d836d14d1075e15783d2827f0764150824b0a5e1d643e8400f83b2268400784e10d3d003e0ec89a101d20edc0ef85f70e5e0dfc1498015093e04fc2a686f5107a0e84007853f12820dbc4288a2103ad04fe24f84c9027e0bd4105413f84c208dc29f83a108d902d60ef813f151e009c258878f016a054e18687ea816b009c258878f03be04fc54786d7095a0f140a9867f0c461f4c05a876300aa0f94102c2f50ef1054e1e2856f0962077c25682050fb904fe25887dd078a12c409f87eb0ade12b424c839d0fa61b5c1c28153100a06f441f867f0ec6035c3118926840b2a1c0a9c3c507e2054c28d87a702fb1ed423a876a827f12b425887dd093212543e986d7070a0fc40a9893711c215f40f4817d0c7d04be20f840282230a545a54027878a12c42568027025e01541998205093209443e983f10a36190409f80d7089e1ed415b88310c421de433e893d0fd6044415d82ee84a30f1425681d9004e04bc102849903be083c1ce83e10a45081625984b1095a0d7c3ee820503b21f843fe88cb07d61f8c26586d0804f12cc25884ad004e1f843ee81d904a21f8c3e8839111960fac265824d04ee21b42778ae7046a200c13dc43d0d0909de1c889a107e621b45734251895a12c401387dd09660d7c3fe8204804f12b425880270fa60fc43d286d6804f12b40ef820f07e20e743d28026841f0d7c102420789060e740f789370f4a0e0c1fb89630ea904be25884ad06be077c3b0876309320e740ec83e111060812060c4b3095a077c548812f03b21f5c3f086db0722232c1f889e909ce030425c412f895a077c2598a910ffa0f6a096c11f0895030624c839d0a5604b2024c5150a7901161078242806f129c2568710805f06dc243402d806e1e2a00dc29d0536006c1bf855f0d122ca4200401b840e0c1c1af802d06060a3c14a85590aa6047c1a7850512c20f1417585b50b6e170c29a801b059200bc0288395075900b62af88e3052a0a3c1818307069e006c08f875f005a00be13e87d90f361f4c0ca882909b6172423f85d30ce211e4024402d851e0d3c2ae802d081612cc1ad870c805b0114060855d005a0bc4097841b12c60e542ae8484805b00b40178488840f0be42af827a808b0c0c02281df1162157c1038251045a0e642538276873314541cc425182c6157c128827b91c61e2a128c28f069e081c0a882510abe09f4491819504ef238c3e942078aba0d6c022c163023e09dc022815101820a3c13e8207060609ec53e8441087a003213dc34f0e1a215c4154207840e09f41478151060603941b4862f0c260d3c4a982a2840f081c0b080451162154c28f82ff04f6106c0068441150d09ee14d855f113e2a1a103c55f0a3101160b088b102ba058c06085590aba047c1e08207093a1324022830704f6258c1cc850d047a04ac13b83c10aa614842e082ff08ba22ec54345218abe154c4b68519878a238c4b0450d8aa6157421043998aa615740e6842084f70c1c02288b1040e15642ae849d0992154c1cc81cd0ffe09ea1ccc28f060e22c410385590aba1274264855f04f60c4425988e50e1909ee13d830284ef0d8c38140459162081c2ac855d093a13240b081630536) (q (ReplayFast.packedGroup 6 0xae0a68074801716fc024849f00160fa429880250d3e15f42cf40258302167a005c49f00920c3417585bf004a13cc2cb85330056002c02f83c30946043c1f9839301a6028404f80a309fa0ad40388981028601741bb83ab05c2080c24b82ca80bf002c01580250a66165c2798515093e012413a82eb040216fc468889500ce0f0c251880b012a0fcc0f4807b13020ddc07e83ab092e017a005c02b004a165c2798049061a0bac17d800b142a02363fb83170da9002e3fb849f078e080c24b849307e60cd41ff85610146034c005829e8057012413a802509e600aa012c49f009209d42df808d004a00ae190802a804b16fc1758049093e075c459808d0a860dcc1b8851500f60c3449a83210fa200941d5805d07f2038406a8102804b0e3c1ec8025074d02362cf85570afa0232024c5bf0b3a05ec130804882f70c0c21d81a7087e080417d817b0416023c573417b860610ec21f8475002e2434047817b1232017a181c2eb0fa212641ce841d12b20c0a015c3a500560eaa190c39d0fa1069e27e81a70c8109d62df874080bf017c27f4231841211b2049c09309621e3c0ec88cb00c9024e04980650f1a12c44e589e881270f5c259809306c604b43da878c81271e4c00e80930e82151a049c0650f2600740ef843b0bb62694047849f012614f410d823104e90c7e13d8866863b07c414d405987520e9402c83de86370524153431787e213f432089a9029a128c15b4315881e069e0a682b68337066c0d38662862722442a0430b841e0a6a183c20f00f5047e08f8316843b047c10e4169823e05a2181c11f088d0bfe08f832081ab047c06a4067823e019a08ec11f02390be618a868482bb0574342412b82561a12066c0cd0d0905860b0868482c7058c34242f188861a12177c3070d090bb617c868485d70c4c34240b7816e1a1205ec0bd0d09030e061868485771104342411982321a1215cc5a10b150ade2d0845e856b168423042b18b4214a2153c5b707890a962d883c4853b16d41e2429b8b660f1214bc4c5078909de29283c484e30d4c1e2426d86aa0f12132c34b078909461a483c4849b0d5c1e2424786b20f12122c457078908ae28083c4844f0d041e24223868e0f12109c5ad0789083e28f83c4841b145c1e2420984ca0f120fec5af078907c61a883c483cf16f41e241c98b720f120e1c5bb078906d624d83c4833f160c1e241938b020f120c8c5650789063e2b383c4831b16141e240ed85aa03b20c1c55b04ed008e143802282bf15bc2d2400f8f82003a0adc589102d04d6138879681f30b7427840ef895a1252074c1d901d103660d6847680bf017c007406b85a601aa055c271088902a624c8936811f138c48a40858ada17ca032c0110f15018e18e86cc809f03bc3d480aa803f0a6421c4003850218d430d81b5054a0a8c2f485ff003e000a000c00f0002126c03181910d561e8c027826504fe01540f382510ef2019415280af010a18743168365064a1f743b387bc810b063c032c5d30c6202641b4406384fe0a8c30884b100aa187415a80d70fba125441f404f8962052a000c27f055e25540de83eb049a063441589230c22185c2e9815b0c3a175431888c9011e17742f68000808f11740a48079041a0bca020c3bb0ef900f6435815f0cdd00ee01d803d124e1a4a017c04713d500b606c89ce80470c9c158401b92060ac411381fc80230d7c351879b015209b43af80110eea00b42568287064e006c3a284ab0fae00743ec881b044a008c316862f0c4a184c0c940238aea0c9c14381c3154618a4172867504261c2a00dc2a1015212b4386813500c6008c3694011815204d41af80110542010400d85c30da612b4011870c80370c04008c063005e0c0c09a8745005e0c1c032826d0ebe1f64107870d015225841e2879b0d461f44369801b030605b400889470269004604285650b0a1d7c008847303e607c402780f90d1227dc1048016802300440de81f30bfa013c344416d8c3e187440c862d14060cf2008c5650d42249c19280d7002227dc52240658da61f4401781350306083c38681af0be100be136875f0e8a09fc4b083c50b0a02a409a847b0f361a8c3428159095a1c34122867509561f5c36987d10aca0194042816d030a06bc0cf891b12461a242e9824f12ba18c422b845b133a01bc3ec802f0b721114452416d80b625841e285650d0a0564136875f015204d44a38a1b03e606f4239892b064a004428f851702da077434f800b13ee019c11540118ece004434f416d8aca147c28b807b0d3e03844fb40858aca161412f889104e20d5422d816d0a6e16d2032c26d0ebe02a412286d30d461e6c3a2868502b212b4386805b09561f5c33a813506ea12a4133844d128e26140de84731256088c14180650fb201f4042806f03920da2122c6a30f3602a4136875f0e8a1a14256870d026a18d430d890f133a274c409891b048a0cbc36980b10166061412384ab0fae0504254841100fa016c1ea844d08e6088a123ca39048d09b6054826d1681095618d868480c7018c05441c984fe18b4317861d0c2625243d040a98fa204d412a81d912c20f1424d835f073a1d64568852b09661c341ad81c90d120f3c2b0829d015200b42d587ae84ab04d40ec8961078a0d7c1d785810b0a160c016869f1342170a0e5c255039618ba136c0090da5) (ReplayFast.packedGroup 6 0x18d4001813304ae00bc4cb818709f2026c30482e8808b0c3c3c7401d81261d24022801d03a21fa2022c1530f1e024c0f7858d000a181436b81d10fd202543b1818f033a087414a81f1008a0a7410484ad0e220b5c26a890b029208ec179409582a6024c0f78095043a067204ac1ef02a61e3c0a5871103a21fa404980110b1a00143a486d705de05643ee819107e2016c04a832504da09c432f807b01ae04d40fe840c812b16340a9878f000a06440e887e90c0a0a6c14e820d048a2c241e6809483df024c3a481530f1e07bc00e81230fd107be0a9878f00221634002860503a21fa427d80b90b3e10fc584820d098e16340a9878f000a07443f48093002213ec05c86050b3e10fc584820d0e921b5c38881ef0ec6063c14d82a5048e18cc01b880483df12b400041d182a6048c3c741c780121d8a091c4b30e22004409186d683831e043ee41ab897a12ec3ac419d8dae16340fc4155844e0a6a0a9c1530e2219e401b801482a71b5c04987d304020b7c09187e904de1f741f8814791c6016c1f141238fba041625582c481f30ca429e40b98afa1422049c0930f1e054c05c87e901261e3c36b87d301961f7425981050e2102e6049878f040a0554091871101f20c9405c8147125d055604980b50f1d051e335883b127a057c22787dd0a1612b434841238dae1294049878f022a1b5a07cc0b90dae024c3c7830905ea02d43bc80f9022b08f43ee40f98e221b5c43d86750fba048c0f7876281731b5c049878f04660c22050c4ad0411024e0498010812b18143f4894f0392167a049c6d70126231c3ee40938dae024c38880a1012a010c3b1409585ba032c04a881b0fba1de414782ad033a02e2050c0930e220b7404a87eb000a0c043bc80a10ec60a1c19385fb0c5a187402d82b301ae2132050c43b087e2c2416e80cb0602181444c828d130e063c2b081150b36130c06d884f0536051c08e409381260d7c02e828d01421b5a04ac6d701f2055404a82dd055a067405c87dc822b06ac0ce863e812b0d7c0aa871101260174168809501f3024c1af828d01f2017438840f98022055436b8291052618fc07c812b13ad024e31d82fd0ef207440ef801103821e8c355808b022a1d8a045c1a5051a0b3c4c381a1038e024c045821b0f66292208ac575044a027419d84ab022a19d20e8c1c10e2207440f082fd0ef107863b187a30d5612b401441d18dae0a3400880a1819602820e0c2850fd5055606787d2813311a450181550f461aac2c985950aea1de404c84dd03c10606041844f057e08da0bdc1b50412009c0a2c017020d050e2568716827b264c3bf412184120a6a086c8050fc5041e10481e7053501de229843080eb12cc38b84af0fd61b7400f87d8800b01d400287eb0dba0d7c25884a7095e1c5c188802d87961f8a002c077002201d4002802d020e1d1c00884a700db0fc447181a70c8202a424c873f03d201b2083c107021a0fc425387a4821b0bbc0ac810705920ccc32f84a701ae13f2083c2ef011e1d84199899d0c5e184c5098282811f002407e402d8fba01d43a4801106be07e408381590f461aac256871100121d8c199892b133a12440e0862d0c5e187441d8613102616a405880b3027a23640164005802201d404786ab0f461d243bc8281065a15dc0fc87dd02b226741f8898b146618b431a80af0166189441d88bb080209741728005132210b41c3812103fe085c23283c90219023e008835f011e129c258870f020f069c1ce8499108903f625384b101572014387408f80120b2404780ab138a0ffc20284af094e0d3418840ab848205641b3862d0c5e129c30e862510761dbc30982c50cae1ddc3a38815103e0a041638004811f09041af843f08760bc41d8815906ce18b425384af0c4a0b14188808f0eee07ec3b04075802203f4083807501fa02ac25380110ec60ccc3ee814300ee056416e805b060221343bc80d706ce0a1c336414385e2033c45d40ab8022050c05587dd058a0c5a055c35f03620b74065845100b622641ff812b143e166c2ce8169095e02ac17341438022041e021807681fb03f403a41038f6a069a07ec07700220d7c065828501ce12c402e828d01430b4404ac0890fb9024e0ce869480eb1fac00884a709621c5c033c7e3058a1b7202fc0930e0501763b1814b0f1d01260c7824d053501160c7831c805712b44c7402784ca094403d402583b21b3a00bc1b50aaa067c0c983c7073d005600581b50b7e1814104829b04ca2144128800d8f2e01ea005c5bf05f60804186804900162b1c01380170906158c012800d078e0054275402583b608440474017802e00942bd859e804b009434f40178b2e138c1fd800d002a005c24c8648804f002c0248275061a0bac10082fb0b7e0f0401588510f2e150403d804500ba023423681bd039a074401384fd0ed61d6202ec05d039a12843e8405d8fa212641ce83f708da06f44bb87d30496059c25888310dfd01160ea856306860112015c57d009201740a6814500561a7402f405d80ba0fcc02fc3f70fa1017603c857d001601244c0805d0fa2019c02f80750da902361d0810e80eb16fc44a810f07460e8408383710a81019e2df85e50119017e2be804913020174005846d037a012413a830d05f6009c241839f0aba29a436a40278e8e0b243ee8777004e1c3a02ec4590f5d)))) (q (q (ReplayFast.packedGroup 6 0x404a806505ce129c104826703be006c365868101061b0c014807f094e082404b84cb099e136423e853f12360f9c2e9867100dd020e34086cb03be022c17e86c5044a1b1a014c01b05ce129c104802900ff1b1403ec1cf09421b52014c6810d96077c11284488037129c17382670052006c059815905ce082413381df1036020c04b84cb099e136429f83e7018a01bc33a86730c6a1764326899d13a601f41b4406f886a280c466858f0b3217d4323806f0ca20afc1c4813b13a60cc4336406f9406206c0ac84350c6a17644ce89d306d201bc03f8127024a026c0894097846a0aac33a86730c6a1764326899d13a601f6192822900fa0502041c68f05fa1a5a03ec159086a06d4041807f057e049c22780af054e1acc00b401b81ba10d417384a704120abc13f807d0996133c26c847d0a7e246c1f386110c32174c30e864d0c6219c401d89d31406031400d407d9036059c0c682af05ce08240da81df046a0aac33586750ce6031430e86350c9a00ec4ce832509d20a9c04180ac80530b9c0ef82f900521a3c0df873d044a02c2014c4a701ae11f406e82670412035c265853f07ce136426782af04fe025c48d8a030c2218642e9861d0c9a18c401d89d3018a00a403e801b8b32168c323801b12d1035e06b80dd80120b2206bc267012e20242ca807d885a271411b88b500fa1dda04bc2af0cd619d430e861b0076204c48d8185032e062c04b85e7018b0b143cf4097836a082441a8097051206f4118838103e502ce25281be80370d8400d40b1846e1ce2056c44f057d028603c80a1000102a614888e30cc5028625782e70d92129c04ec3cb0f19026607386fc812b12bc0004093836a0482044c18f015901f6104875880f3012400086bf00ca129c01b82090e1e0e743ac80a911c207a202ec19509b609fc151847f0ba60e1c33884370b29015614682d1019627ca024c4b1000101162598702806f000425784e4805f06d40c982970535007610484c6800709dc02440018dae000c0008037022a07aa001c0030002015402e8762800700bc000801d0126000c36b87d305be00dc0f582ff04de079c11389010bca01ec0078551028d00de049801d0fd61d2400180010dae10d413182c10ef20ee40c2822e805f000436b800901261d243c786d700221aac3d1801d0fd6000c000805b03be1d8c09187e9006e05b43ee819107e201e42e98813123602bc05880b3008a00ba03cc6310ce2243c4ce824f00dd011613f81850312171c2f58139037a07d40f980f704be0fbc20640378ec6024c3a48045102600dc48d4045803a1e3c3f581230fd21f740c8800310361de40c686ab0f46004436b800103be18642e9864d0c6219c44ce890f00de0c9403e818110660a9c0708306806f024c3a48003016602c4057878f0dae004400086ab0f4600743f5876302461fa43ee82c50322099c40d8779031a016c0ef81850b8a00dc0f9816b00e601e4138820f02d20a9c0f6840701ba238431f403783be06142e281f302d60772007c18d04e20c2a000c711000212b43e980ef0fba069c27e817d001d0006000801d0006024c36b80450ec600dc0e082fe806f000436b80450ec60b54111871109661fa40f3826906ee22541078037004d0116000871109661fa43e980a1008a09a4256802783ce1e5c53d817a80031c443c787dd00221b5c00080ef138d0006049878f0d561e8c3a4801d0fd61c4400181cb0fd200443b180370001000e013800300bb002436b40278fa61c4400186d7095a20143ee40038dae1f4c0018763004e0174062805481032714135405d8e2201143e9405581261d2400e87eb0f461aac040878e804f1b5c04987490ec609fc00e87eb00061e8c35587d3138a009c3c7805d02da1c443ee81050fd2016c017815d1122015406b80f712cd015600180270f1e1e8c00e87eb0d561f7408287e901261d244e2805b005e05740b0807b041e22440a883f1032205b4206883f089e091402a82130256271420289d711a20e841c5853f0982090c0de81c5004618fc3bc811901e10156448853d0626132c1f383a1086e1654325846a805f05b413f87a10202035c07086a511220cbc0f981851236174c318867114060a2a013c9c50006058c01787e903ce011438882df04de0ddc3328026808b024c3a489510c22187425680550fba141c27e402f8a5a12cc0f587108007024c3a480450dae00743f587a30d56000c00880810ec61f7400483f1122603bc3884003808a1b5c00889c5046e1de40018133012a022402286d7013a05840ae807b002208dc3bc8003026609340c78095138a03dc16b89d70e220b2c25681d48007011436b8011138a00bc001809901131f744eb8088813b08dc3bc80450dae00444e2809d02960524099414b813a011436b8011138a000c0a4c7dd163e022204ec2370ef2011436b8011138a026409980950fba0fc40718913080a0e8c0804095808a004415d809481331b5c00182d709661c42001c2370ef201140498749003a1fac3d186ab0ec60784193809d1546000c1b38675013104ce00e87eb0f461aac3b181e1044902563f4801d0fd608dc3bc804500221b5c3d186ab04f62c243ee8707095a00dc11281c6805f08dc022801104f600743f587790aea024c3a48281008a1e8c355842d0576221451783b9161219ac33a84b50c4a) (q (ReplayFast.packedGroup 6 0x68c000409589de0002049c32b0001023e1cb8000811b1214000408b8916000203fc48d000101b6237800080d312a4000406789da000202ac1ad000101361c6800080930e44000403b800201ac157812f000100de0008391132a21b42094033801a24a4361402d87d60002011c3f302210036006874f00221b72006c34f00160034008c0010196144a006c00103b206c436486c5036a003400886bf09661b6c1048021084209f414781bd0d8e0c9c10a8022801b00040d884cd001a094a005c34f001600a60b8800080171b54008800a803f007c0004021800206d40ec82090082005c1cf856107ea2172008c2790001002e0058000801b00040b781b503b223dc26f846701e62c440cf83f3136e06641bf400b82f21c92002c00103b2010410481e702f609cc3cb4001800a002c00084b10e0a129c002809300150016006800106be00440d8808f0592003400288ff0065002e005803b000212c4257803680170004253802d0076008402a873b0906002c014805e805b00ec0108001096203b2010c03b00020084016878d094e0b1402f402d80920004253803b004200b41648001094e0034019800b00ce1c5c343870f086a1834026870080cf0034019800b058a1f8c240818500fd008601d800100421e341f884b10e76032c00587031096069409880a90559008601d80010962002c1848001094e0082026c06d001900ee006803b0362000436a84b1009a1afa01dc00d036200ec0058201001a00cc00586c50dba1a0421a860d05821b1a01dc00d0362002c18486c280670034000808b00660dec1be8783000a00ec033873d096203ac382827f01b9019e00582f88077022c0464033811600cc032800d03620abc00080dd01f900ce00582550002129c00084b1011602540068065012e06c401980690076019a034c7030dfe1a1c46b80690ce900ee00688d70cd619d430e803b00d2037204bc08b001a06c401980950002134c11684cb001a11f404b87030dfe0ccc48d88370e1d025e04a800d0f76002c263850b013a025c1e58760812f0ccc48d867702bd00ce04c808b00ca002c17c8032812b0034002879481271e6c06286ca8117002c1874081819a02f4334406f857609ec588405d82ca21d2010c6fd00421d1a01bc22d00160194386803700360174252874480bb019416f800b04d20034008800100b603d442d88af0d1212040b181ba809b129c3db403780161f641008064806b107418a840880670b143a3402190a61f3c218803300b9002e00084af001500763ac81ab066e08fc158400b806e008400e800b006a01340004035806a0204037897d0342003403986d50932069c1ce81728103000436984a700e500d6000800d00ca06c401a80810962022a040c00d000223fc2588702806b163401a400b80420204049800d00de002c3ec87e3019612da049c30d0db9022e094870c81030084006800500ca06c403780cb096e1e3200ec021016a0084032800d0002013400e81b0809b12c40734021869e00840008081096208b40008195001a21ec33a861b123612c425382c9009a06c43fb86be809b013400480fd00c902060068001006e02040d886dd094e0052040c0370102003400084a70962002c38b805b04de0b7c02e83e30062286a040c00d000a1e4c00084a70962022a010c34f000212c400680810002223c0ca86750c36246c253822d0126008435f87f70d89024e00681b100430034000888f0ce2136c0ca865304b219d430d891b014e008416481e500121a1a040c0490102023417586dc811b06c4006408180de08b4006808b02c6002c38b82df01021f62045c00d000a027438140838322067c122829c80ff098c117407d836a076c14b842080f70824134802680f308240f381d70a760fa40bd407385b2017406580c708621f4202ec11b04d5003600084b1001901360ca84350b920ee4161827f0591010e0c68154801b0004257800d00de08b402185550412009c3ac826f0e1d010e006822d00de08240da810704ca2144013402d802a00da00dc70d010e1d7a006c0a1012a0004006807905ce006c03284a7036a082441a81a100fd006e000807900360174006802d05ce019401ac05b05ba032c2288043143e00d41e6889102d204b40fb807307da1ec411c836b05c500b61738065094e072430281b50412024c41a82a5026a06840a7807b009a0c4c10c808d08b9003600d8079000212bc173800d005a01f436e400d80f20b9c0e4860500ba006c10e806f036a0824049800f04da2244006406f894e000202ec06f0d9201bc000805d00f2077c041801105e218140e4859f09e6138c58884a7036a082415282450da901be03782a900b901be03c81df000201bc041c4af045901be02e801105e2271430281c90b3e13cc271806f138a0c7c1c5405d803601e4000809505ce028402e86dd00fa019425380cf041201fe36a804d87e21d64026840080fb01fc36284a7041201f203fc34f142609fc36586810ba617243188671086610bc52785a680bb01e4000801b012a0b9c050807f005b00441a7805d094e00b202ec05d01b901fe032801d81860b7444c83ff00b604ac084401b80f2000400d809505ce0c8c0e484a7003901be47d86ad117e100a033c2c50f1900a616b81cf1222066c46a401b80f2000400d8065094e019a00dc0a100f2) (ReplayFast.packedGroup 6 0xb9c240826f067d005e01483f111c6005c16a80210ada038c57f805c802f001409a80bb07e2238c01c8017095a06441f886fd0c56042c380818d0235005e00280af095a005c37e40158daa1b743698015004b00141f880d1026a02fc000817f00aa03b200ac6d3002a00340118135015a0124169802501a6028402980a900960f5c1d6826f07bd00960428379068a088c3f982b6802b1b4c00a802382fe001200ac027026a02bc0568049001a10d40118025014e0b9c0c880d3013e20cc3f9812d002a03ac42086c3030a25ba013c00505c2008c2874025826a02bc00680170d85008e09a80af015a003413786c3002e06440f380230106091413289ed1065008e47a812c802f21ec33a861b10260b22006c0b5002e0032010c2d50ada038c4a58057091e108a00fc0390285005e00b830e803b12b40024017800a12b40028503002e1c3402489c50256010406280f1063e06e200bc163003e0b7c02d826f01e622bc34480b70211003600686d2802b04c4049801c801b02d400640118a9e002a006c6dd0d861b5408582ed0d8d002e2aa855d00da109a004c115009203f420180990bad00160028065001600240438005001a04ec1fe400d800a1f42004c00500ca00240068005002e0ff2006c00d000a01cc369400d8012003400a800507fa001436982eb05be004444a81b5000a033c07a807700b6008407f80d50146029408940218386041c0278265029a0a72006c0050ebe001400687d8803b013403f40178412079c01380b304e605ea006c00d000a1c34004835d07b606d4002820903ce01ec02189510eea174c2ba86710b22132c03c4011836a08ac022400d800a1f4400280770da5002600287d1001a002400280cf003a06ac04a869e8013002c03b8008801b00143e8800b07820fdc0678759073a030c28d823f01c20ac401f81568017001436940098932033c1ce83e101990016019801100d2017c0028049018e0374030810f037100160128005005a003415080170012002c1508311011e12cc380821f030a031a00bc009036a033c10480410ac6005c0638021006d002e00682a1005a00ec0028025036a00cc0678295004607c40c6800b1182170c017829d08ba011c06f872680770094002822300c600cc40280090075018e0da80cf041201040a2405f822208840634045839a035a010c031036d001601680250066001400680210ed21e5413f8045027a144400f8716808b0a84005805e80430034035800d054200cc00583110966135c034804501ca08d438789c50269002e0da8033019e01a40108070800b0094005800500bd002e031800b00d700cc0248111018e10dc26581850b2a20843a94063804a089c0068069031a06d401980cf009204440638437030a0f84003839d024604942af806280d3007c019402d811200b402fc0750fe900861f9815b0042238c1de4025819e0094241806900d60034150800900be01f438b899b0efe008c04b8071819e0104038407d801a0024150803300fa0c4425980aa80fb033c02080090542120c0198049100a031c21b80f100fa06141dc80230eed0026004803280d700cc012806b011200b404bc0750621023e2598716811300340198049018e10dc0c281270266175c003812280d7032c0948a8280d30094034810d006501a6012800d00d200cc40280870222132c46b86750e1e186c02480c110560ed44b24069804a00cc402802d010e00ee060870e806701ac01d80890065018e0c682970636299a019c00d007601ac24180cf00c600cc35f84b30db608241cf839d0da900ce36e803b00d6041409b8209031a1b6c01986c7030a087a031c0630d7e0444034814680fb06e408c4063807601ac06781cf026e04c403e819f00c501c607b81b9020100ee01d86d480d71b541f889a90269009601287e30077040c0564033819e033404d84bb011e0eca012c00d0592031c0c2891b0ba619c435a81108043162408d400d801a00cc01d828d00d60084012406387162c44049808a804b0444063813901d204a42eb802500c612fc1d9406b802206c201dc00d00660c24241803b044629440e9828d0042044407485d7004a018c0c983b28077003401980b5051a00ec06580ef0c860b3417a8071012e175c01280db0572047403583be81b703bc21483bd00d7036c34c403b807601ac073814789661b6a000c957000101de03b8000804b009400040418082000209fc13f000105060c180008277081c000413982f2000209bc305000104d63708000826706cc000413186ea0002097c1a9000104ae14c8000825305bc00040fb81f60002093c4170001049620980008247295c00040e981d20002090c4150001046e2158000823309240004115826e000206cc0d90001044e1cd800082232654000410b857a0002083c3af00010416212800082031b9400040fd9386000207bc17500010186030800081eb0d6c00040f38216000201cc039000103c6436800081df115400040ed91060002075c74b000103760f1800080d701ac00040d78ffe0002067c1d9000103362b58000818f148c00040c588320002061c51d0001001e0038000817b232c000404b80960002059c771000102c612d80008123024400040ad95260002054ca370001029e417800081432774000409d8f56000204dc489000102660d78000812f))) (q (ReplayFast.packedGroup 4 0x1e065800c80030014255800f0012271421a834f0012032405d8001009203b40c28006801f0c4409181350281003600581350e1d002e00280390013000c0328009004a1b52004c00300ca001400486dd09561b0c188812100c21522004c0030016163408f800502fe0014255831100920454078808100de0022005c00509560c4405880228007003418680170022005400180870035000e16a8087001a041c024812b001e043c07d809d0116004c00581c30446063c2cf8177022e134400c800300a20c62005c00f001a002c3f040158022005400284ab003a0b9c1fe401d8036001400680670b7e0b7c02d826f01f20cd200ac005001a00442558014802f12ac00240158092043c095809d0179004600886d28017012408383f1015a04d42b6843b087e00d400583c70ac2024401888f080231b54008800d015a0184002843f087600aa007c049001e0032008c049001a003c36a8061009202b421d843f078e0162007c1070b7e019c17b808d01720042006c01d001a0054007800d0fa1003e00280390e1d003600a800d0fb2007c002400d802a003400b8005001e008425680e680430b6c02d803d01b1003e007801b96820012007c005001a016c097801b0322143c00282df010e09bc0f382ff001e0daa00dc00505be077c25587450036) (q (ReplayFast.packedGroup 1 0x600284ad000a12ac188800100ce0034090813f087e002c4c7806d01790036004800500721bf2000c0050012000401c87168003001425680090002) (ReplayFast.packedGroup 0 0x2000c0324001800a12b400080070011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h44 h48 h52 h58 h60 h64 h94 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u52 (R u44 Z3060 44) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1046 u5 5),(R (R Z2167 u108 108) u122 122),Z3501⟩,⟨(R u7 Z342 7),(R u57 Z1242 57),Z2577,(R Z3895 u12 12)⟩,⟨(R Z594 u108 108),(R u94 Z1533 94),Z2801,Z3983⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z3142 121),Z4064⟩⟩,⟨⟨(R u1 Z44 1),(R u94 Z1120 94),(R u101 Z2311 101),Z3575⟩,⟨(R u65 Z418 65),Z1288,(R Z2645 u116 116),Z3920⟩,⟨Z657,(R u94 Z1551 94),Z2843,Z4002⟩,⟨Z897,(R u100 Z1845 100),Z3211,(R Z4088 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1175 71),Z2373,Z3670⟩,⟨Z477,Z1388,(R u101 Z2736 101),(R Z3941 u12 12)⟩,⟨(R u71 Z739 71),Z1583,(R Z2910 u116 116),Z4023⟩,⟨Z932,(R u101 Z1901 101),(R (R Z3313 u112 112) u124 124),Z4122⟩⟩,⟨⟨Z287,Z1217,(R Z2433 u112 112),Z3833⟩,⟨Z526,(R Z1444 u124 124),Z2780,Z3960⟩,⟨Z795,Z1614,(R (R u121 Z2945 121) u122 122),(R Z4042 u43 43)⟩,⟨Z971,(R u101 (R u71 Z1997 71) 101),Z3384,(R Z4143 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1067,(R Z2217 u108 108),Z3519⟩,⟨(R u71 Z365 71),(R u57 Z1251 57),(R (R Z2591 u116 116) u122 122),Z3900⟩,⟨(R Z598 u108 108),(R u94 Z1537 94),Z2805,Z3988⟩,⟨Z869,(R (R Z1734 u36 36) u42 42),(R u121 Z3150 121),Z4069⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1137 7),(R u101 Z2322 101),Z3596⟩,⟨(R u65 Z427 65),(R u94 Z1325 94),(R u52 Z2651 52),(R Z3924 u43 43)⟩,⟨(R u94 Z688 94),Z1555,Z2856,(R Z4008 u42 42)⟩,⟨Z903,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z3236 u59 59) u64 64),Z4094⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1187,(R Z2378 u112 112),Z3756⟩,⟨Z481,Z1392,Z2748,(R Z3945 u12 12)⟩,⟨(R u71 Z746 71),Z1588,(R u57 Z2927 57),Z4028⟩,⟨Z947,Z1931,Z3321,Z4128⟩⟩,⟨⟨(R u7 Z306 7),Z1223,(R u48 (R u44 Z2448 44) 48),Z3868⟩,⟨Z538,(R Z1472 u30 30),Z2786,Z3965⟩,⟨(R Z808 u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3039 121),Z4048⟩,⟨(R Z991 u28 28),(R u100 Z2049 100),Z3415,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,(R Z2221 u108 108),Z3563⟩,⟨(R u71 Z369 71),(R u121 Z1270 121),(R u52 Z2601 52),Z3904⟩,⟨(R Z621 u5 5),(R u94 Z1541 94),Z2824,Z3993⟩,⟨Z879,(R u100 Z1752 100),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4074⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1158 71),Z2339,Z3616⟩,⟨Z446,(R (R Z1363 u28 28) u59 59),(R u60 (R u52 Z2662 52) 60),Z3930⟩,⟨Z705,Z1559,Z2888,Z4013⟩,⟨Z908,(R u37 Z1879 37),Z3258,Z4101⟩⟩,⟨⟨(R u100 Z182 100),Z1197,(R u48 Z2385 48),Z3764⟩,⟨Z486,Z1423,Z2762,(R Z3950 u12 12)⟩,⟨Z758,Z1592,(R u121 Z2937 121),Z4033⟩,⟨Z956,(R u101 Z1936 101),Z3328,(R (R Z4132 u42 42) u43 43)⟩⟩,⟨⟨(R u71 Z320 71),Z1227,(R u121 Z2523 121),Z3876⟩,⟨Z574,(R u94 Z1479 94),Z2792,(R Z3972 u43 43)⟩,⟨(R u1 Z823 1),(R u94 Z1643 94),(R u57 Z3110 57),Z4054⟩,⟨(R Z1018 u116 116),(R u121 Z2093 121),Z3443,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1088,(R u37 Z2291 37),Z3569⟩,⟨(R u1 Z389 1),(R u121 Z1277 121),(R Z2641 u116 116),Z3908⟩,⟨Z631,(R u94 Z1545 94),Z2836,Z3998⟩,⟨Z887,Z1758,(R u94 Z3194 94),Z4083⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1169 71),(R Z2354 u42 42),Z3635⟩,⟨Z469,Z1373,(R u37 Z2716 37),Z3937⟩,⟨(R u7 Z722 7),Z1566,Z2900,Z4018⟩,⟨Z913,(R u101 Z1891 101),Z3292,(R Z4116 u43 43)⟩⟩,⟨⟨(R u100 Z186 100),Z1205,Z2421,Z3820⟩,⟨(R (R Z515 u12 12) u43 43),Z1431,Z2770,(R Z3955 u12 12)⟩,⟨(R u48 Z774 48),Z1598,(R u121 Z2941 121),Z4037⟩,⟨Z966,Z1957,Z3339,(R Z4138 u42 42)⟩⟩,⟨⟨(R u71 Z330 71),Z1232,Z2537,Z3881⟩,⟨Z580,(R u94 Z1529 94),Z2796,Z3979⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1666 1) 37),(R u121 Z3132 121),Z4059⟩,⟨(R Z1022 u116 116),(R u121 Z2106 121),Z3456,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1054,(R Z2168 u122 122),Z3506⟩,⟨(R u7 Z344 7),(R u57 Z1244 57),Z2586,(R Z3896 u12 12)⟩,⟨(R Z595 u108 108),(R u94 Z1534 94),Z2802,Z3984⟩,⟨Z859,(R u101 (R u65 Z1703 65) 101),(R u121 Z3143 121),Z4065⟩⟩,⟨⟨(R u1 Z45 1),Z1125,(R u101 Z2313 101),Z3579⟩,⟨(R u65 Z421 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2646,(R Z3921 u42 42)⟩,⟨(R Z675 u30 30),(R u94 Z1552 94),Z2845,Z4003⟩,⟨Z899,(R u100 Z1848 100),(R (R Z3232 u59 59) u64 64),Z4091⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1177,Z2374,Z3679⟩,⟨Z478,Z1389,(R u101 Z2738 101),(R Z3942 u12 12)⟩,⟨(R u71 Z740 71),Z1584,(R Z2911 u116 116),Z4024⟩,⟨Z940,(R u101 (R Z1904 u69 69) 101),(R (R Z3316 u112 112) u124 124),Z4123⟩⟩,⟨⟨(R Z294 u69 69),Z1219,(R u48 (R u44 Z2436 44) 48),Z3854⟩,⟨Z529,(R Z1468 u30 30),Z2781,Z3961⟩,⟨Z796,(R (R Z1627 u28 28) u30 30),(R u121 Z3036 121),Z4044⟩,⟨(R u52 Z974 52),(R u101 (R u71 Z1999 71) 101),Z3385,(R Z4145 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1070 u69 69),(R Z2218 u108 108),Z3521⟩,⟨(R u71 Z366 71),(R u57 Z1253 57),(R Z2592 u122 122),Z3901⟩,⟨Z599,(R u94 Z1538 94),Z2806,Z3989⟩,⟨Z873,(R u100 Z1749 100),Z3155,(R Z4070 u42 42)⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1139 7),Z2325,Z3613⟩,⟨(R u65 Z428 65),(R u94 Z1331 94),(R u60 (R u52 Z2652 52) 60),Z3927⟩,⟨(R u94 Z694 94),Z1556,Z2858,(R Z4009 u43 43)⟩,⟨Z904,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3245,Z4096⟩⟩,⟨⟨Z179,Z1191,(R Z2379 u112 112),Z3759⟩,⟨Z482,Z1393,Z2753,(R Z3946 u12 12)⟩,⟨(R u71 Z748 71),Z1589,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4029⟩,⟨Z948,(R u101 Z1932 101),Z3322,Z4129⟩⟩,⟨⟨(R u7 Z315 7),Z1224,(R (R u48 Z2459 48) u64 64),Z3873⟩,⟨Z540,(R u94 Z1474 94),Z2788,Z3967⟩,⟨Z811,(R u94 Z1634 94),(R u121 Z3040 121),Z4049⟩,⟨Z1002,(R u100 Z2050 100),Z3424,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1077,Z2222,Z3564⟩,⟨(R u71 Z370 71),(R u121 Z1271 121),Z2632,Z3905⟩,⟨(R Z625 u5 5),(R u94 Z1542 94),Z2829,Z3994⟩,⟨Z881,(R u100 Z1753 100),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4075⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1161 71),(R u48 Z2343 48),Z3618⟩,⟨Z457,(R (R Z1364 u28 28) u59 59),(R u60 (R u52 Z2665 52) 60),Z3932⟩,⟨(R u7 Z707 7),Z1560,Z2889,Z4015⟩,⟨Z909,(R u37 Z1880 37),Z3259,Z4102⟩⟩,⟨⟨(R u100 Z183 100),Z1199,(R u48 Z2392 48),Z3778⟩,⟨Z487,Z1425,Z2764,(R (R Z3951 u12 12) u42 42)⟩,⟨Z761,Z1594,(R u121 Z2938 121),Z4034⟩,⟨Z958,(R u101 Z1937 101),Z3333,(R Z4134 u42 42)⟩⟩,⟨⟨(R u71 Z321 71),Z1228,(R u121 Z2525 121),Z3878⟩,⟨Z575,Z1499,Z2793,Z3974⟩,⟨(R u65 Z840 65),(R u94 Z1646 94),(R u57 Z3111 57),Z4055⟩,⟨(R Z1019 u116 116),(R u121 Z2096 121),Z3445,Z4161⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z1104 94),(R u101 Z2304 101),Z3570⟩,⟨(R u1 Z392 1),(R u121 Z1279 121),(R Z2642 u116 116),Z3910⟩,⟨Z637,(R u94 Z1546 94),Z2837,Z3999⟩,⟨Z891,Z1763,(R u94 Z3200 94),(R Z4085 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1171 71),Z2361,Z3663⟩,⟨Z470,Z1375,(R u101 Z2729 101),Z3938⟩,⟨(R u7 Z723 7),Z1568,(R Z2906 u116 116),Z4019⟩,⟨Z915,(R u101 Z1892 101),Z3294,(R Z4117 u43 43)⟩⟩,⟨⟨(R u100 Z187 100),Z1209,Z2427,Z3823⟩,⟨Z522,Z1432,Z2771,(R Z3956 u12 12)⟩,⟨(R u48 Z778 48),Z1600,(R u121 Z2942 121),Z4039⟩,⟨Z967,(R u37 (R u7 Z1973 7) 37),Z3341,(R Z4139 u42 42)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1234,Z2541,Z3882⟩,⟨Z583,(R u94 Z1530 94),Z2797,Z3980⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),(R u121 Z3136 121),Z4060⟩,⟨Z1023,(R u121 Z2109 121),Z3458,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1058,(R (R Z2169 u108 108) u122 122),Z3512⟩,⟨(R u71 Z362 71),(R u57 Z1245 57),(R (R Z2588 u116 116) u122 122),Z3898⟩,⟨(R Z596 u108 108),(R u94 Z1535 94),Z2803,Z3985⟩,⟨Z864,(R u101 (R u65 Z1704 65) 101),(R u121 Z3144 121),Z4066⟩⟩,⟨⟨(R u65 Z62 65),(R u7 Z1132 7),(R u101 Z2316 101),Z3589⟩,⟨(R u65 Z422 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u52 Z2648 52),(R Z3922 u42 42)⟩,⟨(R Z676 u30 30),Z1553,Z2847,Z4004⟩,⟨Z901,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z3233 u59 59) u64 64),Z4092⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1182,Z2375,Z3745⟩,⟨Z479,Z1390,(R u101 Z2742 101),(R Z3943 u12 12)⟩,⟨(R u71 Z742 71),Z1585,(R u57 Z2923 57),(R Z4025 u42 42)⟩,⟨Z944,(R u37 Z1910 37),Z3317,Z4124⟩⟩,⟨⟨(R Z295 u69 69),Z1220,(R u48 (R u44 Z2440 44) 48),Z3861⟩,⟨Z531,(R Z1469 u30 30),Z2783,Z3962⟩,⟨Z801,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3037 121),Z4045⟩,⟨(R u52 Z977 52),(R u101 (R u71 Z2000 71) 101),Z3390,(R Z4146 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1072 u69 69),(R Z2219 u108 108),Z3524⟩,⟨(R u71 Z367 71),(R u121 Z1265 121),(R (R Z2593 u116 116) u122 122),Z3902⟩,⟨Z605,(R u94 Z1539 94),Z2808,(R Z3990 u42 42)⟩,⟨Z875,(R u100 Z1750 100),Z3158,(R Z4071 u43 43)⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1145 7),Z2329,Z3614⟩,⟨Z436,(R Z1338 u122 122),(R u60 (R u52 Z2656 52) 60),Z3928⟩,⟨(R u94 Z697 94),Z1557,Z2859,Z4011⟩,⟨Z905,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3247,Z4099⟩⟩,⟨⟨(R u100 Z180 100),Z1193,(R Z2381 u112 112),Z3762⟩,⟨Z484,Z1421,Z2755,(R Z3947 u12 12)⟩,⟨(R u71 Z749 71),Z1590,(R u121 Z2935 121),Z4030⟩,⟨Z950,(R u101 Z1933 101),Z3323,Z4130⟩⟩,⟨⟨(R u7 Z316 7),Z1225,(R u121 Z2516 121),Z3874⟩,⟨Z541,(R u94 Z1475 94),Z2790,Z3969⟩,⟨(R u1 Z814 1),(R u94 Z1636 94),(R u121 Z3041 121),Z4050⟩,⟨Z1004,(R u100 Z2056 100),Z3425,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1080,Z2276,Z3566⟩,⟨Z386,(R u121 Z1274 121),Z2637,Z3906⟩,⟨Z626,(R u94 Z1543 94),Z2833,Z3995⟩,⟨Z882,(R u100 Z1754 100),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4077⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1163 71),(R u48 Z2345 48),Z3619⟩,⟨(R (R Z462 u12 12) u42 42),(R (R Z1365 u28 28) u59 59),Z2700,Z3935⟩,⟨(R u7 Z710 7),Z1562,Z2893,Z4016⟩,⟨Z910,(R u37 (R Z1888 u5 5) 37),Z3260,(R Z4114 u42 42)⟩⟩,⟨⟨Z184,Z1200,(R Z2408 u43 43),Z3780⟩,⟨Z491,Z1426,Z2767,(R (R Z3952 u12 12) u43 43)⟩,⟨(R u48 Z768 48),Z1595,(R u121 Z2939 121),Z4035⟩,⟨Z961,(R u101 Z1938 101),Z3335,(R Z4135 u42 42)⟩⟩,⟨⟨(R u71 Z327 71),Z1229,(R u121 Z2529 121),Z3879⟩,⟨Z577,(R u94 Z1527 94),Z2794,Z3975⟩,⟨(R u65 Z843 65),(R u94 Z1648 94),(R u57 Z3112 57),(R Z4056 u42 42)⟩,⟨(R Z1020 u116 116),(R u121 Z2100 121),Z3449,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u94 Z1117 94),(R u101 Z2307 101),Z3572⟩,⟨(R u1 Z398 1),(R u121 Z1280 121),(R Z2643 u116 116),Z3914⟩,⟨(R Z649 u69 69),(R u94 Z1547 94),Z2839,Z4000⟩,⟨Z892,(R u100 Z1799 100),(R u94 Z3204 94),(R Z4086 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1172 71),Z2362,Z3665⟩,⟨Z473,Z1378,(R u101 Z2732 101),(R Z3939 u12 12)⟩,⟨(R u7 Z725 7),Z1569,(R Z2907 u116 116),Z4020⟩,⟨Z917,(R u101 Z1898 101),Z3299,Z4120⟩⟩,⟨⟨Z188,Z1213,(R Z2430 u112 112),Z3825⟩,⟨Z523,Z1434,Z2773,(R Z3958 u12 12)⟩,⟨Z785,Z1603,(R u121 Z2943 121),Z4040⟩,⟨Z969,(R u37 (R u7 Z1974 7) 37),Z3353,(R Z4141 u43 43)⟩⟩,⟨⟨Z334,Z1235,(R u52 Z2554 52),Z3883⟩,⟨Z586,(R u94 Z1531 94),Z2798,Z3981⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1678 1) 37),(R u121 Z3137 121),Z4061⟩,⟨Z1028,(R (R Z2164 u108 108) u122 122),Z3488,Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1064,Z2214,Z3515⟩,⟨(R u71 Z363 71),(R u57 Z1248 57),(R (R Z2589 u116 116) u122 122),Z3899⟩,⟨(R Z597 u108 108),(R u94 Z1536 94),Z2804,Z3986⟩,⟨Z866,Z1712,(R u121 Z3149 121),Z4068⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1135 7),(R u101 Z2317 101),Z3591⟩,⟨(R u65 Z424 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u60 (R u52 Z2649 52) 60),(R Z3923 u43 43)⟩,⟨(R Z678 u30 30),Z1554,Z2850,Z4007⟩,⟨Z902,(R (R u100 Z1867 100) u116 116),(R (R Z3234 u59 59) u64 64),Z4093⟩⟩,⟨⟨Z141,Z1184,(R Z2377 u112 112),Z3752⟩,⟨Z480,Z1391,(R u101 Z2745 101),(R Z3944 u12 12)⟩,⟨(R u71 Z745 71),Z1586,(R u57 Z2925 57),(R Z4026 u43 43)⟩,⟨Z945,(R u37 Z1913 37),Z3319,Z4125⟩⟩,⟨⟨(R Z298 u69 69),Z1221,(R u48 (R u44 Z2442 44) 48),Z3866⟩,⟨Z535,(R Z1470 u30 30),Z2784,Z3963⟩,⟨(R Z806 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3038 121),Z4046⟩,⟨(R u52 Z983 52),Z2011,Z3412,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1074 u69 69),(R Z2220 u108 108),Z3545⟩,⟨(R u71 Z368 71),(R u121 Z1268 121),Z2594,Z3903⟩,⟨Z609,(R u94 Z1540 94),Z2811,(R Z3991 u43 43)⟩,⟨Z878,(R u100 Z1751 100),(R (R Z3179 u58 58) u64 64),Z4073⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1148 7),(R u48 Z2332 48),Z3615⟩,⟨Z440,Z1341,(R u60 (R u52 Z2658 52) 60),Z3929⟩,⟨Z700,Z1558,Z2887,Z4012⟩,⟨Z906,(R u37 Z1873 37),Z3257,Z4100⟩⟩,⟨⟨Z181,Z1196,Z2382,Z3763⟩,⟨Z485,Z1422,Z2758,(R Z3949 u12 12)⟩,⟨(R u71 Z751 71),Z1591,(R u121 Z2936 121),Z4032⟩,⟨Z952,(R u101 Z1934 101),Z3325,Z4131⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1226,(R u121 Z2519 121),Z3875⟩,⟨Z545,(R u94 Z1476 94),Z2791,(R Z3971 u42 42)⟩,⟨(R u1 Z817 1),Z1641,(R u57 Z3106 57),Z4051⟩,⟨Z1017,(R Z2061 u112 112),Z3427,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1083,(R u37 Z2285 37),Z3568⟩,⟨Z387,(R u121 Z1276 121),Z2639,Z3907⟩,⟨Z629,(R u94 Z1544 94),Z2834,Z3997⟩,⟨Z884,Z1755,(R u94 Z3193 94),Z4078⟩⟩,⟨⟨Z87,(R u71 Z1167 71),Z2349,Z3620⟩,⟨Z467,(R (R Z1366 u28 28) u59 59),(R u37 Z2710 37),Z3936⟩,⟨(R u7 Z716 7),Z1563,Z2894,Z4017⟩,⟨Z911,(R u101 Z1890 101),Z3263,(R Z4115 u42 42)⟩⟩,⟨⟨(R u100 Z185 100),Z1202,Z2420,Z3816⟩,⟨Z493,Z1428,Z2768,(R Z3954 u12 12)⟩,⟨Z772,Z1597,(R u121 Z2940 121),Z4036⟩,⟨Z964,(R u101 Z1939 101),Z3337,(R Z4136 u42 42)⟩⟩,⟨⟨(R u71 Z328 71),Z1230,(R u121 Z2532 121),Z3880⟩,⟨Z578,(R u94 Z1528 94),Z2795,Z3978⟩,⟨(R u65 Z845 65),Z1657,(R u57 Z3118 57),(R Z4057 u43 43)⟩,⟨(R Z1021 u116 116),(R u121 Z2102 121),Z3452,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u94 Z1119 94),(R u101 Z2310 101),Z3574⟩,⟨(R u65 Z415 65),Z1282,(R Z2644 u116 116),Z3919⟩,⟨Z652,(R u94 Z1550 94),Z2841,Z4001⟩,⟨Z894,Z1817,(R Z3205 u122 122),(R Z4087 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1174 71),Z2372,Z3668⟩,⟨Z476,Z1384,(R u101 Z2734 101),(R Z3940 u12 12)⟩,⟨(R u71 Z736 71),Z1580,(R Z2908 u116 116),Z4021⟩,⟨Z926,(R u101 Z1899 101),Z3305,Z4121⟩⟩,⟨⟨Z284,Z1215,(R Z2432 u112 112),Z3830⟩,⟨Z525,Z1437,Z2776,(R Z3959 u12 12)⟩,⟨Z790,Z1606,(R u121 Z2944 121),(R Z4041 u42 42)⟩,⟨Z970,(R u101 (R u71 Z1988 71) 101),Z3382,(R Z4142 u43 43)⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z1239 57),(R Z2566 u58 58),Z3886⟩,⟨Z593,(R u94 Z1532 94),Z2799,Z3982⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z3138 121),Z4063⟩,⟨Z1032,(R (R Z2166 u108 108) u122 122),Z3491,Z1032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
