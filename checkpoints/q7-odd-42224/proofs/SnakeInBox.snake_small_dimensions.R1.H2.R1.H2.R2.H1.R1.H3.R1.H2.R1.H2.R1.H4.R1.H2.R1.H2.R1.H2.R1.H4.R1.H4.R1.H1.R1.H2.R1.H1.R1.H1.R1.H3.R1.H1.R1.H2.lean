import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 12544182333624451366932) (lf 17114816699)) (node (lf 5436219409) (lf 106114751733905) (lf 53332555816989) (lf 3391779)) (node (lf 118208171532435) (lf 8389091373) (lf 1892455) (lf 3408225)) (node (lf 4228112407) (lf 99135164195684672269221896) (lf 130307497500845) (lf 12886179868))) (node (node (node (lf 10000375941) (lf 17047617662) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957384) (lf 119311441649815) (lf 17114800369)) (node (lf 10403111059) (lf 12282388643) (lf 53332690034775) (lf 3408183)) (node (lf 84628054252196339615170568) (lf 106115691372719) (lf 57731273498697) (lf 3178857)) (node (lf 18143888220177) (lf 1925339) (lf 16175194289) (lf 12886376500))) (node (node (lf 40134926082057) (lf 129754184655018) (lf 48933972287513) (lf 3227907)) (node (lf 46732801122309) (lf 93694038668630720082395158) (lf 6913040483) (lf 3211591)) (node (lf 102815008792731) (lf 1630403) (lf 132506789388457) (lf 3219847)) (node (lf 6644097059) (lf 663631) (lf 2056439) (lf 16644522042))) (node (node (lf 95117487743109) (lf 16040452267) (lf 136903761928345) (lf 3211535)) (node (lf 117110136348821) (lf 31339638497305) (lf 55531981545509) (lf 3342673)) (node (lf 121506572230805) (lf 125907840311429) (lf 16846282987) (lf 1572871)) (node (lf 30239321546787) (lf 1728595) (lf 7986798647) (lf 1966147)))) (node (node (node (node (lf 1597573) (lf 138552827412566) (lf 1597573) (lf 1597573)) (lf 57727112241189) (lf 119311307415701) (lf 2072701)) (node (lf 11879456905) (lf 3691421747) (lf 53332555767837) (lf 3408169)) (node (lf 7895918115861830975622) (lf 8388976669) (lf 108203214782563847118798886) (lf 3539297)) (node (lf 10805829783) (lf 119310502125705) (lf 9298240007367613317292) (lf 94569274638376))) (node (node (lf 73735) (lf 32438747488291) (lf 9076770979996205891734) (lf 16980582625)) (node (lf 15944596496403) (lf 1482805) (lf 69825498701855) (lf 3522871)) (node (lf 88520954929289) (lf 140200551866543) (lf 1621353597059760200) (lf 3309933)) (node (lf 88521357631641) (lf 7315497029) (lf 8892402629997261095088) (lf 16644472884))) (node (node (lf 92919001325701) (lf 1433647) (lf 136903762043093) (lf 3326211)) (node (lf 117108257235091) (lf 93696104730989123407757334) (lf 15504023779) (lf 3408201)) (node (lf 120407194820755) (lf 46734412161093) (lf 136905372803273) (lf 3441021)) (node (lf 1017911383730471075) (lf 1712335) (lf 2056419) (lf 1572943))) (node (node (lf 918820095555379332) (lf 8781505959783715651750) (lf 1794139) (lf 3326223)) (node (lf 1237015) (lf 94905178124557991190806554) (lf 59930162274341) (lf 3473749)) (node (lf 720662262378037388) (lf 1630279) (lf 68726792478821) (lf 1966087)) (node (lf 56628540153895) (lf 6107619411) (lf 16712130743) (lf 116561655005256)))) (node (node (node (node (lf 1597587) (lf 16107995236) (lf 1597587) (lf 1597587)) (lf 89464347826477860678582308) (lf 990909030104334484) (lf 69827243663455)) (node (lf 14027202705) (lf 3691405347) (lf 68725718556701) (lf 3309873)) (node (lf 13745439023113) (lf 69823216705591) (lf 131407143526599) (lf 3457381)) (node (lf 12819095707) (lf 8560262138234951729288) (lf 69826438291503) (lf 117659019165736))) (node (node (lf 1122439) (lf 102815948431523) (lf 53332287348821) (lf 16712081601)) (node (lf 46732801122323) (lf 12148162708) (lf 1843297) (lf 3195197)) (node (lf 720660063086346376) (lf 12953575601) (lf 128108608659625) (lf 3482023)) (node (lf 106113677893785) (lf 15906513101) (lf 974899) (lf 123157516910646))) (node (node (lf 110511187435657) (lf 4228243499) (lf 119311441666201) (lf 3482023)) (node (lf 86321931657349) (lf 855784546461073558) (lf 15504007331) (lf 3162443)) (node (lf 1286173) (lf 55531042021381) (lf 8855486620552901755048) (lf 3383707)) (node (lf 55528894275619) (lf 1712209) (lf 1859763) (lf 15033958496))) (node (node (lf 1433745) (lf 106114751783081) (lf 16846135515) (lf 3408153)) (node (lf 47832447000599) (lf 1126004372998078634) (lf 13134568224772871192612) (lf 3408215)) (node (lf 990878240020267148) (lf 98531217821735768159698950) (lf 68726792233005) (lf 12886147096)) (node (lf 100617059377319) (lf 14698602707) (lf 16712016089) (lf 1966159)))) (node (node (node (node (lf 2483101701) (lf 138553901154406) (lf 2483101701) (lf 2483101701)) (lf 97318121824393) (lf 103367511432038939215151174) (lf 14093884496544902398014)) (node (lf 82814444134824463330082835) (lf 12550840499) (lf 121510330736797) (lf 3473717)) (node (lf 31338296188949) (lf 11732412989545260630046) (lf 9076843046387410583718) (lf 3408231)) (node (lf 14966841503) (lf 1794253) (lf 8855513644349823500462) (lf 138549740404776))) (node (node (lf 1122313) (lf 97318390292621) (lf 53332287348761) (lf 1144052859925168320)) (node (lf 29138736029701) (lf 1499191) (lf 12986944728738332016672) (lf 3211583)) (node (lf 972865490711117960) (lf 581699) (lf 136904835915977) (lf 3506547)) (node (lf 123705863905425) (lf 15906611405) (lf 811091) (lf 139650191573046))) (node (node (lf 7379382255801213173892) (lf 7449600047) (lf 119311307448473) (lf 3178761)) (node (lf 117108257235077) (lf 1107989974220062870) (lf 59930430972003) (lf 3293515)) (node (lf 6241361941) (lf 117111478853765) (lf 16040960235) (lf 3506559)) (node (lf 55528088969221) (lf 12396576851988690042896) (lf 8523800679) (lf 2031808))) (node (node (lf 1187857) (lf 132503030833321) (lf 9224371956933029675162) (lf 3277083)) (node (lf 100615985504407) (lf 9224227823600260169882) (lf 129757943210210) (lf 3539287)) (node (lf 4228128799) (lf 8486466157489704943750) (lf 130307900350637) (lf 16644243480)) (node (lf 127005338427555) (lf 51132995624981) (lf 8389615707) (lf 117661971955796))))) (node (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 12544200349672429617172) (lf 16846250171)) (node (lf 9731940489) (lf 132504104607913) (lf 68725718605909) (lf 3424547)) (node (lf 118209782145171) (lf 8389091357) (lf 61029942616103) (lf 3440993)) (node (lf 6375596055) (lf 99135754527523827993837576) (lf 9298240007368016167116) (lf 126454307012636))) (node (node (node (lf 13221601413) (lf 16913465468) (lf 13221601413) (lf 13221601413)) (lf 127555161366664) (lf 9076798002144061571270) (lf 17114800321)) (node (lf 14161207443) (lf 12282388627) (lf 69825498701915) (lf 3424567)) (node (lf 84628054252200188107210760) (lf 106115691372703) (lf 57731273498665) (lf 3211625)) (node (lf 53328528777241) (lf 1053962173398220994) (lf 16175177937) (lf 117659824472116))) (node (node (lf 79791760605864921497911300) (lf 1062946280693907596) (lf 53332287234073) (lf 3252619)) (node (lf 83417800140907063963435012) (lf 93696104730989123407855654) (lf 7181475939) (lf 3227975)) (node (lf 102814874558611) (lf 1728707) (lf 136904835899593) (lf 3375485)) (node (lf 87650737709102135901454371) (lf 647239) (lf 2023651) (lf 1572931))) (node (node (lf 95118293082253) (lf 12819226791) (lf 8265118743802991411352) (lf 3244303)) (node (lf 117110136283269) (lf 1405154423445291048) (lf 59930430971973) (lf 3375445)) (node (lf 121506572230797) (lf 125908377182341) (lf 16040943787) (lf 1572999)) (node (lf 56627600613411) (lf 5839167571) (lf 7986667575) (lf 1966275)))) (node (node (node (node (lf 1204359) (lf 139652339056726) (lf 1204359) (lf 1204359)) (lf 57728185999399) (lf 990910679573217476) (lf 8389501021)) (node (lf 14026940553) (lf 3557187619) (lf 68725987057741) (lf 3457321)) (node (lf 7896026205551422750854) (lf 1423169371576303644) (lf 108203214755541699262988326) (lf 3375461)) (node (lf 12819112095) (lf 128106595131529) (lf 1957999) (lf 102265856147496))) (node (node (lf 188423) (lf 10994736874783114616866) (lf 9076798002144061472918) (lf 16980582593)) (node (lf 29138736029715) (lf 3557187621) (lf 140202699579551) (lf 3211577)) (node (lf 119307817394327) (lf 140200551866527) (lf 132506789404901) (lf 3211631)) (node (lf 106113677910173) (lf 7315496973) (lf 1007735) (lf 139650057355316))) (node (node (lf 110511187370117) (lf 3288719399) (lf 119311441764505) (lf 3350935)) (node (lf 99516339626131) (lf 93696104730988573316399126) (lf 15772459235) (lf 3424585)) (node (lf 120409073868947) (lf 55531042054213) (lf 136905372803241) (lf 3506557)) (node (lf 24741763391523) (lf 1695943) (lf 2056403) (lf 1695936))) (node (node (lf 918828891648401540) (lf 1369121227842879504) (lf 104576584825608357357961242) (lf 3358995)) (node (lf 30238247673875) (lf 105015911211163) (lf 13134568226422340206660) (lf 3490133)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 59930565189677) (lf 1966215)) (node (lf 88859811084653856798556166) (lf 14430150867) (lf 16577781975) (lf 117661166649416)))) (node (node (node (node (lf 1597603) (lf 16644866148) (lf 1597603) (lf 1597603)) (lf 89464347826474012186542088) (lf 990910679573102740) (lf 69827243663423)) (node (lf 7674638256168252833928) (lf 3691405331) (lf 121510733455517) (lf 3326257)) (node (lf 31337759301653) (lf 69823216705567) (lf 9076870068535266394310) (lf 3506533)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 13503516619794991923246) (lf 126455112319016))) (node (node (lf 1237127) (lf 129205167038635) (lf 48934106603593) (lf 16711950529)) (node (lf 15944596496389) (lf 12148162708) (lf 53332690051105) (lf 3244349)) (node (lf 972865490711134356) (lf 12953575585) (lf 136905372803303) (lf 3359091)) (node (lf 106113677893777) (lf 14832738501) (lf 1007715) (lf 126456051843126))) (node (node (lf 110512261177481) (lf 7449468971) (lf 136903762043033) (lf 3514795)) (node (lf 99516339658901) (lf 1107989974220161190) (lf 15772442787) (lf 3195211)) (node (lf 2214830107) (lf 117111747322053) (lf 1925227) (lf 3408255)) (node (lf 55528357437477) (lf 53331750395977) (lf 1728691) (lf 15302393956))) (node (node (lf 1302663) (lf 132503030849705) (lf 14832853147) (lf 3424537)) (node (lf 87421443301523) (lf 1126004372998078618) (lf 128108474425541) (lf 3424599)) (node (lf 990879889489035404) (lf 127008023060679) (lf 13429720636300764741676) (lf 10201096216)) (node (lf 127005338443943) (lf 14430134419) (lf 136905708339416) (lf 1966287)))) (node (node (node (node (lf 78582687194285503361908741) (lf 139653412798566) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 96768366002312) (lf 103367511432038939215151126) (lf 17114718399)) (node (lf 10134659219) (lf 12148170915) (lf 9298167940976811344076) (lf 3506485)) (node (lf 31337759285257) (lf 106115691405495) (lf 9076870068535266164902) (lf 3424615)) (node (lf 1318945) (lf 1925325) (lf 9372026984762365821102) (lf 12886310956))) (node (node (lf 22541666164741) (lf 130303739125901) (lf 48934106505241) (lf 3162371)) (node (lf 46730922074117) (lf 34638441930775) (lf 12986944727638820388896) (lf 3277119)) (node (lf 10404368998033204142098) (lf 680003) (lf 136904835915945) (lf 3252619)) (node (lf 8265006124671624773776) (lf 14832738445) (lf 811059) (lf 12886425658))) (node (node (lf 7379454313395251101828) (lf 12819243183) (lf 136903762026649) (lf 3326217)) (node (lf 117110136316053) (lf 31339772813353) (lf 57731139264581) (lf 3342667)) (node (lf 88521223397525) (lf 125907571875973) (lf 15906726115) (lf 3539327)) (node (lf 55528894275589) (lf 132505178579089) (lf 8523800663) (lf 16913006716))) (node (node (lf 2214731785) (lf 106114751766673) (lf 1810525) (lf 3326235)) (node (lf 118208171548823) (lf 3959857197) (lf 127558718603460) (lf 3391835)) (node (lf 6375612447) (lf 1646665) (lf 132507057823949) (lf 138548666662936)) (node (lf 127005875298467) (lf 46734814781461) (lf 8523833435) (lf 126458065109076))))) (node (node (node (node (node (lf 1204357) (lf 16107880534) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 119311307530437) (lf 16846119099)) (node (lf 10805715085) (lf 132503030800529) (lf 53332555767885) (lf 3178789)) (node (lf 118209782210711) (lf 8389042221) (lf 61029808365639) (lf 3490145)) (node (lf 86441664369572614550798358) (lf 99135754527527676485877768) (lf 9298240007368016167084) (lf 16107405340))) (node (node (node (lf 13221666949) (lf 17047683198) (lf 13221666949) (lf 13221666949)) (lf 32438613270563) (lf 8191327264458147414166) (lf 17114734785)) (node (lf 7748434236364146507923) (lf 12550824099) (lf 69825498701911) (lf 3473719)) (node (lf 84628054252200188107194376) (lf 105015911309487) (lf 57731273269289) (lf 3359083)) (node (lf 53328528744465) (lf 5436448837) (lf 16175177905) (lf 123157382692916))) (node (node (lf 84122371432581) (lf 129753983303820) (lf 123709622509781) (lf 3260675)) (node (lf 86321931657363) (lf 93696104730989123407855638) (lf 6778806307) (lf 3342663)) (node (lf 120409073885339) (lf 1859779) (lf 136904835899561) (lf 3391869)) (node (lf 11476983971) (lf 778319) (lf 2023635) (lf 1597632))) (node (node (lf 95118293049477) (lf 16040452263) (lf 9150593986187843141784) (lf 3260687)) (node (lf 7822122132367603810436) (lf 4228341803) (lf 59930430971941) (lf 3391829)) (node (lf 121506840682637) (lf 7822338331541218279556) (lf 9224444023324234498218) (lf 1597575)) (node (lf 30239724216359) (lf 6107603027) (lf 16712130791) (lf 2031683)))) (node (node (node (node (lf 1335431) (lf 16107962464) (lf 1335431) (lf 1335431)) (lf 57727112241161) (lf 990910679573217428) (lf 1711436586065690716)) (node (lf 11879587985) (lf 3557187603) (lf 68725987057693) (lf 3522857)) (node (lf 1253401) (lf 1564735) (lf 108203214782563847118569510) (lf 3391845)) (node (lf 14966595743) (lf 8560262142083443769540) (lf 69826438324327) (lf 12886278184))) (node (node (lf 319495) (lf 10994736881380318609451) (lf 9076798001593970114710) (lf 16980517057)) (node (lf 46730922074131) (lf 11363446580124630417428) (lf 9371954918371161129118) (lf 3391803)) (node (lf 119307280507017) (lf 9371810785588751483038) (lf 136904835916005) (lf 3285391)) (node (lf 106113677910169) (lf 14027432133) (lf 974947) (lf 12886392886))) (node (node (lf 110512261111941) (lf 4228259887) (lf 136904298930391) (lf 3449251)) (node (lf 117108525670547) (lf 105015642841255) (lf 15369789603) (lf 3457353)) (node (lf 981871590655615122) (lf 46734143692805) (lf 132506789159081) (lf 3539325)) (node (lf 29139809902627) (lf 1827023) (lf 2056371) (lf 14228652116))) (node (node (lf 9961593105864873607174) (lf 106114751783085) (lf 14967087323) (lf 3277077)) (node (lf 30238650343447) (lf 138001260044443) (lf 13134568226422340206628) (lf 3539285)) (node (lf 990879889489084564) (lf 98530627489893313900199942) (lf 68726792429645) (lf 2031623)) (node (lf 100616656707747) (lf 14698586323) (lf 16577781943) (lf 16107765832)))) (node (node (node (node (lf 873787397950718084) (lf 16108011622) (lf 873787397950718084) (lf 873787397950718084)) (lf 89464347826477860678582280) (lf 1761367) (lf 14093884496544902529118)) (node (lf 1204243) (lf 3959840803) (lf 123709890928797) (lf 3375413)) (node (lf 31338296188951) (lf 69823216672815) (lf 9076870068535266394278) (lf 3539301)) (node (lf 12819095703) (lf 12175328519692063703106) (lf 132507192090855) (lf 16107503656))) (node (node (lf 1368199) (lf 1053937981860438178) (lf 48934106603545) (lf 16175079617)) (node (lf 29139004497941) (lf 12148162708) (lf 12986944728738600517712) (lf 3277117)) (node (lf 972861642219094152) (lf 106115624206496) (lf 132506789404873) (lf 3391859)) (node (lf 123708011454621) (lf 15906480325) (lf 1007699) (lf 16107618358))) (node (node (lf 110512261243017) (lf 4228243495) (lf 136904298930389) (lf 3522821)) (node (lf 117108525703317) (lf 1107989974220161174) (lf 8634112179769926238370) (lf 3244363)) (node (lf 2214830101) (lf 125907840344261) (lf 7449976939) (lf 3441023)) (node (lf 29139809902597) (lf 53331750395921) (lf 1126035161941164210) (lf 15436611686))) (node (node (lf 1695903) (lf 106114751766697) (lf 16846151899) (lf 3490073)) (node (lf 100615582834835) (lf 1126004372998013082) (lf 130307497681093) (lf 3473751)) (node (lf 1302559) (lf 7896134315035445444742) (lf 132507057873125) (lf 126454038577176)) (node (lf 127005875314855) (lf 14698569875) (lf 8523849851) (lf 2031695)))) (node (node (node (node (lf 10000343173) (lf 2031856) (lf 10000343173) (lf 10000343173)) (lf 127555161366694) (lf 103367511405016791359471638) (lf 9408965512754617893054)) (node (lf 10403094675) (lf 12148170899) (lf 9298167940976811278492) (lf 3522869)) (node (lf 31338296188937) (lf 106115691405487) (lf 9076870067985174806694) (lf 3457383)) (node (lf 18144022470681) (lf 1794243) (lf 9372022478413690945710) (lf 16107536428))) (node (node (lf 22541666230281) (lf 130304007577741) (lf 53332287332425) (lf 3187075)) (node (lf 46732801155093) (lf 30239992635415) (lf 15101206689) (lf 3350935)) (node (lf 10404369013426501156891) (lf 811075) (lf 136905372803301) (lf 3449251)) (node (lf 8265006124671624741008) (lf 15906480269) (lf 679987) (lf 13893058618))) (node (node (lf 9887797121271134814221) (lf 11745452199) (lf 136904298930377) (lf 3195149)) (node (lf 99516339626117) (lf 31339772813337) (lf 59930162520133) (lf 3178833)) (node (lf 88521223397517) (lf 125908377247941) (lf 16846266603) (lf 11275395112)) (node (lf 88255274378863047984037892) (lf 132505178546321) (lf 8523800631) (lf 17047224446))) (node (node (lf 5435957257) (lf 132504104607917) (lf 53332555817045) (lf 3522847)) (node (lf 118209782161559) (lf 3959857181) (lf 129757741859012) (lf 3318163)) (node (lf 2080595991) (lf 44535120453701) (lf 132507057823917) (lf 139648178307096)) (node (lf 127005875364007) (lf 12544200349672429731908) (lf 8523833403) (lf 16107864148))))) (node (node (node (node (node (lf 1335429) (lf 16644751446) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 121510599237829) (lf 9372081034554964132026)) (node (lf 10805715081) (lf 132504104607889) (lf 68725987057749) (lf 3309863)) (node (lf 6715326495144419672198) (lf 8389042205) (lf 108203214782563847118798918) (lf 3514795)) (node (lf 10805829787) (lf 99135754527527676485861384) (lf 9298240007368015970476) (lf 16644276252))) (node (node (node (lf 882786900221427845) (lf 139654889193596) (lf 882786900221427845) (lf 882786900221427845)) (lf 58826892337187) (lf 9076798002144061571222) (lf 16980582641)) (node (lf 1220629) (lf 12550824083) (lf 53332690001951) (lf 3506487)) (node (lf 119307280507029) (lf 105015911309471) (lf 57731139051561) (lf 3195245)) (node (lf 10625473221738958618640) (lf 6241787981) (lf 16174948529) (lf 16107601972))) (node (node (lf 92918464454789) (lf 129754184654988) (lf 119311441764553) (lf 3285391)) (node (lf 99516071190675) (lf 93696104703966975552176150) (lf 6913024035) (lf 3375433)) (node (lf 102815008776339) (lf 1613893) (lf 128108474212521) (lf 3416479)) (node (lf 15235113123) (lf 909391) (lf 2023603) (lf 13423345736))) (node (node (lf 112711552966797) (lf 16040583343) (lf 9150593986187708924056) (lf 3293455)) (node (lf 7822230218758660702340) (lf 4228341787) (lf 57731139018789) (lf 3424597)) (node (lf 121506572181645) (lf 8412634141899923931268) (lf 1941613) (lf 1695879)) (node (lf 56628003282983) (lf 5704933395) (lf 16712130775) (lf 2031811)))) (node (node (node (node (lf 1335443) (lf 16644833376) (lf 1335443) (lf 1335443)) (lf 89462576903014139050622984) (lf 972894631594852500) (lf 2089087)) (node (lf 14027071633) (lf 3959873587) (lf 68725718556749) (lf 3326251)) (node (lf 18143619768341) (lf 34638576148527) (lf 128108608413863) (lf 3424613)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 61030076833839) (lf 13087604776))) (node (node (lf 581639) (lf 102816082665643) (lf 1777753) (lf 16712081633)) (node (lf 46731190509587) (lf 1482930) (lf 9371954918370892693662) (lf 3522875)) (node (lf 88520954912905) (lf 9371810785588483047582) (lf 128108608659657) (lf 3342703)) (node (lf 88521223381137) (lf 14832771277) (lf 974931) (lf 117659958689846))) (node (node (lf 92919001391241) (lf 7449485359) (lf 136903762043081) (lf 3457285)) (node (lf 117110136283283) (lf 105015642742935) (lf 15772475619) (lf 3490121)) (node (lf 981886983952621714) (lf 55531042086981) (lf 136904835670185) (lf 3359103)) (node (lf 55528088969251) (lf 1958095) (lf 1859795) (lf 14362869846))) (node (node (lf 1302673) (lf 132503030849709) (lf 14832853203) (lf 3375385)) (node (lf 47830836387863) (lf 855786745484361882) (lf 13134550210374361710628) (lf 3359063)) (node (lf 990879889489084556) (lf 98531217785703672605851654) (lf 68726792429613) (lf 2031751)) (node (lf 127004935774371) (lf 14295916691) (lf 16577650871) (lf 16644636744)))) (node (node (node (node (lf 1089541) (lf 16644882534) (lf 1089541) (lf 1089541)) (lf 89464347826477860678565896) (lf 47834326425623) (lf 14093884496544902529086)) (node (lf 5570224147) (lf 12282405043) (lf 123709890863261) (lf 3391797)) (node (lf 31337759301641) (lf 69823216672799) (lf 8781695141208057757862) (lf 3359079)) (node (lf 14966579351) (lf 1679555) (lf 132507192058031) (lf 16644374568))) (node (node (lf 1630343) (lf 1417261) (lf 53332287348809) (lf 1144052860462170336)) (node (lf 46731190542357) (lf 1482900) (lf 12986944728738600517664) (lf 3326269)) (node (lf 972865490711134344) (lf 565315) (lf 132506789404841) (lf 3424627)) (node (lf 106113677861009) (lf 13758931085) (lf 1007667) (lf 16644489270))) (node (node (lf 6198790635083801870468) (lf 7449468967) (lf 136903762026697) (lf 3547567)) (node (lf 99516071190661) (lf 1107986125593821334) (lf 1876069) (lf 3260747)) (node (lf 6241394717) (lf 125908377215173) (lf 109412288176133265261609002) (lf 3473791)) (node (lf 55528894308389) (lf 53331750363153) (lf 2023543) (lf 1966272))) (node (node (lf 927837191354318982) (lf 97318390276241) (lf 14967070875) (lf 3522841)) (node (lf 118207768879251) (lf 1126002723126591642) (lf 1062977070778040516) (lf 3490135)) (node (lf 2214846487) (lf 8486430125394151096454) (lf 132507057873069) (lf 16107372568)) (node (lf 100617059360931) (lf 1744981) (lf 8389615723) (lf 2031823)))) (node (node (node (node (lf 13221568645) (lf 16913399932) (lf 13221568645) (lf 13221568645)) (lf 127554691580040) (lf 103367511432038939215052822) (lf 17114833145)) (node (lf 14161191059) (lf 12550856883) (lf 1826911) (lf 3359031)) (node (lf 84628054252200188107210772) (lf 106115691405471) (lf 1908841) (lf 3506535)) (node (lf 53328528793625) (lf 1925315) (lf 16175194349) (lf 16644407340))) (node (node (lf 40134926016521) (lf 96768634470540) (lf 53332287332377) (lf 3195139)) (node (lf 46732801187861) (lf 34638307581975) (lf 1859683) (lf 3547567)) (node (lf 87421711769747) (lf 1614019) (lf 132506789388489) (lf 3187075)) (node (lf 2617548835) (lf 8707854109071898083468) (lf 13651140118577370775602) (lf 16107651130))) (node (node (lf 86321394720901) (lf 12819226795) (lf 136904298930329) (lf 3162383)) (node (lf 117108525670533) (lf 31339772715033) (lf 59930162520101) (lf 3244369)) (node (lf 86322065875085) (lf 117111747289221) (lf 15906726059) (lf 12483354682)) (node (lf 1368103) (lf 8855446076609906966672) (lf 7986798679) (lf 14227767363))) (node (node (lf 5436088337) (lf 132503030833297) (lf 68725987057755) (lf 3178785)) (node (lf 100615985488019) (lf 8389091381) (lf 129757943210180) (lf 3375457)) (node (lf 6375596059) (lf 44535120437257) (lf 132507057627309) (lf 92369446043676)) (node (lf 6715398561535624495238) (lf 12544200349672429731860) (lf 16980598971) (lf 16644735060))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d444b486f868a21ba32cc0290cb106a621a895281e706a40794851889e22e2195c29f065506ee04781ba8b330a3c45641eb805a07aa1ecc3c107b1164e1e38592808700a40214371805e0dc21b7c02f06dd0db6017836c895b17a442843df868222321b2c33f06c9016e018805a80af00c402b4059806201621e4c3c907bd04260198108821700cc08541078066041a101c25d0405080601a8200879f0f3c2cc41ff806a07fa1e6c3cd09590d9e19f83668b370f3c2cd44d5868a1352257c3cd095d0de61a0837886eb0d041ba459d879e16721bbc34106ed04be018812e916f0f3445b4957898214224aac5eb06e6144a4a9c3e301e2106a332c66506311abe2e184fc8c7f18fc000425b8d7e1aba046c08d04b51cce3a8873284df09fc137807692a308c4178472b8c060bc2369c3950b261b4c3a0872a929f109c2e78514929b17bc08282d48f7b0ee41dd82428ebf1d7c03b829f006600d4168475f8f7a1d7a4a5c29f0c0608cc178494983ae204233fc94307f90df625a837d0831069e03681a70cbe1cfc33f442b8afa13fa212c4250b8a10aa332c66500d90bd63068567048d0bbe17a85cd05dd251e14488c6913311cc238816900ca2262238c47108e60bca4a2c06302d103ce06280f30265250e2dc83fb09dd250607b8426927f0f8c1ff493d879e0f2c28d493586d224d249dc1f105a511be237846d08450ebe1d983af071924e60688138926f0c8c1908076926b0d1c1c64933806a00dc28d487d850221f2498c0fd026d24be2da83fc925b0f8c20e492b8742126a494c53f09ed249e026821e8ebf1d7c03b492581d2127c2134923846208fa490c14302d912861f484a10831247e2fa86188c771cfc31d80008dcb1d1c1a386e507f92476075812092371bbc36346f3896e193632686f2923310a421583f109591ee640585e30f7104be043801d025e016248bc449084d1196208841307d6119236dc6db0729245614c82b4922717cc41fc5490c711a5e21f80bd090e049441f869692230a24163490f8b8a102a1c2c3d70709220e16b82d504c6220a486c427071210b2485c6030d75242615985d3081d241e230854f00aa0e42482c48707fd240e2da83fe920303b4075864291ff075c47ec2890559239e1a588e68d2f1a5c37288fb855a16f41ff48f983da217a47bc0f10bc60b1247ac27b04da01da46bc1a3097519de22188d68ce71cf433946578cae19da330c66100d923ce06d82b08d1710441a383828ca3194434548f18a5613e2477c0b711ad23b6074830d05a923ae08182d68dab1b541ca48e9907e1b92473c4c109d5239607e842891c711842f944b38966047a0a7c0a1029d238622985f291bf13bc2dc840091bb10f41a5840291b703f416a48d78346235a46cc3470805235e02081248a6314c427c48d5817a1002094c1290435234e0f682d28daf0d7427e4647872a191c36b48d180ce091a187c1e5061e0b0a0a7c18f029d19d63838674919f0d6c27d48cd917e087c27c84fb076a007c1b248cb81fa0b5a464c4c90bd60dcc29785189173179429c88b8918f17840f482c2918b0bc41778605031e0532461c1e90a4a084a377c7510ddd1aee14f831b05e51996332872d0d7523060468076917f0d8c27d48bd81f201da45dc5610ba909ce13980768da30364207463d8c7a1b441ca48b986e6223c2e78518916f064c23b84ac916b0f8c20d48b38b6216dc30c48b18f52075c40948af8b8217ca373c73d0dcd06ee0c481ba915b177418882c4864f0cac03b8141064e0bca195c22f065522ae1ab84f69153050c43648a78da60e52195c32505e10ca6194832b00ed229611882f6910f0c7444348a3894a186244bc18703170bcc17b818b112d228618d82d4913f153c44d489d907a100244dc5e90be5226615382a50029225e12f8076912b132427b489384f2088a448c1f5043d223e1b985eb085122362f285e706f112f62e184f8837712f40dd488b8b820bca444c275044520c6156883109dd221e18f8076910307c44408321110b171c16c425b84b6220e0c5807691030c84168487f87920f2c1c9487d84e201da386c7470e1921ee14d82ae90f30fb4206464d8c9a1c0a437c5cf099a21bc2074877885e17ca43ac29d018e0ac2439c87304ea09e43eb48738f360a0c3ce487185320aba437c0c9002921b61f780a48e1f1cf4387486b8f1a1e54318879690d31d3c37f486786221862432c11f0d3f1a7c3a8866e90c701b41ca86610e821b4a430c3a10939217e16982d7032a042242ec5c705651c16383870490b7116c2f947458e8a1d1c380485987d610a242bc7ed0c621f1a42ac29d019e0ac238dc73d0e35214e1b184108d53195c354474f8ea21d3a428c29705a9213e1f785d4909b129425b484b8eaa1a8e39e86a290930a5c0fa82d30a32146c26782670b35211e3aa88458e7a1bca421c3ed0ba91a7632b869c90830fac211483f8e8e19c241ec6530d351cce39985be8cb301b4021865f0e7e196241dc0e1056920e603182468cd31b14325c06d0c9619a241bc48d096d080e0e282028dd715f427c46538ca61baa41ac7470e891c5e3a8871690671d4434f4643800201b431f87410cc1190600086430c8120c634c87118e621c42417c7470dc920b600083950c821cec36a482b8e8e1a5a414c53703ea08821cfc39f0029) (ReplayFast.packedGroup 6 0x264c08f4a0b853623e2504c1a3023d28061d984fe92130acc484829d05362802503c0e9093e1cda502c5d30819280e31887be94030d8c19f49ff8a9e17ca4fec7bb130e271a4fdc5e708922102142c25d050927e60ed82ac92a30a944a8499b854e050c1794285838a08d2139c28504e5228614b82d2913b0a7c450466985c2075c33485bb0b722274156466983ae266a0f3c5090a0e079c334836c93ef19f435249f5881a27ce012836693e316dc30b48bd926e0b4c16a81fd117927be15082a3067d27b614882930c7d27ae1ab84fb0b9e103a379c43f0de606a2339c6730e0527a62ed84a50c291b762ed86ef0e9e106436e861493cf0b7c4ec49998ade26624f2c5e50a32144c132c26503fd23a6474812093c70f8c21a84870c1a1d0c3a4874b0dde1b9c38283ff021e02f43d549898bce26224f0c10307e6223a4eac43f090e275430646e98cd61ba24efc2df0f59277614e829b0d79276e21a893e821f121c1f185db094a241420d810f096d2766188828f131a212c47b49d7887e24124eac7490dce100a4e9c4c90dd5274613d8838939f05f409d418382ee060c25b472984961ca24e6c257049e0842187c28f061d272e2dc850a93931b54262864091bf1c34417835103b2237a4e3c2ff0f412716188861693870c44174472980da1a46348826a872b15cc1ca872893830f941fe49bf8ed21f8443149bd833e03b409148d9866a253447a43c187820f1425a44ed898a13b2305c5670c16236427e49bb899214bc27c40298052100443149b985861f8c16249b7899a0d124dac4cd09f926ce01d81d9042d009e0328026834300f40d0812493631fcc0098009002200524d7c317062a1982276c1cf09d926b614b82b093570e9c1d2840293530d0c1a285d482af055c1ff49a787ca1cca200c33b066e10020bdc17902f618624cec5fd095226724d2c0dd056d268e18683349343001c073499f87ca11f41ff499d86261862494c3551251266e27787150e261a7432982ad0b7a23524adc7cb12b500a601580290241041608284288dbb0da42c585128d871b0c396836d055a141c33e86988c7b0f6431e86dc911b02dc244888d0ce220bc46e499983a613b24cbc09b0211265620d89938dde19ba082c105079a108a4c8c43f016e12241ff498f84c608024c6c5fd1145262e264852d09f126262a1844f0be5261e14b82ae930b144c28c82650b35260e1a384ee930302c4060882c92ff1854423841892fb11f424286da92f70f5c1e989629147176c45149798a7217ca4bbc96912d90dbe32786c306dd25d62f081e90a4625c2259c0f107c610fc34a869b0dde19d432984b292e707a44b8c4c10a1512ce0d484b307fd25be293834b11bd25b6411896b8fb618c440f496992b2259a3f3c0090fcd259e3ec89658c5a20724b1c4a30952218a4b0c03d034a049204cc3e701d602624afc3e707fd2576315861f0fb9256e009801100120f7a453c3730a72229a4acc62b12a7189c3eb49019096185a477c62b0ee1233606e80cb0d7922e614e80cb0561229e289888b8b9e108a424c3110bba0a3c16f859905861f8e0f287e28fcf004c00886bc8fc7078445647c58a5a13243c7c4fb09f20ed41b247678bba0b0a3b2c18f0142042a3aec063047d1d462e5840c8e830c6c3a3833504da23d407c87408e8f09d419a4741853e0b4416a85c10bda0bc411882008e7f08c439580128e7b0a9c23884990286004430182f28e77181423c473985d60cc41214737884a109c2f583708e6b0a9c152839c8e63051430286ba8e5b0a2c14686408e4f1c943de8243076e1042392c3b9076a104238ec26d04f61bf2383c5c711151bf6443807702820bba37dc2a505ed1bde2e5840e8db3174c208468585120b122e1c2890585145e28b85c30a35052e0a5839c8c770cfc20841dd8c76190434286d50ada0772367c7cb046600243e58231046600441ef40758bda2122039c07300e906a62f181a8802b1dac00a46bd8ede1b621efc7630d9d0f2e3ae86bc87471d9c1d14341806e0d021bcc3cb07bd080e01a820286ef0f2c1bc437587960dd21b8c3cb06ed0ce61e1833886df0f0c1b7436d87860db219cc33906e10dbe19c836e86db0ce41b643a38eca0e8a009c0130745002600483a2802300441d140158fc6005236cc7e700291b3e3e280148d7b1e3c00a439d873a00521a0c34100290d0e1a18014872f0e5c00a433f867e00521a2c3450029192635e86488d6f1af435b46938d7a1a4a347c6bd0d1d19ee35e867a8cb71af432d43958dfa0e52036c6fd00d9000639680008d871cec36146cd8e82229a31fc7410c7d1afe3a087268d631d04358465d8e82197232ac73f0ca9061635f818480371afc00d468d8d7e1a32333c73d0ccd070e39e81c28d971cf436546638e8e198a235c74708d5197e3a3865e8d5b1d1c35646838e0e1bda340c7070d9d191639886448cfb1cc438e466b8e621b322abc7510aad02663a880988b7f1ce42df46678e6e16fa331c7350b7d155e392855688d71bec23543958db20e520e1c6830385197e34081c2830b19f40c240998cd60262036c66700d9195632f806c8c9f198c036401b8caa006a322c64f0035000632280008c931924000437d886e0df244cc39d113122b60158900912f00244664327853e0c9a369c3c70da5223621e88ee80eb)) (q (ReplayFast.packedGroup 6 0x237408d838682330d2c08e8119141d29fe08183de949317d430a4a398c421f5a507c6e911b922fe2e982b2846b22fc1b18235099624ce24c84930011242e3d088f9860e1e02469c40f081a0ecc1b3487f8016000c00683de90ef00cc01a82d68f4b183c546475f854223e213bc277008f011c11146fd8542234a11ac8bf01be173c2084109951a25fc50781091545086621c8112821325fc11a8109155617a452387cd087e17a40898a390f9d04265078109155a18c422e41098a9e17a443b8a03053e17a418d82d30c62153c084844f129a1bf40f88281043221fc3af46fd8bd20a7c18d82d303e200d43f9893300ed04260848234871f0f4401c838e821317a43188a4712fe2ab43fe8113152d0286050810888bb0bfc3d3423588ba17a411a445d92fe283c3d28633127908d622e8a8a831f0a7c18d82d505a607c40f68aaf04ea0a0403b86fd031e242c11a445d8a9e1172089c5db094a044a507ca5915622a345558a990bb62a2c2528a890c621dc4524811314fe2a1a089c3e30226046408a8a0f12092a2654c8a8b151a2aac5588a590eee29244388a0314fe1ff4544898706221ed253fca7f148d044e21c848702252ac652c8a96822712dc37f87010dde20bc45a811313b52abe538833495572aac556c6310c56207a555c7d70c4e1f6a554c815154f18c43ea4a0f941e22d2552c7a70c621e82551c93d0c622a02550c5f511461d4c41a860c953f1f343158800953b1f4c318881095370f7c3188014953318cc31787d6952f1f3c3d8c63110091e963d282dd0f612a562ee89af0cc22a4e2548618952311ec0cd84b6951f18c43b84a8d95061f5c31087dc9507188c5414a8b8fa218c44064a898bb617d42528487114621a43a98119105e276a543c7cd150b18c43fe445d88ba17ca165c5db01e20c44165884b114524f649e87ac950718c44104a818f6a0b743d34a7f8b8e0aba53ec0a713a9292652487cf0fae10e431787d0949318cc318880d08722012165c28f06220b2a4bfc7710c621dda49ec7a105ba1dc2499c54f11d7014c1114109831e0422460c0d508b2104a45dc05b026d2216099801d026d20a63c682e10ee1146e3c682db0f590e26150834084cf11042938a4881470874044821e80eb07d429d85f3105201d413382d305a2174401980a30a31099e29d85f3071207d413385110a3200dc051451183ea14ec2888885025a1684110438983ea14ec28d851512660dd42e8846110bd01d6414853b0be607d400580750a36028e1c4821e80eb07d403a80a30c62189c3c087a10c370c1c3ed40a385460b4c133861b05ae028c44288bb0b3520a60fa882911230a8c47548298a7607d4414821e910b174426782d30c36166a210c1f50a76146c28a84210ba20b5a414c53b0be607d449e8031025a108416b82d10ba20a8428a8341008e087449b85a10fad04b601881f50a7624f428d85190b92174426882d705a626a40ca8267008e01da03ac53b0be607d449e829705ae0b4c0198195110a04b4210851b0a32186c13385c909a201d403b89a904e6011c414412d83ea0a5c16b80330a7617cc42f812d112122160fa829705ae026c4d6438987120dd2283c5e50a7617ca168c88505a1097e1b585db086e129428385b30b7225fa0c3c1871181072612f8263039129a653482c69393240c30640ab83ae0a3405582ac8903120425184b685b3130c4e44271850209c449b807701f20b6253dc0fd0bde112c42c48bd8bda22f253cc139031204d253bc1d10c81274e29589d294e306cc5384a758b2a133c4aa4a738506087213cc27911a129c60d5807680d705b40b483bb00d5099626488c904ca2552537c07d00f612e23e0ca030f81272e4e5841894db0acc00e805894d711242f9499587d6112420644a7833e129c4ca81228c8707940f0864294d3081c0904a67832e041a2ddc8330e2e0b1c28580e906d210a220ec5e101e210ec1b585bb083a16f42dc82c713ee142a2ddc5e10df21bd4354867d058e16ec2854a1585be2852532c43f090e12da434c61910d212da531c3eb0892179c4fd8859145a065c2068a6188da0f3252fc569039e20b252ec0ad017618fa52dc9ed058d29662f38a3894af15142f94a558362294e06a813294a320bc1fe4a4f861a066c19a4a4d8bca14b42f94a37946e12d2525c5b30c1929261a58668880b10144f785d4948f153c522c4570be5246e48d838294870f8c05e8904947f001451f8a410db2217a520c01d043d28fe00f821e947b17441694a3b834620da28dc53b0a351ba637483869473113c4ff437d8e0a0df41fe47458c1a1d1425a4a378c9a1062196c2d704c60cb2501ca030f7528d62a485f2946714e42f285f29463010414485e103d2230c34f81d5039a22b2517c279043921964328684945b10a421181970136041a50bc6a90e111a9e35386a30d061d5450b4a2b884a10a448c85d303322532514c4210a31289e1f18418944b0fac2054a2381a60ac2510c0d9081e007c09a4a1f8bf6185250ec3590da1286e078843911ee16f420d4a198b7213c250bc41b0b6a228a50ac5bd0b5e26e24c0c47d090a260238dc52109821bc437a870d0cd619f42778383040e142a283c5070e3e1c6c3418755083216d44f4469f858e1a7c0904a13891228461f183ff0832283e41786f08cd302f43344a0d8836) (ReplayFast.packedGroup 6 0x4c26986fb0392064403b4a438b02004a0b0c40b02c2103a51fc8110a4e1fb2495c35901be103a1c2c45308c20cb201fc03f07091d9e188876687370e6c495486187362182452c1450c0a1cd44524a31817a0ffa46fc0bb11bd257e056895e934b26943da4a2f863a0bba511c3630db1286e2438402942b01941234a0b8c32096430a4a09834a00f409149f38ba215924e4c82f106a27224dfc82f11f51bee30186fa937315d427c49a58c621eda4a0c605116f0514179472b8abe1caa421c1b300be05ca17cc29b05610b8e1f98940838f0a7c2f783eb10b227ec0828033116e1814421846d05f2071c171497b8a9229124b8c8b3118d24ce206893311a5258e1f58841145a065c4698005020d24f60a281708b2b08cc2bb85950ac91cee0a2873a9253013c09848e58b8e288a1bac5e506e9162600688e4884314ec2104099815a026203ac5ed00e916162c2839b0b11249e16f8a3092170b7c53448ff85be26e2087c431021d219616e88648c8700b432148f186762852473c5e314350f161e2896285c7173c17142cb8bfa0b2a472c00f1415225e3f889be820b17bc082473f854a1cfa441c877110511e623c889681570b8405542798afe09e2132c52f04c9224621f8a4290ff0b6c47f40998526026220ec2df0839148629088e6822b043408a486d8bde239242fc4c911e1213e2bd892880e701bc03947e78bde22423afca991515118e23187968e3f14d453a43798fee1f9a01bc03706f10dde01b837686e300dc1b846fd838a0802374c0e9033604ca365c70b09dd1aae22d80050bce17a42e280d90092288453c810a8d17021c02d460784660bda2d2c357081d06ee02a8139072606ec09a45a181e210e4504441d83d2149420e45718ffe0fac403456185461af2140c28111d513de06f86bc89eb0c6c14f82d289ab17bc05044798a8e249a231c2e10f5110b64f78842880f18ac40c44058c5620221d6c87710bd0dd62648513130a15644c543498992118c1ba8513130a15842ac84f706c61012196c03706e9087e1a3856713a9028e49b894d00ed01660518059043d0c9614f81f1064a0b4a171c40b081a009404d8344846b1ba41fe414981420b52096c5d30845011e1408046823b0e64236899513e6102a08cc7a905ba1eda08ac7d701ff18c431380ff127a1f6c089c87b02262a6c14e82ae822726943c08303055e0a6450141098bce29aa07fca8f0c5e189c318854b0f4a04242f4811910fe1f443e787dd0fb61f1c1ba84430bb6044c25287cd0be6047407f840902920f7c06f801d0446169427f87d30f02123408a812d05c61f520a4c1130f9a17d425282a3019a026c16a830d11461d643828a3b0f01045e290897081ff17a408c863110fe047408483750a96045c07f87d4823b003c3af411783ea29b428b40ff951e18c408b83df0f4a1f7431387db02121f1c31787d1088604643e781130f9a12942ed887f0f9617a42a58501023a1f4c290825f0b1613541f782a308220d9c1da83ad073216a4216827301fe051c436411d951e047431887a50fba189c3ed81090f8e18bc3e8844302321f3c08987cd022e0f7c1f7887f0f9617a42a5823508220d740a4834909f105261f782a30b92132c008840710da0b540a4814b0659101e05080ff095e11e21a4c1130f9a0d741f782a30bd215d427a80110baa18141a442358546152c2f486270fb618bc3e881130f9a17cc23d840709f613fc21585c90996159c2d2857b15420874008830d050a11cc17c8348822f2a3c08e86310f4a1f7431387db02121f1c31787d1088604643e781130f9a1f2c2a58117046a242a08bc631151e152c08c810910fe0dd43d287dd0c4e1f6c3e3862f0fa2110c3e781130f9a001409687d5094a176c2f487d3022e135623d811505c504b62f481f5025a087a171c5f5094a176c1b585210982107c37886f5106a19f4306850b0ade077c517879a822b17d42f480e9022a21a418682d5053e27f208bc7cf10fe28fc0ef81f50faa0dac29084c10a161c7c34086830832107c1f081170d15047608c862f0a96042444d811d08c61b2c17189ac885b10b426a8607109e26a226ac39b073e0d9c1f78410885b173c26a841107360d9a171c0cf153504662f4854b14d62a1c31386310fb618c43d287dd0a9617a43188119061a1bf44c387cb10fe10b416a82e314fd10b614f8349938e280a171c30d05a625340f88273008e01da08cc631021204643e3411b893e21a208cc62f15162a3c22085f50c62152c24381190ea620bc41a860d0ace261c3d080bd080623741a384ff0fa504662fa85e90a9604242d0858b0842046400583f302060dc4216849f0c32176455441198a9616842c58421078e2a3c2fa85e914d618c40848aa70bb216442c6861902320a840f6811b001a1f2c139821c8233128c2fa862f0c4e152c17183df08821f0c3b087a1060a21cc3cd897b0232088c00f842a85c70ae410282a90f860b8c54d86ab155e1b344d68873069215c453e411d852e04722d0c5f50c62152c30b85d90b421084554411d83da028c08e45a18bb2168455187d4955f26b400e82229547152c544c1f5043929b62d0821c884317a421085f2941f050c0b846cb81c626b208eca6d043d046e16b819505a504663ed87c70fa61f443ea87cd0696121c290811909761c04381882f0d96))) (q (q (ReplayFast.packedGroup 6 0x1e2e074878983be0c3416847838bbe202a3bfc09315191d062ef88048e7b0fac4b184288e53299c21141c98f96072238fc7cb12651c763e5887c865f1f2c197415b8f96056a046c7cb0119061e3e5818684e31f2c138418f8f96063a051c7cb01451c563e58a2a8e271f2c53846d78f9622f2139c7cb04e51b163e588d880131f2c00440118f960042349c7cb0e791a063e588f48ca31f2c38e40138f96004a317c7cb0e8117fe3e5893684df1f2c13745b18f96220a2d5c7cb1231062e3e5818a864f1f2c19345718f96221a03bc7cb00ed14463e089c70fb511363ed83050f3511164fe87da86c3037c1af841286730d8427f426b8c361e020fec7cb08e2004400483a3135102d61a38412812702d43ec80930f2e17743db85d9102e07d440e853714e502d62ee81c70126176405a879304d607f440c426b8f9617642eb830705fe1f543c187c1053e21dc0c741fd8bb202d431587d4816b07f40fa8959016a175c19c826b07631f041a4c2ff15550ce62ed88090f9e0bfc4a887c0864b176c54b41fd8f96256404985db0bae1e443cc830705fe0c143c6877f0f161e2414f8951063621dc0fe8a7111b109ae0fa87e7084214ec14f83250a2216aa0e3c9a50f5902d62ec8aa90126141c3ca86310f19024e2ed8093038e201c1358445088e203c05a87ee84d709ac0e3881d0bb6024c40385d9102e1f642eb83390fde02d431a880e816b09ac2ff8349038e204c15488b10bba1edc3ec876d0fea024c22185b1016a0bfc18287870f821e7c24984990636252c1bc43398e3e14d41b98841075e11b41bc426b8692071c40985d70126176440b85db100e17743db83f70ae2207431787ef0a4e01042ff82a911621db43fa82e1021a16b41d8842f088a203c2d880a708220d1c27787150e261134346868107ae0c1410b82130706092c19c826b0d261b122d8c52700820b842d685b1055a1a6c34c86750ca21c444b08121024a085c109899902ee1ca2317c4470e3e27841b9888f108200cc206840b004a0d4c4f786bd06f2134423a85d48bff071c0da45af8fb211963168822889b0dec2d887150e261a7434082ad070e029c1a38464876316b42d8840b089a10320e3c0930bb22aac2d78aa90bba0ec42ed8a970c1e18cc08481c7085916be2ed85d90faa1f3c3eb85330211165626786030b29113605383471061071e22489510636143c0e3440586660b521a4c349080a10b617f87c086930d24411834912cd10162ec8349102e13242ed809307ee15c42ee87b70bae0a7c2ea85ff0c061814411840506f1101e1838786880b132436b83050f3d0d2604985db0bb20d243ea84070f9d0d2604983f70bb61764307810d0bae101422686330c620d2440183eb089204244c4837110b227ec082803308ea11b418387fb08161e0c06f84f308590d26264852d149a04245348a45069200d428c444d8bb217742ed80930f661ebc203c52d02111016203852d02121012049c0930bb211343ea87cd0fae189c3ed85af0fa60c143cd857d131516be05e82e10b5e16c40eb82ad0d3618bc32989d70fa1113604985d91552175c2ee85db012618ac1708205055216bc2d883b11452207c40287fd017a113452688110e4e099c15687ed0d362ac432989d7101911362ed8805103e0b842eb844d089e20343f6848705fe010455787c101d22272514c631012516ae51482d6892f20f415643b18c621ed217ac9651045024e3ff8093036b259c41140938fb20bfc18383050f821e1c3cf809304fa2072049c5dd0f6e0ec418d894b0e620de403380bd0b5e16ac049880f13ae1b9c3a482f481271f2c18d894b0e620de403381c9036a125c0b9816f013a1af4001801d01250ec63e5831b12961cc41bc8067039211ec243880f036a05cc0b7809d02821af4001801d11ea024e11f824705da0ec404983269567203c31a881c956314e422685f2955f16bc05e844111d228c23fdc803132a1fea1d3c4b7074e12e2553c29f05ad2a8e29d85e510b51a9e25286a6954306c43a34a9b88a6179c52b415986d610620aac15902aa12da26ac2d309aa0b42547c1b10669055e0aa81569517034c4d64a7f81b6116c4844a7d853220ea3fbc0d7056d1fce06982b68f971fdc3f986310f95236e074841e911717bc46d451d9116147253ac1e905811d9e147876694db03844d64a4f894a228c52784b694d70b6c4a345418a8229ca534c109148a0cb2521c53912a922960c0811e859310743f642c1859216c416041c994860724118800d000e22940ad8603002615fc1224a438fae0034118871d039208fa47dc0bd090e10fc306874d0e921a7437388fa8f47176c3d149518bd213d22cdc6030c02166a4a4c9250c311d762f488ca8e7f02f43bc41c9801a001c452806703921cfa393c79512921e9a0adc2a504620bc417b819103920034393408d8462003400388a5011a1cfc17780670282056c393c26f047d056e0068007114a023439f895104620bbc2e5814102b61f5a36bc5810dad056e47a872702b60cd237dc821103e134e2fa88a2811b00343ae81c9011a134c0c8826f04621c743eb44d38462003400388a502de1bec24c8012865f15e45214329851223da0e4c231001a001c45282a500ce018c00988870652134c37d860303220c9c0e4832e8ebb08c40068007114a0a94491875d00ce) (ReplayFast.packedGroup 6 0x127c25182e302ae14cc13787d303ae1b94415870d106a21fc30680b1018215b416c866307c2250c211852706e61f1a372c6a10ea61a142e1861701d2077c2c5894e84df14cc28d87db0bea1eb42f384870f061f1c21e826f0d4220d43068567131509be26486850b8603a40ef84270a2a0f842c5859f0c2e2254372875282af127c3ed83070f021d8c3ea81570fa611340c481c904de0f7a38ac307090e1d843e4891f0eb61d6435487050d0a251c2e180e90faa077c0f288510f8e10f438a41918d4e1a120a6c191029909be032802704de0dc407d8424910f12d41fe83c307a224d2352c43d110d055e0eb828903d2251c29184c10d421a94415870d0cfa21fc0ab89430cc521de196871e90070a9c0a1860700211f9e06989148f6707a44ab4715830619b2125c24b049e27c4161463b83b21c5228ec0e90bd60b0416281df0b6e22cc30b849f0b161472013c04b004d143603e84ba825b171c09643a7818a143205fc7b30fa20e9c21780450f5a1f343c087d908a611841c287cf0f8e129405f87a10fce1294244837d131a18ea3f3c3110c7721c43dd40bf8f8e1f343c687ad116202fc31d86ed06d61a743ea887f0e3e1f4a1d3c3a70f67116c3ec436780460d9a1d3c7d10f1a1f641c2846108a605442178045021a1f243e187610f5a1f343e787c707c6129441f87db0bea121c3e2837d11b20e9c38087d5105e1c7c1fe834b0fa51c7e296871e8cdb12dc3d984b4830f07243b1850d07be0194122824702e605c411781868a1b0a9c07b861081870d2c417880311ba0ff40e781d907ce000433680c2874f0c5418b84a503d20dac29283c30dea1bbc335867d0dfe00fc28681a7135e16341d347c5894a121c1be84d28e3f13244f280070f8907fe12481fe8e2b0d4427746fd90661d3c4b8461187e61b42022c0450fb9049e11786fc804f0d6c0134045824e01143ec889b0a961f5a222c54b112508862a582730441023e04785b0808b01143e841af8fce17ca022c9870fb2049c3d0883f0e2a18e422680450889056e37788db0c2101163d0876304d617a44bd885b0a7a035443b871f0bd20c9c0ad81af008a04e238ac83f0f421e343ec85e9024e1f3438a8a4d0fa623d44bc87c691eb075c3ed84870bea1d8c3b087c90bd20434293843d100627f4135844d0c361c043a9829f0392236424f84a50f9e03f4043842701a203141a14715907e1f6c3e684870bea1e843b087c90fb217a4093810d0e2a1f3c252843113fa09ac226861b039223d407488b50dde211437f875511b120fe4ac87d88e3f172c301871e808b0a7c193804513511c562f485f30e2a20fc1b847158bd203f438a486d8982148c4cc40878bde03f409a8133010e16c23c4c5d3071221b231dc0bf142518463a786ef0e2e10642da85b90c321e242854509868618ea0abc5b30c221422093c7dd024e10bc08687c90ec21f443ea87d908a6118422d87cf0f8e1f3425283e306d6106437886ef108a20bc37f8755155617d424384b702ae236238dc34b0e3509be2be826f048d23d614f8aa7131e0b52470c29f05e20b4c12e86fc91b3282c25b84b502f61ece03f81a6805700ac017841e806300c43d948bd8016050c4a280769163122405f893e874f12dc1d3847d0d990f0e2528a2686df0f0c1b748a9839e1902443c34b0e1a20bc0eb84ef100625bc26184c51301200e1a5870d105e19fc46e41279006049c3ec4883818e035c35e4127885e114c230845b15161f5c31387dd0f9e1f443e687c70f021f6c25284890bea0df430c830d135a049c256480390061f643ee87d10f42116c1c284610bda10bc3e787cd0f8e12941f189530fb6121c0c4829f0fae14cc1be84d314920c342c582d50a2603a426488b50fa61bc41a58a5086fb0f8c3a98759105e1a0c1be43758a5a0dd243ec3ed0e7521de14f80f51151200e22987d88fcf14cc31c47ab89a21f9a2d5c5ab084a064c0c68168875b003c1d647a381261e8c3d546d18286029227bc02509f50c961b186d084e307d41384093864a13dc3cc80928baf0d8c27e40938bae13dc04983250ef220942ee87b70bb6201c40187c110ee0bfc4114877864a259427b4841836e06b403b48319042176c402440585aa10142ff8051026d0c9627b80930c5618c42eb832515061ddc40f85dd0f6a200c40dc2ff1405206609c840f003e234a401c0fd11390c961928a828ff71e7c2bf857706f1009e06880268ff316042bc837889ef13dc3ec47eb835e04c43f4c0d1018a1af23f3c1fb0a3113de51c84f68f971f2c218843d0fd51f2e3fc84370fd11ee6068804502711ece028807689ef13dc3d7c7dd0bba1eb23c1c98b0992167c521477d8f7217742ed87ae8a2314ec2a7837089ef1f6454c84f68a1f03f4287810889ef024c2eb89590c721df427b851108a603f438a8a3506e11df64ac86390a66024c2eb87dd0bb61dc44708a968eeb1f3c2ed87dc8a1f0fac53d8a210a1e0e243ae45118f0617642ed880289ef1df42ec8774831f033427b41898552144201ac18f006a13d2042c16d02e2062404281bc87130a8c1c4479387b212d21aec36306ba0e8c0088013067d1dfe3cc882481271dfc40e80930efe2094312879286c312641b047998c4a20721d6c1fb0759158615085608f271dfc3ec4033806600d416847918302048a3c1c7831035)) (q (ReplayFast.packedGroup 6 0x9e42e485d1099622dc4ad403b8a96159c2fa87610f86185c30c88a30b16155424f87cf0b520f4425d81a500761f4c2b683c50b22095c3ea85c308421eb201dc54b03921d8c27c82790482091c41c85cf0ba2132c4ad822f00ca01dc39d839d0202059c308401b808a1dc405e87d1087e0b8c3ed848703221d4c38086890ce217d447d85670fb20bfc3b087c30f92258400d828b00fa1f4c13385690ada093c12682551416083c10884a30076138c36a84030e5a125a127c64b078a1b843c9407d8fae1dc405e843f05c606443a986890a7a01f4127428b895205e4532407d849a095412c820f13d2010403e424f8ee202f421f81910ce2258434487610f861f2433288fd0d3612cc32987cf080626241a387c7112a249c3ea401b817a10fc24381910ce225843a987d90bea23ec18287610f861f2430b86191146162c2aa849f094612a43e785e70036099c2b687c7078a113c2c888a70fa9006e2aa80bd03221a241ca83a90756100c376869d055a0a2c146801b0e5a18fc3278723049e27342c882570a520104107401b8076006a03ec7cf13121f1a021c43f080612ec092807d13560dfc1ec80430cb61b82171c8290fae03fc3ec412394de048a15dc32704fe20e2159c03b024908861f3873283d71bb434e88fc837b0d3c20141bb8a762a220c8c82b137d01ce03981bc82cb17ec251861881870cec19b87df11aa1dca022c0450fb902c62a184ff09f20d6c4db4045808a1f42046c5d10565011604680b1008a036c41f87d910ba030a022c0b1011a20fc3ec845b154607ac1bb804500aa153c04883930b4e088a022c165011a02c43d0883f008a1eb43ec81eb0f9e129455187d508b61f6c3e387d7086e0dac2a5885b115e171c2e281bb09a60c3418882bb0f76107c37786ff0c2606443b282f2837712943ac86830e0a107c074861303231034548813282cb023405887a1107e01143ec81eb15460ddc22d87630c26064402a854f148e02440dd813914f20e4c2e2822104e6168c206844d04060594121419181621e8402287ad107e184c04687d903d61f3c22d87db0bea1f1c3eb84370a96216c2e385c50d561034207847b0766064418683110f760d741714191894a21a437481908187030c42d435d8b8a116c06a88d3081a103c249835d0aea12f20f5c0c30211024622d80550a9e241c1c98353012106fe4fa8a24816302c43e640c38a9618e2058c0c301621e82061c08d0fb2030c046883f0fb201143d682890fb6121c2fa810d03d6186c226839b0f9e0f8c25287610f921f1c196837d13d223642c581be83d720fc30d81ea87370154222863883d71e04046883f0fb211340f58189074e07241ef41eb809211143eb41af835e1d220dfc6ff0dde1ccc1e184bf0a0a1f5429d85e50a2506be38786e714320ff2061c431087a1f3c52c87c681230f240488222818306fc0f540bf81820d4405f883d080502fe06089f8816321ec43a87f707bd02363e880bf0fb220fc1cd883f0fb602c43ec878d008a1eb405f87d503d202343d080db0186103420783b3035e1f3c252849d09a6105c3e3885d1225127618683110f761f9c14c82e388e212720d7c0db05c606ba28dc7631211105e3ac87570d0619f429940c381b622fa046c78d008a1eb43ea81e9107e1f6c05887d9017e146c144854901861f3c28e830d06221eec309840f068e105c3e98325081a1134135808d0d260f7a061c549008a1eb43ea8613081e16ac1a387d303ae148c26084ef0e161c3c3a480c304d5184e06a826a8b57179c4ca840f06ae0dc44fd8429032e29822a4c7db008a1eb43ea83eb0f9e147418887bb061a1f6c3b1844d04de23e228ec4d31096251a20bc1d70a461304277870b10661c5c28e82c7082e25ca299c4370a4a0dac4e5451d8a46130438b87330c261eca1b0c8330e9e2524342412d940e1862061c3eb0fb617d406183110f760fac3ed80d5081a11ec24c8493089a1834367851d0ace0d82061c2890ec620cc3a7812d128e030c3ea451d874e02341ef41af87d6179c4ca840f035e244c1d98371093a11b44fd439b8bca06ba1b0c06504890b8e06a82b684df02342e985cb07da0fbc1a182f106c208cc004414d85e2053417b41fd90661bf44928a74830f150c45541578b261b4c39783d50c9504b6419874f058a281c48f40c3911e0dcc28e40b1808a1eb405883110f76030c43887a081871f5c3e6883f0fb6121c2fa80450f5a02c418a83170ec21f243ec810d05120c1c06187cf094a10c41f1866d0dfe1bbc3a787330786292425f85050faa179429986dc818701143d687cd107e1f6c2fa851b060e1e0405883110f761e3422681c90fae0c343ec80bf0bce0e9c1ef80d100ca04b43e980c30faa179c0d740c3851207a429180c30d421c64163897301d20da42d540c38a4613040eb828910561c340618662825b0e9c0e483df01a2179c29e857d0672061c27c839b0b9217440fe40c3928621fa058c7cd0fb202fc41f87db090e1f5c05887cf094a10c41f184d30f8a1d4c3ac87c7105e1a0c3828549110d02c63eb87cd107e1f6c3c687610f861f6405f8045021a179c05887a1122606bc2f987c706e2147c29e87d30186127c09682ae818710f4243891f0ea61d6441780c30e0a055446e40b18bce1f6c24385f50f1a1eb43b087c30f920434144851b0e2a) (ReplayFast.packedGroup 6 0x1884039801b02261e82039ca990fae18842598771011e04543d787ad151a1d7c55580730f4221c43dd829b051e0c443e785e714c6120c1b4878d010a062407083030f0106261b483eb0892146c46987d306e609843ea408587d61124188876301c6146c20787d3068e0d643e3812d0886010429383a280e7113454c87d70c4212cc313818904d60724042850b07be0194242823700120d7c24c857f077e1b64208817307b6172c03942378ebe2a3454c87d70c4212cc3b8844d011e1eb43d781150c4e062413581c9010a0f7c11b87c70b2a15dc3ea837102e2298c27b878c846f1d8c22b892b07d609bc3e7830d03b9023e2268a990fae2a340478aaa82e308dc4398a14811f17a431084b30c4e27f414f89870f42006c135850b039202141ef8065090a09fc1af84990afe26540b98171077e0284047427f8ec6256c36786030aee090c13f8326889b2aac3cd84a7089a0c2429e878083830d1c4ea41a9890e17742fa84a507c6077407886f303520c5c18a81a50df21bc433086a9105e275c05d81c08a7b0a6429e4115822a277c3c6453d886622e443d83de889b1f5c313844d0f4112ce02284b2894f1f5c31384a685371eb44ec89e7022a1e32063c6ff1475021e358830a808b031c54c87a5008a1dd43d78453052e021a063c0c701ae0f7c14d8a990a7a1f6c4ae860f008a17643ba87af0faa07ec3ae453d90e21eec18187f30f0114ee2fb85690c1914ce252841e820315bc080451d8ae21caa287c2330ca2090a286c713045e28ba285c1c9010a037c1ef45058a86238a27bc41d0f9d13ce22b8a32897f112451244bd8c060532259c04501261e82042c0cd0109129e3ed879b06021eea0dcc1b91082011224ec1790f2102161538084890b124c49e4483889227fc0848a570a221cf208bc2bf022d11e624989b083b7076c53b43cf848e018c03b436781e20d9a1d1c6c7070506f624281bc84c3231c4fb89748027158c13083ce80230e8c008801288d305e445241c194ba27b40e08662888b1fe43cf443381ba0ad20e0c5ad03820b1a12bc2570c2d0fd630183f48843108416c84ef14be13aa1dbc6030c0d09261db824887a30d541e844218906270220bc439109907760788439094a077202bc4570a86015a0fec523098207f4365405786ae0e441c6808b00ae00744f541dd8d4e23dc0ee88e6878f17a42c483c687eb157c17b403b90f600ea1e8c57b09fd033e07180cf0d79049e14f812705a90f1e2a2889b135a102407180cf068a13ea00dc0930035049e0508126878b037c0b9412d8e9e20cc2fe812d0b310f0e07180cf0029041622483eb13f604141cc846d037d0f0626589b8875b102c27985d481b3036400a43ab88a6117c3d18044810b021413cc499092609e2017c02f005a142a1d3c56d09d5004e004801313510b1627b878e855705dc0bd85b7058905fe3f482aa82fb1d3c419817f02fa22cc162436f88720dba1b2c43106c90d762f6835c849f0f04127439b81261b0a1b0c09306c10e4e29386a482af0f1c0ab437d886e0df21bfc5df0a650dbe07784a6806700cc362433d8bbe105a16cc33d05b10d9e049886486cb176c1e142718bda09c21aec2a107590cee229850e84a3177c1284339805e0dba19bc45914390bae0db892885c7024c2e142bb8bda1eaa159c03714d10ac61db836684d308bc13442ab82e6019435e428d891e15b430642778bde232a02cc54500b209dc046847885171e14142c87b00760ada093c29f05a623841778603024e0a1213cc8030c060042025c04b127109ce2a6827311d601da13bca4100b10976027813884b3220c158425187c610cc0ac424d84ba2312042c143010a283c05280670b960fd4401424980460d92107c8cd0f0d040e3cf81030f0d077642388b2835f02ec159410383922332080c34b012b06bc306407d925a264c090403b8196037400a401b808a1dc43e487c30ec21f443b187cd017a0b8c41f87db04d611340c4830500360aac01d830d0fae1f6403e87d303ae07440ed878d10e609e404a85670482091c36780650c0a051439a82f2812b121c2fa843f13aa18344e484e1069e1d0c3a486710e021ccc373804305160f941f381a50c7e192433086db04b209442ab407d839214f42be84f90b92174426582f3133605141ef833912b500ee21f87db090e0aac1358189089a072418280bd0ec21f0c3e482a90fae1f6401d878d10e609e403e87d303a2076c08085670ad2090412386cf00ca11a41ef809503b9040624385f5087e1d843e187c913c6275430689c90f9e13841a7834b0e861d2433887010ea6179c3e387330dce010c30b8619089e0f841f283e7034a067c24f84230c9218fc1b986db0cc2163c3ea407d84f2152c0e487630afa10ac27c8241048e20e403e85cf0ba208bc367806500ee06540cc82eb0e760cfc0b380a480770624226826b0ec6075c3e9853d0afa217c21584f90faa0d1c2e4840305761b8c3d68833128d006e02287d105c61dc421f87db090e09ac0c4844d03920c1417f85f5017a1d8c3b087c30f9223ec0c887d90ace1a84380875300361e343eb88730a9600ec186828b00fa1f4c2b4856d03d60404124831504b21eb44f4829f0bd21f3c16a894d020601dc13b83de83d702f421f848703221c040d2850d0d2d0406431866503d6267a03ec54b09f2)))) (q (q (q (ReplayFast.packedGroup 6 0x20ec0a64007854a0a9c00a40058fae08dc02f83a10aba120c00382f705de171c2e98299063e0c343da800507ee1f5c40e81fd021a2a04083875f1042177425883cd03ba245c40240078fae08dc003805e80471824555881c800f0ef440f80070f4e055c1b180230b0a08fc2f5827e82af159c2ae84830f6a207c00387a708e220842fa8553000a0f0c23c847b092a203430687430e961bbc3a78705090a174c0b0881d1042177440f85f5085e05ec3b487e10892115c22d88050fda1ddc07886fb094a14cc4f48315083612d41b583e902ad121640f855b0aba1cac18684d3100a0fac40e85e70ba911e636c88430a390f0e1d084bd0ba61b64207886108aa207202fc2370fae0ef402f80070f4e0f0c40f847181be09fa1e1c2ef09220f0c2e986d90e4a11cc4d843c385e2172c238405f800e1e9c2b884790f0a037c02f8843090a0ee44d84007800e0a641e182b488f30c1c40f41fd903a07f43bb42378fae08dc1dec62b1039095e12b82e2846f157c3eb8237077a0ee423c43bd81be157c248881f10861b642b8894113620ef40b985fb045e1e7421983050f4d12461b183b50b0508de3c2881f10e208da001c003092104ae001812a878b000c1e24611800629fa137c00304dd06e600181b88a1f000c287451d80061472286c0030a190f3e00183ce878f000c1e3412d800604b2139c00304e502c600180b08a13000c2844271800609c2303c003108117fe001871c8147000c05145fb80061c4a2fcc00313dd152600185488297000c0a545f780061cd22f6c0030d010cfe001833e868b000c1a2439d80060e721cfc003073d0d0e00183428bd7000c328439780060e5a2f2c0030e6d170e001862e8b5b000c2ff45ab800622620c5c003031515c600185708b4f000c4374077800601da238c7251362160c23888528b471c944d8459d8c1e2a3440e4597899214b427d459580060ee403281410d02091a0bdc4a902f612da2c9c457081d163e31885f10aa9140639484288653230c0c8868880271404009407b80f60ca2093c501024d06ee0dd83288b1321dc194437586ea0ca22bdc71f065109c6138832886bb0d7419442bb85760ca219dc33b0651141e28383288aeb1654194407580ea0ca22b1c9d30651155e4aa83288aab2614194426584ca0ca22a8ca4d0651153e36e83288a97279419445498dae0ca229ec9bb065114e64c583288a6f23241944535911e0ca20fcc1f9065107ce0f9832883df07bc19441fb83f60ca21b9c373065114c62cb832889a3134419441f583ea0ca2297c5010aa114b629683288a5717ac194451b8bca0ca228cc5370651145e29c83288a2b14bc19445138a6a0ca2101c5010405080628082008a17145c19444f78a2a0ca2279c519065113be2898328899f133c19444c989920ca21bbc50106ed12ce280859c86e314041b844a78a560ca2005c64100150f7e25283a282470694091400d834a12ea005c6b30615000e006800300160f7c3b786310ed50b263bb8795100a0b243da44918ba21cd401284fc89070c6c14f82f088a31294377874f083623b4269412b908204ac440444d83b61b5220cc451126109e613c816c880b0c6c54743db8092088a1e2c7130a1a08bc0ae824286530ca43ea43bf8bf211fc30643a38bfa219a1b4c5930e5e128c25481570da6122c25d81a50c950676076819d023d0ca61948814858b0adc15785d105890d4e24488d6865318c440b40858dce021214dc065078909be286816e84ab10dc1eb84b4842f0cbc4da4081834a00f425d8081042d030624c8353118101ee2648530803303c405e828901261b8c37688330dde1a7432b8329058e24b41568121023e11a412a890b003201ec32c806d06d61a1c06040f787e603dc21441fd84de18c40fe4207910a22ea0fec7fd053613cc14d86231042116c3b58815040e0fac2f3898915560cdc1b487b5067a20441f587950f4e1c9c16d81fd060e0d1c3c280d5081d0da607e87890809081e19e820701aa1e143d38359860e2aaa103c33d0f4e201431188210f2a0a6c3af84a5102a176422d835914d61ed42f48a451556147c2a1891f10221c9c3a9870d040e0d1c37b82ff0f7e0c6c4704359900a1d7c31188210d461d542698aaa867b036c15b429b8c56207c22d829b149a0cf41f583690f0a09ac1b48785056e08da19ec81f0ebe1fb4311882108b62a5c41884a509a610dc3ac86830e0a0cf4074841b07c20d643c2836981aa06c440c4359903e0c0c3df83070f4e036c48a433d94aa1e1441b830703361e9c06d813285371d7c54c87ed0c46208422d8795102a176414d8a97094a134c21b836b067a1d640ef81e90d061ed4299895101d21efc52a832786061e1214dc45b0ed604241f585510b5629fc06a87a704ff0c1c3c2426f950e116c3118aa3155218c45558a990ebe09bc54b8a9b02120fac2f38a590a22216421180fb023b04741e6426f88b62a342ec8aa3082a134c1bb87590d0602443f6843706d609bc299881101d2295c52a85c70f0a23cc11b426f89ae12942ec837b086e0dac20c853307c203a45108a5511a61e14135c0db046f0c1c3d3420789de130440a40c1840e03020c4c5fd1389006e314861f00350456258863882271244306874b016e194c201408f80e61f62042c703082d006e00d87dc80e71f5c5558a99151a) (ReplayFast.packedGroup 6 0xd0e1f783428923077c28f858b0a0614ac24840078ba60cdc00340d9819203620d3c07f034e12da258c2830669055624386e30dfe241403f84b702aa069a22cc64d082d01fe03f84b680ab015422c813880ff01fc25a44af8ba213da256c3150c2d02e60ea80b911f9051e1538117028e01da250c64105b2073c14881e10cbd127e29d84ed0c1a16cc275863b069e119a24dc27b00c2091a24ac43f090e02f447d85b7092e240a248c4c909ed121604989108907174c14e8500883317bc2d6893b014506e620c80fd037216c2240ca8d104911e623c87fc88ff15c417844798ffe18c43e64477890211a2168c2d1054208020a6c06f029911c623b827e84a3006c3d0423f84a208fa1b4c25106d106a612881a88033094400c446984a218f2210c2510841119e128882c85b3094416c445f84a219920d3c251034d1176128897c88ab0944321444d84a223c20f3c25103cd107612888fe883709444d7441584a2218a014c25100510fd6128864687bf094436643cd84a21b6a1e4c2510cc101b6128806c878f094432a43c384a21f8a1dec2510da90e8e128864e87430944424439584a222b21c9c73f0ffd006e315801a870318ac4b24375814e0ada0b0c51b02c106fe1f581be825b177409641ef8a2e07ba0d4c2190351006616e80188557188c2c7417982f20aaa1b3c251072507762f181dc82fb17740be41598bbe05621a4c5db0a6506262ee8188863317741d14313892621f20dcc07103710b9e316808e85a712c431b42cb8962119a14ac4b109350a2e25883c884ff12c41e64279896212ba0abc63502ad09be22f815684d70ee4500425d8a560dcc27942558c66055a128c7c90fea18c43f8424d88d22a4a11fc44d072908de1ab84590b4d08962f5823e83df179c1b9854b001e14020f1c375070a1542094c60703e204a444041cb828609e20dbc20105a506060f7851914e505de0db825c82c3145c2f9415b899a0d120abc75f101d053607c8206829715441c2857a8247111c29a411d809e04da08bc57105e504160ef89a3058503d619885ff01f20b4205ac0f900ed024604887a50212144422485e714ae2a6408240918892179c1f581090122295c288873d13f603ec3d28a99023901661fb80b508b611543bb80e90122201407887b50bd222743df8aab151a016453680c786921e9a02cc80d01d20244402878500b201d205ac7fd01d202444028507016a2a342f487b501e21ddc52a87850c662aac02c875e816b03a404885070e8220142f98a470a3e1fb45558a8d15321d7c1b58437094a01643c280b501ea056c06340918bce1124084851110b1016620a837700b2115c048889f018f1ddc07887b480b3129420a85d90bea03a43f6836b086e031c38b874f0c320c3418387a700b212b440881170f69031e37f8a3b106e1ddc0cd845b04d604ca05ac6ff0fda0dac546875f094a10542ec8aab016a0564128853307c21ff407480c681eb116c52a40c782a2031c3ca81230f3a0a2c3d382ff013a1efc0028171000e005406686d0816b054437f86e30fda0dac20a8a8d0ebe12942ec8aab0bea1f5c42287550c32185407a830d0b1a031c3ca81230f3a0a2c4398aa10f4e293c3bb8891016a1ff2091c30506021e9c43887be816b12942fa88450eaa282c37f86c708f611fc2458123112e1ddc53783d708b6035405a8380824717d425288450eaa186437786ff0df2195c3f887e108fe122c36688970d72048c422875507be1ed4536845c82471efc18c82b901e229f4540812281eb0c3418b83130f6a1efc2f4803501e9031e0638785100a149412f858d0b22081421b836b094a17d43eb87410fe21da43f0814b08fe122c366814d0a661bd4422866b0eaa00fc30c8a95112e0c343da83130bd21efc07ac0f5021a049a0a6c7e10fe21b343fe8437029a12e41eb889701de06040fe414d81d21fc43b4819b02ee19840d2877708b6294a0a5c8050a4a097c2c68591086e0dac2528741096a12dc12a83d3029614cc2508177112d052e4028437094a12d41e98255096e149412f858d0b221d043f887690de221143aa861902f6069c44b841d07d211ac1738664818f2014292825f0b1a164421b836b094a17d43a087f10ed21f841f18365090e0df45088a370de21bbc38d861907ae0f4c41a86ff0c1a12dc0bd81a70cc2107435f8a5d0cca15cc14a81cb044a078c263865e80b31fb4402836b0e8201643088777078e10ec3ca852515562a343af8a6d094a056c063878480b31f5c541875f0c221ed440287770592016443881df05961efa083c49f094a27ec40240f58bd222744a8831b053e1ddc07a81070362093430341078eee2aac43887a70b86041a04ec2ff013a1efa06bcaab120a1d7a011c0d710ea0052002c59d0f7e008c002405f801e08c40e4814c800b1f5c002881f000e0abc3d3805f002a027618383050f0a07243ce405f800e0abc3d3805f001e0fbc04e881d103e0fdc0a5830d063607f43da81571362161c30282f704760584249827e82c309bc13f415787de0ee41da8725097e102c05380cd100a10bc22a878506ce068c406414b87de0bcc30289b10e4a033413f409d802a052c04e85a280bf0ef400383f50abe15741d0881f00be1e9c0ab814304fd055e2af855d000e0e8402f87a7103e00540a681c9020f0c143ce405f90aa)) (q (ReplayFast.packedGroup 6 0x8bc095409d813a005209bc137013604e20dcc18309f906162e78337046d060e2bc8581136105f610b812a80db01b4348417991de1de20b0c28f0e65052e28a88ce824320d4417834f125e0a3207ac57d0255030e1f18093085622d204bc5fb0a1a08bc0ae822480fb1d3c41984a9062e060c0be81790309008e43d8023056d00b614385a88053025c0148aa506ea00b202ec9150f8100b604b8161150e025c0dc81e90a36147c12a85f30c56052c07a820d041600b4227805d104e202c243844a80bb03d415c81e9012e146c28f81b90be600b4227877d06f610bc12a814b041a082c0f2805d01e212941f1836f141a01f40d2833880bb07a404b851b0a3e06e42f9802d089e1ec2016c1e9012e146c0148aa50a3e06e42f9842f04aa18c40b082b9040a28fc2c484c909222a0c5558487005a1d4c417860b139100b60c4821a805305840dc814b012e03d41068209041607a40f2802d057208143188255018623f401486950d361d3c33a86530ffa10fc2008121137a258415f80eb08aa06f451f85890922017424041bd878e1c841bd85288187025c0dc81610396052a02ec3c70e4201741a6852880bb024c46a85b50c2d00a6105820911fa1a64388869b0ca619d40b081b90296043404b820d03ca00b4542843f133e049409081bd018626f44b081a301d600a41e48455098619741a884f10c8a15ac02e41cb817a2a120b0c1b903d2025c07a81610a36147c31882b303ea28fa0b0c09703d205820dcc073012d052e04b814b037207a428d851f10b61dda0a5c1b9012e147c0f482b9040a1ddc0e5814b147d072e28d88e28373025c0398631012f1074409881d01ea20943ec81b90256149c3f785dd0a3e07a40ef862d1046025c09f8787060e21c43d4413f8fb215d413e81c9027e063c1bc81450c0a072c50a86bc83970a9c4e88116831f09f4468413f8fb204fc2ba862d1046159c2bf859f08a20de4186814512821c1c257413f8c5a208c0ab827d08f6123424387870ffe048c1e285fb0666167c13441238392063c14d81cb0d79025e07a88250fb21074409881d0c5a208c2fa8157037204ac29387ef0bba1f94105851f03d207840f281df0f820a3c188830305fe1ea409f847b08a213642b4856d02461b4c1e681890cf61a3c3ad875304561aa412d866305d2166404b89ce82470a3c2ee84a306321d6c3a986a90cc616641f083e907ca03a440381230ffd04fe3ec87c102ae07a40ef8787027e201c4f387f30ef104fe3c3827d04ba0dcc2e884d10a1610cc10785310b3e0fbc2fd83cf027e05b20dcc41d1026149c3f7881d01ea20943ec851f03d2077c01684410f52055c316882303721de423e846d087911f640e87d90c5a0c24411446d85321e1c236880704ba1344238c20f056911b641287d90c5a208c0ab87e5035229f43ff41b98ade17d4236825d100e0c043e0829911e61ffc24383090c1a1e1c3a188e5037111b62e884d104b111462fa87d902ae18343a1874f09a6185c403858b06e6142a225c0f1086a23a44ed4441903a1f641828464883b20740da81e90992147c20e86eb025621c421ec3010f8110763d484c90a3e0c1420e442b94a21bc2213c20f122903d63d280f4883b1bac09543ef89a20d121dfc5e10b750416082821c874f0e5c1ce829487332a943d4407f941601fc1e44389885604aa1c3c55909dd0bf6243860c84f3177418b841b08aa296a11ac0410a4e11041a58235070e1b24417870d11be09c2103c27d025506fe0d6827904fe0e6423681be835b01bc0d68197040d0bee243882f0e1a20d44af83bf093d04062fa843d090e074c08040ef86d6056420f83e901de1052175c4a3143d0b5623e83fc859f0f94233413582661a2c09a42cd8552118c3bc42a182321de20cfc0d70f6d03b60cf831701d90a4e24688d682170fbc1f5810a84c718fc13140ed81da05f425481848327064c23842838a7618342b683cc84ef133415285d484e316e41f383a70841002e148800a84430a4c110426388361072111c1fb09a2144c12e421b90e21f020fac4c909de15542ac853882c3115c0b041ed887e006444841bb83d21212095c79d02561e7a0dcc3e3086212942a7403181fa112c53d85ef07d60dc451084270712222c13b81b904c60664018412b8c621e6a094c87b019e0ada06bc98701ad03e610782b681eb1e643ec40d78f2e03d43ec80f901ad047617f833506361f0207cc96710461ea408e896710461ea40f88307066a17ec3c340d7836a261c3d487d901ae03e408ec31b085903e63d4842d053e13d426a870681eb1e5c14187d881b3133c2b240d78f2e1f64027c04f0c4a188c40e404f8902013c05ac15704aa2072027c38112da06ec07c804f03da07c405a81f50c0e03d408e85df01b217a406b40d991061fa420387a881af029c31880d9150e10c41f180d708a21b8a08eca97100d03d607e811d083102d63038177016a04ca027c0f50436013c2d68129066903e607c85ad06360cc402787c10436088c0f682cf0be21fac175878711060bf43d440f9825609c407c85ff066909c60fa812b05aa17a4258881c83eb07d4138821b02520b3419a4025804a17e2141c283103909c614b82830f4e0a0c14f87bf05f621ca0fac04903ea18c42b041f585460a840248014837707d413881bb0436012402785610a91) (ReplayFast.packedGroup 6 0x7c013826f08a61184217800709020c640868aa50f461da43f68811100a072c0f1836b094a0d9437788450dfe1d54315881f0bea121c505817b034d009e02283aa803f023c00f8319102214142e385c50b8218ac55582bf154a0c7c18283070f8209b40d88027013a04dc06280510149007e3af801f0c120c6408a83190062078c408403186e21204003801f0062179c07b83190bea18241748017007609a455280e901f603f40e587b504da0b6c0dd86a1106a0bf42b3809d060a0194120809e8063176424383190bea0fdc08687cb0fda0ba43b488050a4a0f8c252836b04be289c1be85910dde1bfc0bd8154803f25ac315896b000e0fdc0228250800f2aac18c800708b61ff2003c75f150e182418c8115021a00c40fe830d0072001c18f87c0800f0c6419e8aa5060a0764003801f03260c1c12e826d018225044d84039861a135c3048319022a076424081bf00721ed418887c1003f007c19e8aa4803f0c64182830704da06c400f831309320cd44d88209047900e618c82e909ae28fc3f68609022a076402d84810bd2216c297833d06762a941968805020e00e438082ab060e0bfc13687c1036208da01cc437096e066c0a6811d060a0902018c609063204540ec803907d6179c18c810d090207f4408855113120c942ec803106e21ed44fd80f7062206b400a87c104fe181413b40398c120c6408a81d900b6120454b82e90fc21da4408855106ee00e4136808b06c60d5c3f6843706d6020c1a480e9019204d2045c551063203543f68505030a061c2a185c503720e341c8808b0515035618c87690fc20ba42528437010605641f08325081e032606d80c9013a2a92041c52504be16342c8836b086e176c25285f50de21bd437788450cd61bfc3aa803f096e12d40bd83d3082a0fa40a9846a8073154418c80d50362295409c80e90072007c24c84931362132c1428aa501060c14095408385d20d1c1ab87ed0a4a10dc1b5891b0691007e06a801f0825016e23d8195003e1234136401f81aa06c452a8139081a21e400f85c510b60e2c02d806f0112020c085816b080a053a0ecc319002d065623d848d0826062e06a826c829300cc0a440598e1a20bc243805907fa076413840a58286266c0c582f7014a06f40ca825a84db09b43c3432b80ea0cd2155c8350e1a26642b78a4a854f1adc1e6426d86321e12134c429084a0fc40d6827e8463146c264855105560e1c29c417f8632101a004c30505fe0c643bc87c1036207240bf87e904621af40328169028a09b4004809104d108c6153814304ba05a403180670ae208c41bc417f83921fa4490817e81c705942518a0b08bd021e043841a811b038c04685d6864f0a240e3431f85fe0b0455243198c6201ca0dbc00f054606da07fc0ff01ad0ba600b8794815f0f9c05783fe85bb0b0435e4085810a276a160caab0c120afe039863100750a6e0d2841a851b150c46742878db20ad213ec1a3082e19cc2d04245848a13e20dcc3b50772102a095c1b90255060e0c1812a812f025c095413f827e04aa0c7c18f0255048e091812a84f7126c095405f80be04aa13ac575025509b62ca812a84d3143c095425d876e04aa0bfc17f0255009e013812a84b722f409542478ac604aa0e4c1c902550916197812a806700cc09542438e8e04aa120c5ed025508f62f5812a84771ce409542398f7a04aa11bc5c3025508ce491812a846316ac095422f929604aa115c32b02550896444812a80c7018c095406180c204aa10dc23b0255085e11e812a841b08e4095420b84da04aa104c233025507d62bc812a80cb019409541ed846204aa0bbc275025505c6122812a8267090c095406780ce04aa082c5810255031e120812a813f091c09540918aee04aa03ac27b025500ee40f88710f820adc01d832680d71d7c40e4059890e20bc386867f143501565048455009f09e41604049815a247200bc81d0fae005c3bb80490f0a072c01187a6802f005c3d38047850a07d43c24035900a06a43da401783ea1e1401a80471556005c04e4035950a01ac40280550f8200d43da88710f4e2aac5418255009e2a040ee8307061a1e14182812b10e6025c19a404f80aa1f0443887a700920d643c2403580aa1f0454285e9006a013c3c24055950a01543da804f0f0a0a14063404f809e1ddc03588050bd2291c3f6843b00b2054403a836b15562a0c12a848d0692068c22c405580aa1e141818aaa80ab2a140358059050a01243d382dd151a0c442cc86a30eaa0154555406b94b2024202ac80509a60952024caab050a1e9c02480470eee0bfc3e08305025621cc0e48aa1002a15c406883db0be205da024c777009e06c454281fd01aa116c02a830d02ee04cc09c80910e8e1d94024806a808f2aac18288730256188c4108aab0bea095424382a90ed20bfc3e081430a1a0cd408e8571063e0c743da88bd018a027c3bb8a8103da2014023860d0ace2742023c5e705120cd418680930e8620cc1b085f10209005e3eb82850f4e02f4049820504aa10fc55584871506005c0b887430e9a1d243a588330dde195c3738705021e28c420188050b7a0d1c52c87ed069620442a284fb008e174420c87b51502010c182819b10e604120b8c5f50c1a0c142b38171025507d640e8aab03961e9c0efc3030435072e1ac881c80370fdc00d881c837b))) (q (q (ReplayFast.packedGroup 6 0x139424b40f989ce138c24a40e180ee06f41774099812a03dc1cc808f00120ba204ac08f04620ba2035c0851011012e43d80f8808f012c023806a8097011c025407d8bfa0582037c3f508ce19e409e8098808f086c023806f061201bc18c821b00fa02cc3ff407d838a086c0dd806f0bea042c2b7831903ce045417e81010e861d243a587ef0dde1b9c387870510da043c289880706e601f40e382bb03dd01f618c81bb02160714037856f0bea0bf43a4870f0dce079c08a87430e961c1421f821b011e03844af874d0d1a20cc0e9809506a2182408c811305be17740cb81e300fa13b4040826280fb042c2b781bb0bea0bf43a181e7022a10fc3a587050e9a0b7c03e865703a602541a8834f0e92040408c81130052136c0e141e3853216f44eb80a70569070e2ee82df106610fc16182c70e660c541fd8961049e0e5411381c2838b086c0dd808f00de17d4085856f063221ac09487ff05fa1d2438781c5030203e20e2c31902521ffc085856f0a421fbc11c82990a9a0c640f182b714e60a0410781c508fd08e63048196846318b44b641e7811e079c11882e7061225b2118c0d304370e641828976842b25b45558964802b037c0668014841b00e40ba835f050d07fe1a5805883fb00e415b415d82ba0bba0dcc0df0d79051e02d89b0828301d4120820b0282051c0dc816883eb115c26083eb077e164c385898283df083c4d641e7800e20720f1c5cd10f611c20d8c1850361072606580dd073d06fe1cc819f05420e4c47e400f801e26820ddc08f02a7054c541881c8373019435e40198eda201c1cc87b700321ffa09cc2c101ee1de2098c16905e60eec03285f705290226031806102d2022409c813108a61d92030c06301fa05a40a28143052a08e403081b882df05fc19a824102820bbc0f6820d02d205bc06880c5074d06e60f683a6832705040c94187854a061a088c145032a05bc2b8821b05dd006605e801913b5013e043814d08aa0444027414d88aa01b410a408792c224141d08087089901b60a6806c836705d403380fc822f045c0a080768363060c03b41ad82820bca069c0d3056d018603083b9013d06ae082827a834f001c4114197887a208a0cac06302dd064e0b7820d05dd063e1b5843b0705014e1c8838d00a60a2a0c3c1ed00be051417b416b86e21cf20a8c429032e05aa072c15101c901a60a8806882d305a4136416f82de09b20b6c16d04d906160d5826c80c7018c136416782ce09b2032c06504d90346068826c81bf037c13640dd81ba09b20c1c1b304d905fe0d8826c818b031413640cd819a09b2065c0cb04d9034e069826c80cf019c1364175893209b20a2c14504d9057e0af826c82c7058c1364141828209b20aec15d04d9050e0a1826c82e7183c169416b8c1e09fa0acc60f0965055e30e848082ab12ac24041538c4a1202077c601090100ae01580ee80ff05ec03f407d8bba01f20a7c2db065100be01781e681ab122c06a414d862a092a0a5c44f03dd04862478120803310d400c40e18632038209fc52d046104ee1f282d481730b8405c41378b8e120a09ac43f06a5005e00b82c881b3180c06c405f854a017a096c4c90295040e16081028187132c061412b86321fea092c53f07a101161548044824703d40c1411d90ae1fba08cc76d06321da208ac97f0ef1044e3f283190fc1036610480d882172a744094107928209b207fc455042103f60b9826c81f721ec12c40f78fee21d443d82dc81e7138c50d86ed0dce195c38181a108ee0a4a074c1a3087e02dc08989c9068e19c43808125071e0a4a070c48708c900c641a882f0d5a0c4414785dd087e17f43b687e5016e02ec05680e10cc60fe4232891f133a062429d803104a60da2070c5b9098a130c26d864908ba0ff206dc2ff060a036c13a87c081b710fc40981d7021a081416680930eda1f941bd85f5090e0bfc182830703d612540c887c104da159c2b4856d0e021d4c0e4818f02f60de409f824f0e6207fa06ac3a9074a1d1200dc319003503064d6887b041d0026086800902fd02ce136830114fa1f02054c399060e09b4249809680ab1234252843905be03c413e81dd147602cc05483170dfe1c24419865700a9025e136839905fe030404b87c081930c1c1cc40c383ea175a060c30704da0bfc09187c0814b0c141cc408b947e0c643f785271025020e29287ec80df0c642d7402d87ba00b202dc49304d90146188812c80970c640ab87d8808b0c6416682e101fe0462003c623000d00e6070826c806317d414783111386059409d867b0505009e2b882ee80470c64174401f87d6111c2d2400789020c64003801f0fae0b04552862b103e009c18283190fae072c13681b1004601dc1208335063a0ec2011c3190fae072c315881f0ebe121c2fa80930ed21f84174810d02ea00c4217846108a61fb44028367094a1c043a9802280630c643eb81cb04da18ac40f875f090e06c4079803101d203ec40284a50862030c04e834b00961fb2018c3190fae06c4442809c804f0c643eb82c1154a072c13681b1004e0cac18680310ebe001c00f83190fae0b04552862b0ed21f84174846108a61fb440283670ea61bea018c2c1154a009c037807106321f5c0e5826d0c56207c0d887b9013a0c7c062825b0f81009e18c87d70c560c1440f40239416069a00fc3190046) (ReplayFast.packedGroup 6 0x2e085801d01ca0b7c44681bb0bba02dc01481a3087e011c35086710d121c040d0819d023e06bc09a806d01d60f0c1ec821111521b7a000c04701ca04bc3bc843f0eda1f9400e8205090e06ec2fa8609021605cc10380010062002c10c8463100e26b4053820f005200f403c8063013e159c17d89d50e321c041a58753005d00f62f782970b5a028c0fb88a0806304bc00e810b0116148c018839903de088c1ae403182160074291808b0a3e04bc3bc83f701ca06ec1c980da8017182407281bb02e60ae400580c1073100be403876d0fca03940dd810b0fde088c26085d902f600bc2c68591049d00a607281bb0bea042c2b6834f13a9002e072812f0ef210fc3b687e5003a121c0dd85f507ee042c04982ff03ae0e4c133866903d612540c887ef069e0d4426e85690ce21a243a9810f049a038c50589cd077a12941cd851301b5000607281bb025e1de421f876d0fca0074243804702161edc2ee82df0002149c0ff8041046a0f5c35086710d121d4c4de804900da26cc0a6400181ca03e41cc876d0fca04bc3bc87b7003a0b7c21f848702160004014803100161a8441789c909c6100a005c04703761d9c00581030f8100c63f280e5025e1de421f87b7003a0b7c07c876d000200f40148399014e002c50b8030807b007401480e5090e06ec2fa810b008e1d6c3a986a9105e20d40908767007900c6053810b003a1f943b6812f0ef2182407281bb02e61edc07c80010a4600a41cc82df087e121c2fa804700161a844178835024200c401ec2fd0a760c2c27186b502760fd2005c1bb0ece0172000c01d05be039421f81bb008e042c005804f00021bfc38487011066195c01e404f803a0b7c072843f0376011c085875b0ea6195c354803d905e237c04340018016042c000856d0ad2007416f81bb01ca06a42ee843f090e17d4023817b007a20bc41a88df12be275c4cf82830b7a0f7c1de84670d6e1b04250830b06da0b94114818904c21b4a01ec2df0376177407280470d4219c44b0824f061e0c541858165054d002e000801d05be06ec2ee80e5087e17d40858047017602b400586ff0e121c0438288330e9e195c34680ed105e016402784dd09d20fec01e8a090b7e0af4109400b815a02ec000801d05be06ec2ee80e5087e121c2fa810b008e01f43ad87530eaa1aa4346805909ba13a41fd80810cce0e84005407d815a02ec0dd85dd01ca10fc00e84870bea042c0bd807f098a073c148807d0cc61c344a1407f815a02ec085856d0ad2039421f8487037617d452e8467094601fa03ec6890d420b7c0dd85dd01ca011c040806d01fd000600e82df03761774072843f090e17d4085804705f60bf435086710d121c043a9874902f61b9c4af807d0176000402783d5001901f607281bb0bea0bf43a486e7003a0b7c21f8047021627541a880868003007408580e5037617d417e87490e1e13b421f84870dce257c17d87530bba1c040bd87430d1219c435082df008e02ec210804f00020fec04086b509c201f418540f9803a04bc3bc87b705be039421f876d0fca06ec2fa83f70216075c193839304ce03e40808668825f04bc3ec401d87ee0074072412f81ca06ec30480f7073200240b941298326090205fc0fd02da019c0328143028a0de405f86bc8237037415a40e5816a023a02fc5cb07da017a067c2c1135a21ec06740bf8c06017a04dc2b102e102663a8818701fa104c0b6806502860cfa04ac2c1025101be06681b8809b061c11986050c06019c1bc4025940a0094512404588de010e0a88422803b21ac011876d03761f943ff80990ef202540cf81a9100e10fc2ee8487011e011c0bb85f505d20134295851900860e6415b818114e6089410781f3003a068c07283f301360114165812f0bca268c08d404584e624340c681990669010e17480990ef2067c3ff876d0fca02540858393008a01bc1a5804280df02543ff8487021602643bc843f033e0a2405f81bb0eda1f9417f85f5060e0e4c15485dd01ae275450d85690ada1b8c376869d01da06fc0e884df134e01ba021c487021610fc14480bf037617742fa810103a213a427082fd13921d0c3a687490d4219c43808753044203b4373804303b618fc0d283a30836095a080c43f0376177424385f5021612540c8856909ba1a843a9813d062a095a026c76d03761f943ff80990ef202540cf81a9100e035c08584c1009a0dec1b882cb02020e6409b82ae8203042c3ff834b0376067c2ee8095090e02643bc80d70eda1f942fa804705520e4c14488dd13aa1b8c37685690ada0884399869d07ca08fc0df404d85d2023c02387ef0a9a04041cc8225009a277415741018216130417487ff01321de421f81bb033e17743b687e5012a17d40238393008a0a2408085910b1a04f44ea8a1b0ada1b8c087873304420f9411f413d890e042c21f8289017e06ec2ee85f5069e043c0e884e905fa1d0c3998221059d043e21f84870bea07ac0c886710e021d4c126824e8203042c0dd85f5051203e4260843f03521774023810f13aa286c2b4856d0dc604043a7822105d608fa087c10b037617d414480f9090e10fc05f84c1035217741a7810103a213a417e89c90e861d2433887010ea6088437380430c2e18fc14d4101890e10fc05f84c1055a12541cd869b0ad20ef4329899e81f310fc07c89d51436)) (q (ReplayFast.packedGroup 6 0x121c1fb80190006035c02e8067052a0eec1d9800b01b6027c0b8808102e6004c120833101de0212001c14501c201240a283f70062059c0768605013e000c19882f2809303c402e8066802b00543ff401d807a01dc02440158096208c1cc8015060a017c023809d00da016c078842c802b011c0378305002a05d402d80d706f2016403640118b92174402c8010802b10442e284110db2173c2e583ed0686034406180770021002e00a8073002a18ac00a8073002a0afc00a801d0016095200ec0150a36026c2f9838501b1002e00a80731506002c08a896d002a2a9405e85f50132087c051400b802a0c6400587fc802b00544c3801c802b25a400a839880c30c6c14f822b0d7606b408b81430482018407280e680f301e403f408582aa055a032c07900c901ee14f831b020d019e03383350ae2018c11d8194803b1f6400e80b480eb0a7406582b480cf01d42b88128803b259c3ec877f003a01ec411800b00ce207405480b280cf03044ee806701f61de2033c0af0bea1edc00587ff0fca1db405c81a9100e02b405882f90ace01fc05381c0803b1dfc1cc801d0012208a018c0bf0062035c14a806702e2027c0b482ed03da0502018c605028a04c401881688013002440e401d8732208c03d800b0ffe0c1c243877905fe0c1400c87c1003a05cc00580a9009e081c042401d817202bc05685570156061c0fc801d0b3501ee411807b10e2012c18187c080f701ec3bf40bb81760a5203dc82307320c1403d804f02e50126024806481e3051408880e1830606142b880e0810b0214074c249013d002e074800a802b208c182801481db013c40e400b92ce208c00a8305001603a6039809b05660362000c15b000103960d5800081c70a3400040db824a0002061c0c300010236046800081b304fc000401f803e000206bc445000103462eb8000819f048c00040c5848a0002060c12d000102ee135800080f701ec00040b989920002059c2c50001000e0018000816314f400040af8a2a0002056c265000102ae29b80008153129c00040a38a72000204ec17d0001026e29680008133165c000405780ae000204bc3c1000102561d68000812302c4000408b8a820002044c9890001021e4278000810b0e2400040818d5e000203fc4fb000101f629f800080f30d6c0004077820a0002036c4fd0001019627f800080bf1334000405989960002027c0f5000101362a2800080930d54000404786ae000201ec547000100a62a18000803b091c000400b90460e640058309002b0004123881c801702cc002c00100720be442a82b50d7a030c511820d00910006000800b000a1ffc1608aa5060e2a7a005c0950732023c0058aad012a0e6404782f500170c1c002c08f02260e044b6800b003a013400a8029019e0e6417f87c1005208140868047007a001418c804e807b0c6c14f805d007a17a40198126809f011c067881d015204ac01ec31b045e013a00ac00108f2002c067839905fe1f0402380cf002a001418c80a902550056023831b045e0174027831912a200f40fd8014809f017440e804f040e01bc0f682ef02be04ca026c00b0046035a013c063013d002e4b680470052002c04a839900460ba42168207009a01bc01381850306017403b8571025606f40a282ee804f081c05f804f01220824099806302c6009a027c0bf0366012602d8378801725b4014800b00b2071c154811905fe1f04024831900be011c08581d7003a0b8417f8319000a01740f482890a46043401e804f100a11242f381f502d5013e02382090c060b8407281bb03ba013c186858b13e60bc2024c047012e20740ba805b040e0122005c029001601660fe839880170074014804700160c640e3811905fe1f04002805d00b2017e06f80cd0139016602c803c80bb06140c182410ae201dc0de815d026500f618c8047007a06cc0a34059863208140868047099e082406c858b009e201422483eb0296026c207404f85c203940dd85f5021610e40ee80f113d21d6c34e86570d5202e40558a0904f100f6023809902da03f422b814300ca0ac4284805f0821002e15480e5037600a4023809705fe05d402d800b0f81007601e8115005204e400e8399008e05fc0c581b3000e025c40e82ff00b6081c3e0804986f204ac10480c6807b05e400389648063018c2b84029800211e2005c37904ea05ca000c0011556002a00ec1a70ef5002e0da800183760394023810b0bea121c00e8001063201cc1608aa50126075c00582ff087e02f4170826703d612543e081910226046401485690d421c043a9810f14161294251880507be11a425d819b005e071c14f831b006500be20d81e505c5002e00082c1154a0c640e5811507ee0004039817f008e0b04552831901ca182417f87c102de08dc2b8808901a2031404e4001811e002c0008307130e0e62005c12f0ef203940dd8001016e121c08581a3010a201c3b687e5003a1edc16f888d0fde00bc0188303001500c6085801d01ca223405b8029034610fc24381bb0bea147c291837301d215a4079402f82160074072888d016e00a421f84870eb61d4c3ac8657105e20d438281a1133e14ec2348134801706ec2ee80b70052039421f801d090e17d40858047001620bc41a88df00b20bec0578991133e14ec14182d909d216f4233868f03c2197c11682530959) (q (ReplayFast.packedGroup 5 0x4e40898119038e207402a804f040e201c063809f00020b2c1248137010201b415a85cf14590006003813905be0b040018855011a0fac00089dd0d7a01b415a81ed0812029c3e0867700a219ba002c0070c12001415f887b084e065a002c00700060b0400a881d000a013c103800e802303dc003400d801a0ba4184800b000e013c103887b055e0adc063809f053a080c010808b07950036003800300ea21ec15b803901ba072405983cb072e0e7402683788013000c08e4007801a2a0c004800700190026006800904a9003e074806c8013003c0068aa50632000c0ec8a8700461ddc3f6843f017a0b8400d896d060e0bfc182848714060024009829f063601ec067805d0bd200cc008401380160034552801b12da17d401182e10632000c3f68041017a1f843b480930f6a0c9c0f4814f0d3e07540e680eb0c7e0e5420d8591120200ba004c9610ce60022007c00d0c56003a008c00b0636049a007c00b00060dc4006800f00222a9418c80230eee1fb4402808300160dac25284430046010417083190fc21da415c809312da097c2fa85910b1a004c33786c7007e063c06a802b108a1d54451849d05fe117a009c00b06d6129437787170e9e0dfc20f878b114500462f489fb07d611240848043008a11d40128094801f002c001800d06320dc400b85e707d611240228a2d081900364b2882307320c1440e8207009e208c1cc830705fe1f0402e8335004e15c2004c3d70019000e4b480b50012001c001800f0ef6004440080b70912068c004808900d62a0a008c00900520acc02b8457008e00a418c8053148e0ebc4874009904600243bf800300760c24005807d012e081c06d804f00ca027c034807102b200b2007c00903be000a004c0c90007000c003800304aa000c18c803b00062a0c4b6800900060c14552400992da000c55280090306022400c80130b5a002c2f48127103500260058003001200a40088205003217a4044801d0b5a0c841918063003e003c4cb820105ae1744151807901cd007e0b480fd08e602ea00ec00b011217a419a820b036e007400f8169001e039c1008a3d01c5007e00583350416052405082d0803b085c0484019800600240448319150e04543b487e1006900460118002801300a418c804708ae002402b801d00a50026005804700520ddc01b84bf003e05d402d80df019a0044062834080072acc00180d30732208c00480038096000a00ac0750ba2017c08d8344802700f40bb821d050207c42d681b10485000e0018823085a0e62001c003014a208a001c01507ee000c18d807b045e035c1bc805d00c21724077808702e5000e00a87791046) (ReplayFast.packedGroup 1 0x11e001c4c38153042a02d400880050612002c002800d0012001c00183710582))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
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
  intro h30 h32 h56 h58 h60 h82 h92 h122 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4138,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z966,(R Z2141 u58 58),(R u121 Z3144 121)⟩,⟨(R u7 Z344 7),Z1225,Z2333,Z3479⟩,⟨Z532,(R u30 Z1509 30),Z2594,Z3759⟩,⟨(R u7 Z722 7),Z1840,Z2798,(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4164 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1021 u92 92),Z2205,(R u128 Z3295 128)⟩,⟨(R u65 Z424 65),(R u121 Z1276 121),Z2383,Z3574⟩,⟨Z570,Z1584,Z2650,Z3793⟩,⟨Z769,(R u101 Z1901 101),(R u128 Z2894 128),(R Z4019 u32 32)⟩⟩,⟨⟨Z161,(R (R Z1124 u82 82) u94 94),Z2238,Z3321⟩,⟨Z460,Z1362,(R u57 Z2490 57),Z3644⟩,⟨Z628,(R u101 (R u65 Z1698 65) 101),Z2686,Z3868⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1962 7) 37),(R u121 Z2935 121),(R Z4062 u60 60)⟩⟩,⟨⟨Z285,(R u71 Z1171 71),Z2269,Z3384⟩,⟨Z485,Z1408,Z2551,Z3696⟩,⟨Z685,Z1757,(R u101 Z2740 101),(R Z3909 u32 32)⟩,⟨Z919,Z2064,(R u57 Z3014 57),(R Z4095 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4145,(R u65 Z23 65),(R u65 Z23 65)⟩,Z974,Z2158,Z3158⟩,⟨(R u71 Z366 71),(R u57 Z1239 57),Z2342,Z3509⟩,⟨Z541,(R u30 Z1520 30),Z2616,Z3764⟩,⟨(R u71 Z736 71),Z1853,Z2805,Z3980⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1034,Z2220,(R u128 Z3302 128)⟩,⟨Z441,Z1288,Z2392,Z3579⟩,⟨Z577,Z1594,(R (R Z2668 u56 56) u60 60),Z3816⟩,⟨Z785,(R u37 Z1911 37),Z2908,(R Z4031 u60 60)⟩⟩,⟨⟨Z181,Z1129,Z2252,Z3327⟩,⟨Z470,Z1366,(R u121 Z2516 121),Z3653⟩,⟨Z638,Z1723,Z2690,Z3876⟩,⟨(R Z859 u82 82),(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121),(R Z4068 u32 32)⟩⟩,⟨⟨(R Z295 u69 69),Z1177,Z2276,Z3390⟩,⟨Z493,Z1473,Z2560,Z3712⟩,⟨(R Z699 u94 94),Z1765,Z2758,(R Z3931 u56 56)⟩,⟨Z926,(R u57 Z2076 57),(R u121 Z3029 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4154 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,(R Z2168 u122 122),Z3225⟩,⟨(R u71 Z370 71),(R u57 Z1250 57),Z2348,Z3550⟩,⟨Z548,Z1566,Z2632,Z3780⟩,⟨(R u71 Z745 71),Z1868,Z2824,Z3991⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1054,Z2224,(R u128 Z3308 128)⟩,⟨Z450,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2435,Z3599⟩,⟨(R Z593 u92 92),(R u128 Z1641 128),Z2677,Z3830⟩,⟨Z796,(R u101 Z1934 101),(R u57 Z2922 57),Z4043⟩⟩,⟨⟨Z185,(R u7 Z1143 7),Z2258,Z3335⟩,⟨Z477,(R Z1388 u92 92),(R u121 Z2529 121),Z3661⟩,⟨Z652,Z1732,Z2696,Z3881⟩,⟨Z873,Z2011,(R u121 Z2943 121),(R Z4072 u32 32)⟩⟩,⟨⟨(R u71 Z321 71),Z1213,(R u101 Z2310 101),Z3433⟩,⟨Z503,(R Z1495 u94 94),(R Z2566 u58 58),Z3718⟩,⟨(R Z703 u94 94),Z1791,Z2773,(R Z3945 u32 32)⟩,⟨Z948,(R u121 Z2102 121),(R u128 Z3095 128),(R Z4124 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1002,Z2191,(R Z3234 u64 64)⟩,⟨Z410,(R u121 Z1268 121),Z2373,Z3568⟩,⟨Z558,(R Z1574 u32 32),Z2644,Z3786⟩,⟨(R u71 Z751 71),(R u101 Z1891 101),Z2855,Z3997⟩⟩,⟨⟨Z141,Z1105,Z2230,(R u128 Z3314 128)⟩,⟨Z454,Z1341,(R Z2460 u64 64),Z3608⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1672 1) 37),Z2681,Z3840⟩,⟨Z802,(R u101 Z1939 101),(R u57 Z2926 57),Z4049⟩⟩,⟨⟨Z189,(R u7 Z1149 7),Z2264,Z3351⟩,⟨Z481,(R Z1392 u92 92),Z2542,Z3668⟩,⟨(R u30 Z671 30),Z1753,(R u101 Z2729 101),Z3885⟩,⟨Z880,(R Z2034 u56 56),(R u57 Z3010 57),(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨Z334,Z1221,Z2325,Z3446⟩,⟨Z525,Z1499,(R (R Z2589 u82 82) u122 122),Z3724⟩,⟨(R u7 Z713 7),Z1817,Z2786,(R Z3957 u60 60)⟩,⟨Z956,Z2124,(R u57 Z3111 57),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R Z2143 u58 58),(R u121 Z3149 121)⟩,⟨(R u71 Z361 71),Z1226,Z2335,Z3481⟩,⟨Z535,(R u30 Z1510 30),Z2601,Z3760⟩,⟨(R u7 Z723 7),Z1842,Z2800,Z3975⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4165 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1022 u82 82) u92 92),Z2217,(R u128 Z3297 128)⟩,⟨(R u65 Z428 65),(R u121 Z1277 121),Z2385,Z3575⟩,⟨Z571,Z1585,Z2651,Z3794⟩,⟨Z771,(R u101 (R Z1904 u69 69) 101),(R u128 Z2899 128),Z4026⟩⟩,⟨⟨Z164,(R Z1126 u94 94),Z2241,Z3322⟩,⟨Z461,Z1363,(R u57 Z2493 57),Z3645⟩,⟨Z631,(R u101 (R u65 Z1703 65) 101),Z2687,Z3873⟩,⟨Z833,(R u37 (R u7 Z1971 7) 37),(R u121 Z2936 121),(R Z4065 u32 32)⟩⟩,⟨⟨Z287,(R u71 Z1172 71),Z2271,Z3385⟩,⟨Z486,(R (R Z1416 u32 32) u60 60),Z2553,Z3707⟩,⟨Z687,Z1758,(R u101 Z2742 101),(R Z3910 u32 32)⟩,⟨Z921,(R u57 Z2067 57),(R u57 Z3015 57),(R Z4096 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,Z979,(R Z2164 u122 122),(R u30 Z3178 30)⟩,⟨(R u71 Z367 71),(R u57 Z1244 57),Z2343,Z3512⟩,⟨Z545,(R (R u30 Z1521 30) u32 32),Z2618,Z3775⟩,⟨(R u71 Z739 71),Z1860,Z2806,Z3983⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1046 u5 5),Z2221,(R u128 Z3303 128)⟩,⟨Z443,(R u30 Z1293 30),Z2427,Z3582⟩,⟨Z579,Z1595,Z2674,Z3820⟩,⟨Z787,(R u37 Z1915 37),(R u57 Z2919 57),Z4033⟩⟩,⟨⟨Z182,(R u7 Z1135 7),Z2253,Z3328⟩,⟨Z472,Z1367,(R u121 Z2519 121),Z3654⟩,⟨Z644,Z1726,Z2691,Z3878⟩,⟨Z865,(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121),(R Z4069 u32 32)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1206 u32 32) u56 56),Z2299,Z3401⟩,⟨Z496,Z1487,(R Z2562 u58 58),Z3713⟩,⟨Z700,Z1773,Z2760,(R Z3932 u56 56)⟩,⟨Z940,(R u121 Z2093 121),(R u121 Z3039 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4155 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z994,(R Z2169 u122 122),Z3226⟩,⟨Z386,(R u57 Z1251 57),Z2362,Z3551⟩,⟨Z549,Z1569,Z2641,Z3782⟩,⟨(R u71 Z746 71),Z1869,(R Z2829 u56 56),Z3994⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1058,Z2225,(R u128 Z3309 128)⟩,⟨Z451,(R (R (R Z1338 u82 82) u92 92) u122 122),Z2439,Z3601⟩,⟨(R Z595 u92 92),(R u128 Z1642 128),Z2678,Z3833⟩,⟨Z798,(R u101 Z1936 101),(R u57 Z2923 57),Z4045⟩⟩,⟨⟨Z186,(R u7 Z1145 7),Z2259,Z3337⟩,⟨Z478,(R Z1389 u92 92),(R u121 Z2532 121),Z3663⟩,⟨(R u30 Z655 30),Z1749,Z2700,Z3882⟩,⟨Z877,Z2022,(R u121 Z2944 121),(R Z4073 u32 32)⟩⟩,⟨⟨(R u71 Z327 71),Z1215,(R u101 Z2311 101),Z3434⟩,⟨Z520,(R Z1496 u94 94),Z2570,Z3719⟩,⟨(R Z704 u94 94),Z1799,(R Z2776 u56 56),Z3946⟩,⟨Z950,(R u121 Z2106 121),(R (R Z3102 u92 92) u122 122),(R Z4125 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4161,Z61,Z61⟩,(R (R Z1017 u82 82) u92 92),Z2193,(R u128 Z3246 128)⟩,⟨(R u65 Z415 65),(R u121 Z1270 121),Z2376,Z3569⟩,⟨Z560,Z1580,Z2645,Z3787⟩,⟨Z758,(R u101 Z1892 101),Z2856,(R Z4002 u32 32)⟩⟩,⟨⟨Z155,Z1112,Z2232,Z3317⟩,⟨Z455,Z1347,(R Z2461 u64 64),Z3610⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1677 1) 37),Z2682,Z3854⟩,⟨Z808,(R u101 Z1940 101),(R u57 Z2927 57),(R Z4050 u32 32)⟩⟩,⟨⟨Z190,(R u71 Z1163 71),Z2265,Z3359⟩,⟨Z482,Z1396,Z2544,Z3670⟩,⟨Z679,Z1754,(R u101 Z2732 101),Z3886⟩,⟨Z884,Z2053,(R u57 Z3011 57),(R Z4077 u32 32)⟩⟩,⟨⟨(R u7 Z339 7),Z1222,Z2329,Z3449⟩,⟨Z526,(R u30 Z1505 30),(R (R Z2591 u82 82) u122 122),Z3735⟩,⟨(R u7 Z714 7),Z1818,Z2791,Z3958⟩,⟨Z958,Z2126,(R u57 Z3117 57),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4143 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,Z2145,(R u121 Z3150 121)⟩,⟨(R u71 Z362 71),Z1227,Z2340,Z3488⟩,⟨Z538,(R u30 Z1518 30),Z2606,Z3762⟩,⟨Z728,Z1843,Z2801,(R Z3976 u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4166 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,Z2218,(R u128 Z3299 128)⟩,⟨Z436,(R u121 Z1279 121),Z2388,Z3577⟩,⟨Z572,Z1590,Z2657,Z3801⟩,⟨Z776,(R u37 Z1906 37),(R u128 Z2900 128),Z4027⟩⟩,⟨⟨Z178,(R (R Z1127 u82 82) u94 94),Z2250,Z3323⟩,⟨Z467,Z1364,(R u57 Z2497 57),Z3651⟩,⟨Z635,(R u101 (R u65 Z1704 65) 101),Z2688,Z3874⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1973 7) 37),(R u121 Z2937 121),(R Z4066 u32 32)⟩⟩,⟨⟨Z290,(R u71 Z1174 71),Z2274,Z3386⟩,⟨Z488,(R u30 Z1449 30),Z2554,Z3708⟩,⟨Z693,Z1760,Z2748,Z3914⟩,⟨Z922,(R u57 Z2070 57),(R u121 Z3027 121),(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4149 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z980,(R Z2166 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u71 Z368 71),(R u57 Z1245 57),Z2345,Z3515⟩,⟨Z546,Z1553,Z2619,Z3776⟩,⟨(R u71 Z740 71),Z1865,Z2817,(R Z3984 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1047 u5 5),Z2222,(R u128 Z3305 128)⟩,⟨Z444,(R Z1312 u58 58),Z2432,Z3591⟩,⟨Z581,Z1603,Z2675,Z3823⟩,⟨Z790,(R u101 Z1932 101),(R u57 Z2920 57),(R Z4035 u32 32)⟩⟩,⟨⟨Z183,(R u7 Z1137 7),Z2255,Z3333⟩,⟨Z473,Z1378,(R u121 Z2523 121),Z3656⟩,⟨(R Z647 u69 69),Z1727,Z2692,Z3879⟩,⟨Z866,(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121),(R Z4070 u32 32)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1210,(R u101 Z2304 101),Z3417⟩,⟨Z499,Z1493,(R Z2563 u58 58),Z3715⟩,⟨(R Z701 u94 94),Z1787,Z2770,(R Z3933 u60 60)⟩,⟨Z945,(R u121 Z2096 121),(R u121 Z3040 121),(R Z4110 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4158 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,Z2170,(R Z3232 u64 64)⟩,⟨Z387,(R u57 Z1253 57),Z2368,Z3563⟩,⟨Z552,Z1571,Z2642,Z3783⟩,⟨(R u71 Z748 71),(R u37 (R Z1888 u5 5) 37),Z2833,(R Z3995 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1072 u69 69),Z2227,(R u128 Z3310 128)⟩,⟨Z452,(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z2456 u64 64),Z3602⟩,⟨(R Z596 u92 92),(R (R Z1653 u92 92) u94 94),Z2679,Z3835⟩,⟨Z800,(R u101 Z1937 101),(R u57 Z2924 57),(R Z4046 u56 56)⟩⟩,⟨⟨Z187,(R u7 Z1146 7),Z2261,Z3338⟩,⟨Z479,(R Z1390 u92 92),Z2537,Z3665⟩,⟨(R u30 Z664 30),Z1750,(R u37 Z2703 37),Z3883⟩,⟨Z878,Z2026,(R (R u121 Z2945 121) u122 122),(R Z4074 u32 32)⟩⟩,⟨⟨(R u71 Z331 71),Z1219,(R u101 Z2316 101),Z3437⟩,⟨Z522,(R Z1497 u94 94),Z2573,Z3721⟩,⟨Z705,Z1813,Z2780,Z3955⟩,⟨Z952,(R u121 Z2109 121),(R u57 Z3106 57),(R Z4126 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4162 u56 56) u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1018 u82 82) u92 92),Z2194,Z3263⟩,⟨(R u65 Z418 65),(R u121 Z1271 121),Z2379,Z3570⟩,⟨Z563,Z1581,Z2646,Z3789⟩,⟨Z759,(R u101 Z1898 101),Z2858,(R Z4013 u56 56)⟩⟩,⟨⟨Z158,Z1118,Z2234,Z3318⟩,⟨Z456,Z1355,(R u128 Z2481 128),Z3613⟩,⟨(R Z623 u5 5),(R u37 (R u1 Z1678 1) 37),Z2684,Z3861⟩,⟨Z809,(R u101 Z1941 101),(R u57 Z2928 57),Z4055⟩⟩,⟨⟨(R Z271 u5 5),(R u71 Z1167 71),Z2266,Z3373⟩,⟨Z483,Z1397,Z2547,Z3689⟩,⟨Z680,Z1755,(R u101 Z2734 101),Z3900⟩,⟨Z887,Z2056,(R u57 Z3012 57),(R Z4078 u32 32)⟩⟩,⟨⟨(R u7 Z341 7),Z1223,Z2330,Z3467⟩,⟨Z529,(R u30 Z1506 30),(R (R Z2592 u82 82) u122 122),Z3756⟩,⟨(R u7 Z716 7),Z1819,Z2792,Z3959⟩,⟨Z961,(R Z2138 u58 58),(R u57 Z3118 57),(R Z4136 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4144 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z973,Z2154,Z3155⟩,⟨(R u71 Z365 71),Z1228,Z2341,Z3505⟩,⟨Z540,(R u30 Z1519 30),Z2615,Z3763⟩,⟨(R u71 Z733 71),Z1844,Z2803,(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4167,(R Z87 u82 82),(R Z87 u82 82)⟩,Z1030,Z2219,(R u128 Z3301 128)⟩,⟨Z440,(R u121 Z1280 121),Z2389,Z3578⟩,⟨Z576,Z1591,Z2663,Z3811⟩,⟨(R Z779 u32 32),(R u37 Z1907 37),(R u128 Z2905 128),(R Z4030 u56 56)⟩⟩,⟨⟨Z179,(R (R Z1128 u82 82) u94 94),Z2251,Z3324⟩,⟨Z469,Z1365,(R u57 Z2503 57),Z3652⟩,⟨Z637,Z1712,Z2689,Z3875⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1974 7) 37),(R u121 Z2938 121),(R Z4067 u32 32)⟩⟩,⟨⟨Z293,(R u71 Z1175 71),Z2275,Z3388⟩,⟨Z490,(R u30 Z1450 30),Z2557,Z3710⟩,⟨Z696,Z1761,Z2753,Z3920⟩,⟨Z924,(R u57 Z2074 57),(R u121 Z3028 121),(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4150 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z991,(R Z2167 u122 122),Z3211⟩,⟨(R u71 Z369 71),(R u57 Z1248 57),Z2346,Z3525⟩,⟨Z547,Z1564,Z2630,Z3778⟩,⟨(R u71 Z742 71),Z1867,Z2819,Z3986⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1051,Z2223,(R u128 Z3307 128)⟩,⟨Z447,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z2433,Z3596⟩,⟨Z583,Z1604,Z2676,Z3825⟩,⟨Z795,(R u101 Z1933 101),(R u57 Z2921 57),Z4042⟩⟩,⟨⟨Z184,(R u7 Z1139 7),Z2257,Z3334⟩,⟨Z476,Z1384,(R u121 Z2525 121),Z3658⟩,⟨(R Z651 u69 69),Z1729,Z2693,Z3880⟩,⟨Z868,(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121),(R Z4071 u32 32)⟩⟩,⟨⟨(R u71 Z320 71),Z1212,(R u101 Z2307 101),Z3432⟩,⟨Z500,(R Z1494 u94 94),(R Z2565 u58 58),Z3716⟩,⟨(R Z702 u94 94),Z1788,Z2771,(R Z3934 u60 60)⟩,⟨Z947,(R u121 Z2100 121),(R u121 Z3041 121),(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4159 u60 60),Z35,Z35⟩,Z996,Z2185,(R Z3233 u64 64)⟩,⟨(R u1 Z402 1),(R u121 Z1265 121),Z2370,Z3564⟩,⟨Z554,Z1572,Z2643,Z3784⟩,⟨(R u71 Z749 71),(R u101 Z1890 101),Z2839,(R Z3996 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1076,Z2228,(R u128 Z3311 128)⟩,⟨Z453,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z2458 u64 64),Z3604⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1666 1) 37),Z2680,Z3837⟩,⟨Z801,(R u101 Z1938 101),(R u57 Z2925 57),(R Z4047 u60 60)⟩⟩,⟨⟨Z188,(R u7 Z1148 7),Z2263,Z3339⟩,⟨Z480,(R Z1391 u92 92),Z2541,Z3666⟩,⟨(R u30 Z668 30),Z1752,Z2722,Z3884⟩,⟨Z879,Z2029,Z2999,(R (R Z4075 u32 32) u56 56)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1220,(R u101 Z2317 101),Z3439⟩,⟨Z523,(R Z1498 u94 94),(R Z2588 u122 122),Z3722⟩,⟨(R u7 Z710 7),Z1814,Z2783,(R Z3956 u56 56)⟩,⟨Z954,Z2117,(R u57 Z3110 57),(R Z4127 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4163 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1020 u82 82) u92 92),Z2195,(R u128 Z3291 128)⟩,⟨(R u65 Z422 65),(R u121 Z1274 121),Z2382,Z3572⟩,⟨Z569,Z1582,Z2647,Z3791⟩,⟨Z765,(R u101 Z1899 101),(R u128 Z2887 128),(R Z4014 u60 60)⟩⟩,⟨⟨Z160,(R (R Z1123 u82 82) u94 94),Z2236,Z3319⟩,⟨Z459,Z1358,Z2488,Z3620⟩,⟨Z626,(R u101 (R u65 Z1692 65) 101),Z2685,Z3866⟩,⟨(R u1 Z814 1),Z1957,(R (R u57 Z2929 57) u58 58),(R Z4061 u56 56)⟩⟩,⟨⟨Z284,(R u71 Z1169 71),Z2268,Z3382⟩,⟨Z484,Z1402,Z2548,Z3691⟩,⟨Z683,Z1756,(R u101 Z2736 101),Z3908⟩,⟨Z917,Z2061,(R u57 Z3013 57),Z4085⟩⟩,⟨⟨(R u7 Z343 7),Z1224,Z2332,Z3469⟩,⟨Z531,(R u30 Z1507 30),(R (R Z2593 u82 82) u122 122),Z3758⟩,⟨(R u7 Z720 7),Z1831,Z2795,Z3960⟩,⟨Z964,(R Z2140 u58 58),(R u121 Z3138 121),(R Z4137 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
