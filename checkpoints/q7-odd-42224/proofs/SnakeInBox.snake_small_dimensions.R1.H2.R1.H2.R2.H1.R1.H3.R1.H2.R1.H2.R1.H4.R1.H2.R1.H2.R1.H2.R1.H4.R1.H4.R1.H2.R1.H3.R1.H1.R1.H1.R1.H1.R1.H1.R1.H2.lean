import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2264141 : Store4 := (node (node (node (node (node (lf 286725) (lf 129205167022243) (lf 122060287959190) (lf 3326223)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 1144036915530088606) (lf 3277119)) (node (lf 85837127537679366701088780) (lf 69823216705583) (lf 132506789159081) (lf 3424615)) (node (lf 1335331) (lf 8560262142083443769540) (lf 132507192107241) (lf 1335331))) (node (node (lf 22541666164741) (lf 129753983303820) (lf 6376087579) (lf 3375389)) (node (lf 30238247673875) (lf 1396149973036711974) (lf 9445746397716005191888) (lf 3424585)) (node (lf 4228128799) (lf 140200551833759) (lf 1941613) (lf 3539313)) (node (lf 1368103) (lf 5167947789) (lf 25502253116) (lf 1368103))) (node (node (lf 9887797121270329483268) (lf 12819226795) (lf 53332555702301) (lf 3408169)) (node (lf 1253401) (lf 34638710399019) (lf 7046996005) (lf 3391829)) (node (lf 14966841503) (lf 12953575585) (lf 131957302051020) (lf 3539325)) (node (lf 1035923583082487970) (lf 62128917192721) (lf 140203706269886) (lf 1035923583082487970))) (node (node (lf 1140957193) (lf 62125695672337) (lf 69825498701855) (lf 3309873)) (node (lf 1269787) (lf 4362575901) (lf 1071984270166769830) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 179227241021511) (lf 140203907735787) (lf 117660227125306)) (node (lf 1400875) (lf 5570600981) (lf 3350935) (lf 1400875)))) (node (node (node (lf 1335443) (lf 59926403964965) (lf 123709622509769) (lf 3227927)) (node (lf 3422740499) (lf 7084346957107568115856) (lf 1585320401323032608) (lf 3408193)) (node (lf 88521223397517) (lf 96114251522628260181950494) (lf 1925227) (lf 3391851)) (node (lf 6644129827) (lf 8560262142083443753096) (lf 141303419363505) (lf 6644129827))) (node (node (lf 40134926082057) (lf 4228259887) (lf 14832853147) (lf 3178785)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 9445746397715736690848) (lf 3162443)) (node (lf 6375596059) (lf 1581121) (lf 7315742765) (lf 3506547)) (node (lf 56628003282983) (lf 15906480325) (lf 2089087) (lf 56628003282983))) (node (node (lf 112711552868493) (lf 16040583343) (lf 6241755165) (lf 3522857)) (node (lf 18143619751945) (lf 11584834533905444192282) (lf 1603338648525766692) (lf 3539285)) (node (lf 35736342749209) (lf 1613893) (lf 1957999) (lf 3441023)) (node (lf 22542605918217) (lf 132505178579145) (lf 141303419248833) (lf 22542605918217))) (node (node (lf 3288473609) (lf 62126769446929) (lf 12913288357932669026334) (lf 3424567)) (node (lf 50029859659795) (lf 35738356244535) (lf 7584161895) (lf 3440993)) (node (lf 123705863954589) (lf 15436677319) (lf 140203907735727) (lf 1753174)) (node (lf 32438747488291) (lf 186922480205844) (lf 3547567) (lf 32438747488291)))) (node (node (node (lf 2483101701) (lf 90673421238059478307651596) (lf 123159866687688) (lf 3424537)) (node (lf 1677893651) (lf 3691405331) (lf 123710025212065) (lf 3522881)) (node (lf 87971467575436) (lf 140200686117039) (lf 7449960547) (lf 3285391)) (node (lf 24741763391523) (lf 1925325) (lf 9445818464107209818288) (lf 24741763391523))) (node (node (lf 110510650499205) (lf 7449468971) (lf 6510321755) (lf 3522851)) (node (lf 10256777044239291965458) (lf 1581239) (lf 811043) (lf 3293515)) (node (lf 86441664369572614550798358) (lf 35738221944865) (lf 7584194637) (lf 3187075)) (node (lf 10846928735012546469922) (lf 15906480269) (lf 210015244501054) (lf 10846928735012546469922))) (node (node (lf 253969) (lf 35737416622125) (lf 123160135155868) (lf 3326251)) (node (lf 1261025489527685128) (lf 104466155389082) (lf 61029808136231) (lf 3490135)) (node (lf 35736342732825) (lf 5167947781) (lf 69826572574767) (lf 102264782405656)) (node (lf 57727649128485) (lf 123709085524113) (lf 3187075) (lf 57727649128485))) (node (node (lf 5436219409) (lf 106114751783085) (lf 140202833862875) (lf 3359035)) (node (lf 102815008792731) (lf 35738356211759) (lf 57731273269289) (lf 3375461)) (node (lf 123705863938201) (lf 40136939708425) (lf 1080995317913796782) (lf 1966192)) (node (lf 10994736874783114616866) (lf 52232641372183) (lf 3195149) (lf 10994736874783114616866)))) (node (node (node (lf 13221568645) (lf 130303739125901) (lf 1794139) (lf 3195163)) (node (lf 1946329093) (lf 1499191) (lf 141302345474265) (lf 3227975)) (node (lf 120956816408716) (lf 140200551866551) (lf 16040960235) (lf 3408241)) (node (lf 3020234789) (lf 6241787981) (lf 811059) (lf 3020234789))) (node (node (lf 900812294652502148) (lf 11879702699) (lf 6510321741) (lf 3260711)) (node (lf 819742003801809042) (lf 1581209) (lf 7047241797) (lf 3244369)) (node (lf 12819095707) (lf 11806208975238779502624) (lf 7315497005) (lf 3416479)) (node (lf 127005338443943) (lf 53331750395921) (lf 140754603065566) (lf 127005338443943))) (node (node (lf 1433745) (lf 26941055115281) (lf 53332690034775) (lf 3457325)) (node (lf 14563877015) (lf 33539064438813) (lf 13208364209916567142438) (lf 3162463)) (node (lf 35736342700049) (lf 13691822212) (lf 13503521126143666995246) (lf 131952670539816)) (node (lf 10920940888539839889416) (lf 712787) (lf 3260675) (lf 10920940888539839889416))) (node (node (lf 10805715081) (lf 97318390276241) (lf 140202699612375) (lf 3195197)) (node (lf 120409073901723) (lf 69823350956063) (lf 62129453998121) (lf 3506533)) (node (lf 123705863905425) (lf 12101532530700077006856) (lf 13577312605488510992432) (lf 123705863905425)) (node (lf 102815948431523) (lf 1540278906820018198) (lf 3211535) (lf 102815948431523))))) (node (node (node (node (lf 286739) (lf 1053937981860438178) (lf 118761685827734) (lf 3358995)) (node (lf 1204243) (lf 132504104607913) (lf 1843297) (lf 3326271)) (node (lf 85837127663781805736280084) (lf 69823216705567) (lf 131957033582760) (lf 3457383)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 141303419363565) (lf 2617548835))) (node (node (lf 40133852209157) (lf 129754184654988) (lf 6107586587) (lf 3391773)) (node (lf 47830433718291) (lf 1396149973036711958) (lf 8302034753247350751392) (lf 3457353)) (node (lf 6375612447) (lf 7084410014100092207262) (lf 7584194667) (lf 3359091)) (node (lf 30239321546787) (lf 14832771277) (lf 25502122044) (lf 30239321546787))) (node (node (lf 95117487743109) (lf 16040452267) (lf 6510321693) (lf 3424553)) (node (lf 18143619768341) (lf 11584834534455804051498) (lf 7315431461) (lf 3424597)) (node (lf 1318945) (lf 17248559295) (lf 131957302050988) (lf 3359103)) (node (lf 1035927981531660455) (lf 12396644407632368042000) (lf 141304358904033) (lf 1035927981531660455))) (node (node (lf 3288473613) (lf 35737416572945) (lf 69825364451415) (lf 3277107)) (node (lf 32437673631771) (lf 4094009373) (lf 127558852591782) (lf 3342687)) (node (lf 87046201075363972919820304) (lf 179227241136199) (lf 132507192090799) (lf 1523770)) (node (lf 32438747504683) (lf 6241689621) (lf 3449251) (lf 32438747504683)))) (node (node (node (lf 10872832132) (lf 59926672416781) (lf 123709622509721) (lf 3277079)) (node (lf 82814444134824463330082835) (lf 8855301943827497287824) (lf 123710025212121) (lf 3440961)) (node (lf 121506840682651) (lf 106115691405487) (lf 7449976939) (lf 3457387)) (node (lf 87650737709102135901454371) (lf 876635) (lf 9445818464107210014928) (lf 87650737709102135901454371))) (node (node (lf 9740205152083120300036) (lf 7449485359) (lf 14967070875) (lf 3359011)) (node (lf 47832446984211) (lf 12819292327) (lf 9445746396616225063072) (lf 3195211)) (node (lf 4228112407) (lf 35738356260913) (lf 7315742765) (lf 3539315)) (node (lf 56628540153895) (lf 13758931085) (lf 69826438225983) (lf 56628540153895))) (node (node (lf 95118293049477) (lf 8781505959783715651750) (lf 123709890977949) (lf 3195179)) (node (lf 10330320810210796666888) (lf 105015911211163) (lf 1603340847549022244) (lf 3359063)) (node (lf 53328528793625) (lf 5167980613) (lf 62129856929895) (lf 3473791)) (node (lf 26940786663433) (lf 114912724066449) (lf 141304291786944) (lf 26940786663433))) (node (node (lf 5435957257) (lf 91882494582086001678942224) (lf 12913288357932668993566) (lf 3473719)) (node (lf 10404224882845128286226) (lf 35738356244527) (lf 7047274569) (lf 3490145)) (node (lf 123705863954585) (lf 15436792007) (lf 140203773485287) (lf 1835104)) (node (lf 58827026554915) (lf 1531274456344330260) (lf 3383707) (lf 58827026554915)))) (node (node (node (lf 2483134469) (lf 90673421238057828838834188) (lf 123159866687640) (lf 3473689)) (node (lf 1946329107) (lf 3959840803) (lf 141302345490649) (lf 3547567)) (node (lf 990879889489084556) (lf 140200686117023) (lf 7449960491) (lf 3309935)) (node (lf 2751766563) (lf 1925339) (lf 9445818464106941382832) (lf 2751766563))) (node (node (lf 110511187370117) (lf 4228243495) (lf 53332555816989) (lf 3309861)) (node (lf 118207768879251) (lf 1499305) (lf 7181492323) (lf 3342667)) (node (lf 12819112095) (lf 11806208975238779502624) (lf 7584194605) (lf 3219847)) (node (lf 10847144907794660253730) (lf 1712209) (lf 1720444884026638398) (lf 10847144907794660253730))) (node (node (lf 385041) (lf 35737416622121) (lf 121510666272924) (lf 3375405)) (node (lf 1261025489527668744) (lf 12550750362) (lf 13208364209916567371846) (lf 3539287)) (node (lf 53328528777241) (lf 565253) (lf 69826438324327) (lf 1245208)) (node (lf 57727649128457) (lf 132505178546321) (lf 3195139) (lf 57727649128457))) (node (node (lf 10805715085) (lf 132503030849709) (lf 140202833862871) (lf 3391803)) (node (lf 102814874558611) (lf 35738356211743) (lf 7584161865) (lf 3391845)) (node (lf 106113677893777) (lf 44535120453641) (lf 1144045712696983726) (lf 2080894)) (node (lf 10994736881380318609451) (lf 1540282755446358086) (lf 3244301) (lf 10994736881380318609451)))) (node (node (node (lf 13221601413) (lf 96768634470540) (lf 6376104027) (lf 3244315)) (node (lf 10182728842672787832836) (lf 34638307680279) (lf 123709890961569) (lf 3342663)) (node (lf 120957017759884) (lf 140200551866543) (lf 15906726059) (lf 3441009)) (node (lf 2751766533) (lf 7315529805) (lf 679987) (lf 2751766533))) (node (node (lf 1155085) (lf 11879702695) (lf 794717) (lf 3309863)) (node (lf 963857191877664914) (lf 1384601) (lf 7315677253) (lf 3293521)) (node (lf 14966579355) (lf 1441187619047604256) (lf 7315497005) (lf 3441021)) (node (lf 127005338427555) (lf 62128917192777) (lf 140754603065534) (lf 127005338427555))) (node (node (lf 1433759) (lf 62125695672361) (lf 69825498701915) (lf 3522861)) (node (lf 14563942553) (lf 4094124077) (lf 13208364209366475784230) (lf 3211615)) (node (lf 53328528744465) (lf 1630279) (lf 13503584177088541540398) (lf 1376296)) (node (lf 10920940892388331929608) (lf 745555) (lf 3285391) (lf 10920940892388331929608))) (node (node (lf 11879456905) (lf 132503030833321) (lf 140202699579551) (lf 3244349)) (node (lf 120409073868947) (lf 34638576148527) (lf 132506789404873) (lf 3539301)) (node (lf 123708011454617) (lf 128106595147973) (lf 13577312605488510795824) (lf 123708011454617)) (node (lf 129205167038635) (lf 1540282755446259734) (lf 3244303) (lf 129205167038635))))) (node (node (node (node (lf 141839281831940) (lf 1417261) (lf 999917878962077846) (lf 3277077)) (node (lf 1543675923) (lf 132503030800529) (lf 1585320401457348688) (lf 3350935)) (node (lf 85837127663780156267462668) (lf 69823216672815) (lf 128108541313192) (lf 3539303)) (node (lf 2886000675) (lf 8560262138234951729288) (lf 132507192107217) (lf 2886000675))) (node (node (lf 22541666230281) (lf 3288719403) (lf 12765570287955625000986) (lf 3522845)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 9445746397716005191840) (lf 3490121)) (node (lf 2080595991) (lf 9371810785588483047582) (lf 7584194667) (lf 3391859)) (node (lf 56627600613411) (lf 15906513101) (lf 208914457788476) (lf 56627600613411))) (node (node (lf 95118293082253) (lf 12819226791) (lf 761933) (lf 3457321)) (node (lf 13745439023113) (lf 11584834534455804051482) (lf 1603340847951921220) (lf 3473749)) (node (lf 18144022470681) (lf 141300197744801) (lf 130307833036972) (lf 3383707)) (node (lf 1035927981531652258) (lf 12396716465226405969936) (lf 141304358904001) (lf 1035927981531652258))) (node (node (lf 5435957261) (lf 62126769446953) (lf 69825364418591) (lf 3359031)) (node (lf 32437539397651) (lf 11658630518499585654812) (lf 130857387475110) (lf 3375457)) (node (lf 88521357631641) (lf 127008023060679) (lf 140203907735783) (lf 1572928)) (node (lf 32438613270563) (lf 186923151409220) (lf 3482023) (lf 32438613270563)))) (node (node (node (lf 1089541) (lf 90673421238059478307651620) (lf 119311441666201) (lf 3375385)) (node (lf 10403111059) (lf 3959873587) (lf 123710025212113) (lf 3473729)) (node (lf 121506572230797) (lf 106115691405471) (lf 7315742819) (lf 3211631)) (node (lf 11476983971) (lf 181426532859980) (lf 9445818464107210014896) (lf 11476983971))) (node (node (lf 84122371432581) (lf 3154468903) (lf 1810525) (lf 3391779)) (node (lf 47832447049751) (lf 12819292311) (lf 843875) (lf 3244363)) (node (lf 6375596055) (lf 35738356260897) (lf 925805) (lf 3252619)) (node (lf 56628540137507) (lf 15906611405) (lf 210015244632158) (lf 56628540137507))) (node (node (lf 112711552835717) (lf 1450033) (lf 123709890863261) (lf 3244331)) (node (lf 1261025489527685140) (lf 12752216234) (lf 1603340847951675428) (lf 3408215)) (node (lf 53330676293663) (lf 598085) (lf 69826572574827) (lf 3506559)) (node (lf 57727112241161) (lf 132506252353741) (lf 141304291655872) (lf 57727112241161))) (node (node (lf 3288604689) (lf 91882494649641645491191824) (lf 12913288357382577635358) (lf 3506487)) (node (lf 10404368998033204142098) (lf 35738356244511) (lf 7047274537) (lf 3514795)) (node (lf 123708011454623) (lf 1646665) (lf 140203773485231) (lf 131956831289446)) (node (lf 58827831894059) (lf 186923151294484) (lf 3178761) (lf 58827831894059)))) (node (node (node (lf 4630618117) (lf 90673421238059478307602444) (lf 119311374549144) (lf 3490073)) (node (lf 1946361877) (lf 3959840787) (lf 141302345490593) (lf 3162439)) (node (lf 120957017759898) (lf 105015911309487) (lf 7181459499) (lf 3342703)) (node (lf 3020202019) (lf 15705260236) (lf 9445818463007429755056) (lf 3020202019))) (node (node (lf 110511187435657) (lf 7449468967) (lf 761947) (lf 3211559)) (node (lf 100615985488019) (lf 1499289) (lf 6913024035) (lf 3178833)) (node (lf 14966595743) (lf 1441187619047702576) (lf 893005) (lf 3375485)) (node (lf 10847144912193109418018) (lf 62127843418185) (lf 141304358756543) (lf 10847144912193109418018))) (node (node (lf 148437157003280) (lf 62126769446959) (lf 123160135041180) (lf 3391789)) (node (lf 10805780631) (lf 35738222026781) (lf 13208364209916567371814) (lf 3359067)) (node (lf 35736342732817) (lf 112713432342661) (lf 69826438324271) (lf 1277980)) (node (lf 10920688686960707141640) (lf 132506252353681) (lf 3227907) (lf 10920688686960707141640))) (node (node (lf 11879456909) (lf 132503030849705) (lf 123710025162911) (lf 3440955)) (node (lf 120409073885339) (lf 69823350956087) (lf 7584161833) (lf 3424613)) (node (lf 123705863938193) (lf 57729259986953) (lf 1974385) (lf 123705863938193)) (node (lf 10994736881380318601250) (lf 12617996332616565440534) (lf 3326221) (lf 10994736881380318601250)))) (node (node (node (lf 107761535877253) (lf 129754184655018) (lf 6241869907) (lf 3277083)) (node (lf 1237015) (lf 30239992635415) (lf 141302345474257) (lf 3375433)) (node (lf 1302559) (lf 140200551866527) (lf 16040943787) (lf 3457393)) (node (lf 3020201989) (lf 5436448781) (lf 203416228479026) (lf 3020201989))) (node (node (lf 24740957921293) (lf 12819243183) (lf 6510321693) (lf 3326247)) (node (lf 963870386419859607) (lf 105565331456152) (lf 6644342821) (lf 3342673)) (node (lf 12819095703) (lf 1441187618913386528) (lf 132507057873069) (lf 3473789)) (node (lf 127005875298467) (lf 53331750363153) (lf 140754602934462) (lf 127005875298467))) (node (node (lf 11678236816) (lf 35737416605713) (lf 69825498701911) (lf 3178801)) (node (lf 14563877001) (lf 4094124061) (lf 130857454854342) (lf 3244383)) (node (lf 53330676293657) (lf 56630687899719) (lf 13503584176538450182190) (lf 1409068)) (node (lf 10920940892388331913224) (lf 679955) (lf 3293443) (lf 10920940892388331913224))) (node (node (lf 11879587985) (lf 106114751766673) (lf 1008928926708973726) (lf 3277117)) (node (lf 981871590655615122) (lf 34638576148511) (lf 132506789404841) (lf 3359079)) (node (lf 123708011454609) (lf 119311039013063) (lf 13577312605488242360368) (lf 123708011454609)) (node (lf 102816082649251) (lf 122060287959238) (lf 3260687) (lf 102816082649251))))) (node (node (node (node (lf 1335429) (lf 59926672416811) (lf 122060220711062) (lf 3211543)) (node (lf 1812127763) (lf 132504104607889) (lf 1585320401457348640) (lf 3375425)) (node (lf 85837127663781805736230924) (lf 69823216672799) (lf 131957033337000) (lf 3359083)) (node (lf 6644097059) (lf 8560262142083443769480) (lf 132507192107185) (lf 6644097059))) (node (node (lf 40133852274697) (lf 3288719399) (lf 14967087323) (lf 3522847)) (node (lf 47830836387863) (lf 1396149973036613654) (lf 9445746397716005126304) (lf 3539273)) (node (lf 4228112411) (lf 9371806279240076607646) (lf 893035) (lf 3424627)) (node (lf 30239724216359) (lf 14832738501) (lf 208914457788476) (lf 30239724216359))) (node (node (lf 112710479126669) (lf 16040452263) (lf 761885) (lf 3506473)) (node (lf 18143619768329) (lf 11584834534455803985946) (lf 1603340847951921188) (lf 3490133)) (node (lf 35736342749213) (lf 1153027620231053472) (lf 131957301805228) (lf 3408255)) (node (lf 1384489) (lf 12396716473473078755344) (lf 141304358772929) (lf 1384489))) (node (node (lf 2214731785) (lf 62125695639569) (lf 12913153249393756520478) (lf 3408183)) (node (lf 50031738724379) (lf 1564735) (lf 1908841) (lf 3408225)) (node (lf 106113677910173) (lf 14362935495) (lf 132507192058031) (lf 1638472)) (node (lf 58827831877675) (lf 186923151409172) (lf 3514795) (lf 58827831877675)))) (node (node (node (lf 872488965) (lf 90673421184014633310388236) (lf 123709622395033) (lf 3408153)) (node (lf 10335994003) (lf 3691405347) (lf 141302345490653) (lf 3506497)) (node (lf 121506840682637) (lf 140200686117051) (lf 7315742763) (lf 3244399)) (node (lf 11409866915) (lf 1794253) (lf 8892402629997261095088) (lf 11409866915))) (node (node (lf 92918464454789) (lf 4228243499) (lf 6510321755) (lf 3457315)) (node (lf 10256777031044749778962) (lf 104465886920854) (lf 876643) (lf 3260747)) (node (lf 6375858207) (lf 35738356162593) (lf 7584194605) (lf 3449251)) (node (lf 56628540203047) (lf 14832738445) (lf 210015244632126) (lf 56628540203047))) (node (node (lf 112711552966797) (lf 26941189365801) (lf 123160135155916) (lf 3309867)) (node (lf 1261021641035644936) (lf 12752216218) (lf 1892455) (lf 3424599)) (node (lf 18143888220177) (lf 630853) (lf 69826572574823) (lf 3539327)) (node (lf 26940786647049) (lf 132506252353737) (lf 141303352131776) (lf 26940786647049))) (node (node (lf 5436088337) (lf 97318524526761) (lf 123710025195735) (lf 3522871)) (node (lf 10404369013426501148690) (lf 69823350956091) (lf 62129454243881) (lf 3539297)) (node (lf 88521223381137) (lf 44535120453701) (lf 140203773452463) (lf 1884262)) (node (lf 10994520702001000833058) (lf 1761367) (lf 3178765) (lf 10994520702001000833058)))) (node (node (node (lf 4630683653) (lf 97318390292621) (lf 123159866572952) (lf 3522841)) (node (lf 1677893637) (lf 11289668611578869858322) (lf 123709890961617) (lf 3211591)) (node (lf 990879889489084556) (lf 105015911309471) (lf 13355938164705535475754) (lf 3375473)) (node (lf 24741763391493) (lf 5436448837) (lf 811091) (lf 24741763391493))) (node (node (lf 110512261177481) (lf 7449600047) (lf 6241869853) (lf 3227943)) (node (lf 118209782145171) (lf 1581225) (lf 7181459491) (lf 3211601)) (node (lf 10671579287) (lf 1441187619047702560) (lf 892973) (lf 3391869)) (node (lf 127004935774371) (lf 62128917192781) (lf 140203773386943) (lf 127004935774371))) (node (node (lf 1302673) (lf 35737416605737) (lf 1826911) (lf 3440941)) (node (lf 10268893321) (lf 4362575931) (lf 13208337187768711561254) (lf 3490139)) (node (lf 53330676293661) (lf 13691846853) (lf 69826438291503) (lf 126455112319016)) (node (lf 10920940892388331929636) (lf 1008921229187940496) (lf 3252619) (lf 10920940892388331929636))) (node (node (lf 14026940557) (lf 132504104607919) (lf 140202833862815) (lf 3522875)) (node (lf 102815008776339) (lf 69823350956079) (lf 7047028777) (lf 3457381)) (node (lf 123708011454621) (lf 12101532526851584983048) (lf 62129856716849) (lf 123708011454621)) (node (lf 102816082665643) (lf 1540282755446358038) (lf 3162383) (lf 102816082665643)))) (node (node (node (lf 1122313) (lf 1062946280693907596) (lf 6241869851) (lf 3326235)) (node (lf 17044108140563) (lf 34638307581975) (lf 123709890896033) (lf 3408201)) (node (lf 2214846487) (lf 140200551833775) (lf 130857723322538) (lf 3482023)) (node (lf 10773096719422698307588) (lf 6241755205) (lf 25502253148) (lf 10773096719422698307588))) (node (node (lf 9887797112474236461060) (lf 11745452199) (lf 6510321741) (lf 3375401)) (node (lf 963870386419851410) (lf 1531963) (lf 7315726405) (lf 3375445)) (node (lf 14966579351) (lf 12953575601) (lf 132507057627309) (lf 3506557)) (node (lf 819750800968704162) (lf 62127843385361) (lf 1153061708313116862) (lf 819750800968704162))) (node (node (lf 1187857) (lf 62126769446957) (lf 53332690001951) (lf 3211569)) (node (lf 972865490711134344) (lf 4362575917) (lf 130857454854310) (lf 3277151)) (node (lf 53330676293649) (lf 179226167279687) (lf 132507192090855) (lf 1490998)) (node (lf 1044931881915957384) (lf 6241804309) (lf 3326211) (lf 1044931881915957384))) (node (node (lf 14027071633) (lf 132504104607917) (lf 1144037465621479582) (lf 3326269)) (node (lf 1286173) (lf 69823216705591) (lf 128108608430249) (lf 3408231)) (node (lf 8264866511433774596240) (lf 128107668906121) (lf 13577312604388730732592) (lf 8264866511433774596240)) (node (lf 129205167055019) (lf 999917878962077846) (lf 3293455) (lf 129205167055019))))))
set_option maxRecDepth 524288 in
private def p2264141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc33c45f18e6617c22fbc7310bed1a5639886d88d271cc434a418b8d26062a098c6930261192634986488cb71a4c32d46318e5e18c2350c72f0d4118be39c862e8c571ce431545fb8e7217ea339c7390ce5189e37686268da31bb436846a58dda1a92316c71f0c5917fe38f85fe8dab1c7c38e46b18e3e1c0a351c71f0d45145e3a28516884b1d1421246038e8a180a045c74501151676394859c8cc71cac2ce46318e4e1672317c7250b39145e38385168c5b1c2c28b462b8e12145a212c6d50849189e36b8424871b1ac41c642978cc60a5a0c5c6310315180e315818a8bff18bc0c545fb8c5a062a098c6270261022e301808a80ab17fc02a45f78bee01522eec5fb00a900162ee80048bb3176400245df8bbe00123c7c4ed0f1d2036146880c838b08fc0e2486f848621ba453c54f102922961ec80a907ed17f62fe80549147119c3e3c38d0f8e1b6a3b0c0a90ec1174e2e9800491430d341bb489f8356076233bc6930ced19c63a286708fbf01f43ef45ed8e8a17b2139c28104e60172363c1f90599186e01a86c68bab03b400285d50c351aae1c685590d561ccc386489d8596086a1d7c3ad075e087a44dc4730b81214642885a2913307ec166489787460eb42c8489588ca118c3e448938b5e167c2a485210b21224643d83e4911f223c02a436f890a0dbc1f9488f8bee1cc4314440586ca10122fec7110bf9223613f81730d8d222e1d6844e911310a416746c787a61b1a443c045022122161738346910713ec2b2859288a703fc22948818ac214f42c8487f86ca0ff243ec2e7059921ee2cb83e1099121e6059840090ef0f641f34875884e0ff2439c3a707460e02190c2e7106d0c7e18f832100b921c61ad845587b20fe2228c455071e1142437c51d040521b60fc821a90d707e40c7486981e60452433c56509f6137a432c73b0b3d218e05480ce90c3028406746cf8aca13722f1c4870bc61b3a42fc4430b451ace359838c90bb0684157485b81a21e1c19e4859895a13b4418884b098d12ce25984b50efd215e21d83e690ab02940508784906b0b5c41a4849869a2122429c5a510a3203c1f3484f834a135a3f3c5a10f7a15fa3f0c0a905451dee13e827100b9197632e80548def1314322c7e70ded18563f086148c2f14b42d046118e5e18422f4c5e90c2d17e62fc80548bd717ac054877a8bcb1794322484d80aa1ad439885f68c871cbc321483f812a20fa3e0c7c109111ea60d0835b09c50b5616a87a88d5b1ab41c647a982a20cda360c7a90d81212e3798640909312b42624847869a13cc26648458992165c1f44843869a1f6a420c34d07d920fe0a9883d8052034a357c19703b9176e1c685db0d5d20ee027822290731bb430a47878f0e184241bc1ab05411fd63fa85a0906b0ba4419c5a10f2a0cd2418c4ed0356075a365c7450d951a0602a83090bfa1c44340482f8abe1372416c46f07f920ae17a83348f4f1e9c33848298f121cd213ac27500b9209e2b2882586ca1372411c28704ee0172354c3d300b917462e886a90719208615182a1015606bc0d68784903f0f042bf481d859e10ac2e0481b85ea153c277877880d301a4033833a9033142c28884c488ff04ec215847e902f0f641fb4815895a1352409c045100520463ca8338901f1cec361c72f0d85203617f82a29007200c02e80f1062e0b3a401c1f71005202e1ed843507d520261b28406900f1aac1c64805851a0ba41624803862a0b32400c31b063a01723ffc1a1031d1ff623985bc8ff707e416947e586161f923fcc45d0b611fde16782d30fdf04cc3f7426f84de01723fac5b10fe71d0c39a47cd8876122237ec7cd0df91fc60fc821c8fdf090402e46238e72188a3f6c5210b1d1fae1b284028fd314dc2d04659842a19642d047e78e3e1cf23f2c30d00b91f8e37b871f0d891f86376873e8fbf08f4099805c8c4b17a431246598e7a1c7c32c47dd8e321bce39c86f28bc7178c37447db87b20fa23ecc36509c51f5e30386198e66186232ac7390ca9192e399864a8deb1cbc37a47d585761d6a3e9c40d0ed10a0e14185928c731c4431c47d18e861b923e7c13b01f91f363a287168f970bfc2d846658cca1d1430647c980aa0e342fc87c78e661aaa3e2c79506791f0e24387c18d1e1bae37686ea8f7f121c39bc7370e721b9a3dec7930e311eee3a187168e031cbc380466f8bd219ba3dcc43d02ae121a3a1c7450e851ede380872f0e911ed609b808d01711ece22e84868f63054419e47af8e9219a639786688f5b1d243d5c72f0d9d1ea639c860e8e4716742d187230f4f1d1439a47a5888e168a2f6c7230b3900ae02a802b0bee1cc42f647a381e20b3a3d0c42d0b3d1e7e02282228c031a6c2f0c0550bc218023cec443090d1b1e0228080838b06340e245e78bce1b1a3cdc15d0f2d1e663ca83368f2f0cdc2d187958d121e4e39c87368f230f54253478f895a06640d584c709aa1e36378878b8e8a1bf23c4c7450cc91e1e397868a8f0b001402a85d30e6617e22f9c1070206010407285f30baf00142eac5d70ba91e0e38f86f68d2317a434847818e721b023bfc005071a175439686ac8efb0f5414285928ef71994151465d8bee1cc432e416982ea05a402e4779835613543bbc599054102b6056845f05e61dd61fb859b054511061db8441091111662198459090d) (ReplayFast.packedGroup 6 0x279e4d182a493cb231c2a787ba93c7098c0af833c93c31ac436249df85ee0be43e445258a4a1682385c70b0b4127762a8854d0f911efe3df85a293b7149c3e449d9866e1e1c06849d782a61e72351c6a306f1229e27488a693ab168417a879893a70b7c19a49d18aee16ba4e7c6690e921fe24e6c5f70bde00fa4e5c3d907e5272648381ee91530f0445449c781521f842cd83f6938b165c26543fb86b60fea123c247064515f62cd892887770eec27c857c938714bc2bc49c182ba0cea4dfc2a50cca033a4dec3d907ce0fcc4ddc7810d9926e612b89a0936f05441f386c1019926d61fb88d1019926ce0a980cc9173099445c49b18c621cea4d7c2f3135b053419b49ab8f2a1682123c245048e16ea420c3d907ba135c2e9869706bd1f8e1a684f710821f8c266497d81e60b3a142c7e112fa229213ac28504e918060818107024e01042f885f889a7135426981a90c020d7a4d4c6b10cd5258e2948962934f029c0518784934b066412d852f10b1268e14782910ba526860cc88588bc7178c452499f8f8a169a4cec56d0b75266e2d087bd0af1266630886e8932f234c29b89958f061cf42d0499388ba16b246dc6cb0e860fcc46d85ac91eb10ec2d1873b0dea1b0c39a834d09ee21044c5898307ca14d4293859b07ba21ec35988f50336177a4c8c095088e259c4ac498f84b22152469c53711a5263636080ce93170d3427b8989898a165c1f24987858a021c287c2c3058a143c076861f0d65261604a81511079260e1ed8435130325942d1497f8a66096c3f3497d8da219b205bc0b70fd525ee21d89670b3d1a8e35186c48f6309943d847cd8782056c3e6497981c60514081497782a61f324b8c52d09ea00a41a6897092eb10ec1ec845d10ae0fdc061848692e70bfc14687f90f5e1f824b8c43b0776167c1bc896f8d421cea3cdc43b0f3525b614682ff106e1ebc463496b85fa0bec2ee49698f26168a4b3c73b0d860fb24b2c73b0d860f92492c5c31249258e25788d292c3011408d45638ac616424afc11f025a121a386c70d0ab1257614984b10c5d0a5614a83dd0c5d256e11a822b03ad256616e87a492af047c0674955895e131248cc28d014a24624a9c5610b71254635684b10bad253e04e835b080d253612b894b82ba0cf24a4c25305ee0cd24a3c64b0bf1251627d81bd09bd2116379878106a6066c4224943851a20da4a0c2ff0b5d0b2617f82c884db1984136493f8c3203b249ec3db07c924ee2aa85ae9273098c0ac833c926f052c05280d0926b04941624933888a14c42cf493184ce01bc2bf492f85fe0a82483c4b1120d24b649585d70d5f0084357492b8322068c0eb492985421cbc151492782b21772492c4730f220c7c2df49238042066c0ee492183ba060c0ed491f8a2607c248ec025036a076a46ec8dd03b5246e1068211032e00fa48cc2fd0545245e2bc857f046a213642683c2922b115c2d8491384b20772488c025029e034a487c03f041d24361e784a6921709341a34909860e0c142fc49078326131a42ec2e710b92416012815901a5240e217848692030e641cb83ec8db31acc2ef82930db123fe36b839f87ce0e7c1f448fd82920bb419b48e591f22394066441b87b6106c1f348fb87b610bc22d842491cb04b447248f98242048c2d84163911e058a47bc46111c923d60c984b110f617b2479c30111e315442d748ef87d20d4c2e948ed8a92137a475c6310e9118e6174828d066e1a1c3c486710e86203415082c3058a23ac2d885af0142029411a8185084203b40d986390c3923ae17788c691d318dc0da48e787b610bc1f345238a9a148c2bc48e5860616c2471c1d70342137a470c05b00ae0a2a3ddc7bb0af10b5617782d491bf0b9c2a485ba8ba30854106803f03ce17442f748dd8342027415748db86b6152426e48d985ee0be42ee48d7878a174435a483f812a10f441f860f0f02210246ac2ef0ff1234e0cc84c691a31b2c30647dd8fba15e2467c095087a0f9a466c42f08721aca465c3b3094d23263758488918f153c2d7462981520f64333866d0f0220e436883e7019e0334452841b004a048c0b184690d2a18a2462c5dd0d320d82460c1ab09da2302461c6a10e35230625684d6917f01542fe864f0c3a07c407682c8917b116c23087c8917700940ad80d2917300a427c81dc916f034c066802510a912d60f284b50c0522d601081d8916715243c7408b87ba0284045403d84b200f410a48b187ba0f9a457c1a70aa20a843d785ae915b14bc42348ab8a260154389855891530edc3e448a189ee2282403c35b07fd1d163a185ae8e730bfc146880d0e5e0a82399c5af0a921392397c1a70e5d1c7e17d871e8e63078c3c2472f83462152396c66d0da20fe2395c25b0afd1ca60d1819103b11c9e30083628e4b06640ee471f851a069c15040bf826e023405f471d808a086a388c3d50b8612aa385c2550a4a1f22384c3d50b861652383c5e10dc51c0e44c83948ddb086400e468584e209f434246e1895e17b236cc4b10bd91a163f2805d01e20b4207dc0fb0015177e34285de8d071a14341467f8d0a19fa328c6850ca118f6342863c8c3f1a1430f45f58d0a17d21c6c6e1071901563708054800b1b8400246bb8dc21aea2ecc7110bb118de39686368c131cb430446998e5a1a6236bc733100d174e39985d28cf3)) (q (ReplayFast.packedGroup 6 0x57c44743bb8eca0db4282875b06da0da415a83bb08ff0bd43af43bb856a0eec2788771069a12b440d86f1099206643ae84070b9a115c23f843b05ae044408a8a2b14421d8a40dc74312290eee2a783bb0e2e1e243c5881b0ebd2b2634f8376957f14041e98386957703c455f48d992922aec19b88d906792b1e25684ed11a5240e22d8902958b18c433a469588ae1efa0b2c1650d29245648a8406958709cc1114ac1866a0cdc1318160957f05940884abd80ce0582443c0f3110e0172511c15705c2288a4a3c94703e1236613188d89577051c0aa85dc957310bc36b49ad85f226b24e5c45d13952ade0c985d6956b177446c825306752ace0a68486930f19142664935926a261a558c0f3011d2abe16682cf03ee03c402e4aad886a17421d2c3a507292aae1438594874f0e9c2274a0189fa2802536ca6d0eb92aa623c85b8954f0bc412a83348d2b05bc02e461b850205bc30d41bd837a138a2f7c6950bdd2a9601a805c877709941dd485d866a21740ea4aa38ad61392319c1250c652a8620484a8953f0f142424a9d8aca283243fc40910fd220644083949537159427d858a953313ec367482789f6209a3ebc43b0fad11ee18f85bd0b7611ec54bc56900b92a561b483fc952704ac0684a918aca137a05cc0b907f91f5e53f88568c67021c07687d70161067e31b88d8800b0014319819e902320442d343f386ba0fca298c5310b4d2a3e0c182a49517012c08c4a8984ca0cd2224c5310892169a1ccc3990f912a160d588a695030d3429683e514ff203c2cf4a7d8962180a0c6c18d037d29ee16f8996945b27ac2fc4a21842e043416949ab83560a9a497c28d125d23a6102854491c309743e447fb935620aa3b6c29101420a92342c6730ccd09be16f843b133d070e16f89d30f2a1fa20c7c1f90eda1fec0c782cd063a288413741b789ea1dc20c7c1c311d21a140db87fb03f21db410d8221031e14fc11d88e114f51f763ee8a2c944309cc29f821e8ff707e43b682210ff60e5429e826f8ee229f40e1c76d03f20b4c078826f0d8e07e40c78a210556070a53ec6c705ce14b42ba88e90d0a06dc3fd81f90eda086c110818f14fe01f403d8a7d03422a045428a8902360af41d683950a322a2c06f809d151b0a9c52f86669517122c24c85b89513222c08d4a878bce191a542c42d043601f408d4a8389ea066c1a98a72950323a43af4a7d8d0a06dc3b681f914fa29fe10d818f04760a2a53ec8e90d0a016402b8a7b864a1b1a53cc64903b523a60fc81bd031d21b647488d88d0b07e43b68685043521ae05484668edb1db436341b7836e21aa137c86d04f209ba53bc52d0ee11f7e09c87df047a017403d80df055a02fa53ac36709c91db60fc80450fca20041698139100628841924759847a29d23abc75709da13d43b647578eb213a43ab4a758d0a0c92539c52d099929c63b9876b0b861dc23fdc0f50ff5211604b8844916302444584a6f86160b423eec54f0fb90e962c983a50b1929b629f853d072929ae0f182c694d310ec1f646598a6e066432c4a678b6208dc2d64a6582b6009406841ff861607fc1664a638a6e29861a6898894bf1e4c2cf4a5d8a020f5a52dc0f5059d296628d82cc94af05c44344a558bfa182c058488f943e16842d1853508621f220b0c88f02c1199633282a2936f212c423472589ee1c92476c1a111d9151e0fd853d0abe147a2a1c095136d022e048808a86df10ec2d187350e86264c36583d908ba0fcc39d86c307ca1cfc375836f0ff208dc40b812b090e121403785dd0d320d841cb85f70d6a153c1e243918a860e442a3470b84d21c2a420c597108129061708a4090bf0b7442f4a118a7e284225ac2930969022e148808a909313ac4244a338b8a28ca50bc4fb142d294e3f08a518cde198a4dbc447136d293e32481d6949b07ec16948c9876623224d9c0a91365292e3c380cc949312b427584c68fb313fc3ec46a38d460f92523c50f0e8d29161ec8a389313169439d86c30dea2622520c44302ae2902521c6450b4d290624487370b4d1bf637e8578870714cc2d040bb8766007c1c1408d811a02ea51fc52d087615e43de859e947b0bdc2ab85ae93ff14b44ff4a3b8a5a266a51cc095088e214a51bc095088e2142475c8d5051a23aa51ac2df0fd128c62968995146128ce1888a08946314b45164a2f8b3e1cec37a84cb07c21c8a516c4ad09d2131a515c6e50e6a12142cf83b30a421652154c0a905fe273c154450f8f261fa2154c28d05fe0aa209bc50f0b4102ee09b80ba945311c42de4a278abe139200cc01906b1289622388769447110c3df4a21848209140c74a1f8a4e168250ec3e90b2e1312219c43308b6121a4a8c4af12a1286e21b85a2943308ac11384d4941f05cc5074a178abe209250ac55f09bd284e1ad89ca942309ec41d46938d261ad2507c16700b91aa64418a0b0d51283623985c30b71282e2b285b9028216ea504c5690b75281e3c985a4940b050c0694a038fe616ba500c27b0b190dc629585a080570dc401549ff89d227924fec79313f710ec2d14785834e068c3c2413f9332034205cc13f017127e60ae89f78876121a4fac59b07f11f462d887d1090d27ce29381930efd27c62d787af054d27be054835d08a91eee3dd85ae93db033c4f5c091012e174a4f4c4350f91230e2bf88c306f1) (ReplayFast.packedGroup 6 0x10e43b887f304f61a3c43c80690dca1bbc37387430bd21e4c2d780d10b3e152404e852114021644203840106fa0da221cc43b0f8224cc39b84388fe71f4422e87690eba118422b85a906521734042877104f61a3c19d865d127602742038401082e14041be88928d1f1a3c46487f2938310ec0ae87d108c21e6c16b839b01360ca40e38ad3057a1d8c3ae87550ee2200c0cd81931572017c290859f0e821cec34886c313822ad2195c32b05ea252e3af87e385661d6a195c3290b52021405883a712960b7c170832b05de071c15e876305ce0b3c173875d0eaa226407a87e3072a1dc429f8ab892970be417b82f50ebe0acc3ad815d08760dbc2d187410e761a442f486c31272252c45881cf14aa03424e0c8b10bad0e9e19485a9074d02c62d48329016124ee113822b13e1224e2c985950a921484075c0eb0b5d1eb63d685b090cb025c55947ed8d0e1a243a187930b5e167c2a487ec874f02143a940b1810a173405883a70c0b0bd4159875e874f0e9c1cd8752874f1d4c0ae843b0f36181416b875d0ec61d541d386e50dde1b9c3a186910f2616bc19d859f0a9209342908a77107616442c6879f14b90e9e3ae843b038e12241d988650f821dc413d87f3074e1d1c3c9859f0a42164410e859503f607dc27e85728fe71a1c34487430f26224a3e0c7d108b61f042968ab101d71fcc2cf40b1810a02c43a980eb0eb6057412b890388760b7c3e2c7c50b4503ae3ad815d05ee0be407582e113fa1a2437389e30f62240a075c15d05ee0be421d875d01d6168c3a0873f0d221bac4a589e304ca240a075c2f50ebe0bbc3b1875502ba0bdc17c832b0fc6182c21d85f90c32240c37286e70f021e4c458859f01d614d429388fb0f91240e2f086bd0876240c24488650f920f1429388eb869a22a6475859e90cb14d456588648fc710ec29684f50b3e28fc39f85ab0dd627e2305c05f100502c604285cd01621d4a1cdc2df0f3502c63ad8ad502ba02c434386890d161a3c3a187810f26190c37589030ee210ec2d7859f116212242a4850b0a420ecc1cd85910b160e34359824d09ce1c4c491895b03ae15640d285de81632b540588299057902c64e0825304c6057405887470e9a1e4c37589030876167c45484890736276a058c15d1382094c13185b108c217f430585f90b5e1fe40588ad9087616c4230845b12f6297c3f1834f0dce24ec24440b188761184129826302ba02444f580b115ae2b66285853511792b5e2cf87410e7617a437a80d103a6241a56ac75b15a7057413289c108761a1c34487d10f821d0c3c9845b12662ac21d3c8a9074d2b4606381d491a3115446880ce9497292c19d47c184d20f043e0833a959f268c4944acd801e2732565c3970736235249dc3c50d6e1ad436b893b0bed188e12b87248c03025430786110c461e04345810707da0cf419b8949127200541d082570c012a7e2f088bd0d7a2a7a558c5af156216c2470c37111c12aee22386049573200c140879e95670084069465d8cba09aa21cc439076e1222558c46113b918ae3e489dd095e18aa1d3c3a70b5d28ae22d85b0810b02143b949cb939611524e8c3550039272e34b8360938b14dc4ea49bd86a202641f54821934620824d6c4fd0edd23ae39d88d58dea1b0c4e283e4810b0aec04248a988c22aca1d3c33b091208ac1d3487982be0cec03884889063099429687fa810b02143b540fd859a03f4169481582ae0b8419b47af9152156435587150772178204dc15701351cce4ee85ae81fb04e407e4661925e1ebc2d8460781e629341ca4085810a1d92208c1ab102910160d5892e87ff08ac2d743a780e201544e8866104d5021604281570f2e0bd404dc43d0c0902163aa875b01361e5c17a876908ba0f6421d836f0ff21f443a787470e9a05340af83310cde19243c087930da2215c1f2859f0eea021400b84c3097e03563c281d681371d6c3cb82f50136030421d83ff0b62115c1d38879080a0b5c16f87630eba063c20080d50015101621d85a311ea1cd42028766874f118422b82f50ede06ac27684ad074e19ac1fe86b106b6135a1ffc74f0e8e1a443c980db0b46167c3ae82d70a4229dc3b18411031e002c0258223157609ca1d3c4ad09da06ac1f7883713560a4404e80af07fe181c1ad89a309ae1e3406bc19b1061035606b80d5074d10163a1878906ca101404e82a703421cca3cbc2b50ebd026e3b5809b0ec9181617087968137026c15a875f0eaa10f417a82e102ae1e5a208c0b315610eee49989dc82c313c43b3409b81361daa06dc25713a502ae037816081371d943ad82b508fe26b41f784110776036406e80db056a1d7c1b684cf01fe030405583a7122a1d8c14683d908ba2354475874f0e8e1d3425787810da2272c1b0866f01361a5c21c8ab88157223c3ae409b87b2026c1a983e481370a8415181a30156174c2ec86970c0a0d8404d89bc94430a8415180ab0f0926b615a847f01b2037406d87d30ece23d4447875d074e0b5c3b189159562063c005488f84ae070a418c35309910e9e025811b0222007421483a687771dbc3b283bb0eb60dbc15a847f08ba1d7c1ec881b0c7e1afc37287350876167c24383e50662130c418481b8e8616c21ddc76f07761f4c3b343bb81b2036c1b6841106d20eec3b282b50eb61d7c17a881b0d0e1cd44d68949066e))) (q (q (ReplayFast.packedGroup 6 0x45408d87b500962452002c2b30ebe060c002859f086a24cc3af832d038e0ca4035826904aa0cc4285811d0e9e1d1c2f4866f0de607bc27f81b2823b1dbc2cf843512661d7c0e385a90b6216bc3998465073604743b48667064a1e0437981b90b9a1f643b3450b886a231c256874f0e8e17a433786f303de131427fc0a5076b0f8c066406b886a27943dd854d0aa21b5c0cf833b0d0e1a24345868d0f121bcc30886d503660e6c2bf83e300d6034a002c32d038e01a439a87410e761cf43c486cb0e861a4435086c30dea1b542d888c70b5e115c3b7854909fe15dc00283b489ff0cec465857e8273063c225844d0c0e0e5400581fb00960b4c10d81390eb106c60c78a5b059a25f40fb81fb001605a40d883948307071c2d081830ff6275439a873b0ede1e2436587430d4216bc2a48577130a0ed63b384ff104a142c3b4424b83ee092a0d8c04b036107260e48084865b097c0e141c985761d4a055c605010b1dc43ad80ab03920994034848314ee13d4196808507690cb627a89c10eaa099417382ef05ea0bdc17c886d0ec61d7c16f832d0eba2134499859f086a182c32540ab8eb601a42418a770ea613d43ab82df05ae0b843ae87630eaa0ad40b8818f0ebe0bd4055842d14ae1eae08d804b00151d5e3a988310f2d11fe49c89e90b45072623f81c90ee1153e22285350b3d072626787570f561d6c29684ad0a9e09944ff85790fba0cb438b87210e321e2c2f486f30f260724453447f92761dc4423847f13fd24ee15a8752908f09943ad47ab8a9e28ec13281828f530bd431a86870d121e243a1879312d20a9c2d78a1f088a280231ac2f510560cdc49d89ee8c5714dc3d5814913a917361a684f3143a1314048809712a1142e1ec80a9054e1ea41fc41ef80aa18ac32781ef051e061415041b3898a255425887770dae18d40d9439b8a9a277436b80a50c6a142c151419f82920e6a002c34d108e0de42628a1d004612c404880048307153c29685a11462173439a826904aa1e2c3a188a70b5e060c17a819e930b0d344c380c906f10b564c2878705a927be0ac865c9197050c46549358d0e27e23d5c0a905ea070c51a893b04ba1cd42ee87890c6e1f84285c2a7051e06ca036c2f513de1b4c36687ab0d221e4c3a48335066e16842d185b10b5e28f4036850b1269247e2eb85d50c9a0b1c118891e87e31a9c3a7837707e216c2500c2350d5527b634885e90c9224e449085f9134e27b24efc63b073126de30780ce873300a4343869d0e6a24e447e894906f2168c50f8398924f0b2c088461582a2025430a87a4923b052449344cb85ea16844ea87fb0e6a1cec0a4815904a61e243a186f50bc217e456785af0e2a0d4c0cd85590a22132a300c151088e18044c248c38e6a1d043a18691117327e42d8463b851a1e2433887430e3e0b142d785b108421aaa1ddc2c3030a06ca1dac7bb067615440a48159076a0eec21a859e810b099427a868d0daa15fc34486f3120e2a0c34586430f7615441da859f086a24cc2a680690906021435986d70d5a18f435b88b9123a0f0a1dac4f504ca01a424187410e761cf434886490d861bd436a833b120e15fc0a481591202076c02a863b076a06d245cc4f50d0e1a243c486f31506241c2eb80a105220a8a1dac7350e821e2434886490676248c0a48159159e17e2042c26509ea1eec2a8854d00520d3445c88c303260ed41df89b70b3e10d435687c90bae052404249b78e6a1d0439d87430d221a842d8833b06ee22540a48726917326dc45c484d89ea1d0439d884d0bd21bd40d08907055e06d404e86350c7627ac02a80250195213627a87410e761cf432486c30dea1b5449181db120e15fc012884d0bf211141a789eb0ba60f741f5486d8a5a09942d087410d220cf449c873b0dea1b0c32482f905ee0bd427a89070fce240443681da92030324480884c939303cc30381148157167c13287bb0aa21cd43a0873d0e861a4436a833b0afe23e4055464b85ee0be42fc864b05de09944ef89dd0a4612bc38b87190a2e1bcc4e448a38052076a435c3c30af51d2e49982f510562a9c19b85a30a4a09a40a489e88a1b06ac17a80690906228c4a48337127205242f0869b0dc6280443587350b42168c22287c90a1614342d7874f0e9619bc35889ab0ef2136c05484f106bd21ae3c4881b10d626aa500c43507b6168c39a87891356030c42848a38d0e1a243c4874310361e4c4d585af0b4602a40528553088a10d4451484d804a00a442641c9898a167c0e483e301a5181e225844d0c0d27e64a4833702462b0230ac615019927c60a88aba89df12b453d443989de10e24edc1a91459270617087b1132b1e543d241b1889a046a0cfc19f0361224e2798892930f14b41a685a10e761b0c37a8a1c92cb0b7c3ae48bf87b222fa3e0ca350a6e1f0249ac445112923b60cc820c919328d429b8199130d22fe22389650f49224e1a6852d132a29ca3f9c4ed0eb51f462d087c18e761bd442447a585c21e9239bc4450dad0fce1ec83f28d1f10d42d145cd8a9e13a451d4439833214bc3ee43a788460f74077406980d21daa1cdc1590bf10cae3c48743125e23b42d740b18d0e1e2433889351019027e2898421117d0216048809f149501a621d80b1065216a404283a702ba1734195839b0fa2115c22e89c10eb60acc3af875d0ed2) (ReplayFast.packedGroup 6 0x175c1af884e824b0b5c27684ad015e24e44a4833511fa049439a8a1f06290496036836d0bc21a6c1af86e305ae19c43c5874309a6135c2d88553034a119c21c8421058d032e036840907de0cec3b883cf05ce0bbc17a82f70ec61d7c05b876f0fc612b4288806d06da02bc27683310a1605443d28095088e1cd43a0878b0d2217a43128939067a23640818699024a0d7c06581cb09ad02de1b280b709f606f41c0838700160d5400c4105867602bc3b481050ebe0bd40548317038e04b400282f8862f04142bb80ae85f31d8c16b828d101a0a143c484650d0e18d2096c0af01520bd416f87e90c561cd43c4874509fe134415341058fc6120c19d877100da02bc17c89f1111e0fc43b182d7015e27c43b483d9020a1a1c34487430f2625742d8854f0b42287c23186ad025a0d4c25d82950bad04163b483d9015e24e44a4833711fa04140cf84ad062e10d4222832d0f910fc63ae8755079e204c0c7880302ea0a0404089c9073300c400541058ed20cec036836d015e24e44a4833711fa17842ee88c50dc61c54082854f143e11fa082c7350e761b2c3a186c308aa041405180c30526175c1a987da865b287c2a98a02862f2144391829313d50c56057854f08fd0be63b483d9015e01b41b682e705de0be417b87630a2228dc285825706621fa40cc87350e821b2c348864912720cf44628455013a031c42e424188ba0902031c063020d0b563c986168483273c3d689c6844f146c169418d8f360cdc19a814902b209442fe85e10dbe03bc23387f48273231c51e865c81df14ec29586b2816317a432488dd019d022621a83db10a101b6034848302721d8c04481c705ae0bbc3b380af06760d344c8898305661d7c03680b1029205640c687fb105614d429386870f921d0c51e80ee831b0cec16b82ef048203bc39a87e90a9e287c32e85db044e1b7c233818c81630a3416b82ef13aa0cdc29a80b080db0b5c1a6898313220cec17780a900da04b431588fd0f51090619d84ad09d61f0432e8a3d0f6e2862096c3d90d0e1a2433887430f021e4c4ae85b10b5e1f6c3f484650122025c48f408982721d8c3b380af0eb602243af82d7106213dc177834d0a1a132c4c185350a4e277a044c29902721d8c17780af0ece00a427b82d709060b541a68983073219c43a1812d04820fbc044814902b216c42d784670dba1b7c34c85fd06c6155418b85da81130b5c19b89d90d1218cc3c98845058a153c50f808905261dfa120c0af0ece0b5c27b834d13060e643a1802905de03043b4841507b216c42d7898108ae119421684450482050c25183b306f21a9c34f86910de61e4c4a4881908fd090616b82ef066e276434883f0825b0d344c1802909ee1f4451e85b10a6a149c36b86db033e0cdc4ec869107e204b423341398ece0c542e5875f038e120c19680058eba1d7c17a80af0b5200144f8827b0eaa063c0d882410272002c545804b11390cb617a80af05be28d4277832d03861cd40a4815904a21d0c02a85fd0b6216bc38986df0f8218ac2ac838b08cd172e1598315815e0c542bbc0c106520af218ac75b0b961d9c057888f0eba0cec4f885770ee20c543aa4601924e1c722e5c2e70ece1d6c2bbc51109ee02bc1a686011192142a288c2df05c2142e3ae81b10ea90c5e1a5853506ee25bc2d04315862e0c54139805d02d2011444e811089ff02a43c486cb13ea1f82277c2df1389098e13180aa8873095c1318946877712b45288836866313b427741058b5e16c42ac838b0a26144423382c307b22b12077c28d0f1219c43a1892f058616bc11a85130662156431e8714815f24ec3af8753067601a424183bb01de1d8c14682d70faa02bc3aa8105118605c42d1842d088a04540708a1f058a18ec33986870e8e22e2057c0af05ae0a3419d8abb0f4a051c0aa87350e821e2433887430d2224bc16185af1056089c4554105851a06ac41b818d0f1224d2077c93b0ebe1d4c19d877100d20eec15f87d5020a1dbc077875502e2223c3ae8547031e27243d5844d0457112c1ca41058ea61d7c3ea80690b5202bc3aa8171111e1d740c789c90f5604e40d840af85c22aec22387a5028e055439a87410e761e243a1881b0d221b0c41b89ab0b5e28f446c82910aa6182421c80ae81df01a4241833b05c22aec22387a5028e055439a87410e761d0c34886250d8616bc2d8882b045617f402a85f90dbe187438985590716144423383d90e460a444d180ef01320fac00a8104887317e41ec8821137a2252208c53509890eee3a982f50f2d0906079897d05a609040b489c8824b04940438a548737199404243518a5a2a0422285cc867715d40024331851a0eec497432586a20fb2134c74311e109563a1823f825216c20f7c3db0c4d06e612881b88393096c21c41b985be23820d9c305115d063617f866080c30184566418589da10420c1c037157d047611f818c8157055419e409f93460a8a042c151012a0332002c0050ee101ae0ac8269067500160e480ab13e20cb404281c7000a1d8c16b82b30ebe0a3431c814902b2027c3c4867100d624bc0c282c2813f1a1c39a874a80d70a343c486710e86203416282c30b6216bc47980a1013d0016055832d0eba07244f88755010a03042d483290b9601a415f82b314ee06c409c800509ce13a43b7806b02d206e412484de80d7)) (q (ReplayFast.packedGroup 6 0x29da045c48314e21dc42de85bb145211dc04540ef890600141f787fd0fc6084c2e1826514ee16843de80ee806f09d401b40ef87de07f42a4857909ea1f8a045c5690ac205a402e8051872a1134023811a802710ac3e740118022004c015c2e10ea9004e009801105be0b84173802b00a2018616681fb0d8e0b3c078897d14b6062c005875f072a012c40180610ee225c43b3803113a1018629f810480a30304173801105320b7c1708329005e0af2015c9650021004e173801105be0b840c6401185ce00440a8801302ba0632009c011065e05740ac814902a20014030802b002614dc15f8681045e08cc1ec80530d1e0dc42d384450dae014436d86530cae11a436586430d860fdc06180c70fb6076c26081d480a71d0432d88ec80270afc340822f046e0b9c3b58773042614cc045868f06e204dc36b86b30d6e17d400986550e3215e427c805281171cf436a87410cb6084404585790af613e41ce83c3002617d435e408b84261daa030c02b1295004e108820d002600fa015c2e700220cbc178802b01520b3c16680e103c214dc0ac814900c21a3c1b885a7088a1f22030c7350e821e2432d8211041a24740cf801300c2268c547402b800a05740ac8149123a067c2f085fd0dbe11ac0158533040a0b3c16680e103c2022c0c0886f04f500ae1028773059e0b3401580e103c2060404580ef0d1e070c39f408b80c21a3c1b887370b4d018639a87410116196c2eb821100260832029c053046e21aa008c01103de04bc12e8011088e0afc03081b902561852030c229088e02543a086250206041c093820b0bf218641d38a38802304bc0028011067a1a1c34486cb0caa1e4c347837105360184299826f052a0bd4028c2bf05ce0b340f08211041a1acc009805085eb001417988a505df1f1c2344295800a0cf4344865505ce0b340f08211041a004c15f82950d6601462fa868300a200fa14ac33d0d121954173868d0daa0bc417982cd03c208441068013139a01942bd854904f71dcc0fec76b11361da2030c12f0022240c13d8061025e004414d833d0d121e4c1b8868f0d16184432a8005052a07f214dc4450a76267a0fec2bf05ce0b340f086b303fa1a0c028c05300a20c220fec1fd0d650a5619e86870d96001417882f3114a02a4234885b0dbe00942fe427b80220cf434489fd05ce00143b58773042729c43fe876883fb17d4432803f0a6e0842030c94b00220cf434489fd05e60bc4002812f00220cf434487930caa1a2c2d182e7059a08143b9802b03fa0b3c308806100be072e02e80d181e21d52008c011025e095c4a5402b84260b32008c12f04ae08a412e825f000a0bcc0e581b90e6a1d0439d86cb0bd21b0c00883d9015221dc1fc83e501a2025c015401180220b9c13d82cc83731a3c0dc853b0b4d09ee10282e70e761cfc36186eb13ee17842fc84570dc611b447389eb030221bc128c5c10ee5004639f82e70bc20b3c37180e108d6070c0778010830f061c15240118ee60b9c166873b0d861d040088251012e0c92128c73505ce0b3c070808b059a17e410285d30302084e4378224802307842fc865b0bd2004404b89eb139a065410941cb85e604bc114825d04be001421a844503721d0439d85e90cb601862f085f9088a10d421d82e7059a1acc07781cb0023078410280cd01a60184109801110aa06044378773044b29c42dd41cb812e0f7c4f589a3096e18c2097c2e7025e025422387a50e8218940e5810283df265419e418b805e1d6a097c2e7025e08a419e86890f2627ec0c6412f85ce04bc0c541cb81c20b3a0e1c43503dd062e00282e7005e1d6c0c582bf0386072c34041cf88ae22920e5c18b05ce00bc3ad81c300aa193c15f81390e6a1d0439d86910bd21bd406680d310ca0a7c14d8855067a073c0e98a7d120e149c0f941398d1e06f409c41c3920a1e1c49c418b85ce062c097c12f031a06b621d87be831b142c3b5418b800a0afc0c68681031a0b9c017875b012e02440d687350e8201542fc864f038611143c289a3031627aa0e1c1c30bf227ac04b89a301221e1402a864f03170afc2588193031607cc2938a2e838717e404b8091086a0f7c4a880ca835b06b40dec4450a6a169a0d6c18d0d1e04e650f87c8805f04e43ae875504f225f40c78a5b059a002c3cf81fb005e1bb41d48394831b0b9c02f81398eba2abc3aa4137888a14c2096c29303ca0b0a01bc0370101049605b8951099227cc262410580962b0a065c9a30bd902de21a893c815f14042c9406d85420a8c0d781ad10a901a6204839b01521da2002c06906761dc403683cf015e04141f78409019602dc3af89f10eaa04943ad812d0eba00143b18a11026e1dbc1b28a17105a0e5209bc28d05ae1d6c19d87710eba09ec0368501015e27c425681390d0e1a243f687890ce21e4c14a8435088a246409b4139851a0b5c057882b066e23f40ac81390cba1d3c1128677058504b6057833b05be13bc3f481c304a205240ac819f0e6a1d0439d85e10e861a4436187150b5e06341c5843507b615642568723051e268c4f5812c824b02bc0608329038e0af205bc0cb00da10241f7833b0ee20f3c05b876f024a1f8a096c3531015049605789f1095a120c19d877100da0db444784ed07e21d8c16b81250d0e1a243c586f30f260a5406b854f0b46287c21a86ad0d32) (ReplayFast.packedGroup 6 0x1442db83190ec6022c3f180ef01460ccc0a480c90186205c36986cd0c9225744ed81da81471a1c34586cb0c860fdc0628138811b14dc2168a610ecd022e27384ed0efa1d6a028c027012a1d540ba84830aea0014112856100a1003e3b784ad004600dc3af802700b2017c3b483d90b86022c4a985bd00d20c643aa876302a2111c09988530d7e1b2429b85350bda17a4312829301a6003c083408b8ede12b401180370ebe009c02b80590ed20f642ba800508e2028c2a485610b6e0e5404682af056606843ad808b09da1d5426a89e10265028e01187690ede115c095876708e200dc3af802707aa017c2e180110b760c643b181d50eb603bc05188170da61a4406d40a389da0044093833302a2031c05186c90c92248c09c40a3814e028c27683d910ee1f6c1cf843506a604e431f86410ce21b644ae85d5134e07b416341399242076c0d489a6824f029c05184ed095a0f6434386890ce21e2c3c086f312ba21140998877158e269c21a81a9123e135201bc0230ed2120c0088005038604a405487550ec6049c22b88a50da619bc15381a1006e027e3b7856510ce29d201bc0230ed200440e18755000a120c0948763024e115c142828f07b222943668781052206d432f80a90da619bc15387930d22170c23b806b02ea016402f85750182027c04b85d7135606bc3ad891d006e0ccc216826b026f14dc2d241278b86254c2dc85bd0ad201a4400409f81520f6400888a5050a26d436986cd05220a3c3378781036a0a9c0d7819e80d701744008a08804701ac0118085802229dc3b5815d08760cdc3ca85a6804711cc0358a770ee20214011876f10fe1d9c1a684f3130613142cb8617101e0d42011c06b0ee2021453b84730906008c424876708120ff4200835b013a13a42568085098a0d3c424809f0292056409386870d121a343c587930daa069448b84d6824f004405aca890fc5027e00883370d121a2c3c98611076a169a042c0110df61bd4348873b038101ae0d680230b8611cc4a98a0d0ad211ec0348755088e2a743fe806b08120ab4200406b812a0da43b38407069a027404283ec80d305a405a822b0f21008e0dc876b08e6008c1f78069099e21fc53b875f0ee21d9c008834d09e6260c04f86890d3e0cdc553806b02921c9c09c83770e761cf406487830d86287204fc7810de61e4c09b85cc80d3008c239801114ee1d7c3b7877109d212b40348409080202740588337066a2a9c0a4819f034a1cd439d87890dea027c1a984c481630b5434440698ede1f443b3402383721dac0118a9d141a02c42a484470ebe01a43ad4023835a2a7405885c30aea0fbc3af8127004506b60dc876a8163170c50687fd0ad206b405881690ea906b62b484730b860da4203813d00ba06b43aa429b8a5a267a14ac7c3066d084e30781d38f0204ce04a8a24810b1b04042400f801e17ca034c76f012a0544008806907ce1afc36487890f161a442f487790666074c06940238ed21d7c3b1828d088e1dc4241809502a2004400283290426283454e85690ede01a419183e702661afc36480b10f1217a43b3802301a5049e093876903870f640548542824f071c2238771012a054400883ef0ffa283454e88010a921dbc02f80690a860f9c05286bf0d921e243c586910bd2189419980d3020e070c32e800f035e01b43bb812713461a5a0e1c447012a14dc429406988e600442cd81c307360da404e80690801070e008859b080e02741cd4037838611c423b805d04ea0f54388841503aa140401b85610e1209ee1d8839484df115c142425f8966135428985fe84bb249420a8711004d02c62e183cf08e62a82013c31f0161008e013802300d908be41b89a9118104a61ec80a9051a0a8c1428a530cce19cc3c082c302520b120f1c25f0a6620ca0dac9eb11dd014e29b8199042205241ec82570e761e4c02986f503ca078c563891d118a18dc0da820a8423095c00883330d121e4c2d28445042108a60a4853704ae067c2f087c90be21c5425781e71236194c32b85170dea2b1c2ad421184ae004419986890d1619543c9861110ca2ab42d2420b8d9a190456883f483fb1e642d040ef849a03bc12b859103df0e540c4c53d0eb9036e19a80db049a03bc440875c825310840948515031211a436d89eb11fd0756280877c8387243420a84a483830cdc19a8149034906e6008879a835b05a43c8844b016a15841ca41a5826e1a3c38541918a3a090c2b8418b89ea06640eb41878322069425a412f8f1a1312095c84313760fca093c4db09aa0dd41af410593d6268c0c3862e820713b45638199149e1bea077c24d04ae164429f875c816b05a422687908163170c2de85bb08ee2a5a008c00500221dca046c05d0182027404685430eaa05a4226804702250046008876305d20bb417582e70ec60b5c002875f01621d540a8809512b2111c3a0873b0e7e1a4431286c30dd6041c081887701ce02d43b581ad091211b40328706816b120c10987b10fc502c63af876305ae0ca4058876b02ba10ec3df85a308ae1d0439d85bd0b821a442f486c30b9e22c42c185890aca15a4159875b13c621944a685dd0eba175c0c082230382012c02282af001602d402e40b18ebe1d8c16b8005090603bc3b4808b0fc6041427a82650b421d04348833d0e761b0c3f389010162025c4f641058aea)))) (q (q (q (ReplayFast.packedGroup 6 0x97e1d5817d02da097a246c17d050e0d1a033c06702c5122e49782a50ec21d42244c599053a135a241c3f506e111fe1fa840b07f911f61e8817d08e50e061598409070111ee1fa85b884bf017441182af0b2505ee207817b08cd000e001825e816b0b8405a41098a5a04220f6c4f103d906c60ca81b081671034059417f890605fa227c483089d11de24185ce87af120c1eb4475890611f2228c48308a111ce254876a88e3128c3b5446f894e1daa235c4a50ed511a6250876a88cf12ac3b5417982f21daa0bec17d0ed505ae0b5876a82db05b43b5444d88de1daa225c44b0ed510fe24d876a82f705ec3b5440b88161daa204c4090ed5103e207876a887312743b54431893e1daa215c4970ed50f561ea876a87a30f443b543cf879e1daa210c4910ed5105e246876a882711d43b54403892a1daa1fcc4770ed50fde238876a87eb11cc3b543f3891e1daa1e6c3cd0ed50fc6226876a87d7170c3b5417182e21daa1e0c48b0ed50ed6249876a875717243b543a789321daa1d0c5c70ed505de0bb876a873b0acc115432b85fe0caa175c7410c920baa1cdc34d07d6165c0cf401180221fdc08a4391851a17b2181ca3305ee208c181438b844a16ea1c1c44714fe04ca1bac199115902ce15980b286e308942dc436b8fca0b3a1b4c3bf0e4d03f600481f9031e03f21b2c20507210d5611d81be81c70b64071433b88c223e424340b98172100a100c4570b65046621d84f3069a14b4100859702310646267819081b7133c06d433795221dba195c32b0edd0cc6417876e865f2a6c3b7432d95461dba192ca990edd0c5e2a3876e862b20243b74309944e1dba181c6a90edd0c06412876e85f328543b742f794161dba17ac8db0edd0bb64a2876e85d7238c3b742d591061dba163c8670edd0af63f5876e837706ec3b742b386ca1dba157c5670edd0ab62b7876e84f315ac3b7426b8abe1dba134c4cf0a09099e27d876e84bb13943b7423f89c21dba119c4df0edd08ae271876e845313743b742258aca1dba10ac4cf06d5084e26785728423133c281420b899e0da2100c43b150107962eb81e483db00a444f415b82b612220f2c67b05c9078e1e081df84ce15fa084c73f0b3d028e50780a303ee042410f41d58862167a0e2c5330e55070e12d86ae83830c1413441b98ab21c5422d84610f5e1aac21f848902b617820dac2db070505160528145019906c625881a303ca180a0d7c3530bad05263618148835b1bd40cf41a9858a1e9c2d041a58c921a4419a81d703ba04841198abc833f14b427984c480e3056c012848900e2077200dc01b07560d62059c0b30805063622181128307060c56340e3858a0b0c07180e50e61062e52387f8830714dc52140ab8a4a286c22487c90e1602aa0bac539042a0e842664159895a06ac0ac4169888e167c39f80950bce0fb20aec4f111450566331866f0549054607a811080d7200403585bd02760b3a0a4c6e90f65022e109808a820b10ec22e83d9048202a42f188a5060e0c140ad86d30d9a17e4337878110ae025c08241398c8a2b1a095c67905c9049e4d885a482331bdc2cf41138a660b8c2d340ef8a4e167a06dc2cd032216ea064c3d30b25031e181823f0589030e29b88ea816b286c19a8337028e1c2a053c7e514b1028e50781f714dd022e04a89b2810b0804166407986020b0c11885ae80d30e3c1c9854480c3096c0c5405385d2250a028c4f704ae066429b8725006f212c266402f82422a4a013c2e910be1e5440a400f800a003c3b94011823201cc08a400f801e004419480c105c20b7c16b87550eba1d8c01b8027057a1da41ec875f0eaa1d740c780c1005e0c6c18e8801017a011413c871d044607ec1658119011e044421683ad001605a403c8541003a104c1a4835703060f941ad84ff0d7d009e194800f05c20b7c3aa875d05ae1d8c01b80c1004e0af201bc299063201840c64027801e0b843aa82d70ec60b7c3ae8011018200bc18c831b10021d7c02282790e3a088c0fd82cb0a42044408c816900f210b444583ad08f21504013850103be209c0e24027882e009c200856509fa027426f81a11519003e002800f0ee5009e20b8a9480471b2c509400f801e0214007802300221dc43b48a7707b228e401386170e821a4405a40278eaa008c3b48483002200143af81e302521d743b180b10362200419a8175008a0934300400f835a170c01180c10ed20f6401b875f004e0f5400785650b7211c402880950eaa05d402984e709f61f8c1b3876704ba03bc272834d005210b40d081db150e0f92029c051012e025401b875f0b86003c2b285bb06321d8c2dc8457004e0f5402b805f00461da41ec86cf09be162c2c9877d06b60d9c0d08521049a09cc3ad836d0eba014c0cc85a5042210d4222820b0caa1742028c5c3001e15942dc8471006e1d7c01383d500461da402884e709fa13ec3ad83670ece03bc27288430052068453c86c880a300dc3af85c3001e15942dd83190ec616e422b802707aa015c02f80230ed20f642ba8011000a1b3c26f858b0b261df41ad81a10a42093403e827300ea1d6c429875d085a10d4223844503321d541088113041608a4070867314d5003e01b875f004e01642e1800f012a1d54028895300d1014600780970ede008c01b875f004e0f5402f876907b2170c008845708e2) (ReplayFast.packedGroup 6 0x1d720fcc1f90eb90a26102828884070814101422184421d7210fc21f0eb9013e027875c809b01343ae404980921d7210ec21d0eb9088e111875c84fb09f43ae4303906e26ac04e8807091107b621d87810de622445344197851a0ba443c8a2082bb0094489402f835600a40f6849302ba1ca40cb89ab04b2093c2eb802f0bb90bd628182a6853f0244430427f8fe21d7210dc9670b4907de0fb875c8413086c3ae420785b60a340d588370cce19ac33987930bca0b0c2d28209040e075a136c05504d909ee18085490b5d09ae12d89c284ab0f3c133825e84970fac24142418f26153a115c3d3006a0e220e6c3cf0a2104c63a18461060e257c12a88f90261062e2e28302827f02a44f589ca822f27ac34b40a384fe0d1a008c4e30356139c0e684f50ee213dc3b380110146045c0d087730ec60bfc1468005027e1d920bdc3d901521cb43f0413f85721d4c22e80a90fc219b436888710455045e3ae8773000a1d9415c8753062e09fc08b83cf0b2a14fc1ca84a50eaa006422380950a261da208bc773034200143b282b903161d4a051c4e30ee613d43b880050eca0eac0d081ab09ce13dc3b380110eba045c051875502f607343b980050eca0ae43a98153073a1da4054813f0f65062e082845c814700143b2827f031e028c0c582410016012c111424192fa0c341858886839f09fc41d418b800a1d940bd83170a4214fc198839505ce296a051c27f014505ee21d83aa8147028c50783450b06092a08bc4e30ee613d43b884f70ece139c00287650ec60eac0d581a1073a1da44b9810b85721d4a008c1a10356139c271877309ee1d9c27a8771021600440028765075614dc1ce87690876167c17a873480231dcc0088755000a1d9417181170ea60e743b4836f079e05ea08bc45d01e30b8c26940118ee600143b282b9073a1da410280050eca1d4c054801101e21d8c17f82db101a062c3368177079a1b440e740f186d60b4c14383d302e6165408b80690a3609ea008c0050eca0384120876301e2208c07a8011141e0abc0ff83a4802303c4411811b002209ac0ff859300ee0172120c28d05fe0b6c40686850589004600880f1072a208c1e483b10b29042e27b876709ea1dc427184e7035614543aa8773000a1d9421681a10a6e090417382ff0ec6042c1d5859f0e6a1b2c3a1829f08bb0e743b4429f88ba264c2a4829e821700143b282cf021603c421142418a6e10b419882410a3a1d8a198c0050eca0eac2cf87350e861fe42d787690a920acc11f4241885a00143b282b90ea60cc42cf82410e6a1da43a182b3096e16ba198c44b07e200641ca826b0661147616d813706561cd228bc26b07291456271877309ee1d9c0e684e7035606840028765085a0e743b482b90ea60254289c0a9131a21da252c177089603d4252811689c706ac27381a109ea0cdc3b8412389ea138a08fc123023e1dd2288c16b08e5143614682ff0585142e40085c087f7299c1fd85f88a0b10ec2cf4503860e24243c289e6835b0d342968a810b3e165c0d6873a89fb13dc1a687810de6211427e44ff805213dc1a686a306f21a7c3c086f3108a136a27ec4db07c9067e1a683d90f021bcc42183e5016e067c04b8091088a254227dc27f0eb90da601484f311420da41bc44f98e921cec17f85b10b3e115c216846a89e30f6454044e982ca2582175c44309d10ab613284f50a5a0c6c2778199134a0b7c15682eb0b4d13be3ae81f7059913a60ab899e825f0e1c1c4835b05660d2446084ad025d139627a831b0b76152415684e38dfa061211ec5690b2608f42dd44e18876297a061c43b0332030a0afc14d02be17e2217c42f07c90dee1bd850684c3098440f414b823a0b32052c14b060e029412a84610261137e077859f0a6a1aca065c45f019617e226ec2250b81136e2cb83dd0823104409241e5851e079226bc45708e113561af88c08847208c1a3401b80360e2216ac3eb05a9107e1f5838a883b22ec4cc87cc85eb0f6422e82f4802b0b6c30b87350e821cec32d86f50029049e20e82c5083e108c093441d8cea19c43188735083a1692269c5371489134622b8472899f1d4c20dc00f0ec90e7e002877285df0e7c20d82ee89970eac3b844c9884e11d20b5c17902d60172260c17907a211ca0b7c97d10020c6c18e816f110d0cc61988367079e162c2c9833f14b10f36237846b079e10521c7c38f079a11bc0a08480890f097c2374485879e162a1fdc485090d0a7e0d0829f07f608fa242c06f090912de2a4823e80cf033403380ce896b0c142d744b383322b1c42581ec89570dac07b805c8953175c4a88193051e068c2fd44a78fca0d1a252c04506d5128e0cd88b4816302c45444437935e278c2ee825305e20cd2212c3f706e103961b882f708e9038e2d6845708d1031e0b6841308e5019623583a308e500563a1867105b614bc0cc825b09ea25fc4cb865912c6241c0ba84cd133616642cb806511e6005406389dd139a038c07284370b561092072c0e501ce1dfa250c3670451127e111821d00e61fba24ec8df1335126e1c783930a8112661598874892f102423444338866235a24ac2730b2105f60b6817d00b9124e0d5802903da05743948197049e263a248c177068d123e13a8592870305cc4b0401181ea004200cc3cf04ce1024159825f0702119c1c388730031)) (q (ReplayFast.packedGroup 6 0x7dc07887d501b20b3c024805d01ee03e4005804d07290126021804901f60ec206cc4e30ee601d410b81fb0eca0b9c40084830596010c02280770092002c3aa8395011e032c06c8773013602c453883f708e501d6166822100ea0872078c1f9079209fc110807580ea2002056c2b909c61dcc3b287d5056a1d7c3b180f100a7014c333879305d20a3402780ac81e30ae427187730eca1f5415a80f10ebe1d8c174828d013e0b5c02788f50e6a1d9c3c482c703420a82078c2b90eca0ad43af87630faa1dc4072c26514ee20d2065c4e30eca1dcc17080f0815b0eec11783d906b6039200bc3d90876020c08d87350e821cec39f87890d961a4436186eb015a0f941f38017069e065c3b1816f0eaa0b840ab8a2304c6116440a895105e2032a08dc04f0f4a1d8c078c16f0ea9027e00287730a260ca404f40e588fe1da204fc41f04960bdc123809e8133046c3aa404f85ae27ea019c3ad089d008e02781b7064a008c20787d3088e013c0db80f106da139c1be80330b8a1d940dc804f0b8a1d940ab83d9088e08942ba84e700be03942c785210b4e29043a0873b0e7a1cfc34886c30dd60f941f380930f7211641cb809908be235c1e286b90d6a175c2fb84b103d6094c31682370671039602785c50eca0934140853705d500ce1128593065e09342908033050e16ec3b282e702ae2042019c2f7047a0172011c169036e013c27381af00460acc05983850066002a011c0f1036e139c0e3804f02d206bc115818b00460dc402781b7044a139c0e380f102d206bc115818b0046142c3b185750b5229c42e28765056a073a011c769044a15d42d4845701ca29c42e284750eca016c15a87b9037e1b94011823e81cb060419480e505aa0f3c1fc8273047a0a220c5c447009e062c3b281b9084a0e2c1b8815705ce115c14a41b9809e08942ba85a914e206e426e850b063e1d8c0e7c0270ebd06e60ab84470d2906be112834903161d9445f83010ed105a602781b702d206060c5876482d306dc027822505da03c4273833703761d7c0b485210a6e06041268273035e144c2078214835f111c0ab87c483030b5413f80270ec505a6027822505da111c3af81810b4e1d0439d86910d8605a412681d105aa10dc46a8093035d05a619482eb0a2a0cd2078c2e101d5013e0278753073e03ae15c8764809f13d43b884ed073e1d940f881b901d603c4102816901ea013c1b5416994da073c1ca404f831e05cc1c08331009e0e62078c773073e1d940e384f50ee203ac27381f109da06e41f4853701e21da400c843b0b3e1cd43a1814a81e31d7c3b983ef020a0eac12a83cf01e21f9419f82c50b26146447484e9071d03c63d1838681d7139c3b9839f03e213b427a877103720fa43af80110eca1d5407581690ed2022c1d5825501e2028a0b4c4f50ee213b41cf876503e20acc0b48019875600620b4c77309ea139c0f88755012a0db421d81530176149c29a80d3897e29a436486c30bd21ba4488843312ed02ee0a9809502d2297c1a4860f0dce034c05d897681d71d5417387e506860cfc1e985950b2614842a481d30ed2006421d80ea83a702a415381d30ccd0fa6158876483730e7c3b281b907bf0ac43af41b989ea0fa421d876309da1dcc008892f0cce19b433487810f261bac3a480ed07da12fc2cf40ed8f261e0433982ff051a025404b8091091618bc1ef85b111ee250407780ed046206e2245c597096212bc25c85df119a0f921f4c7730ec613d43b884ed073e1d940f8836d075600643b483d905621d7c008828d05fe05ec52983e9022f0d84258811687d30f64060848b14a6199c3c083e8889b00a43a9444988121134239439d8b4a20a420242c587a62aaa13dc2db0ec507c627b8766829709ec1ce82e7029505c60b8845c81cf0b0c16281f101ce112228ac4e30ee60b9c20f45138aea0eac2718a70855f16542c88269055d125e22684968a2305f42188562898f12bc29484c689d3112c1f88394870f0eac1c342c98592138c3b942c980b20b241f988011339138e0028764859315b428540ed851a0bfc1648a2b01da187c26f44db87d611ca16ac3cf05a90fa62cb84b907d111261c6864e85e705c43aa40b5817e0b4a055c68b0e762a9c22480ab05e602d20f6c5eb0e69066e3798781087607b41f2819b09b505de0bb875489a70eac0be80a289830b7c09b44b78f2614dc2cf44a58cfe1aca017c029053e00ba027c0f308c20444022804f0fca22241ca445d831e21a422e412b8256242224fc53705c6281a248c6f30f02211414f8124878f119c237844d082901be03783c6870f208c248415f83fa06a449f815e8037006c040421587f2073201ac03509820e1c1fa821481270f7404983e68293052443b429b84ca0a6a05bc34d0052190432387810de613f44228839016e241c4aa8445053e1dfa24ac52d07050da61a683688147028c3ae41cf839e1d72249c4e90eb9122624a875c82df05bc3ae438187021d72241c49f0eb903f607e875c862f22643ae4205862e1d72034c20500d11186526875c88bb1eac3ae43cd8c361d720c7c18f0eb90f26363875c87631c0c3ae43af8ef61d721d2c3af0eb90d16102886e84e709cc3ae4331911a1d72022c0450eb9010e021875c843308643ae4217842e1d72140c2810eb909c6138875c83f707ec3ae404b8096) (ReplayFast.packedGroup 6 0x1d4c04a80bf02fa11cc0b584490ed202a409986bf0f1222144d5416b83561d9c10584150052047c20380cb013a1d8c14689be82c3133c15a85850a32160c2a483ad0a4210b43ea83950026138c3af842702be0b8c05f80b102d601640d584730ece0584205876906ba136450386fe831f109c09140db81ba036c02e41678a020f3c1d58282827b26b4091811b082e05042474137805a048a05ec0bf020d029e1e78267071102361d580bd00620e4c0ff8a59014e05f418683d5025e023423940bd85720ac405e810f8a421d8c16e807e817b0eb40af81ef085a1d7c3b1876904f61d4c09b82ff051a07b2047c763040e1d6a046c2b9082a10ac21f83ad075600c41c9851914b2029c1138453067e04342c9837f010100c61d683ab05720ac41ca842708522224169836b06160cfc1a0830d07aa11cc05e8415011e0234003803104060864040408d801623a40fc407f8ed229143a940778b2602340c7842700ee0f3c21883d508560d1c3f28245029a04f420084a080ef063c214859302ce043c1eb807700fe0442087c75f084e1634046811d019206a4034810e835306843f28245029a04f415c83150ec61da41548752821f059c1a3810f0411063e2c9818f037e09142278431068d063e2c981bb0452063c22783cf08620f54215836700ba0d1c09e8400832f1d9c3ad84ff0ea5023605580b1011a04b444b85930246109c0c7c44f082d04b605880ab0259023605880ab011a225c096c82301ba046a046c26709ce02c4055811d0236048c0658427072a147c0c4827b011901e617f86710e8601e4286812d1282079c2e9870c8193099c064418b88ae027418a4181808a02620bfc267090902b607880ad037d05e6056811a82e700a44ab883c82e303dc091825d004e0d9a0b7c305060e17a403340af84ea02ba0b4c0bf023503fe07f817e82cf03fc228411182221d5208ac1150ea905961f8875482bf112c3aa415782ce1d52022c0450ea9043e08787548097012c3aa415182e61d52023c0470ea903d607a8754821b04343aa40f381e61d520a6c5a9064d04ee2d48212825f16a424041238b721dca08fc5bd0ee5046e2dd8772820f16fc3b940fb87f21dca07cc3a10ee503de13c877281e30c6c3b940e5863a1dca06ec3130ee5036e188877281b311e43b940cb861e1dca05fc5690ee502ce2b08772816308943b940ad86321dca055c5c50ee5027e19d83fa8137003c3144083860a0ffa03ec3ab090d01d6090811e806710f4019406b89ea09aa02cc40f0399015e1ed842e80a70a4c0d8403787ee1dca01ac76703e20d3401b81d6806702540a98106805b0fac3b9402b93621682013c3f50ee500761d5848c803710ec16d8767002f07c4531401380560ae42718773002e1d8c00d877114da004c538806b07ee0a040bc83d509b611bc06e84290102086416940138056006c3b88a6d0026005c3b185210572138c3b987650faa0ad43af801d0b062074173831b1002026c3aa804502ca054200ec0d900d600742a481850dfe1bcc3c988490b4e1d9c1708026803b015c02c881d155216e417384c90136124c3aa401b8faa004c27680170ec6036415c84e30ee600ac290876505760ad43af857504ca126c10881230a92006c08c8477055a1d9c06d85b905ce0c74400847501362a94206812f0eaa0f2c22784928037005c3b187d5002613b415c84e30ee600ac2ba849b01fa1d9429082b50ebe099409185490576084406c803300360b3c16685c103ee0fe420183f5017e1da455284f10ecd006e3b284ed0a42138c3b982e7063620042da80b102d6032c170800b0eaa012c01681710222297c00e83ad074e10e433386ff06ae006c18187de806715d406d847b10021da42788767081e0f4401a401380560ae42718033002601363b9877114e21094536401380660ae42718773002e1d8c06c802b0a421d9415d87d5056a1d7c2ba826509ea126c07e804d0eaa0b8405585a705361bd43a0873d02aa051c4838a830d221b5419a8aa70af20b9c2fc8549059e17042e9808300250136271877302de05c400584e90096146418b82c9100206fc016832d04660dec00e40338572138c3b980170ec600ac29087650faa0ad43af804d01960b843aa818f0016012c0298771093611dc13284e502ca00cc22e4053844a29b440e80f506360594088404f93161d9a026c0d90a421d942d387410d22138c3b988f50ece01343b8847704ca13d424e8a88809b0894536881d05ce200440a8027879a1d5200bc02b0a420ae427187730eca1f5415a875f057e0a34174804d05ae014c3b88a6d0832027c0278027002e1cd43aa883503fa06a43c4867104a6050c0a680e10586057c08881e1010e012c15387ff0015005e47a87670166005c3b4404d8aea0392011c4ed004607c2024c77100ae1dcc53883d509121654134822480570ae4271877305761f54056807503ee0124111804d050201ec3b884f514ee01f4015404d90020134167402b81b209340fb82b909c61dcc3b282bb056a297c344802b059e02fc140804c817f036452f871909c61dcc3b885790a9202fc2dd402b85ce0b2c19a81110055036621d80d8817f1dc4271877308ee036452f87190af215242e083b507ea02fc06f40d9885a111c0b88754809b0a2c02e806b027616242e040498572138c3b9807503f6))) (q (q (ReplayFast.packedGroup 6 0xc82023c01709f603e40cb80490766036c157817d068d00e616e8095088e03e452285a50ed21cec01386c30dea00e43b8804f08120f3c23e847308d2036c04740398ed2009c07c839b00721d9a01bc0f9019602340be809a803b042c00b400d802e0f7c006801702ee03e43ad82b90ea601341b6805f0ed202a41ec80370ee200743b1827b051a04a40ac82e7016201641a3401d81f2032c00e40378ed20f64054853703320ca427a89a5006e1d8c13d812905f60bf402384c7099a241c1a7805310a6019c21a86130f9217940ae405387c604fc50386cc808f0a341ec86f10df21b2c02986e10bce04fc17788a4806f05dc07c80cb023e049c087834701f600dc11c80f7072a01740b280470131013629b8199002e03e43b381f100520d3425980b7099a077437c824d04b61a941a3877106f20b9c06580b107661d8c13d81030252009c3b4400d802e0f7c03a801701f201843b1828d009a003402fc02701f200e6204847d01b6047a006c75b00ea005c07c80610ec60a34026802702ee1d9c043811f002e05dc17380dd01b60ebc022809900be0304216842b09fa02043338039001a24a2043c47308d60ecc21684fe809b1d6c00b817701f21da405483d902b2021c0118771009a13ec0248106810f05dc07c836d010e0b9c04dc347019e0eba043c3d9015205643f08a530cda026c25886d1027d018606580bc804713d43b480c10ece1054014834d033e1b3434f88a506f2115c01140178eca018415d801680eb004c3a94017802e1d6a016c2a70b320044469401f8332075c31f86410f121bcc3bb88d2802f1d9400787530eca005c00f802d0ee201d40094023876611ca00fc765002e0b84009825700ea1dc401180130332111c24f864103ae07740d0801f14c61d9c20781830162099c05382f902fe0ea447440758a6e095c0cc844705c213d414d8113096e05540a387410e76190438c865b0dea075c0ba8375122d005e00b84ce80c3003c3a94051811a021c02e40358de61e042cb83dd01ae104200bc0130eca1d6c00b80c100c2144c12b819905be0bcc20783cf08ce057c0b28007072a02cc0bf8ac709da03c437d40178182004c3b2875b00c2095c0cc82df0a6e1d9c01a81f1069a014426686f10df61e2436586910cb6083411687970a261d9406088590a2a02c41998abd00ea005c3b440f18d22069419e406184ae066416f85370ee213d4287888f0d12190438c833d00c207742bc8121046a2af2064c0f102d1016e05580c900b5049e06582cc8087011404c811101ea03cc22783a5008607e40054123881204ba087c0cb0235041e06d8346820711bc0038590818b037c0728785018a0bd2072c7850106076a06fc8bb10ae1ce4095857c8107020c13640af81a205dc211401d82ee00741a38277015d033e07d811e817b023404383af00ba05441a340b584ce052a057c1cb06d502b60a8805c810f0394043408d81e213ba043c0d1059d016e06d805a80f7001c1b240778ee213cc3b3404380860eb4111405b816202ac08d4059820e03ec4114017804e048a003c3ad0a42144c0468a6d072a146428d8077002e01640bc80070ece048c21083c1004e1d9416f842d099e281c05a864101be1f5400f8622800f0f3c28983ad011a0e5428c807700b205e43af80170eca29b4290812301f602bc3ad89b9079e099c2c98123023608cc11d83c1015a0a24003807b06b2029a02cc08d14da005c3b282df00ee0eb41ca85190a2610b43b18087079e01640c182670b26048c08d8233047603ec155832280b3021c1e7808d002e01dc1d683950a32144c3ad80af00b603ec02c84ce810f1484216808d14da005c3b282df0b4a1cec37a87410c921cd4338878900ee0eb41ca85190a12144c3b380bd0eb61f8c09e875f09d612b4524828d05d220142628195033a049c151808706961dfa05ec2df030607c40cc825703ae06840b8408d811a01de2718017802e01da046c427019e04da00bc3ab075a033c00b808d02ce1d6c158875f035602f45368453020605dc48540bd8a4210b4213842902be041c16781a8811f0eac21080bd02f902360678167002e1fcc1738341011a032c04680cf07560ac40b38017075a023c0c4818f0729023e216808e811b0ae415880cf02ce0f3c00b83ab0a4202343ad84490ebe1d4c53681ab0f1e2684563855704b21bc437d87890c920a8415384a3051e2152047c08f0ebd01de15c80170a4210b43a9876710920d3437c85e707da0ac404a875f02be29b42598031856e1d6a00bc521085a01dc00b84e7135a00c40c482b105721d7c3a9875b0ece066405b84fd0052076434f81a111420d6c1844031875a0e5403b8017057210b44d684e7084e057c018808506b61d4c3ad8767080e025427e8029013a26da042c7530eb61d9c27e834d00522b22018c2b90062043a03bc3ab019e0f3c1338593003202340964017819e0eac00b82b1056e0eb403b8232802f0eac15b84fb05620eb4474833f019e10b41198161010a1d6c3b3827b002d05861aa8076819f14641d683950b06058415c82b70b0a1604216842702be1d4c3ad809502d602c412f808d08921d9c01481f109fa0d34307869f06ee253c067416b82be160c0b082b9056e1d6c158875f0852109c2c285870a321484216816b0276092412182d103531d8c16e839c82d7) (ReplayFast.packedGroup 6 0x14b426580e2802f00040028765001229dc27d852d099614d429081c706da00a427f84fd0766183c34f8595107a218c450826900de1a4c1b140158ec60b74223800d000200143b2800900ea005452285a5002e1da439a876707be009e3c48001080a009a00ac00900ea025400080050eca1d8c16e8447001a148429685270a6a29dc158875f005a1834310863f005e19d4334871f101a24bc00a80110346248c4888854805f002416e8001000a1d94158875f09f614340f0821c805b0a3400082ff00121e24338871f125e068c0734021879e16442ca8549030a099a00fc5d30bb21a5c26a8296802b25e4136814f00c5003e15282a70522140a004c0090ece003c2ba8077000200143b2852f023200340e4819904b60dd444986f10df21bd417187430d4a1cec38d81771266167c0e2806b0a4610b421a83b3077e277435686d70d3200541ef89090b610056000845708ca11c43b483630816113445040098002003c00482e30c2e1cf436a873b0dea1d0432d873506da14bc006819904b613d400a897f007a2a0c483806b041a05d4263855103ea193432785d70d7601541c680e911f60f0a00cc3d900021f84142817b14a6199c2318361095e1e0447f86968013003c000800d002a1d8c27a825b03320724002876500320db429782b905621d4c3af801f00121da4054802d0a9215442a6825d06b6115436986cd0c921bcc3c984b7125613341f18020805b003c27a825b00d600b439086491255002620482b30172097400480f3068a0b4a016c0a9001e01ac01687170d9604fa010c25b1266167c21a86d70d661a5c2fa865106c207d422a88d10da60094010865b121d00b6000800f09ea096c297806b0f7605bc390401f838e068408e887d003d00660078001000a1d94297843b0a0a1cd439d873d0e7e1d0c37a86d50dd600340cc84f5038a234c48381e300d6131c1db85970aa222f415c87530fae27ac04f400f8ee200643b380390a6e003c1718016801f003c01c803300321d9c060802d069a0eac29b82b102ee0adc3af875b033207c401484cd016e1c9439486f10df61be40ae824f0d9617a4352837911420ecc01783ef114a1054268402f86c61c9c34b89eb02e500b629b84eb10921bc437d82b1056e1e242f486490ebe00bc3ad4019801e00cc01c80c10a6e00b4171844700fe00640c18030805b003c1e780330072000415881770ebe0adc3ad803f04ce00643b480a9008201f422b88a50da61b3433786f3101a1d8c022802d054501160bb83ab05ce02bc08a4041801e00cc1d5807b02ca057c28b817e807f066400783cf00660eac29b80010f1e21642a4824d0b220d1c081800700d2050409184668073042c019c4e30001009e3a187890f96062c406401b853202d2007c771000200143b283df0002003406187670a6e141439d86f5158e1b0c00187530e6a1b2c39f86eb12ea1da4133843b11621d0c0cc88a906a6071c14c814b0ec609ec1468078801b000400280310ec9000e000800501d5000600783df001a011c00180010036013400781530a5a15d404a81190116107427087670ed2183c37380cd0f3a110404e845700661d8c06582cd04a2064418a400380020134023800f003600341ef800309ea14b421d8a5f0dce1f34333828d0a0a1cec36186f511622a0c48385d712d624a2001c76300720142000c041009a011c007801b0ee202ac158875f007e13ec060800d107e022c3b38769004e00041a3800314da011407f80730445011609a811e8007036408f40018356022c41f82e701961d8c16e828d106e0eec117804f0cce19ac1ed835f0002064c3c986b10d2e06f400186d68083006c3b8800f015613ec020834702ae05440b4805c808313ec06d8341008a01040248111085229b2027c1ab106e0eec333866b0086211435888408093036c1a081808083036c0228222806710ec52f86e713ae0b7442f8991011229143a083530c4a25e4019846d0bde0102023c01b00e9010e1a6819a807f006c00781f109da009a01bc27d075e09c406884ab006e044201cc27d02a2010a013c0b109f6016a00dc00f00360034026825b09ea14bc01c843b096e042438c85e700d6009c3a988b107be10ec25b8641033224b44ad870f0aba1414322896280371dc40268039001e003405580b1021e1d8c00d812d00b500e6013800f001a00e4018819909da1d4c53b8771158e011c12d86fb0dea196c324873b0e3606d40ea806b04c215fc3b1854b076e032c16686b303c217d410781c3007d011e09c818c8073009c007800d01561d4c29b804d158e1bc437d8649008e00e43b180cb05621d7c459811a808f1e24276819905621d7c0d5885902ba1db4251824d008e1d8c0c385d700910136018800e80930a344b5806c808f02ac06580c9068e047c09a80ac80730b642218182804f0ae4007c765001e1d4c01381c70fa900de025800a804f106c49d87650eb600343af843b00ea095c0cc853709820b7c41a87410d22196c4e9820d05ce07841668762803b09bc3b44017812a111c1a6821a801b005c15b800d002e1d6c00e803707be0b8c29b844701f200e43b180cb023e115c0138a070ed21b344524037801a1d6c00e80c1088e005c07c82b10ebe00dc3b1828d007214842968a7709f6011c1e785950b22099c2a480bf030a05f438283470cde)) (q (ReplayFast.packedGroup 6 0x1cec36188b10dea1d0c3c5879311ea0dbc0e38005012e005c00a8989120e12f41f0802b0722007c00d400f800e1d0439a80030ea6000439f86eb001a10ec098873b0d8622c439e86d50dea1e243b88a7709ea070454181e3120e1e1442a800e80170ac400380030ea600340e3843b00021d7c0828769002615d400581f1002213b40118027000e000c3a9875f001a071c00985750016008c276801103e20004082876908760014004801d0cce19b43c087930dd60092005c00d0002001c21d8005001200640058021008600a427f83bd0c1e19040164013801a000c3a98001000e10ec3b88a7709ea138428286670c1e1b9c3a387350e76004c19d87cd03821bd404b80910bba241c2eb402f800e14d41a7897a805b24dc14f808312460392013c01d0cce1e0452f84bf07d9008e0068011000e10ec000800500121d3c3a3866f0f021e4c120892f0045009612080ed0047141407782e5097e19f402b85da803b0004497801b80361d8a005c00d000e000400280090032008400586e50dde1b9c3c485e900390086006800700020014004874f0e8e17a4337801d8f02211406f400b8032002c29a8527001a0004003810508760014004833b003a1e043c988451162215c47384df0b361b5c356877f0cfe1a5c25482e506be0b040f48941045e1aaa00ec001000e0024333860f11762a7c38f830505ca28ac2524019801600340008007000a002404b809100321b9437786e70dd61e243a185e90c9202943c0819b018a12ec26183e1004a29942ce829d03b1006604880970016003400080070876001400480170e9e1d1c3a4866f0c92066c25d84c307c201c4318873903c9005e04880970002001c006843b000a0cec00b84b103260a3c00a862f0de621ea00bc091012e14d42938007087600044f5877f08b6027a00ac6410002001c004807101060352005c00d0002001c21d80050012138428286670c1e190437387470e760cec36188b10026025c00580c50772056a009c0070002141439d86c3001a0014004897b06a6037a005c00d000e0004282873b0dea241c21d86c3116213843a386e706761cd4320860f0cce00140048097024a03142ec83e100e219f425e839105c9001e0048013002e000400a80050eca0024003801902ee002c0b2815f072a07ec1a182cc80331d8c00080050eca001c1d58a7709961d4c006896d003a1d9c00c8769004e183435f86f10e2e1cd42cf8933000200143b2800709962a0c27a83ab14ee241c14681b30ea60054010809107c60492010c8b712621ce40b186690e92239200ec001051a06cc4b682ff035a10d400e86670d3e24643f08368803b0d3427a802e800f00040028765002a05dc0048007001605940af839503f603f42308037021a0822005c099022a012c07980f501fa002a003c753000200143b2801502ee00243b182ff051a008c010800714da00b41e7846f08920072016c763004600240108a6d000e003400080050eca00540bb83c7076600c2010c763001a00040028765001213ec01683cf0042165438282670cde1012016c001000a1d9400a8177001213ec1a3800d038e0a6401883b30b221654016826902ca057c28b402d80020f1c237802d028204ba018c7530ece00a41a681f1038e065c1bc84450d4e1a7c2f48490805b00040028765001213ec23782af08260532011c00d0ea600043b88a7712da008c1b680190ed2009c01687350f410066146800105fe0f6400c817b022e294a016c7710046003427a800114ee0a3417f8753000a1d9400a8177004e1024378871708ce13e454183b30cd2077c4944023851a000400681b312da13d40e38753000a1d9400a81770ece141c011834d07de06b421a802d06d22464333802f8f021bcc01a8350805b00044b6832b0d39005600a80178ebe000400283e8802b1d4c04a800d002a000400287650012005c016802f0756001c5368031079e125c3b4813301521afc36486cb0bd222940668457028611ba018c02d001200540068753002e00bc5368007000200143b283ab012a071c223819703e21d9c04283b306e613f41e3860f140900be3a980950002111c00287650ee212542cf87690e6a1cec3a186c30dea0e6c3b384090066089c167854106160eb40be8030805b00540068753002e02540008447000a1d9401784cb0706167c3b487350e821cec3c587430c4a1b0c37a8a85073600b43b38409056600cc167803107e60ff2019c0010f162a1414c87b5057900c617387e50b620f4426b402f802a00343a98017000200143b28009005e13ec01883cf0b221654133821d03ee07ec09d4031800200143b2800909f61d4c04a800d038e111c0cb81f10ece02141d98373069a13f42ca82af07da199c307826909a61b14488814510c60b9c3c18727098a069c3bb402f812a000422380050eca00243b884950b3e1da439a87410e761e2c3a186250d861bd4542839b0ece1024016802f0932114c1d18065018e115c1d788850b6100be204846b08ce104c1e883af094d00b600080050eca00240a1816d02fa0ebc18581f7059e087c070803b0201005e04a8001088e00143b280090a4214b453b84cb09f6005c3b383cf0042164437f87010a921e043a481330ed21024016802f014611cc1738200805f13ec0be83410a2207dc44483a5072900b600080050eca) (q (ReplayFast.packedGroup 3 0x25da004c001012a00bc003800d0876002400887810f2621140cd84e10126233c47380ef09be2544261859b0efe19440d185fb03e608c425a4011801a001c41f8001012a00bc0a980050012183c32086e712220514066886512ee020c050872f078a075c55b86b8801f001c53b800f0a09002e15880070876000400585a30e6a1d0c3c4800d11ea1d9c1b7876900061d4c0e3875f001e004c00884ed0039004e2ba8007087600042d187410e6a1cfc375800d02621cec36188b10bd21d0c3c48793000a004c42888bb07da166c1a98929002a0c14281819310a9004e2ba8007087600042d187410e6a1cfc375800d0262) (ReplayFast.packedGroup 2 0x1000a1d9415880030ea6001c000800b012a10ec0a981490ed200343af883f0ece003c2ba8011002a004c16e8008802b0034003883f012a00bc0a9843b0002139c27682b30176149c0694011801a001c41f8095005e10ec3a787470e9a17a43c087930dd6244447380ef11ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264141 : (runProg 6 (evenMask 217) (s2264141,get4 s2264141 0) p2264141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h59 h60 h61 h64 h90 h92 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u82 := (R u122 (R u92 (R u90 Z1329 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2264141 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1067,(R (R Z2219 u105 105) u123 123),Z3390⟩,⟨Z386,Z1224,(R Z2434 u103 103),Z3610⟩,⟨Z674,Z1568,Z2692,Z3787⟩,⟨Z811,Z1865,Z2886,Z811⟩⟩,⟨⟨Z155,(R (R Z1127 u82 82) u94 94),(R u37 Z2291 37),Z3451⟩,⟨Z496,(R (R Z1363 u28 28) u59 59),Z2482,Z3654⟩,⟨(R u7 Z713 7),Z1598,Z2753,Z3832⟩,⟨Z917,(R u37 Z1912 37),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z917⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1169 71),Z2344,Z3509⟩,⟨Z546,Z1449,(R u50 Z2557 50),Z3708⟩,⟨(R u71 Z751 71),(R u92 Z1638 92),(R (R Z2800 u114 114) u126 126),Z3879⟩,⟨(R Z966 u67 67),Z2031,(R (R Z3263 u123 123) u125 125),(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z335 7),Z1198,Z2392,Z3550⟩,⟨Z599,(R u62 Z1516 62),(R Z2643 u113 113),Z3756⟩,⟨Z780,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2834,Z4057⟩,⟨Z1023,(R u42 Z2126 42),Z3328,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1083,Z2254,Z3425⟩,⟨(R u1 Z401 1),Z1229,(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨Z680,Z1579,Z2700,Z3803⟩,⟨(R u1 Z830 1),Z1870,Z2894,(R u1 Z830 1)⟩⟩,⟨⟨Z161,(R u7 Z1137 7),(R u101 Z2311 101),Z3469⟩,⟨Z503,(R Z1367 u59 59),Z2486,Z3661⟩,⟨(R u7 Z720 7),Z1606,(R u50 Z2760 50),Z3840⟩,⟨Z924,(R u101 Z1937 101),Z3211,Z924⟩⟩,⟨⟨Z289,(R u71 Z1175 71),(R u62 Z2349 62),Z3515⟩,⟨Z557,(R Z1473 u61 61),(R (R u50 Z2565 50) u58 58),Z3715⟩,⟨Z764,Z1712,Z2806,Z3883⟩,⟨Z973,Z2049,Z3310,Z973⟩⟩,⟨⟨(R u7 Z340 7),Z1202,(R Z2406 u39 39),Z3575⟩,⟨Z612,Z1554,(R u50 Z2648 50),Z3760⟩,⟨Z788,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2841,(R (R Z4144 u60 60) u124 124)⟩,⟨Z1034,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3339,Z1034⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1100,(R (R Z2270 u106 106) u124 124),Z3434⟩,⟨(R u42 Z444 42),(R u57 Z1251 57),Z2465,Z3619⟩,⟨(R (R Z699 u74 74) u94 94),Z1588,(R u37 Z2712 37),Z3823⟩,⟨Z865,(R u101 Z1892 101),Z2909,Z865⟩⟩,⟨⟨Z180,(R u7 Z1145 7),(R u62 Z2332 62),Z3486⟩,⟨(R Z519 u3 3),(R u92 (R u90 Z1421 90) 92),(R u57 (R u50 Z2497 50) 57),Z3668⟩,⟨Z728,Z1620,(R u62 Z2767 62),Z3866⟩,⟨(R Z938 u3 3),(R u101 Z1941 101),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z938 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),Z1184,(R (R Z2378 u106 106) u126 126),Z3525⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1497 u94 94) u125 125),Z2613,Z3722⟩,⟨Z770,(R u42 Z1730 42),Z2815,Z3944⟩,⟨Z983,Z2055,Z3318,Z983⟩⟩,⟨⟨(R u7 Z344 7),Z1210,Z2411,Z3589⟩,⟨Z628,Z1558,Z2657,Z3775⟩,⟨Z797,Z1822,(R Z2855 u103 103),(R (R Z4162 u60 60) u124 124)⟩,⟨(R Z1046 u5 5),Z2188,Z3373,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1112,Z2276,Z3443⟩,⟨(R u42 Z458 42),Z1341,Z2473,Z3645⟩,⟨(R (R Z703 u74 74) u94 94),Z1592,(R u101 Z2729 101),Z3827⟩,⟨(R u50 Z877 50),(R u37 Z1907 37),(R u57 Z2927 57),(R u50 Z877 50)⟩⟩,⟨⟨(R Z191 u67 67),(R u71 Z1158 71),(R u42 Z2340 42),Z3503⟩,⟨(R Z540 u67 67),(R u92 (R u90 Z1432 90) 92),(R u50 Z2544 50),Z3691⟩,⟨(R u71 Z745 71),(R Z1630 u64 64),(R u50 Z2772 50),Z3875⟩,⟨Z950,Z2026,(R (R Z3258 u123 123) u125 125),Z950⟩⟩,⟨⟨(R u71 Z321 71),Z1194,Z2383,Z3531⟩,⟨(R u92 Z582 92),Z1508,(R Z2619 u59 59),Z3750⟩,⟨Z775,(R (R (R Z1763 u97 97) u106 106) u114 114),(R Z2829 u39 39),Z3995⟩,⟨(R Z994 u28 28),(R u57 (R u42 Z2067 42) 57),Z3323,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 Z365 71),Z1220,Z2420,Z3599⟩,⟨Z641,Z1563,Z2666,Z3782⟩,⟨Z802,(R Z1844 u44 44),(R Z2881 u64 64),Z802⟩,⟨Z1054,(R (R Z2194 u44 44) u59 59),Z3384,Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1072 u69 69),(R (R Z2220 u105 105) u123 123),Z3401⟩,⟨Z387,Z1226,Z2435,Z3612⟩,⟨Z675,Z1569,(R (R Z2695 u114 114) u124 124),Z3789⟩,⟨(R u1 Z814 1),Z1867,Z2887,(R u1 Z814 1)⟩⟩,⟨⟨Z156,(R (R Z1128 u82 82) u94 94),(R u37 Z2294 37),Z3452⟩,⟨Z497,(R (R Z1364 u28 28) u59 59),Z2483,Z3656⟩,⟨(R u7 Z714 7),Z1600,(R u50 Z2754 50),Z3833⟩,⟨Z919,(R u101 Z1933 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z919⟩⟩,⟨⟨Z285,(R u71 Z1171 71),(R u62 Z2345 62),Z3510⟩,⟨Z547,(R Z1469 u61 61),(R u50 Z2560 50),Z3710⟩,⟨Z758,(R u92 Z1639 92),(R (R Z2801 u114 114) u126 126),Z3880⟩,⟨(R Z968 u67 67),(R Z2033 u39 39),Z3298,(R Z968 u67 67)⟩⟩,⟨⟨(R u7 Z337 7),Z1199,Z2394,Z3559⟩,⟨Z602,(R u62 Z1520 62),(R (R Z2644 u113 113) u123 123),Z3757⟩,⟨Z782,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2836,(R (R Z4062 u60 60) u124 124)⟩,⟨Z1025,(R u42 Z2135 42),Z3333,Z1025⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1092,Z2256,Z3427⟩,⟨Z410,Z1233,Z2462,Z3616⟩,⟨Z682,Z1581,(R u37 Z2703 37),Z3806⟩,⟨Z833,(R u37 Z1885 37),Z2906,Z833⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1139 7),(R u101 Z2317 101),Z3477⟩,⟨Z509,(R u92 Z1372 92),Z2487,Z3663⟩,⟨(R u7 Z722 7),Z1608,(R u62 Z2762 62),Z3841⟩,⟨Z926,(R u101 Z1938 101),Z3231,Z926⟩⟩,⟨⟨Z290,Z1177,Z2359,Z3519⟩,⟨(R Z567 u28 28),Z1487,(R (R u50 Z2566 50) u58 58),Z3716⟩,⟨Z765,(R u50 Z1724 50),Z2807,Z3884⟩,⟨Z976,Z2050,(R (R Z3312 u124 124) u126 126),Z976⟩⟩,⟨⟨(R u7 Z341 7),Z1205,(R Z2407 u39 39),Z3577⟩,⟨(R Z620 u5 5),Z1555,(R u50 Z2650 50),Z3762⟩,⟨Z791,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2843,(R (R Z4150 u60 60) u124 124)⟩,⟨Z1036,(R (R u42 Z2142 42) u58 58),Z3341,Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1101,(R (R Z2272 u106 106) u124 124),Z3436⟩,⟨(R u42 Z447 42),(R u57 Z1253 57),Z2467,Z3620⟩,⟨(R Z700 u74 74),Z1589,(R u37 Z2716 37),Z3824⟩,⟨(R u50 Z868 50),(R u101 Z1901 101),Z2910,(R u50 Z868 50)⟩⟩,⟨⟨Z182,(R u7 Z1146 7),Z2333,Z3495⟩,⟨Z523,(R u92 (R u90 Z1422 90) 92),(R u57 Z2499 57),Z3670⟩,⟨(R u71 Z739 71),(R Z1627 u28 28),(R u62 Z2768 62),Z3868⟩,⟨(R Z940 u3 3),Z2011,(R (R Z3237 u59 59) u61 61),(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z305 7),Z1187,(R (R Z2380 u106 106) u126 126),Z3527⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2615 u59 59),Z3724⟩,⟨Z771,(R u50 (R u42 Z1732 42) 50),Z2817,(R (R Z3957 u60 60) u124 124)⟩,⟨Z989,Z2056,Z3319,Z989⟩⟩,⟨⟨(R u71 Z362 71),Z1212,Z2414,Z3591⟩,⟨Z631,Z1559,(R u50 Z2659 50),Z3776⟩,⟨Z798,Z1825,(R Z2858 u103 103),(R (R Z4166 u60 60) u124 124)⟩,⟨(R Z1047 u5 5),(R (R Z2191 u44 44) u59 59),Z3375,(R Z1047 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1123 u82 82) u94 94),(R u37 Z2278 37),Z3445⟩,⟨(R Z461 u26 26),Z1353,Z2474,Z3651⟩,⟨(R (R Z704 u74 74) u94 94),Z1594,(R u101 Z2736 101),Z3828⟩,⟨(R u50 Z880 50),(R u37 Z1908 37),(R u57 Z2928 57),(R u50 Z880 50)⟩⟩,⟨⟨Z247,(R u71 Z1161 71),(R u62 (R u42 Z2341 42) 62),Z3505⟩,⟨(R Z541 u67 67),(R u92 (R u90 Z1434 90) 92),(R u50 Z2547 50),Z3694⟩,⟨(R u71 Z746 71),(R (R Z1631 u28 28) u64 64),(R u62 Z2773 62),Z3876⟩,⟨Z956,Z2028,(R (R Z3259 u123 123) u125 125),Z956⟩⟩,⟨⟨(R u71 Z330 71),Z1195,Z2385,Z3534⟩,⟨(R u92 Z591 92),(R u62 Z1509 62),(R Z2620 u59 59),Z3752⟩,⟨Z776,Z1765,(R Z2831 u39 39),(R (R Z3996 u60 60) u124 124)⟩,⟨(R Z995 u28 28),(R u57 (R u42 Z2070 42) 57),Z3324,(R Z995 u28 28)⟩⟩,⟨⟨(R u71 Z366 71),Z1221,Z2427,Z3601⟩,⟨Z644,Z1564,Z2679,Z3783⟩,⟨Z803,Z1847,(R Z2883 u64 64),Z803⟩,⟨Z1058,(R (R Z2195 u44 44) u59 59),Z3385,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1076,(R Z2221 u123 123),Z3417⟩,⟨(R u1 Z389 1),Z1227,(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨Z677,Z1571,(R (R Z2697 u114 114) u124 124),Z3792⟩,⟨(R u1 Z823 1),Z1868,Z2888,(R u1 Z823 1)⟩⟩,⟨⟨Z158,(R u7 Z1132 7),(R Z2299 u61 61),Z3458⟩,⟨Z499,(R (R Z1365 u28 28) u59 59),Z2484,Z3658⟩,⟨(R u7 Z716 7),Z1604,(R u62 Z2755 62),Z3835⟩,⟨Z921,(R u101 Z1934 101),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z921⟩⟩,⟨⟨Z287,(R u71 Z1172 71),(R u62 (R u42 Z2346 42) 62),Z3512⟩,⟨Z548,(R Z1470 u61 61),(R (R u50 Z2562 50) u58 58),Z3712⟩,⟨Z759,Z1642,(R (R Z2804 u114 114) u126 126),Z3881⟩,⟨(R Z969 u67 67),(R Z2034 u39 39),Z3299,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z338 7),Z1200,Z2401,Z3572⟩,⟨Z605,(R Z1521 u26 26),(R (R Z2646 u113 113) u123 123),Z3758⟩,⟨Z785,Z1799,Z2837,(R (R Z4076 u60 60) u124 124)⟩,⟨Z1028,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3335,Z1028⟩⟩⟩,⟨⟨⟨Z35,Z1098,Z2258,Z3432⟩,⟨(R u65 Z424 65),(R u57 Z1248 57),Z2463,Z3617⟩,⟨Z687,Z1582,(R u37 Z2706 37),Z3820⟩,⟨(R u65 Z849 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2907,(R u65 Z849 65)⟩⟩,⟨⟨Z178,(R u7 Z1141 7),Z2329,Z3479⟩,⟨Z512,(R u92 Z1373 92),(R u57 (R u50 Z2490 50) 57),Z3665⟩,⟨(R u7 Z723 7),Z1609,(R u62 (R u50 Z2764 50) 62),Z3854⟩,⟨Z932,(R u101 Z1939 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z932⟩⟩,⟨⟨Z292,Z1182,Z2370,Z3521⟩,⟨(R (R Z569 u28 28) u44 44),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R u50 Z2567 50) u58 58),Z3718⟩,⟨Z768,(R u50 (R u42 Z1726 42) 50),Z2808,Z3885⟩,⟨Z980,Z2051,(R (R Z3313 u124 124) u126 126),Z980⟩⟩,⟨⟨(R u7 Z342 7),Z1206,(R Z2408 u39 39),Z3578⟩,⟨(R Z621 u5 5),Z1556,(R u50 Z2651 50),Z3763⟩,⟨Z794,Z1818,Z2847,Z4158⟩,⟨Z1038,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3351,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1102,(R (R Z2273 u106 106) u124 124),Z3437⟩,⟨(R u42 Z453 42),(R u57 Z1254 57),Z2471,Z3642⟩,⟨(R (R Z701 u74 74) u94 94),Z1590,(R u37 Z2719 37),Z3825⟩,⟨(R u50 Z871 50),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2911,(R u50 Z871 50)⟩⟩,⟨⟨Z185,(R u7 Z1148 7),(R u62 (R u42 Z2335 42) 62),Z3500⟩,⟨Z531,(R u92 (R u90 Z1423 90) 92),(R u57 Z2503 57),Z3689⟩,⟨(R u71 Z740 71),(R (R Z1628 u28 28) u64 64),(R u62 (R u50 Z2770 50) 62),Z3873⟩,⟨(R Z943 u3 3),Z2023,Z3247,(R Z943 u3 3)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1191,(R (R Z2381 u106 106) u126 126),Z3528⟩,⟨(R u92 Z578 92),Z1503,(R Z2616 u59 59),Z3733⟩,⟨Z772,Z1751,Z2821,(R (R Z3977 u60 60) u124 124)⟩,⟨(R Z991 u28 28),Z2057,Z3321,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 Z363 71),Z1215,Z2415,Z3593⟩,⟨Z635,Z1560,(R u50 Z2660 50),Z3778⟩,⟨Z799,Z1828,Z2859,Z799⟩,⟨(R Z1049 u5 5),(R Z2192 u44 44),Z3380,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z1124 u82 82) u94 94),(R u37 Z2281 37),Z3446⟩,⟨Z493,Z1355,Z2475,Z3652⟩,⟨Z705,Z1595,(R u101 Z2742 101),Z3829⟩,⟨(R u50 Z883 50),(R u37 Z1909 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u50 Z883 50)⟩⟩,⟨⟨Z261,(R u71 Z1163 71),(R u42 Z2342 42),Z3506⟩,⟨(R Z544 u67 67),(R (R u92 Z1445 92) u124 124),(R u50 Z2551 50),Z3696⟩,⟨(R u71 Z748 71),(R (R Z1632 u28 28) u64 64),Z2783,Z3877⟩,⟨Z958,Z2029,(R (R Z3260 u123 123) u125 125),Z958⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1196,Z2388,Z3545⟩,⟨(R u92 Z592 92),(R u62 Z1510 62),(R (R Z2641 u113 113) u123 123),Z3753⟩,⟨Z777,Z1773,(R Z2832 u39 39),(R (R Z4014 u60 60) u124 124)⟩,⟨(R Z996 u28 28),(R u57 (R u42 Z2074 42) 57),Z3325,(R Z996 u28 28)⟩⟩,⟨⟨(R u71 Z368 71),Z1222,(R Z2430 u103 103),Z3602⟩,⟨(R Z647 u69 69),Z1565,Z2680,Z3784⟩,⟨Z804,Z1849,(R Z2884 u64 64),Z804⟩,⟨Z1060,(R (R Z2217 u105 105) u123 123),Z3386,Z1060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1080,(R (R Z2222 u105 105) u123 123),Z3424⟩,⟨(R u1 Z398 1),Z1228,(R (R Z2458 u44 44) u64 64),Z3614⟩,⟨Z678,Z1572,(R (R Z2699 u114 114) u124 124),Z3801⟩,⟨(R u1 Z827 1),Z1869,Z2889,(R u1 Z827 1)⟩⟩,⟨⟨Z159,(R u7 Z1135 7),(R u101 Z2304 101),Z3467⟩,⟨Z500,(R (R Z1366 u28 28) u59 59),Z2485,Z3660⟩,⟨(R u7 Z719 7),Z1605,(R u62 (R u50 Z2758 50) 62),Z3837⟩,⟨Z922,(R u101 Z1936 101),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z922⟩⟩,⟨⟨Z288,(R u71 Z1174 71),(R u62 (R u42 Z2348 42) 62),Z3514⟩,⟨Z551,(R Z1471 u61 61),(R (R u50 Z2563 50) u58 58),Z3713⟩,⟨Z761,(R Z1656 u94 94),(R (R Z2805 u114 114) u126 126),Z3882⟩,⟨Z970,(R Z2035 u39 39),Z3300,Z970⟩⟩,⟨⟨(R u7 Z339 7),Z1201,(R Z2404 u39 39),Z3574⟩,⟨Z609,Z1553,Z2647,Z3759⟩,⟨Z787,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2839,(R (R Z4111 u60 60) u124 124)⟩,⟨Z1032,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3337,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1099,Z2267,Z3433⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R u57 Z1250 57),Z2464,Z3618⟩,⟨Z693,Z1583,(R u37 Z2710 37),Z3821⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R u101 Z1891 101),Z2908,(R (R (R Z859 u82 82) u89 89) u113 113)⟩⟩,⟨⟨Z179,(R u7 Z1143 7),(R u42 Z2330 42),Z3483⟩,⟨(R Z515 u3 3),(R (R Z1393 u89 89) u123 123),(R u57 (R u50 Z2493 50) 57),Z3666⟩,⟨(R u7 Z725 7),Z1614,(R u50 Z2766 50),Z3861⟩,⟨Z935,(R u101 Z1940 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z935⟩⟩,⟨⟨Z293,Z1183,(R (R Z2376 u106 106) u126 126),Z3524⟩,⟨(R (R Z570 u28 28) u44 44),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2594,Z3719⟩,⟨Z769,(R u50 (R u42 Z1729 42) 50),Z2811,Z3886⟩,⟨Z982,Z2054,(R (R Z3316 u124 124) u126 126),Z982⟩⟩,⟨⟨(R u7 Z343 7),Z1209,Z2409,Z3579⟩,⟨(R Z625 u5 5),Z1557,Z2654,Z3764⟩,⟨Z795,Z1819,Z2850,(R (R Z4159 u60 60) u124 124)⟩,⟨(R Z1044 u5 5),Z2170,Z3372,(R Z1044 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1105,(R (R Z2275 u106 106) u124 124),Z3439⟩,⟨(R u42 Z455 42),(R Z1256 u26 26),Z2472,Z3644⟩,⟨(R Z702 u94 94),Z1591,(R Z2722 u61 61),Z3826⟩,⟨Z876,(R u37 Z1906 37),(R u57 Z2926 57),Z876⟩⟩,⟨⟨Z186,(R u7 Z1149 7),(R u62 Z2339 62),Z3501⟩,⟨Z535,(R u92 (R u90 Z1431 90) 92),(R u57 Z2506 57),Z3690⟩,⟨(R u71 Z742 71),(R (R Z1629 u28 28) u64 64),(R u62 (R u50 Z2771 50) 62),Z3874⟩,⟨Z947,Z2025,Z3257,Z947⟩⟩,⟨⟨(R u71 Z320 71),Z1193,Z2382,Z3530⟩,⟨(R u92 Z580 92),(R u62 Z1504 62),(R Z2618 u59 59),Z3739⟩,⟨Z774,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2824,Z3994⟩,⟨(R Z992 u28 28),(R Z2059 u103 103),Z3322,(R Z992 u28 28)⟩⟩,⟨⟨(R u71 Z364 71),Z1217,Z2418,Z3596⟩,⟨Z637,Z1562,(R u50 Z2663 50),Z3780⟩,⟨Z800,(R Z1842 u44 44),Z2869,Z800⟩,⟨Z1051,(R (R Z2193 u44 44) u59 59),Z3382,Z1051⟩⟩⟩,⟨⟨⟨Z141,(R Z1126 u94 94),(R u37 Z2285 37),Z3449⟩,⟨Z494,Z1358,Z2476,Z3653⟩,⟨(R u7 Z710 7),Z1597,(R (R Z2748 u113 113) u125 125),Z3830⟩,⟨(R Z885 u26 26),(R u37 Z1910 37),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R Z885 u26 26)⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1167 71),(R u62 Z2343 62),Z3508⟩,⟨(R Z545 u67 67),Z1447,(R u50 Z2553 50),Z3707⟩,⟨(R u71 Z749 71),(R u92 Z1637 92),Z2795,Z3878⟩,⟨(R Z964 u67 67),Z2030,(R Z3262 u123 123),(R Z964 u67 67)⟩⟩,⟨⟨Z334,Z1197,Z2389,Z3546⟩,⟨(R Z594 u74 74),(R u62 Z1515 62),(R (R Z2642 u113 113) u123 123),Z3754⟩,⟨Z778,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2833,(R (R Z4047 u60 60) u124 124)⟩,⟨(R Z1019 u82 82),(R u42 Z2124 42),Z3327,(R Z1019 u82 82)⟩⟩,⟨⟨(R u71 Z369 71),Z1223,(R Z2432 u103 103),Z3604⟩,⟨Z652,Z1566,Z2683,Z3786⟩,⟨Z806,Z1864,(R Z2885 u64 64),Z806⟩,⟨Z1064,(R Z2218 u105 105),Z3388,Z1064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264141 ok2264141)
