import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (lf 1204357) (lf 101716973658265) (lf 132506789388489) (lf 109963645616186)) (node (lf 118207768879251) (lf 1459221259950293061) (lf 9445818464107209818288) (lf 118207768879251)) (node (lf 123705863938201) (lf 1008921229187940496) (lf 141304358772929) (lf 123705863938201)) (node (lf 12819243183) (lf 9298154428528259072156) (lf 138548666662936) (lf 12819243183))) (node (node (lf 92919001325701) (lf 12953493677) (lf 68727060930637) (lf 138551351017536)) (node (lf 119307817394327) (lf 5369307204) (lf 2072757) (lf 119307817394327)) (node (lf 55528894308389) (lf 7919558738) (lf 3326257) (lf 55528894308389)) (node (lf 106114751783081) (lf 1843297) (lf 94569274638376) (lf 106114751783081))) (node (node (lf 11678236816) (lf 69823216705591) (lf 132507057627309) (lf 123159664394326)) (node (lf 1286173) (lf 181426532859980) (lf 8389615723) (lf 1286173)) (node (lf 100617059377319) (lf 1008925627905638600) (lf 3211631) (lf 100617059377319)) (node (lf 1482805) (lf 9445746397716005191888) (lf 102266124582956) (lf 1482805))) (node (node (lf 46731190542357) (lf 9371810785588751483038) (lf 140203773452463) (lf 138553901154406)) (node (lf 8191210140627843104918) (lf 15906611405) (lf 572024230805094462) (lf 8191210140627843104918)) (node (lf 97318121824393) (lf 68725718556749) (lf 1867876) (lf 97318121824393)) (node (lf 105015777091735) (lf 1892455) (lf 125356405981236) (lf 105015777091735)))) (node (node (node (lf 9463472261) (lf 12819325099) (lf 1080992019110461640) (lf 125356808634426)) (node (lf 100615985488019) (lf 125907571875973) (lf 974947) (lf 100615985488019)) (node (lf 106113677861009) (lf 1744981) (lf 141303419248833) (lf 106113677861009)) (node (lf 12819226791) (lf 69825498701911) (lf 100066027552796) (lf 12819226791))) (node (node (lf 110512261177481) (lf 16980123821) (lf 68726792429613) (lf 123158724870216)) (node (lf 7969714099905612644488) (lf 119311039013063) (lf 138553767657652) (lf 7969714099905612644488)) (node (lf 125905424130211) (lf 118761685827734) (lf 3162443) (lf 125905424130211)) (node (lf 132503030833321) (lf 53332622835744) (lf 105564391079976) (lf 132503030833321))) (node (node (lf 10805715081) (lf 106115691372703) (lf 9298240007367613317292) (lf 138552827412566)) (node (lf 14832345237) (lf 15705260236) (lf 8523833435) (lf 14832345237)) (node (lf 127005875364007) (lf 14967087323) (lf 1245208) (lf 127005875364007)) (node (lf 3557179412) (lf 9445746397715736690848) (lf 123156845821996) (lf 3557179412))) (node (node (lf 86321931657363) (lf 35738289045536) (lf 1144045712696983726) (lf 139654889193596)) (node (lf 53330676293661) (lf 1513271052884082760) (lf 140203773386943) (lf 53330676293661)) (node (lf 8560081976655523119240) (lf 105181121531399715726917660) (lf 2080894) (lf 8560081976655523119240)) (node (lf 104465954168982) (lf 7919747175) (lf 139650057355316) (lf 104465954168982)))) (node (node (node (lf 10000375941) (lf 12953542813) (lf 16040943787) (lf 139650460008506)) (node (lf 963870386419851410) (lf 127008023060679) (lf 1007699) (lf 963870386419851410)) (node (lf 7084274890716363292816) (lf 46734747664404) (lf 3285391) (lf 7084274890716363292816)) (node (lf 1450033) (lf 140202833862871) (lf 116558702215196) (lf 1450033))) (node (node (lf 86321394720901) (lf 16980025501) (lf 139104396091627) (lf 139651399532616)) (node (lf 7969822190145161560200) (lf 128107132035269) (lf 974903) (lf 7969822190145161560200)) (node (lf 99517145063557) (lf 119311441764505) (lf 3293515) (lf 99517145063557)) (node (lf 106114751733905) (lf 123710025212065) (lf 123156577386536) (lf 106114751733905))) (node (node (lf 14027071633) (lf 105015911309487) (lf 1648386740367253610) (lf 131956428636256)) (node (lf 12819112095) (lf 7315497029) (lf 8389607532) (lf 12819112095)) (node (lf 1384489) (lf 1810525) (lf 1474612) (lf 1384489)) (node (lf 12148056213) (lf 1876069) (lf 138550008840236) (lf 12148056213))) (node (node (lf 99516339658901) (lf 17248559295) (lf 62129789829200) (lf 99516339658901)) (node (lf 88521357631641) (lf 114912724066449) (lf 1153061708313116862) (lf 88521357631641)) (node (lf 1400875) (lf 123709890928845) (lf 100065759117336) (lf 1400875)) (node (lf 106115288719541) (lf 127558852591782) (lf 116560447045686) (lf 106115288719541)))) (node (node (node (lf 13221666949) (lf 16980074677) (lf 68726792478821) (lf 123158187999296)) (node (lf 2147688468) (lf 1646665) (lf 679987) (lf 2147688468)) (node (lf 93469629776035) (lf 990910679573102740) (lf 3211553) (lf 93469629776035)) (node (lf 62126769446953) (lf 140202699579551) (lf 126454307012636) (lf 62126769446953))) (node (node (lf 918828892453707908) (lf 1564735) (lf 132507057823949) (lf 126458065109076)) (node (lf 981871590655615122) (lf 8560226109437932765320) (lf 7986798679) (lf 981871590655615122)) (node (lf 8412526040113757855906) (lf 123709622493385) (lf 3277149) (lf 8412526040113757855906)) (node (lf 8855234388183685070992) (lf 123709890961617) (lf 138549740404776) (lf 8855234388183685070992))) (node (node (lf 10403094675) (lf 140200551866527) (lf 132507192058031) (lf 131956697071716)) (node (lf 14966579355) (lf 15906513101) (lf 2105597) (lf 14966579355)) (node (lf 3221561380) (lf 68725987057749) (lf 1638472) (lf 3221561380)) (node (lf 64875347238962) (lf 59380406698020) (lf 105565196386356) (lf 64875347238962))) (node (node (lf 117110136316053) (lf 1613893) (lf 141303419314385) (lf 117110136316053)) (node (lf 123705863954585) (lf 123709085524113) (lf 141304359002337) (lf 123705863954585)) (node (lf 1417261) (lf 123709890863261) (lf 116558433779736) (lf 1417261)) (node (lf 106115288719513) (lf 128108608659625) (lf 131953610063926) (lf 106115288719513))))) (node (node (node (node (lf 1335429) (lf 106115288604825) (lf 132506789388457) (lf 116560715481146)) (node (lf 100615985504407) (lf 117111747322053) (lf 9445818464106941382832) (lf 100615985504407)) (node (lf 106113677893777) (lf 1080978823225868432) (lf 141304224686305) (lf 106113677893777)) (node (lf 16040468655) (lf 9298167940976408625308) (lf 92369446043676) (lf 16040468655))) (node (node (lf 110511187370117) (lf 12953493661) (lf 68727060930605) (lf 139650862661696)) (node (lf 119307280507017) (lf 114912455614661) (lf 1876181) (lf 119307280507017)) (node (lf 55528894341157) (lf 7919616087) (lf 3350935) (lf 55528894341157)) (node (lf 132503030849705) (lf 53332690051105) (lf 98967321215016) (lf 132503030849705))) (node (node (lf 9731940489) (lf 106115691405495) (lf 130307497500845) (lf 125358687682646)) (node (lf 51129505521685) (lf 1794253) (lf 8389615707) (lf 51129505521685)) (node (lf 127005875314855) (lf 977398781112287384) (lf 3285391) (lf 127005875314855)) (node (lf 29140480991253) (lf 8302034753247350751392) (lf 109962706092076) (lf 29140480991253))) (node (node (lf 46732801155093) (lf 1581121) (lf 1144046262788374758) (lf 139653412798566)) (node (lf 1318945) (lf 14832738445) (lf 572024230804963390) (lf 1318945)) (node (lf 128104984289445) (lf 68725718556701) (lf 1884262) (lf 128104984289445)) (node (lf 105015642742935) (lf 64878568857698) (lf 126455917625396) (lf 105015642742935)))) (node (node (node (lf 10000343173) (lf 104466155389082) (lf 1049465172316979368) (lf 126456320278586)) (node (lf 118209782145171) (lf 954875284611965060) (lf 974931) (lf 118209782145171)) (node (lf 123705863905425) (lf 51132995510293) (lf 1157564759124345056) (lf 123705863905425)) (node (lf 16040452263) (lf 1576312652513886294) (lf 102265050841116) (lf 16040452263))) (node (node (lf 110512261243017) (lf 16980123805) (lf 68726792233005) (lf 126457259802696)) (node (lf 7969822190145161576596) (lf 114912455614601) (lf 1040503) (lf 7969822190145161576596)) (node (lf 99517413531813) (lf 999917878962077846) (lf 3195211) (lf 99517413531813)) (node (lf 106114751766673) (lf 53332488618016) (lf 109962437656616) (lf 106114751766673))) (node (node (lf 11879456905) (lf 140200686117047) (lf 1957999) (lf 139652339056726)) (node (lf 14832345229) (lf 5436448837) (lf 8523833403) (lf 14832345229)) (node (lf 819750800968704162) (lf 14832853147) (lf 1277980) (lf 819750800968704162)) (node (lf 29140413874196) (lf 9445746396616225063072) (lf 125355869110316) (lf 29140413874196))) (node (node (lf 99516071190675) (lf 4362469408) (lf 1974385) (lf 99516071190675)) (node (lf 53330676293657) (lf 1513271053890756684) (lf 140754603065566) (lf 53330676293657)) (node (lf 8560118005452542083208) (lf 123709890978005) (lf 85772107743256) (lf 8560118005452542083208)) (node (lf 101167352037526) (lf 131407277777095) (lf 102266795671606) (lf 101167352037526)))) (node (node (node (lf 11074117765) (lf 16980123835) (lf 130857723322538) (lf 109964048269376)) (node (lf 1253401) (lf 14362935495) (lf 1007667) (lf 1253401)) (node (lf 11208532131) (lf 50583239688212) (lf 3350935) (lf 11208532131)) (node (lf 35737416605737) (lf 123710025162911) (lf 117658213859356) (lf 35737416605737))) (node (node (lf 95118293082253) (lf 16979959965) (lf 132507057873069) (lf 117661971955796)) (node (lf 87421711769747) (lf 128107668971721) (lf 8523800679) (lf 87421711769747)) (node (lf 125906229469349) (lf 123709622509769) (lf 3342667) (lf 125906229469349)) (node (lf 132504104607913) (lf 123710025179345) (lf 125355600674856) (lf 132504104607913))) (node (node (lf 14027202705) (lf 105015911309471) (lf 132507192090855) (lf 138553498501216)) (node (lf 14966595743) (lf 7315628109) (lf 8389607516) (lf 14966595743)) (node (lf 3221561380) (lf 68725987057755) (lf 1490998) (lf 3221561380)) (node (lf 1482917) (lf 59930162520101) (lf 139649520484396) (lf 1482917))) (node (node (lf 117108525703317) (lf 141300197744817) (lf 62129789829168) (lf 117108525703317)) (node (lf 106113677910173) (lf 132506252353741) (lf 1153061708313116862) (lf 106113677910173)) (node (lf 837765199746654370) (lf 139103322218709) (lf 102264782405656) (lf 837765199746654370)) (node (lf 101717107974313) (lf 130857387475110) (lf 117659958689846) (lf 101717107974313)))) (node (node (node (lf 13221798021) (lf 12550774941) (lf 68726792478765) (lf 125357211287616)) (node (lf 101715094462613) (lf 5369307204) (lf 549504032302579762) (lf 101715094462613)) (node (lf 1351717) (lf 1761367) (lf 3277089) (lf 1351717)) (node (lf 1369155862660481064) (lf 1008928926708973726) (lf 131951865233436) (lf 1369155862660481064))) (node (node (lf 1302673) (lf 35738356244535) (lf 132507057823917) (lf 131955623329876)) (node (lf 981886983952629915) (lf 8560262138234951729288) (lf 7986798647) (lf 981886983952629915)) (node (lf 8412526040113556504708) (lf 123709622493337) (lf 3211615) (lf 8412526040113556504708)) (node (lf 3691421747) (lf 123709890896033) (lf 139649252048936) (lf 3691421747))) (node (node (lf 84672462880915) (lf 140200551833775) (lf 140203907735727) (lf 138553766936676)) (node (lf 12819095703) (lf 14832738501) (lf 2089087) (lf 12819095703)) (node (lf 97318121824421) (lf 53332555767837) (lf 1736788) (lf 97318121824421)) (node (lf 64875347238962) (lf 55531914428452) (lf 109963242962996) (lf 64875347238962))) (node (node (lf 7822230218758660702340) (lf 55531042054213) (lf 9445818464107210014928) (lf 7822230218758660702340)) (node (lf 123708011454623) (lf 132505178546321) (lf 141304359002305) (lf 123708011454623)) (node (lf 26941055131685) (lf 139103322218653) (lf 117657945423896) (lf 26941055131685)) (node (lf 101717107875993) (lf 132506789404873) (lf 138550679928886) (lf 101717107875993))))) (node (node (node (node (lf 1335443) (lf 864792845495992488) (lf 128108474212521) (lf 117660227125306)) (node (lf 118208171548823) (lf 125908377215173) (lf 9445818463007429755056) (lf 118208171548823)) (node (lf 123705863938193) (lf 1080987069898653840) (lf 141304224686273) (lf 123705863938193)) (node (lf 11745452199) (lf 1826911) (lf 94568469331996) (lf 11745452199))) (node (node (lf 92919001391241) (lf 16980123829) (lf 62129722466349) (lf 116561655005256)) (node (lf 119309428072601) (lf 128106595147973) (lf 1876149) (lf 119309428072601)) (node (lf 95119098552483) (lf 122060287959238) (lf 3178821) (lf 95119098552483)) (node (lf 132504104607919) (lf 53332622934096) (lf 100066832859176) (lf 132504104607919))) (node (node (lf 11879456909) (lf 140200686117051) (lf 139104127393965) (lf 126458199326806)) (node (lf 10805813389) (lf 1925325) (lf 8389615675) (lf 10805813389)) (node (lf 100617059360931) (lf 6376104027) (lf 3252619) (lf 100617059360931)) (node (lf 29140413874196) (lf 9445746397716005191840) (lf 116559775957036) (lf 29140413874196))) (node (node (lf 46732801187861) (lf 4362584112) (lf 1080995317913796782) (lf 138554572243056)) (node (lf 35736342732825) (lf 1712209) (lf 572024230268092478) (lf 35736342732825)) (node (lf 6789194545579406164104) (lf 68725718491165) (lf 1966192) (lf 6789194545579406164104)) (node (lf 855785096552431766) (lf 64878568857698) (lf 131953475846196) (lf 855785096552431766)))) (node (node (node (lf 11074084997) (lf 12953542837) (lf 7449976939) (lf 131953878499386)) (node (lf 118209782210711) (lf 1026932878649892996) (lf 974899) (lf 118209782210711)) (node (lf 123708011454617) (lf 50583239802948) (lf 1157564759124213952) (lf 123708011454617)) (node (lf 16040583343) (lf 123710025195735) (lf 105563585773596) (lf 16040583343))) (node (node (lf 900803498022609028) (lf 12148121757) (lf 110016382146554406048989228) (lf 131954818023496)) (node (lf 7969822186296669536392) (lf 119310502125705) (lf 974951) (lf 7969822186296669536392)) (node (lf 95119098552453) (lf 122060220711062) (lf 3244363) (lf 95119098552453)) (node (lf 132504104607917) (lf 123710025212121) (lf 116559507521576) (lf 132504104607917))) (node (node (lf 14026940553) (lf 140200686117039) (lf 69826572574823) (lf 125359358771296)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 2072701) (lf 8117288054694580748428)) (node (lf 1035923583082487970) (lf 14967070875) (lf 1376296) (lf 1035923583082487970)) (node (lf 29140413874196) (lf 6913040483) (lf 126455380754476) (lf 29140413874196))) (node (node (lf 117108257235091) (lf 12953575601) (lf 62129856946257) (lf 117108257235091)) (node (lf 1297089471455658008) (lf 123709085556937) (lf 140754603065534) (lf 1297089471455658008)) (node (lf 8560118009301034123400) (lf 139103322218715) (lf 92369177608216) (lf 8560118009301034123400)) (node (lf 855785096552431766) (lf 130857454854342) (lf 105565330604086) (lf 855785096552431766)))) (node (node (node (lf 13221601413) (lf 12550840493) (lf 1941613) (lf 116561118134336)) (node (lf 204820) (lf 15436677319) (lf 811091) (lf 204820)) (node (lf 11476967587) (lf 121510599237829) (lf 3227925) (lf 11476967587)) (node (lf 62125695672361) (lf 140202833862815) (lf 123155772080156) (lf 62125695672361))) (node (node (lf 112711552868493) (lf 864793395117523100) (lf 130307900350637) (lf 123159530176596)) (node (lf 102814874558611) (lf 8560262142083443769540) (lf 8523800663) (lf 102814874558611)) (node (lf 125905424130181) (lf 123709622509721) (lf 3178833) (lf 125905424130181)) (node (lf 132503030800529) (lf 123710025179297) (lf 126455112319016) (lf 132503030800529))) (node (node (lf 7674638256168252833928) (lf 140200551866551) (lf 140203907735787) (lf 139653010145376)) (node (lf 10671579287) (lf 14027432133) (lf 68727664902236) (lf 10671579287)) (node (lf 335908) (lf 68725718605909) (lf 1523770) (lf 335908)) (node (lf 1499191) (lf 59930162274341) (lf 100067638165556) (lf 1499191))) (node (node (lf 99516071190661) (lf 17248559281) (lf 62129655382064) (lf 99516071190661)) (node (lf 123705863954589) (lf 132505178579089) (lf 140203706269886) (lf 123705863954589)) (node (lf 1053937981860438178) (lf 123709890928797) (lf 105563317338136) (lf 1053937981860438178)) (node (lf 101717107974297) (lf 132506789404901) (lf 125356540198966) (lf 101717107974297)))) (node (node (node (lf 7231862348606289805445) (lf 16980074669) (lf 68727060930661) (lf 126456722931776)) (node (lf 119307280507029) (lf 598084) (lf 2072805) (lf 119307280507029)) (node (lf 29140078370853) (lf 64877494984786) (lf 3326241) (lf 29140078370853)) (node (lf 106114751783085) (lf 1144037465621479582) (lf 138548935098396) (lf 106114751783085))) (node (node (lf 1433745) (lf 69823350956091) (lf 139104396091597) (lf 138552693194836)) (node (lf 981886983818403986) (lf 8560262142083443769480) (lf 7986667575) (lf 981886983818403986)) (node (lf 8412526040113757855876) (lf 119311307448473) (lf 3318163) (lf 8412526040113757855876)) (node (lf 3959857203) (lf 141302345441489) (lf 98967589650476) (lf 3959857203))) (node (node (lf 1220629) (lf 140200551833759) (lf 140203773485287) (lf 139653278580836)) (node (lf 14966579351) (lf 15906480325) (lf 69826438225983) (lf 14966579351)) (node (lf 92919941079177) (lf 68725987057741) (lf 1753174) (lf 92919941079177)) (node (lf 7919296562) (lf 59380406452260) (lf 116560312827956) (lf 7919296562))) (node (node (lf 7822230220957683957892) (lf 55531042086981) (lf 9445818464107210014896) (lf 7822230220957683957892)) (node (lf 88521223381137) (lf 132506252353681) (lf 141304358904033) (lf 88521223381137)) (node (lf 11611185293) (lf 9298167940976811344076) (lf 125354526933016) (lf 11611185293)) (node (lf 106115288703145) (lf 132506789404841) (lf 139650191573046) (lf 106115288703145))))) (node (node (node (node (lf 10872832132) (lf 549473243359494186) (lf 132506789159081) (lf 123157785346106)) (node (lf 118209782161559) (lf 117111478853765) (lf 1007735) (lf 118209782161559)) (node (lf 123708011454621) (lf 5839167571) (lf 141304224555201) (lf 123708011454621)) (node (lf 12819226795) (lf 69825498701915) (lf 98966515908636) (lf 12819226795))) (node (node (lf 110511187435657) (lf 12953428125) (lf 68726792429645) (lf 117661166649416)) (node (lf 6789122479188201341064) (lf 110514274869385) (lf 1745077) (lf 6789122479188201341064)) (node (lf 99517145063587) (lf 122060287959190) (lf 3227973) (lf 99517145063587)) (node (lf 97318390276241) (lf 53332622934048) (lf 102265856147496) (lf 97318390276241))) (node (node (lf 14026940557) (lf 106115691372719) (lf 9298240007368016167084) (lf 131955757547606)) (node (lf 10537312397) (lf 1925339) (lf 8523833451) (lf 10537312397)) (node (lf 127005875298467) (lf 6241869907) (lf 3219847) (lf 127005875298467)) (node (lf 3557179428) (lf 9445746397716005126304) (lf 117659287601196) (lf 3557179428))) (node (node (lf 1243039678521868309) (lf 4362584096) (lf 1144046262788374702) (lf 139654083887216)) (node (lf 53328528777241) (lf 62128917192777) (lf 572022031244836926) (lf 53328528777241)) (node (lf 8560118009301034123428) (lf 105180088500219139439820828) (lf 2064508) (lf 8560118009301034123428)) (node (lf 104465954168998) (lf 7919689826) (lf 138550545711156) (lf 104465954168998)))) (node (node (node (lf 13221568645) (lf 12953542829) (lf 16040960235) (lf 138550948364346)) (node (lf 963857191877664914) (lf 1026937276964839556) (lf 1007715) (lf 963857191877664914)) (node (lf 123708011454609) (lf 50583239802900) (lf 3187075) (lf 123708011454609)) (node (lf 8781505959783715651750) (lf 140202833862875) (lf 109961632350236) (lf 8781505959783715651750))) (node (node (lf 900812294115631236) (lf 16980025517) (lf 132507057873125) (lf 138551887888456)) (node (lf 7969822190145161576584) (lf 128106595147913) (lf 974935) (lf 7969822190145161576584)) (node (lf 125905692598437) (lf 123709622509781) (lf 3260747) (lf 125905692598437)) (node (lf 132503030833297) (lf 123710025212113) (lf 117659019165736) (lf 132503030833297))) (node (node (lf 11879587985) (lf 140200686117023) (lf 1648379043718709350) (lf 126458870415456)) (node (lf 10805829783) (lf 6241755205) (lf 68727664902236) (lf 10805829783)) (node (lf 1035927981531652258) (lf 122060556427418) (lf 1409068) (lf 1035927981531652258)) (node (lf 3557064724) (lf 7181492323) (lf 131952938975276) (lf 3557064724))) (node (node (lf 86321931657349) (lf 12953575585) (lf 62129856946225) (lf 86321931657349)) (node (lf 1297089473536073756) (lf 132505178579145) (lf 140754602934462) (lf 1297089473536073756)) (node (lf 8560118009301034107016) (lf 123709890977949) (lf 98966247473176) (lf 8560118009301034107016)) (node (lf 104465886920854) (lf 130857454854310) (lf 109963377180726) (lf 104465886920854)))) (node (node (node (lf 11074183301) (lf 12550840477) (lf 68727060930667) (lf 117660629778496)) (node (lf 262169) (lf 15436792007) (lf 811059) (lf 262169)) (node (lf 11476983971) (lf 121510330671253) (lf 3326229) (lf 11476983971)) (node (lf 62126769446957) (lf 122610245099679) (lf 125354795368476) (lf 62126769446957))) (node (node (lf 95118293049477) (lf 1135009372759752860) (lf 139104127639725) (lf 125358553464916)) (node (lf 120409073885339) (lf 7969930299079227113608) (lf 8523800631) (lf 120409073885339)) (node (lf 125905692565637) (lf 119311441666201) (lf 3195229) (lf 125905692565637)) (node (lf 132504104607889) (lf 123710025113761) (lf 131952670539816) (lf 132504104607889))) (node (node (lf 10134659219) (lf 140200551866543) (lf 140203907735783) (lf 126459138850916)) (node (lf 12819095707) (lf 14832771277) (lf 8389492828) (lf 12819095707)) (node (lf 393257) (lf 68725718605853) (lf 1572928) (lf 393257)) (node (lf 4161200178) (lf 59380406698052) (lf 102266661453876) (lf 4161200178))) (node (node (lf 117108257235077) (lf 9445602264933327044768) (lf 132507191877809) (lf 117108257235077)) (node (lf 106113677910169) (lf 132506252353737) (lf 141304359002353) (lf 106113677910169)) (node (lf 1053944578930204834) (lf 139103322218701) (lf 109961363914776) (lf 1053944578930204834)) (node (lf 106115288719529) (lf 128108608659657) (lf 126456051843126) (lf 106115288719529)))) (node (node (node (lf 92918464454789) (lf 16980074653) (lf 62129722662957) (lf 131954281152576)) (node (lf 88520954929289) (lf 655433) (lf 2072789) (lf 88520954929289)) (node (lf 55528357437477) (lf 64877494984786) (lf 3260721) (lf 55528357437477)) (node (lf 132503030849709) (lf 1144036915530088606) (lf 139648446742556) (lf 132503030849709))) (node (node (lf 1433759) (lf 69823350956087) (lf 139104396091565) (lf 139652204838996)) (node (lf 981886983952621714) (lf 8560262142083443753096) (lf 8523849851) (lf 981886983952621714)) (node (lf 100616656707747) (lf 123709622395033) (lf 3309933) (lf 100616656707747)) (node (lf 3959873587) (lf 123709622460577) (lf 100067101294636) (lf 3959873587))) (node (node (lf 29139004497941) (lf 7084410014100092207262) (lf 140203773485231) (lf 131956831289446)) (node (lf 14966841503) (lf 13758931085) (lf 572024230805094494) (lf 14966841503)) (node (lf 128104447402149) (lf 68725987057693) (lf 1835104) (lf 128104447402149)) (node (lf 7919353911) (lf 1062977070777794724) (lf 117659824472116) (lf 7919353911))) (node (node (lf 100615582834835) (lf 1459212463857270853) (lf 8892402629997261095088) (lf 100615582834835)) (node (lf 106113677893785) (lf 1080987069898653896) (lf 141304358904001) (lf 106113677893785)) (node (lf 8707655931444491223180) (lf 9298167940976811344028) (lf 131951596797976) (lf 8707655931444491223180)) (node (lf 106115288703129) (lf 128108608430249) (lf 105565599039546) (lf 106115288703129))))))
set_option maxRecDepth 524288 in
private def p2480437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xde42b5409181021e1404880cb077615d412581f709de0ec41ca82770cef06c435e43bb83f60eec086824b0e4209dc0d084ef075e0eb42b943bb82f20d443d083bb0762042c35543bb8cee07ec1a883bb07720eb435581b50f360b8c27784eb08aa0b241b780390022004c05381e302c91aae27884ee8cef07ec012802109e207a40f3807f0d9d13c612d825d00810eee05880af00ba021c3a5861681970d4427e80ca8603021c057409181020d441808091019714043d04091860202043c2835101961e7c1a887a1075e0ee41dd8179099a070427883510f42080c33b803b004a0242278c3b90776080c27880250e4202c412280c9046d13c610182d7077613c418181a100561aac042804081970c043c283510f3e0c04040817906a21e8408680cb036206842b983ad0ced15ce1e483950081032e26681c101950c06040878502f213340e084fd060206cc3c68573019704341018277048a08dc06584f10f37009402a45738f1a06cc27e83510ae206ec3d387a9048a15cc262879b090a105426a47a989fa13ba3d3c4fd06921e6c24284830f4b0b843d1c45505911e6e20181c7024615f23c6c4fd05fa0ebc33bc6e309dd15ae2b5867580ca1d2a278c2030dc609da180c5ed03760c042c6806503910dfe1628676860302041bc836f059211540dd84fd0d1a186c201842f08f60ebc27540818f0a0d443c5879b0f4602042d484030f1a1e5c08d82790eda0f7a040c4cd06120d443c5837f060213c404082a98f161532040c0c9019613fc0d98403040609dc127824b049a010433a8081004a1de4058805505520a4a278c2110d9a15ca180c4ff06fe040c07980ff0ada06cc0208301049a116c21c837d069213c23d1c79b06a21e143d287a70f4615f23d3c4ff06a21e2c266830906fe03fc36684d7085216cc30482030366091413b47a58c361e8e091878c8f431e7430f479f8afe1e7621184d68f370d4426b8799884615923cbc4d30f2b12441864793860e0c823c8c42908461962040c1b1004a029c0b786e101021e3e09a80068f1b1bd40e3478b8dea1a3a1c1c11d0eb90c06020845b08fa120420082d706010dfe1c182c306fd1e2624681c88f0f12fc26944bd86a212f23c2c3510f07018c25e47818dea07223bfc02902d91df625f84e28a4f15142934091815e02c402b80908ef700ac0b6477988ae0fb2362c1f70d891dde03284bd897a07223bac4c50ee70d7c269477180be0722299c53305811dbe03181c88edb105426b476b83760772360c1eb03d2062436042ad864e0ab41964769880619723b3c06f0ecb01a40034763892613523b0c359061d1d7e248830e8ebb06ec0e344bd89320c3a0edc4bd03b51d6e0d5819d0081071609081c48eb3065c3a6475780ba07223aac19304d51d4e13c829c8ea3037c1cf40d981b202fa3a7c14303cd1d36074826a8e970c1c1874749811607aa2fec4b10bf914b629682c08e8f03941334745810e0ca23a1c27b07b91d061ad87408d7309ec35c474184f60c4a39fc08703d11cf611c81e68e77039c04c4663895a198a39cc0870e6f07ec0f4409f813e059239ac40709091cce03f80068e6304fc0f3452f8a72144616085110a5d1cbe26a872d891e0f62395c1bd0d1d1aee09a86ba8e530b9c14f4727810e07aa392c3f902cd1c8e1ec848f09a10d2e1ca870c827b018c0e741398272000c09e405980b20d2c05c4721821206c410182768e3f1074268471d81a6013c020471b88ae0fb4275839105251c6622a843108f51c5e04180408e2b038c133471383460102388c14307e11c3e011828705751c360db81a500811c2e2188529887a0b22287c50f0a520b02369c0870da51c26226838909c91c1e0de81c68e0b0f341ec4703852e0ffc1494701897e13420e6c1bd03991bfe06c834d07391bf6183831e8df703c402044e78392126418844e589ce121c27246f9891a124c27144b7896e09040ed46f78376169237ac49309a51bce2268470816b02d402d46f18a560b02377c25704b20102376c39109dd1bae09281648a27144c29946e98712138a373c25503d11b9617b833f07951b8e126824f00811b860b6811302dd1b7e12181e88dbb050402046db825205aa36cc12b035205ba36bc14302d51b5622b84ec8da70a4419446d1897e10a426846cf827e001a366c4c509a51b2e09f81ea8d930f341ed46c7849613b2362c141048e07b20f2c13f03c91b0e0c086c181a2010235fc1a1028205b235ec1a100811aee0948006827705bc0b6811302750b5615e82bb05aa0a3a35cc30706211ade14883f08d6b0cf403680ac8d670bdc15e46b185ee0f2a357c06d000d1ab627c86188d570cfc08680ae8d53178420085e48d4f16a408685b08d4b1284253863c8d47036405c46a18a8e14aa34fc35b0d3b03a41d3469b87f20fba34cc0e504d51a5e1bc836f05911a561b184d28d2712ec1f2849703b903de07b810900811a461af83a68d1f04740e3468d8246071a0a7c117029d1a2e24783e48d1303ec08780408d0f0f341f241d98376076233ac203049e06cc02080250ce91a1609081c68d0706f40e4468186e20b2233fc0eb04cd19f617e83c68cf706ec0e44679807600f412f4677858e0e0233ac16d02de044c0a74673898a1342338c10501ea0102337c1270262001a336c3fd028605b2335c19704c9) (ReplayFast.packedGroup 6 0x214e22983ee863f124418f477987ea1de241dc83b09a121461c884fd09d5213e22b84eb01be13b2426c80d0639212e030874a909306a423e48478982106c26848458b8210a43044843889a1832420c353107f130c269483d89a6134416983530a5920961c288249077123c1eb483980be073a41bc0cf03d1110e13d8442882f105c26084d0906b039c348478980c61e22419c4b30f7120c61a884d2905f051c0f742db85b60a3a345c68b0f7d056608e8158905b01d40034495892a0f8a39dc05f0e7520ae090870490530c7c24886e888e7107c23948278326148a221c06308851abe03b86ae904b147c27548238bd613142fd48218416084405c407d815e02b407e807c831706240c584ec903f061408b81748e2706d438944438242110c09083da903b0dc417983ca903707e402c81e703d2052438b457583ea07aa17ac05904ed06be0d782f50ae920661c88324902f117c2764815896a0e2426f47c788521f1a409c35509a5204621184d08d33066434c4091860e12d4048476386b21d8a403c3630f0d1ff61ac87868fe70d6426945c981d6155a077c5550a92156c2e480ef0a9114661af859081df156c3f984c5100e19cc269880f04c60d641aa83610ffa106c29b851901de025a407c4c50d29203624a83e6900f1fcc262880709a5202e22a84ea900f201c2ab88098326055a403c7f306c620162a7822d0a95200e1ac855e90030fec0a383ee8d87023402045c98d86154229fc23d0ef9090612084e0885b14242af42c1885a0b0429f452f8b2a08b42e443678a5e0d9a3ffc24b03d11ff611182210b091fee0ee85528ff3092c37647f7894a196a3fac1930ba11fce2b387ef8fde156a3f8c38509c51fbe3f485488fdb065429147eb85e60f1a3f4c09500c61f9e25085508fcb12bc37e47e38fba16f23f0c2310a951f7e25885d48a7303a413345118a7214423eec23d0a8903ae07580968d5b13ec283865486271ab431142cd89f213dc32842cb859a0b2c18947db845e08c42c247d98a4e0a0229cc30f059e0c42288c5110a720da23ebc19102a51f5627d85050ccd1f4e2f484fb0bb11f462a887cf80c602523e6c23d0f811f2e22684b309bd1aae08e86aa85d30ba428785348f93132c11e86e88f8f047c1ec47c586b60c3a0a6c18902991f0e26586e88f83132c3df46e9896a1ba23dfc4b3089a1382378c3cd07cd0e9e1ad83a6888b14a42e74437888a10dc1644547883e1d0a2a2c19304c911d60ca84748a7b00ec0dc4523823e056202ac2550415007e00f80548a43148c29045178a46145a160c53d058114562a285148a6f151c37845318a8e14da160c53105810ec60fd83b08e1f0cf4387471989ee1c6225bc1bf096d1afe0fb86be8f7b095427a414f830a053a3ddc24b09fe09da3dcc44d0d0d1ede3af84d28f6b009402c47b38a020e441e247a18f4214761b1851c8f431e842a547ab889613d2361c0630d051a8635385528a870e2c16086a10a7514ae00f81648a3f112c1f2404f809e1b0a221c4970395067e0d7819f008110d622184350591113e160844f0a56151c2a0451b8a3e150c28d405780ae1eac2a747b1804a1e6c05882e3002200e23d7c0f300811eae3d087ab0aad1eb604681e88f570d4410786cd0a3a162a3d4c45b09011e9e043832a8f4b00ac05847038e060fba3d0c2270aad1e7e01380588f1b048432c478588760f7a3b5c4b103b91d8e03187808a3b01943c045138582144c28e471b825a001a37bc43b025e0f7a367c0650d05149628785248d7b1b342aa45fd895617f2355c1210b951a9e258876a8d2f12bc25885f28cc7181c30883890c0915d622084808ae71a5c2c5456b87f6115c241438181820e0225ec1bb0d090eee1488324875f0c1c186405780ae155c1a8878706a2134c36684910c220c3c03283ae876307a40f380830db90ebe108859e86ff0c1c04842e18282079a15ac483090a0b8420782c88307005c03e41718472112c27040cb8956198a048c389063d020616d82d70569016612482470081015e1a8809100ae016404083830f3a16da040c79d0bf1016604080590a02015c048878506a205c417b80cb038e06ec0de85710bd6043419f83c9072217cc3a5806506fd032e17b8501074204741a5856d0d4e100419f80cb0792120c24283490f4905c61a8817103060d2c3ae85f508521d8c0e3434b824604742d941838a020fd438d4171876212f40328183081605c40dd83ba82e31404347834b085e104c0b883af09e608e412285a7098a081a1d7c501075e0e543868480877716942c4872b042217aa0c1c50106a2060c24981bb037a13542f58415048a11ec1d784f283071404347868d069616cc217818308f50ec622a83b100ca073c0e4811d0ded0ec61a5811d0e561d742f5837f842216221a5c6970b05060e17e83af0dc613ca065c10d0a020cfc1a583c880b3015c04885a9070617b202bc08106a2032c02b805909fa1e8202cc0910102032c02b85a90306095402c41838102032c02b835109de13b41c883490c2e1e841a8845505920de433a858c80b31cac2ff405782f20c2426681c1049607e4280810d04ee13bc27683af075a0e540c18573009602c405780c900ae08dc1bf805900fa082c0018174819702043c285750a02092c277850106a20e441a4857b0f3a15fc27684550592)) (q (ReplayFast.packedGroup 6 0x7ba221c443090e128c07586510e3e19322dac6430e3e191c1fe88f48887110c2ab456b8d1a1732290c14307dd110e075849f0ca50dce29985210335071625581c50b760dcc25885a5095a16d422187890b5a128c2d988e10ad616da221c1c506e616e411585830426072e3568554838b0dcc13181c5039624042808443095a12c402b872504961a5c2fb85f107220dac340845d09d5110e1b981c512021404221878d04960934258869707221a241e2832f11c91e361b981c512021c9628086ed0d8f12bc2ae46b18f1218ca221c373038a24043c484b10886092c25185f0888712bc28086ed1219072e0e283730d621b1c28084af09621c94258850103960e4424f86ed0496093c12685f50be2110c34480410bde0be43bcc3330791072e257864302421234115859300be072a363c373038a1ac4255848d0cd21974090849f0c7e018c0e546b1891a1ac43b78501096212bc36387258bf61fe432446c78a0212c4363849f0dda092c2f846c7895e127c31946b18956127433441c58f1207122e4c6b10cc112263948558838b12340e284890ee21642244c3730126084407741c5895a07142e484890d63193c41f85988b93128c0e284ad06e6122432b88650b91122648084b10912154c1b9856b0ac912260e284a3091215822e4c2270b99071625181c50acd15ae27f84570d8d07161b9848d045615ac2ca864d00be07122b5c37304561cec47d859689131224475437386e615ac3c485ac8ad7172448084af06e616bc25685b50ad620642db456b86e6127c2dc84870e3e128c2d943738b9224041b988fd095e185c1c884ad0c3a0cbc19282910c26025402e805f0b1a0dd4392829c87770ccc1dd43738f121724480848d02ae0dcc2b586b10ef21e3441886850c6d20c61c8832f064a206414a478d895a128c40c86388ef312bc256848d0ef2240a358c1c1091a18ec0e384a30f1915ae25784ad090e15ac27e82f70d620e44199883107811ac6257848d121a240a2b5c6470c761ac432f437382ae12c425784ad0b922404485890706e615ac33086490cca206622b88508ad712b42b584af093e238a1b9c90b095e12b41b9863d0cc21924358c33910310dce25683730ad70e44275849f121d0dce25784ad0c661a5c322864706720dcc36a82f70d62096c2b5871d0781241e48589070ef20e4424e863d0bf61984332832f07ea115c19384f303c60fba487c63908ae18ea3bcc2930c8a1de432349078946241c31c490d894618ca485c4f909fa19920abc19902ad0a7e172829e9213048438349078c6618ec1488778850f0a1c18c45c98b92157a482c23904cd240e3428642920312ac2b448ff891a23ba47ec7890c2923ee090848d038d23e608e88f78326054a47ac45707dd12ee33084bb0bf523ce119865a91e3017c04c46ab86961aac2d048ef8ede18f2476c48d038e04842b048eb82420f6620e83d891cb16942fa85f100c62392474c6ff064d1c9613c8318801f1aec392400b825a05a4007800b0631239e33b8273011a07b2472c48d038902de1b780b691c7189c31984430c852386243871e91bf08f413343dd84f20f721b2c42106ca135a0a5c27b0619045e08b814a878f0d441e348dd80fe07aa46dc11d039d0f1e07183c691b30d6446bc27b0f2d23560908154915b22b445b804083bf18dc031857c83af077c24681d6905f051c417809b03cd234e2d680570b45234625a85de919f0f1c2af478d8b6e1e342f248cd86ea0f0a465c4bf0dd1232624384d0918f10a426a48c5884e230e1ae84d6918322b40f38119030e0982448c1f903d120ae090882b082a1f5c24240b7816e0d3a3d7c203004a029a224c1f70f5d111e22382c5089120a625a8828892b12e424a46d3866e1b4a006c1f7001920de12e88369027130c40946ad837a1dc2295c1a70a55111627f8890886f10dc22243138d5a0c4a45fc3cd04f60f6a410c20b01aa208224ac49506410fc60a183f0862309ec18848bd8486079a295c12d0a5522ee0a186b787fe1ada1f8c3f907e1003635f8141034222ec0068166917700f401686be917301643d68040916f050412881e6916b107c382487b889a21ea459c0610e8122c6045832c915f21dc41e4829871220a2456c1eb01b6079a455c25509d922a620f88a782461c12452c593044e171a451c36f069d22860a0825b03cd227e25c848f07cd22760b3800d02d9203640683209137050c0f5489988461c02236c359071212fc26783a508da205244bc06106c60c3a16ec2dd051d225630d81970b95224e17283a48f5f092c0f3827702821eba448c24d08b613b2447c41d0e09223602c888d0081103e2078468911b02240f4488b805605ba444c02902dd221e0a381ea910b00bc05748838156002c057474b86c61d2a440c167009605aa43fc06500be15e243ec4bf0ee521ee25a838907c6123c26f47618ec212443f94879830e062408c46b186721ac243bc4c10832134243ac12310e7071c24b83d890e306ec346486f840621b60d881a100b20104435c08303d921a603f86b490cf021c1988328907f0d7c02f878086af0d5c41f4865824610a4431c1c709261342430c41f0b81217e1ad87768daf07ec36b48198522206242ec077000d216e0fd8083015d216601080068dab13dc36a4857892e1a1242ac1c7092e0f6a3d7c1030f5d) (ReplayFast.packedGroup 6 0x21c11883e10472085c11686eb0db612fc380877d0f0e211c27082d308460e1c2274207840e07ec3fc86230c321ecc40e467586b619d240ec6e90c2d1fe62af820703f61fe42f487b30bbe1ba61c4831f863e1ba23fcc2070ad21ecc3fc473d8aba1f242aa46e982861cf437447f9828607ec0f581e7014608e4132819102ca046c0e384930dd215723f1c1fb028600ac1ff816d03221cf413247b383f6050c393478d90b2029a103c557040e157a3c4c33704d71e4c2ae4207840e09ac2b487858a961dc643e85668ea7217c363c7fd0b3909ae103826b0bd2168c2c380e90e9a064c2de8267043a08f42eb426b840e1b1c10e854d0a9e064c13580e90a951ca607487548d8f16842b4855b06621ac407488df0aa91ac62c987c90b151a2611e85388b43217c2a542078d62081c39485510ad2086c1f0875306621a242dc85af0b4212fc3c38701108e0e241a9835d0d8d1a2610d83e10a9e064c347826b0926159c3c386890e011d4e2d6863d0b8a12fc3c387010eaa1a26423842306a60d7434447298ad2156c19887258dd61e1c381c5550dff08f446f83a30ef91bae32487c90c1d1b1e21185f48d6f14540334689874617d2103c6b10466087c34482070bd11a2634486c70b751a26344855b06621adc36dc5c70f921702363c5ad0b4e0cc43e485ae8d6f1cac2aa46b182f6195c2b4417b8466087c0bd85e90b761a262e9872b0c2105ee0bd82078b461f8c2eb417b8d12169c2d081bd099608f4383820702f60992344c555047a15142a74681910e001a32bc7fd0acd187e36b83ff0bfb129c1a045f78ffa1a7c2ce45f5889e137a2e4c0a10b9102d603f80b4814b02942e4c0fd0d8116d6045805b0dfe22c2295c08b11d2016a290c1f30286049c4604513801623442f4400b801612b42b1448d8d6a02b403b84878d96001a005c4870a261b1c043802d00161532243c4b10aa5077e3f986328017002c24386c703be0cd42a441df8abe121c24685130d8e0cc40ef855a891b127447644878962144c243855312021b1c1c88087064d121e47684870abe12740efc1df0acd121e28989010962121c2468521094617c431a8087093a18f436983270c4a0e64394863b08ae0fd40e3868f09a2046c2e284150f0a067c13c82a108fd1486257890c8a27002c2a4450983f6050c0f64443828621ba1f5c1b709090e360a1886f02d90a8617282a08627021c36f41e187fa21220efc4870fe5014e23d805308f906660cc8152838b144c07641a789e20ec20b4c13f0db502360138040805b07ec44d400f8042220c056804f002e0592005c443001612b4258800f0a0200b441887f90bed00b60058443001e140425881c5091a1c941c88169034e12c40e2800b001e110c2808725072205a424681df0f19003e257800b088607142558093090e17f4065864b028622ec00783130cba1e2431f832f03c219a438f866707fa214c0068689005a20741c682c8805b22ec1fe800d0d1207dc0a18327011a19dc336889d005a01341e4431383ee050c3a488bb07f21aec00688811171003e2fe81f70196050c257864b0e92098c1d084870a120c4c47386670cd2003c38f865c83bf0cbc08383750f6505a612584ee8017123400584ad02d2002c25684b10bee110c0658831072207141978325064e0a5404681df09fa101c17b871307820dac15a41df801612b424f866103be195c470865e83bf002c256848d094605a63b786388017123400581690962069e3b785f082d3002c2fe8443090e12c434b849f0bf6128c2fa871f103217e2005c3eb034e002c0e28143091a148435b81df08ae23bc0b481c507f2123429581c71192046c20a875307bd14ae246876f0c49077e0e284430a42123434d885111fe05a60b48487091a072438f80630c7505a604981df0391002e0d383eb038a121c251800b0c42186c295871f08ae187a005c4a3034e0fac0e28143088612342da8391065e0c9c192808b011a172422b8681001623840b4400b88ae110c0e2848d0392017c2cb88c900161e442e5468188860714246865b0392017c2ce81c70016048c2e845c9838a069c0a183eb094616d42218391091a214427a82390b921a0432c816990ca07242e7805f02d2166a340c3eb034e07140a184a30b6a110c428839109ea08e42e484870e3e110c0d381c502860fac25185b5072213d411c848d0392017c2cb826502d222522e4c1c50886123433281c900be167433581690ba116d625781c5090e16d4324456b8e060fca295c143090e1a6c1f7861b07fa1c7c30f41a787d612ac2468669034e12ac257864b038a050c35b86310946123432e81c70d0223221f5c44303c213e41f58239093e14841c884eb08ae1e2424686150c76072402f85910cd608cc2e24521895e1ac21f5c4af088613e424686ed093e1dbc31941e18956123424f81a78ede18fa0b4c391065e0c940a183270116023400584f504b613c40f08671034e14ac4668007009a1baa005c37508c20fac0208671034e2334005804d000e04940b44443891a1dbc2ad848d0886148425684a30cae1dc42e482270ad51dc6256848d04561dc42cc4831895a12bc32245218962110c48085530a4207123c6c7710b111c9634b85218286092c0fb81e68887155c25685630962154c480844308ae07141fe85208d030f5414e45cd920a))) (q (q (ReplayFast.packedGroup 6 0x161200ec037003a008c15583e1010e1ff4054800902f61d14153813703de1bc42b041ef87be10d41cb82ac826f07bc24e86ab026d07be2e880c58b721cac30740a98436087c2e888f90b71008e00483e102f6007401182ab0a56021c062808c803b0aac00483e102f614ac04380a901e203f4020801d018b001c0a2887903dd007607187fd11be00742d3830d0c1d0076071801d0436031437885b2818b1d5437885ca803b0a24062801c861b1d5411985c0855700241f0817b0a56021c08d830d00460aac003811303de0ea606f83268557008c0438009065202341558007028a07bc11c8181031a09443fe87070b4e183c2a282690b82183421f847e861b0f840bd852b010e02a407180f101fa010446f830d000e05140f782510aa90c3600d82bf05ca0ea4157c385064d00de00483e102f600dc1578744826f1c1c0aa85a6806f00241f0817b0a56021c0fa80a901c603c407e8041006e001c0a285cc806f038c3788329054a04dc00e8037061a16cc3aa85ca861b10041868269889a0fa209bc13702721ff447941378236100409b8269061b16dc3aa85ce84d311341f18497038d05ee14a8744801300242b440b58cce22a42e940a589961382004c55f016a09a400480870c2e0e2424384a70c29002613480b502f6002430b85fd067a185418380a500ba01c43e2858c814b0cf430a802b071207ec05380e3014a0e9c2c640a580560292004c00902f607ec198833703d2185414a8613047214bc2c6835b0f660c3413d84a50c3509a605a8269010e17f419e85b5805e16d41bf859110fa1a922dac6330b260d6c2508828805f08c401742dd8f92180a017c4a5042e08b40174269816a05ec00485b50f1a0cf401582690c8a0e242fb426982f600ac19e80090b6a0a5c0fd87f9071218cc4248663047a1724052859301d20d6c11e84cb0f9a138413483ab0c8e112c0c882e502de11fc15c813102660b72424c33d0c66085c2c9835b043220a63c386488ff300ac19e85f6814b07ec03880a5014d17de2fb88290ff21ac43e4869f0c0520a60fd80710462210c05386eb01e21df411c86dc8bef085c10c85f70b611fe6319869f0b251e3605a85fd0b6b05ec0fd8009066e07a414a85b5070a0cb22dac23909c6132c2da86fb843215522dac77d0acd14be038852e890f1f9430b40b5816a155a1d1c02100de210c37d80a6816b16d442c886f090e16d40bd8009052a1fe41a088490712214c32480730f0e0e8c46f82670c0a08e405a81fb1086079436e80f10f191fe63fc8828890f121c437c0870b41121e2da848710b30cf42ad4853871220a42ae4487890e0e241c28009052a0cb42ae44878b6a05ec243882910930c8c2ae482986621644074826704721ce2243c009052a05ec0fd87f9068201cc421821f090e016c05986dd0472138c26588290c09121e0fd80731086121c05380e301e2237c36e8605047220a2243c1fb0042121a421c02501fa029a3fcc1fb0d961d9c29747f58ffa19823c4c37f0ffa19222dac7890b69172620385c90712198c3e686468dbb1b740f645c9880e138c27284cb108516d6184800902f617240fd85b500ba0d0404381e904720a543d9830f06b6161c0e4826707461be23d9c4910fe20cb22dac17b03f60c241a0808703d207ac09f823900120a542da800700421ca638a80a68db7178c42f85988b930c241a0808703f61724034860780de121a2e4c30906820a54297c08703f607ac2e485b5027e1e320bdc5690aae157c2a6838702f614bc303855d02f607d4043833103d218f411c87870efa0e8c13346078c0e0c6c30f822f043219563a681930db516ee03c85ba8c3f08c410c86b08c0f08c410c860704620cc42c885bb845e1d340c985c48a5f0dfc2dd830902f607d43fe8649010e07a411c852f04ca08b43fa45bb82f60dfc11882190b76181e2c986890c0916ee0fa808703d208e4133826501d2064c3ed414d83d605340f4417b82f6157a2d8c59110fa18f20bdc5690b420cc42ad85690cae05ec2ab4207870e081a0bdc55f0ad205ec2d0c3870ab9081e2ef859310be18ca0bdc54d066205ec227821d040e03a43aa85c50b4216f2103c331040d165611e8554889f081c29c823d0bae168430142078b0e16842c84009840e00240a1857500fe19bc0a185750146021c30f40098aae157c2b485950012081c2d8844f0b761ac443e86ea8b7708542dd878706be152a2ddc59d0e52174228cc5bb0f0e1ff428c45bb8c920dfc31e45b1845e086436d86b101d21d542d787c90b4d1656004820703ea021c0f482390b2a195429c859e8b2b081c19880090b62165431a84a1100e194a2d8c1f5010e07a411c84a10a5f099c07486c70b21113e2dc887d0b0500ee035882c8013155c2af820704620024334803b0bfa0cf431f82170f6500ee118866906620cdc31f8631094a236432e4009840e002401d833d0462085c37581df047a198c30287e50c05077e25f88cb03bd0e1e1c48322807700242fe8206805f1bac36d86d10c861f243044009870e0524103823103ea17240388087066e07a4053821704c208b401d80d7005e002406683510f0e16e430787dd0ba10e1e10383870caa16c406082170a5e1f743034387840e07d40f38239070e113c2dd47b38c22188e26287f2889f08b42a285d2870f081c0fa81e70aea) (ReplayFast.packedGroup 6 0x3ac0efc0090a9105a6090811d058100260048568829b113434541378036001a08cc085065503f62188436801300242ab40f180ca19ea004c06f0012154a03cc015051901be11f81d6809f08fc2a9402f847e08f42f5401d917e1972007c7930c9500262b4802f0c3200740fd800f0012013c037881c809f00bc30c801d00121874027802b052a04dc3a28616809f002400e81fb001e0534017861902d20982017c00f003a07ec0178021004a129c02781430aea22b403f8521000d013e00e802f004a003c0fd8009009e01ac03f86c10155013e004801d005e00ac14a8745001e013c2da86350c52193413d829c809f00840fd8133023100be007801d03f600240a684a7005e013c1ff866f0dad013e0fd814303ce0534103806f094e01e431a86290c8219bc3268165009e02c402e86b880f307ec0a1806f03ce053410384a70dd218cc313866f0c86059402780b100ba01c43a08592805f00bc004801d03f6003c0a68169052e03c407e80790c9a19443dc864e80f315741c480790712077c04887b90c75077e32c81b5889a0f9424787ca81fb03c40fd840701fa0b54098816e82d307ec043809b0d9620b203cc6390cbe11b434f8168805f0a540048745005e18d43c98640805f002400e82950e8a003c03c802f071204dc31c862b0cbe0b9c1d2835b06b205a62cc82310cc10466003813f0e622304104811880f307ec0a6807901fa19bc0b7414d80d601fc05640fd83f61c4c0da80830d82216a03cc0790c8a0dfc31c407988061bc403c402f805e164c25082ac80f304dc321400f8abe155c00e8009001e05a403c80fd070e053207ec16900f200740fd8009086a077c04180fd004a09a207ec1df010601cc0fd80b101fa09a602088b70e79077e03981fb0156210c3604079803a07ec004808701361d1403c86cb052a00ac0ef82690b0e21f42f342698ea616c2130c3870c2d077e35a885c82d3077c0b4420787f21aec36b41df80120074007c00f0aba0e2400e81fb063d003e0a181fb010e1d2428486cb001e001a0b4c49d093e077c0b486370bc2217c2cb41df803a00242d0807983f6026c034807882d31bc40ef413787122132078c02b03f610140b482bd05760a24003807f015e0144360407983f6021c303809a803b157c00e855680df07d4043809b110e00ea00ec54d01e2007403781f500d601c403a8079026e0984103851884c31fd431c4137843207d409b820708fe0e243e486fd0c05081e0438680826f1664344860a80df03c403787710cae152c039855a80df081c09b80f100ba05ec0374207826e03c400e820700e601dc036856304c2161c00380e9120a20ba130c073070e09842c94207826e087c10341df8db618e209bc49f01e201740ef844f061a113c3418233026d077e0ef85dd04c209a20efc0870012087c0ef82a50b0d077e130854a81e31534078800905ba07d404d83290dd61ff425381df047a180a194c2310d6208bc32a42dd81e20ca416e8724865303c4004808705ba195c2ad8327070a0ca42eb853f0bcd0ca619484a30e060f8a194c7870acd0b7624f80f1089e0b74186c5d70fba08cc2de42dd81e2113c47c82a78466153a078c00901e207d404d8219054e03a415683890d221d5410a85d0855b03040a642a783ea026c1c382170b2503c607880090ee20e1c13085df010e0a9424f85dc854b0abc34f426190be0e5a078c54b0aa2087c00488f900fa1ff43c3835101e20c6413c84a30436172c35581ef90ae0f6a078c21b0b8901f610d85d0803b157c00e855680df03c42ef401d80de01f400e800903de1684039808703d20c9c11c8385061907be24f806e83130f343e3414d8c92051643e859280fb0074004809b0b4101be03e83df003a01bc15282dc81e31f242eb406f8012021c194806f00d601d42ba81e9000e05141d4826080df0f8414a8087089e01bc0348007055607a40f585d70b46062408987cd0fba09842de83e701e20f3405786a90bc20a9c0f7407d80fa0074004843507c2021c19481eb03d2053414a81450472094c0468715015d01f600483e1003a01f41ef843f0b5a0ab42ee85bb0c3d0ab62d682a3055a164223fc59301d208bc3aa85c6887f00241f0801d04d601f60438329029a07ac0f48295000a000c0a282530082023410c807c85bb0b7431944358f12156a1efc01d0ab6002404d82a586fe1572151c85f0ab509a610f85908137021c05680ab00921b0200ec557003a07d404d8269055617742eb8073047a14e42c34269813600740fa800904d217742eb823d0f92177c0438327093e0e143be85e684d3026c00e83df0a1a1534004855b0e4a021c1f08329052a128c13483e30f0e0d4437f83190c12183415282a310550f8e30789090cb50f7e00e8397893e156a04dc1f50aa2026c2a642ad80e6086c47c85c48137026c1568784861b1df413380e90b390ab647c80a9843a153a04dc21b11f2153a00ec557003a026c0fa800901520aac2eb84cb047a1f2427182af0bbd0aae02e817b8d06155209bc8db0b8102a60fa80a90b461ff442f85b9043e160a054c0a903ea1542054c01d00ba217c05486c7043a236c2c240a98ffa007410f805d0436236c2e840378436153a00ec557070e15740fa855103ea00743fe885f006e16742c183e7092e08743478584806f0c242274023843a)) (q (ReplayFast.packedGroup 6 0x2dc252865b047a094c329423d903221443308233889607162568686816f0a4405b84a50722158411785630776071438f841d091e0f5c13d8558838b0714316422f895a1bc205bc0b705210716129827b10261e5c1b088770a1e14d4175829a816f02dc1c88819065213f4376825510a2116c1c8880b0d86071416f80e30cfa0d443668572816f12842b380b7094a15942b0871f11c2124c3fd40b785221294250881910a2112c05b84bb0cb61a1c33040b7818612842528819038a098c27e839110a21bb422d82330b3a08f405b822f0ddd08ce119871505a908ce22d839109fa0a5419680db008208cc17e85970b1e09ec13383c70f2d0ebe030874a874b0bec39a4329865a11b4193431f837606f42f542df8186099a068c0d104bd00a601482b885ab13f417b83910ef10abe409848f079a0f3c269850909a102de1c880b70f462142148c2530abd098621c840108f5094e061867e847b1bb41c884eb031a115412f867101ae08f445182c884a3065c2b2423d86f21faa119c6710cfa0dbc11787a281db08ec2fd40c381861f3c07685508463067c240422f8ce20de433e40ed81da013c2b440ed847203b411784c51006134a117c09701ca08bc262856509a2108c402422f89fa1bb42768457106209aa10fc0ef0b4d03b607685548117022c237421b869a1a8a0ebc36103ad085e208881e83af10ac26b41c58d2a124444b404f81861f4425581d704ca07140278309012612fc3c3870109c20d541b0840d01de0dcc36884a50ac1075e2ca81c58fa203b6239821681871fa42b3401585be0052059c0b3093a008a059c567100e02cc06181d70f0d030e11f80b30a92008c130878706aa0d8438080c301da071401740ed895612fc027855d010e0cd41e880ec816702cc404854c83af0d841aa84bf0956013c01183d109c2143438041c5843616fa076c2c1081a0abc26f40c389561e4a059c567018602cc0a882610742013c40380ec8187159c05982610742201c3c3835506c2099c42381c48167152411f82390956154c0fd87390e9e15741528562815b0804203847e8047008c2ad40338bc60a442ef40238066008c0eb40338aa615842a480330046098418f80c3043e08bc119804f015a02cc11840ad8246073c02e854d0ab207ec3f180ac846709ec1d288550246153a117c04f00ca066c27381230166156210fc9090242066c10f822e8463163c11985c2845f151402780b30a7e180210fc27b03dd066e03281ce8187066c0618551095608c42c182d504d5030e0cd85510a060994133819101c6030c2ac86e505ee0db415a84070a99030e06184c68337066c2a840c384f61ae406183ae8337151407ec22f0a9d02ce17b833f0a060994133819101c61b941e4836d070a139422580fd090101f6203848280671584227802304c20e84019821f00fa066c2b3407d921202cc3074033889e152401182610742087c03e819b0b3a09940c885b903f604040e084ab065208f4128825300820bf4012879b006600c42e8813b080e144211ec5b90e721324324419b809e1b44076c26504ce066c28d80ec80fb1514059807d0b3902ce0598786843f122c2a8421d900e179a011c55b047e154c11e85550ac2098411e83e30a921bec011821d043e152a18fc04f0ac9087602782390a4201942b2831f039e08743554521847a1bec2a840238a4214ac2978123004514be29788548a7f07bc297c27b043e163a295c21f0b0d14862a880650ab2139e13d84e687c70f8c130c4ab04c1086e10d85888167048405981ee8a33153c10d854a88ff00ac36c43e38ac20f8c2ad41ef824207ba1f1c5670956013c1d084bf10ee1e1c1bf83550a6e14ec23f83e30be91446368862f0bce09ec09188548a1b1034160450986c20b02271c4bf0e3d13760df81da850f01dc143431f867e07ec01587390e9e0c7a264c00b0f25131e2a682d50ab9122e2b384a5100e15843688804842f085c2a544878de2196a23fc4ab0de1113e22784bf0acd113e34a8566843319240438580809f013c3e78551089e086423f84870cd61f6a243c23d0462162a10cc219089d11fe027847381ca025a237c1f303d111b61998294889f11ac2558328809f12ac027443f893a12842f0417b8cf6154a027c46b009e05ec3358329086f153c1d2c2330a95008e10f802282f711ac1d2804f04ca10dc032817a886f065c2358329086e08bc2a84437894216f2134c4bf04d110d624587b2871b07dc1c642d583ea0b520dac4b30369076600581d887b712e437e43a989721bc2189c1f90625061608487ae80f30b7c03c4117830a045a1d2c329009e09940cb80a8809f013c11c83a902ad0ca62b3856506520f6c3e7823f074a154c11c83a887d314ec1f1c79307150f6e194823d100e22641ed85d70b1608b42e043df8f26177a1edc5511132085610a854e865312fc270832909a10ea62a4873904d509a626384c9092209a21d2c56502af055c2a6437f86c2109c267432b83761dba194c46f04c902ce18581ce81130224059805a8577101c3898889008102b619f802b057602b40438296863f0a5c15d430d804a02c216ec19708e50b5619a808701361b2c01d42bb880e1aca156c017000d0a9619184dd07d10a2e398800684c309842af4015802a0a2a130c4db04c60982144c43b090909a6288875e84c3) (q (ReplayFast.packedGroup 6 0x3ee07d83930791194e0c08816856b101c0d982b48ca30f1416b83c88bef0e1434e839083e70e242fb412b825607cc0a183fd0352059a327c1a90e69193607d810f0081191620e872e857b0bdc15e463985fa0f221dfc2fd077e0bd2309c4070c251436169850c8c0f0db41bb82c88bff021c0fc810d015e009c02c873e873b0d341ce4525885a043c07d86068a231314308445388a6144213fc52504fd0dc61b8836b059115d61c782c88a7b0bcc1e544c987e2050c3a48292890f050c2ba444980b222421d3c03f0a7904ce2ff84b70bd902660308098811f02cc2ab408b809e1522024c55304960d64110820d0092022c26984c505761702045c6cd0c190126106822101160c6c0fe84ff0366190413b813300920e9c3ff88a10992223404743a7841a133441187f285770d643ce408b8aa607f43ff808b0cee037413a84ee8117129404584ad057613ec1d384490de21962224c3590892133c321444986b207f439f84e50afa1edc03082230b2d0e9e2568486857707f411084ef04ee11241c280e3044a083432083a70b39022e0fe88a10ffe13fc0d987bb04421124112820d106e010402481330c72022c32082190cde196c2ce82bb116618ba320c359019d18e62c9864906c6033a31ac3350f4d18ae17c810f079118a638682b48c3f0bcc1b883c08c3b0bf43714051878a01441e046198722202a309c2f70909182e1c884ea81a70f041e580d3021e181e020870d08b2120a259c33f021a0f2a152c4b3054917de25983228b43098c3d0431d89720c7228dc41f10e9027e101809e896b080c28d4387896a0e1a2afc4070bed0c36101830c89cf04242d042ef83f2139a130c2ef04c10f8627f83e0801300f4004450b88061bda143c33d050d077e28281de87430e84285434187420d021bec3a106f90c161d0830485ff0e8417f439d87420e721cdc3a107350f261e4855e87870f0c2af43c5878a157a1e0c3c10abd0f2e1e5855e8217042c2af410f821e157a07ac0f50abd03e607c855e81f703ec2af436f86de157a1b6c36d0abd0dae1b5855e821b04342af43b5876a157a197c32f0abd0cd619a855e86670ccc2af433f867e157a1d9c3b30abd0ee61dc855e877f0efc2af42fd85fa157a1dbc3b70abd0ef61de855e85f30be42af42f785ee157a1c9c3930abd0e561ca855e871f0e3c2af43918722157a179c2f30abd0dc61b8855e86f30de42af437786ee157a176c2ed0abd13f627e855e86eb0dd42af41018202157a082c1050abd0dee1bd855e875b0eb42af433b8676157a281c5030abd13e627c855e8a0314042af4107820e157a283c5070abd0ce619c855e83bf13dc28181de8bef06cc2fb41df8aae157c075800b03bd16fe20e812110e5027e07b8141013e1b1228dc5bf0a35180603f86e68bfb101c445430d82120c320fac1f5030a01640f4438d87fe00ac1c64445888a01022fbc2030ef5178e1b188c68b9b115c27545c9804a01641d845c381ee02ba236c46d052a219a166c46b059a014e22b83fd09da13ac23e805301be1bbc0c084f104bd16fe3da85848b77092c264419583f21eea0acc19502b109ce101827310d619da120c44d001609022dbc1fb0b0905ae0fd814302d516d617284ba82e305c40f345b189721e4a2d0c1b10f35111e0bc84468b330d6426b459586be135a2c6c11f0e8500a620382fb0051125622684948ac7017c33d43e188b6093427943a587c20e9209cc1390ac505ae0b585628b1323d42b145858e9e158a1f8c3f10ac5081e10385628887110c2b1458387c220c22bac69b0ac507860f0856281970f84065438d871a158a016c02d0ac515ae2b585628ae71b4c2b1453f8daa158a29ac84f0ac514be40d85628a5720042b145218e22158a0a4c1490ac5051e0a3856288b311642b1446188c2158a22ec45d0ac5114e22985628287050c2b143fd87fa158a1fcc3f90ac50ffe1ff856288170f8420543f787ee158a1fdc3fb0ac5053e1f0814e88cb0f8423243f387e6158a1f7c3ef0ac50fb61f6856288c70f84231445788ae158a14bc3e1052d11a61f0846888130f84204429587c20a5228dc66d0ac50fd61fa85628a2310bc23d450f8366100c2424509898a2042273c02b010e0c0436280f6862b0c5418b80b089cb0d64267c41d09ad028607b80a10d89103e015820302dd0c0619b8300874b0bec01e84070906103c1d244c989fe1c840d344c789860d4c26744bb884611d2246c6c501ee029a245c429107502ce02780b288ff047c16f446f823a108c431416b80560ffc0b5434789a20b4c1b383d3068e126a236c02b066207ec043848c83af211c0eb88130a5903661a680d8889f002c0de84cb093510fe1af879c8823220c442431f863e071a206c00b095e177a09cc139022615aa120c4cb0481061e276818708250f8e1b184ce879f130420c84ce878f0d8c3db43bb85f6120a194c1bd0d190bae104818702e50a26201828885bf10a439140cf89a6135c2628844811f033c04742d58d921822099c133080605ba004c10b01ee002214dc1f103cd0a46027855a82eb05d402a42538a5a130c41e40b78852229a027c04f016e15a2116c2550aa902de11680b7047b12bc135422d816e15720cbc7e70acd030e21f87f70bcd02de3e880c3094202dc11e866504ce099407281970b3a08b42e8423d8942) (ReplayFast.packedGroup 6 0x13bc13b839b02190516023800f025210242dd8568819702dc023829510ce157403681fb01960cec0638073028a001a0a6c10d0cc210b431c8058828b04340078163008e07ec092812908121984216805905fa1ec41e540cb83e6011a05bc047052a219c2ac800f03f604c409a8017081216ec06380b70bbe07cc2f440b7808e003c09a84090b7611ac096815f03f6032c32e85d3016e051413781e6816f1f5405b8668828b003c009816303f609dc02c829f003d032e023829510ce07cc2ae40c7821a0cec058406d80fe01b4018409f8d8a170a018c1fb0919004602c81b1001e1b1407b81fb0022029c00b842d057e1e6c0be80c70431004600781fb02ba009402c81ec801f003c0fd8047095a004404f803105de1cfc3168239029900c60088047095a003c018814503f6032a04fc011008e12b4007803103f6051404f80cb8c8e053411c81e8813f011c008800f013e05140fd8161014e017405781a1027e11b419a873f0472156c3b38299052a12b40a681850b3500460f58568801f07ac2b481fb008e003c04f81a1027e05140b080af014e06cc2fe827702de100c14a823900ba0044357803b068218943b381850b1d00460fd804703d6003c04f81a1027e05140b080af014e00c40d9827700b2032c11c8335057e1d9c3cd85930022079432b80390452192201dc29500ba1abc1a0803b0c6e1d9c2cb818586b610d4187403b886a0c442ad4031828a07ec0b081eb008e07a4136816f030a00c433383a90ed100c601d809f03f606840a28161014e04fc0a080308077011c0a281fb02c20ea40c281e904da05bc01d867d0b2d00ee02383a9030a15940b081fb001e027c02381eb028a029c057803b03d209b40b78059047212e418d82bf0806195c3cd865b002208a410cc03903cb0b8c33f418583f6051402381eb03d208e425c814d0ad105860d0809f001e07ec012816105e9028e015833f015d00ee0238145034204fc007809f03d607ec01d8185005602bc053833d03ca09dc0d986670c761ff43328767044a028a0f2c23900b2090c13683a50cce1f0c30641858636051404f81fb030a079402c8025068202ba0f2c1450342027c00781fb0e4209dc36e81610682216a0c2c185028b06840a0800f028906160d0813f013e003c0fd81e504ee0164357818483cb058435780a68343003c0fd886d0d35051604181e30e42010201dc09f03d6003c02381fb028a1a6c13b813f00b2078c01d8184828b027c0f5804703f619dc136808303ca07b40b080a700771abc43d803b0ece18fc0a285e8813f068404f419583f6065413b41eb801e069c1258720832b216c33b400f808e003c03bc4ad1019003e0078195028203dc0fd80770b9202ba03bc047001e06540a080ab00ba04fc049807f010e001c3b380770b2618cc1e384d9043102ae07b81fb061a1c5c055419583f609cc2e481648093191c32587c10c0900c61d18764801f011c05081fb03aa09d4138873f001e00ac19e833f081e0acc2fe840502ca04fc09c81a70ffe13ec3cd807f006207ac02486470c86139432440318062001a024c4ad03d61f940ca83850092196c3d5868683d718ec31b85910c7a06d620e8594832b06542ce859b09ca165a0cac35b0cea17942f084cf0bcd04e613183a1044a08ac09c87d30c9618fc0a2c6750b3d04e609c86471066190a09cc389036a18ec051c59b0cea1792007c1fb04e21cfc13a80a306120d0428086610a0e07ec39f8047095a04e400787010f0e0d8c0a28647084622920a2c5b1008d028e0fd82710e7e09d402380a1012607ac1d8807f0106028c0b2816f028204fc05284090082065428284790f36001c0188219028a0ea40f9865c828b051432543b184e21cda0f5c27104ea07ec0f5816f004a0ec20f5c40303f609c439f8047094618ec1a086330a02227c0f5863e854b0d241cd4219895a203410c41eb854a1efa09cc6650cd2125432440898112165a052c661067e1022044c2ef067e19d4321404783f6050c221804701120592023c047011300942974047808e02243374047805a046c0a181fb0b6e1c9c11c824b03d6049409c844b014a127c023438d8bc2073430440478a2600b422184b5008e1a742e5838d09c6144438f438d88ce19a2052c047071a1a7428980a50a8e119e270872d099621820f5c14303f61c9c2db824b0a2607ac03f82390a5e042401e802d0236110c25a8047071a001c00b8013025a007c05882e50936112c23382c505fe0cec2b284710ad6029632e80a50c1115ae2898547083e138426585c08a8f18c431f85470ba5126e0a1856a87b30f6433482190c7a179c30784cb060e06f424d45cb8cb618242e587910ce51a7622184b50ac91a6e0fd8165013e009417a40f9821603e40204695861202ca11ac179046913c627584ef09e21bbc0c680d08d23042c17c83c88d170be41e5468986721a0617b83ca8cff0b0c1798751119d19f6201859a8ce30cfc3d2466d85ee11ea0d0c1a101ed198e015833d01611986216810d04ed011e0fb81431179010e02380430571197e17b8101067e0f2a1dfc05905c222e215fc42d077d081e21484d683eb101c17b82be80130c0404380090d810226035807f03e901a603f806910860224020402d805a01fc1034105820a010232bc4bf09a61dcc1a882fd0fe2233a32ac38f0b99))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc007878f002607ec05880ff003e006c00b809f00fe0044023800f023600a42af85bb000e04c400e402980260c340fd80b101fe038c055800f013e01fc00f81370036005c02382970022032c33b816d08120adc172830505860b14003812d0052057427d83ab06b60d642ce4029848e118c0c781770756084c1ad80b6803f005c0098047052e00440fd80cb0cee05b400d8309001e000c08a81290052101c00f80ab061a091c450818f08c60b141478305056d007e00881fb019619dc0b68029080e003c0938129024a006c00b8013013e01fc18480470236060c39882110472092c0f6801f043202443234029802207ec065867702da003c0948047081216ec093801b002e004c04f807f023600a405880ff003b00742ef864b0b26190c313806500da09ec0be401d807207cc00e40398bb619d42c74029824e04a4184811b00ba060c3b0822b0cb622fc3174017802600440fd80cb0cee05b40078047021a005c0948029081216ec0a68661085a0e7c1a4805905fa0f2a014c1fb0022032c33b800f00260434058809f00fe006c1848017024e060c1088129024a01740b6811b008e101c01c8029071a177c0c28646807307ec08680b1032a0164064868a8053006c183801103f6032c33b816d080e003c08680b1013e01fc184812703060844094812500ba011c256811b0126141c280838d079a007c1ec85e5089e183200bc00f002607ec08680b1002e1ccc04f4013802207ec01488dd002500a6050801103f6032c33b816d00360c2400780470006049409481270052157c2dd8341014a0afc21680590f36079401c822b095100a600781270252049400881fb019619dc0b6804708120cfc39882390496090c0f68049003e1f0c384860c803f02d42f44013814200440fd80cb0cee05b400d8309008e003c08d801f000e04d4096801300b2029413b8341080e00a402a822b00860224048818480ab22f432085cb11521742021c4fb042608ac2cf8065022500a62e786470cb20b7c04887d50cc9004e09a801305660d0417e8408803f001c008801b008e003c08d81fb026204d400b812d0bc200c42de8083117e19dc2ed816d080e22d42f2401180360c24007811b008e07ec0a0813f02b6004403f8083010e078c09b8041052e010c014801f000e04c409a812d0bca178445a85bc8087003c0a08011027e01fc15680aa803f003c0ad81fb028203dc00881e304ee011c04382970106010409f807f026e006c1848029008601542808507003d01560fd8309001e056c09f8137028201040238297005203dc13b8055000e04d409c40558382003c0ad81fb028203dc13b813f008e13ec04e839b0172015438d823680ab083c02a82170f790276163800708ca13d4096821b02ea08da021c1fb00360c24007815b0022021c0f1813f00fe04dc0a080830082011c14b8029013a03dc13b815f042208ac00f850106820ae402182f1018e0b1c23284f501b20a9406640c7817e0df4066401f83f609dc00783a1077a001c009c013003d00a63308029068100ee125856880232244121824b00b208e40fd814101ee02bc007803102b604fc023827103a2031c2f487670bae161c26587bf0bca00441d285db0ee600ec24e85e6818f2244121803100ba006c007811b018e04ec11481cd0c1d04ee018800f03a204fc0fd88910ece090c00b815b02be04ec24e82368227073430840c7801e0744121813f099a16843b38236816f1b1c2cf406d86b61e1c33a86488037006c036855a80230cd4008406d82261afc07b800f008e07ec23680b700da04c409a8017002604b401880c7010619dc020816d003e078c39081610b760bfc16182c50736119427a416180ee177c32586430b8e1b4445486490a0a191a089c00f03f6044c43686e081970924435406d80da001a05bc04708da0a5c03686bf01ee07ec19e870f10b6001c33b86e08037011c00781fb016e0bbc2038405052e006c065833d10d2058415b82e502c60684003830d00ba129c007811b008e04940d88239048607ac0f6826f083e08642e9426f801e046c2f281cd0c190866256844d08cd07b632e86590f8218220f5c7050cba1bcc32c41b183f61cc20d0c0590515027e0fd809e82c707ec125828a82c307ec434833d080a101c177800f02be058c13c813705620a0c08a812502c206841258730834307ec43482ef008e003c08d81a1021203dc02c86c5031e112c23182c710421b2432e86430c12132c40a41a1867a129c023800f023607ec331805d00e600e42738059032a0e840bec21302f9061645485c682fb1b2416a81cd0bc1058602381fb021a031c42d831500e60f2c1e180390a020e7c27382c700b20104231818e819702dc20384050c76032c31b4145873e0f0a065c00f0236011c382888f083e18f411485c480370a5c098801b002e04b4065863b0c6e177445485c481970cf414380c7061a0adc16b8304816f003c0af8163008e07ec05b80cb028a04d400b8013081200c42dd80870c7e18cc0f9810d0cc202c402c82bf0f350516007815f02c6011c0fd8007024a04a439385c50c6e102431985bb0c7e07cc368810d0cc210b431e805904560bf410c84e68197011c0fd807f0e921b140f687ff0c6603dc11c82430c7e02bc30181f3099600443df863a816f01b405b80cb028a001a0aec24b03f6) (ReplayFast.packedGroup 6 0x140c00280110032127401c80bf072a1c340208481090a115c27487210815011635685a6806b000c303401b800a0bf4371850309de0e542224019893e1fba008c1a50f51001628180050036127c00c8377093a0bcc29e801103e600d41c8844b08ae03e405d83cd0b060f9201ac45b013a1202008c0050a06004200dc43d00330014001850305920e3c1b68011878a01442784005800600141c785290a06001424e83b30722127c25080110a920d0c05d82910bb2185403181cf0242048c0c085a8802313340028503093a128400882cd072a0ecc22b81830902064400c853f00a6048c0e38153037a079412a85a68033030c2d9834b02a5004619f80050942127c24e8391070a0044054801900360f6c31b401b800a0e4424e849f09420cfc00880a900320e1400d85dd02460c7424c81c6803700141c88503093a127c250833f002202a405580198c86189c2ef8633024622fa008c005094212741d983b5071e0e541c880030022190c16482090c0a177c22d81bd038e01040908123006a16bc0b1879a8023127c2ad8005070a0f6a002c0030a06001417982fd077213bc275845b0082035c0084017823a20e2002c5030006001401e80170c0e233c071810b00ea006424f86148033152c04c8548802f00142818003072e013c2a4810b0c0e233a002c0030c0e140c27888ce8007140c22a84eb0862115420983950a061154218818709021c4c329818300b6000c00d8117028e22ac0ae4003893a1284002837b0a960eb41a8850308aa10c40c38481072a194c020804b0e3a1c4c38687190306127c02d829708160adc00c82db000605744558205016215242ad884b0411001628184550862061c24083950ca60104022871d0e261c340c18719093e016c24e84a1082613b402a817704be08d40028003002e036420580cd0cbe01ea0c3c3950862140c17e818700810826281860b0ab907ce281843d06ee120429e809d0e3907b634985fa83d721942a841e980161f7a0f2c5a50b6621c42d141e384fe0f5a0f0c70d0cc1074632a8568839b008c2ab41c190ca159a080c1010a9501ce039854a837f10844614135826a152a0dcc3750a9506c602f854a835f0b9c25d4107820e152a0d6c9090aa906ae228869283530b3c1b341a7895612fc225845909c208e401841a1885a02fa0cfc18d01f1067608f84290e5d065613c82a0831f06cc20181f7001a00c20c5c8af118a012209fc13f0591061600385f281570f3405541798a92154c2ab800f0a9900762a48553003a153200cc31700320b6a05dc6370176186a014c1790051007e00f854e830708c42a741818c9e153a095c12b0a9d05fe0bc83a682fb07842a7417782f20baa067c179019d05d6144854e82e7142c2a7417182f2085a056c0ad0a9d05b63ad854e82cb1e842a74163833e153a0b0c19d0a9d057e0bc81b882bb05e40b9415b82fe153a01ac0350a9d05360bc8236828310cc2a7413f8882153a09dc1a90a9d04e60d5854e826b089c2a7413186060f22097c5a10a9d04b628b806682531134349405d80ba19ea093c1bf0ed504962a786490452185a08ac2210a9d044e17b84010909041620f8474804300842c240f5835e153a06ac4fd07221732065c27d0f2a0dfa064c43b0a9d02be17b80ae80a7140c2e6853508ae0e441c7849d0e16178402985a30036062c02082fd090208c40c885230a9d031e17b833f0a4a02fc1a483c8817f0bdc25940bb809e15f205bc12f0a9d02d6243814302e1029e19f8339014d02be07c83c88013021c0fc88910ffe1e7c00440ab897220941ed40a78bba0296027856e814306b42a7409f841e153a04ec18109d9026e114854e811b0cbc19240898b5e15b443385ac80a714d422b83fd00a619dc23e407581ea041200bc1470a56005a036c42508e101ae347854c80d3107441d405b89fa186202ac455082608242764001800202fa011c04f0045012626084c30a59011e04683008043050c1ff8020808710b4309403989fe0f8432688ce806310b43268276805309dc0838236804b03541a7402183ee092402c86770efd004e2038012803f06a42fe401b8b12115c1fd801785260fca009c02b067e0af2008c34f0591001e0fd855d004a0cdc003829502861c9a003c55d004a0cc4003801d03f61d240a0801700d60174043832d070a08e400d8013003e004437c81c8803f177405985e88027001c2ae801d03f61d240a0801700d6004c01283310036136c008855b0062161a003c55d010e07ec36580070aba021c0128331003e006c0fd802100860e8c01c80e301d2029c2c8805d00ea02cc01485868087157401080250662007400d81fb0126050412d818102ca04d401185688073006c482801c8063007c1ad801b0aba009419880b3010e0cb42fb8568805315a434186e70b15009600e802501c6241400d4025803a157404381fb015e00ac01287270282050c0148040803f00742ae808703f60cd439381410286007c3608041014600a606f82950f4d007e012810b015d007639c855c8037003c2ab401783f6026c19a808700d2016c45880d7069a0e7437380ba802300440d38568802707ec393814100d100460fd80250ad21804155807f03f607a411c8728801f172400781fb0022004c043874900621b2c1564013801e004c04f807f003e0ab400f8013013e)) (q (ReplayFast.packedGroup 6 0x6fc0e382870ac9071e2b081c705ba112c2a282390461071e07e8566837f15842ad800106c606642b2819f05ee04140df84ad079a135c20a84290a3e060a0dfc1cd0eda09ba0cfc36311ae15620ccc363099d05c62b080010aa2156c090819a8183096c0df8171041500660618271065e187c0cc82c906d600641e28051018106660ef828881eb095407a4105807e0b7a06fc11701860a241e2819f04690336111828e814f0cfc34040018a9a1584000811f11ee155a000c0010aae2014132407981aa0f2c1e282fd0456060402040018ac2000403c80a70b72014c2b287e10a36168a053c001050e158403c811f019a029c2b2855b083e02ee19d83dd04b1029e08b82530fc2158408f81010aca107c0cc851b05ba112c1448231046e041406f803705ca1d0c05d80a70bb506663f082910bb1033603c80010c4219942b0811f033101e600084370acd01ce13d848a80031584000847f0a9900062b081c70ab60cec12c8279000201a42b240018676096403981b902020354344853d078a01e4146822b006e146400080cc83d3103416d81e88443035417b83c9079608ac01b824f05060b240ef8182838f153440281c683df12c413540f581ea0b220e3c561044215440e381cf03de0c2c37a42218242154210dc18d043601020c0c221030109d60d8827505710b8601d81f705c21932175c28307810b9e0fc81e1029a020c36f42e383f2198216fc22b015d0b6e043827085af08a4083803b03ee09dc33b822b0469079e0d983fd0452079a16ac1f304610b3e10b8234859b07cc11a42c7806e00920e1c1c30795021619a8393010a02bc20842c5836208b411581e08587233c1418480847f112c34981cc83cf073424182fd0571040e081804082e305c40f341d9847e076215fc10d085a0f2215ec03b04610ae610b82a482330cd41158118856f08ac33b42b38506111a158c0c3046903b6076860e855b073411842ab87da0a2414942a7836e06c413b42a5839a06c411842a1807608a413b429f8e761602128c2510acd0a4628d856084cb09cc2a44251893e008a122c53904ca014c12841c385060f242408349048a070a147c21104610a2e08f81548513030c11b428380a60a0c2b3408d81860232143c0530acd02560ff866080c3018404a428386a21db213fc4c509a909f634381cc84db156c34b826a842f086410b8040849703540e8c1d10591091e06a823681bb0164123826d05fa092c2414025807608d200cc0dd00490046008809b04fa1cac00c427d84fa12742b0427d80f621c410981cb04c605e2047c08f0eee01ea13ac3fb077509ce001855084e30cbc061832684df0fec336425d8f9e156a12dc1bf0461096603981b90631095e12782c880fb1c4c03e42558282060a0c0c1e50461044622581cd079a0602060c0c102210536060814c8173030405c40bd818202f2066c0cd0a95094e1bd854a849f0de42a5424d86de152a079c0f30a95040e081854a81ff03fc2a5407180e2152a125c4db08d1091626d839e846f13ac2b4423589de15a2118c4ed0ad108b6279856884570e542b442298a0215a2113c45d0ad1088e22f85688443095c2b4421b84b215a210cc24f0ad1085e12685688423096c2b4420f84ba15a2104c3990ad10816230856883e709142b441e588b615a20efc4550ad1073622b8568838713a42b441bf84aa15a20d8c4ff0ad1064627b8568817702ec1e5418f8956137a058c2710161061e007818e818f10b406340cb86c2032a0c0c4b907c905de25683e4815f0cfc057402183ee0082021c1b3008505d619f85fe82d30cfc348416387ea114a0aec13b02e90036007800c82b70d4426b415380a615920a7c00707e20c6c1494003809e156c2518002828f017c04a4037871e15a2001c0370ac2098c28d856501d6000a01bc1470a96158415380368007000c01b414781ca23c201bc0370acd001605482a7000a152a045c08b0ab5045e27c856881b3051400e855b0aa2217c2a580d9054e156c027854900160c8c00380e391f2153200ec01d0acd036600e8567003a154406c83850ab6045c0a280e30aca077c11684ee81c7156c0278551028a152400580e2828b1a842a841178d2a15a2071c0b302ad03662ad8567001606f442f854b009e0a9c39585490ff61534059c793000d007600e800b0aa100762ad80b30ad20d64027862309a621042cc87970926130416881dd0aa215242aa87fb0f26071c12a8007003a055c0b440d7829e056a06ac4fd0ad100de0758037039203540d84037837a035c0e7805f0a96219401b855481af070c04a40d5801621dc060804f038e035c2478491097e130c2b480d509ae0d9c16783d681ab002c20e856507ce0354190855c81af21dc1a384d281870e442b440bf86b21e5c20b81bf0fb2094a05dc4f9028902c602c826d05fa1212055c2fb07d50276111854a813308442a5408f86b601ee115854a80eb0e4c020405b83ee0efa02ac14907dd014e001822b0a96000c11285510006026c029812304261c1c2aa40538006127c24e86370d9e084c3044003893e000a011c0230ab5000e24e80028097023c2ad4039839a156a001c55b093e000c0e68568806b177400dc72b0c0500661098554802308942a8400583961522001c003002210f42ba8035000a140c01c861d09dd004600d80030c0e) (ReplayFast.packedGroup 6 0x29c0e580c0814f04442bd40a3846608b204ac70502461542042c0010ac20254028c20d03d6027a009c561000208a40f98217021e029c04284290026159417e88cf06a209fc2aa4013802602142b08429014e000410b803b03e608e411480a300a20cbc05cc0ed0ab5028e0518560810b004c0538001042e043c02782190cee07cc11480b905fa0b0c46781df022a0dc404240b9800207cc05c405182b6014205cc565015f02542b0401380021584009809d03d5029e000803b03e608e4061855d0aaa13742a940a38e3e124c262882303b6181204ac0af0aa9021604285d7101e156a042c12f0ab501f61f18632809f1534027828b0ac1013e2a68001022a15442b08001009e04d4090883880f3095409f404f8ace013c03c80010ac201f42b6857100761fb42bf88650ade07c414d80850c9a06240a44085845209dc386822b045a06240e6407d8a9a000402780790ac201f404287ed10ca02540fc8891010607842b240958baa17e405181ff012a0784162822b08ee0afa042c07d0ac2013c000810d00f208a405c80bb014e07e413b809d0bca078415382c5034a0214060c1cd0752177a05dc8650ac102e62b0804f000211bc04c809d0bae02be262871e814f02742ea407d80f201f400040a386760cfc2ad80a30bdd013e03c8001009e029c2b340ad81062242027c2290b4a15b40fc810d009d029e03c85490002158408a8013014e02b405c85d5015e179205cc0ad021a08a409080b9067602ec11683c5004a17e40ef837081770434114822b02da09dc04f81f9063d02e60cd85f10c7602be05082e2815b107408a85bf013e19cc2eb40a783e600ec2f589090ba901f601d855280f3159c2a6856100fa02bc03c80a7017215e443884a70add029e2b08001014e1fb443280c1047e0b140ff8550814f00040868561023e10a411480a70ab607fc1b1858d04ee19142ac8565020a1c3203cc0af00fa15242b08001015a02ec19d87ed00f2030625385e480f3086438680788177156c05cc363033902be2b0807d000202bc056809d0add02be00081070ac2047c214809d0176029e2b08429000208a4056855b0b1a176c05785e5047e041417b870d014e0acc24040af823e19141a885b5096502b608f875c80ff089c118407d8002045403e854c80f30434114821900f2085a03ec1bf0ac101e617e810b0186070a039c2f9096501c6114810d03f200ec13b82e7029a05fc36f80c1058e01fc05c406984560382027c2a102da08ac0124013826a0006009849f000100ce2538550800b00142a840018026155c000800300d200cc00084730aad00ce00983090ac2013c2ab8033000101a625385e6809f10a426884c3040e211c0d4848a8067000c00cc8050aa100062a480010ac2013c01985510032146c2b280d510ca17ec003811104b60ca42aa4019809e154400981e90ace004c19d80010ac201a42b280d502761bc400c80f505b205040e8406980d21c7c267827909260d443ab8318809f129c00940338d4e1542009c5570026045c02985650066013c0618235047219aa027c0010aae156c027854903de08f40c240338002155c2ad804f0a9201f400080130aae15842ad804f0a9209b419a80df04a601c408b80c3051208d40c6844b063601cc0b480db008201e408c8201038a00ca039c0a901a101c6032817a8027155c04580ad0ab6159c0008013066a030c2b0807300e2159406a85590262068c05740718ac201cc00081eb0402156403883630f3901c608080710ce1004e009856680fb001c25780b28027158400080f90aca0354009807c81f3146c2a8820103320404038867100fb01cc2ac401385ee0414009807d052e073207ac1cd07fa120a056c0ad0116155a056c5610002155c2b380ad0636001c2ad80f501aa052c2b240f5866a030c2ad80f50aca04ec098819f01860cd408080f9078a0d4446b410b821618e2098c2f705d6184a07cc56501f2156207ac55b083a0c6c00380ed01e902b62ad804f015a03542b285490262159c0a5c19901e902b62ad804f0a92156c0568131847a001a056c0ad0acd03e6080833f044102b607a836311ae03e40cc8565015a156207cc0f506c6133c2b2813b11ae1a8426b85db082a184a07ac805028903b61b184d681cb083c3d640d180a6045c061833501be0a2411a8377031a034433c813081b7030c144821b0469028e1b185e30922052a03cc0c3051208d40c680d104be036c0514019839a05f2000c54d0aae03b403c80f90a92155c0008019022e035434c86648033158403c80f90a92155c0b8800104ca03f434c86650032192408880f90002155c03c826501fa1524072869901ea1992072c0010aae01e407c826501ca03b6413856081cb1524072821501fa03b413340f98aae01e4000820b01f203542b240f98002155c03c80f90eaa03942a440f98ac200042ab80790416088c2b280f9095a073407ac0f5046103e62ab80790ac20004105854901ca1594133823901f208c2111c265044611fc10a42238a921d1c2a9823b0aa9082e34c854881eb0844107804105fa03d401b824681f3112c13e407982e2129c2ab817102ae159406a8561038e0cec0df855304b6060407c81df06e201e20e3c1ad0aa106fe25e855082e3155c2ad804f0a9215842ad800102e2045c06a85650332159a0b8c1710aae))) (q (q (ReplayFast.packedGroup 6 0x18ea035c553037601aa08cc24d04ad031e072842d03420bdc06380ed04ad045e2b3826302ca040a089c1cd01aa0aaa052c0a50bb104463b78548821f00cc0a2410b839a09d40db82b8815f149c057404b8022012a06cc0d90aad04262b387fd020700442ad40198aca006406241018aca006623784230031011607e854c802f005c02240fd823a055204bc0970ac9034e237854c817f1e643804075885a038406983c505fa01d2001c003017d00060a7800081f3143c00040f7830e000205bc0b7000103d60898000816b02d400040f380061432076c163000100b6016800081d7132400040e987f20002073c3f1000103961fb800081c30fd400040df82ba000206dc261000103460b98000819f1aec00040cb80060b02064c42f000103062008000815f000c14040ad88720002051c0c90001025e201800080cf1274000404f850a0002026c4050001012611482c680730d7c08a820d0eea135c211860c8067129400040238a12155200cc4d1098a169a008c4a30001000e1e8800180220064000800310fa0942008c0230ab6155c01980390182075404985610022027c0d6817880731a8406084a70bb100ce019854900321cec00140338aae004405680030032007e07380968007007c0008003099a0132001c01f000200e4380801f007200cc05185610032008c001804f0a920124033854c8067008c019855a8147007c2ab403980020944310402380020c2401185570072004404d406182121b0201cc56701460062017c17507bd006601c801f0032156c01780610a9100be01c8011022a00ba042c44b030501460a985e6805f01442a88561005e00e2028c0510072004404f880f0aa9014601c801100a2004401c86a1001e026c2dc4039800200e400cc0190ac2129c46a8550805f004404f81ac803300640008561005e138c128402f805e155c008806f8136159a028c09b0bcd00be2ab8011013e02bc00cc0190a99007e00881348033006401784a7000215440ec85528033006419d80110aca04ec0fd806f080e00ac00f886900a207d2037c019000e0c6c2b2829300de0ff4290406f800e0ea42b0402f8196155a00cc00101961524008808500320854017880480330004067806f0031033e2ec86a70bd900be099802f0e8d02162b280cb010a15240018556810b0214008812b0a9209cc2ec40cb81960004008809f0aaa003c25b8552819703042a48011013e072c09a40c1802204542a840ad822a15ba051c7fd000101e61c2818e8023004400086d10ac100460088001009b09442ab402985ce090c0a6400580520af2000c0a3015a0004002804d013e01e205dc1e508f9028e0028135009b028c2b087ed0099028e2b28001015a028c04280050362073416a809d06be033a056c005002300442b3404d8a9a02b4026856501760304000404d814600140fe8085036207341fe81b309060ae402681d302dd030621f85668177001404e80a2815b028c1128004815303cc08140a38aa2028c0e08560814f16b400785f08147004400240958362073412d814c810b08bc2b0407d834a09da01fc1b1001606040a6402983ca002e0fc803b01ee0a9c0568040800b155c005800500021d64000800b000a158401f80290b2a159a01fc561045e15940c8800b000a0ab411c8244805310a42b3401d841208d2005c55700161f8403e800a803315c400185d48017159c2b08001000a002c0518359040d002e0e08550800b155c00c80290002158401f801d01fa001407e80e90aa2099c11c800b0b6e154a005c00b0de100fe2ab80010032007407480a90aaa08ec133401d886e00662ab800101d6159c2ab80290002158400c801d0a9200fc04284270832054404a8085061220142a880678016062c28a806702360f4c350855907ce05aa033c067039d021618484d709a20d741a9848f0982078a01fc151007e10642138095100a021204ac74d10820dca042c03f06121544024c18b0a2a0a7403383d5039d00fe2ca88050ce60c2426b803f10ee134424981c906ba131c35b852c807f14642eb401d8ab600740428419084e2364402835901d200fc1d540198002158402481b5003102162cc855a8093107427284cf09a20d741af849300921adc0e440518dc204da014c54d0002155c02881930e9a00a43f08557005201f6000849f01b1014601480fd0052158405481c6805300a42ab80eb000100a62a68567005200042b0847f042a014403cc35f0d7901462b0847f100900a601480010ac20c242a8804f824221cc20c84270d0a073c42086f50a660d7c09640478e7e0394108804680631bd43fd40298ac200040148557006215342b3855b06b211fc06583cf100a03a41d588d7007f2104174403182ae155a014c001003a155a009c229004a0adc15040018002004c11285510ac2004c00082130aaa06f4346809a8027159c009804f000208a42b080850aca06cc0f38051012a00c43308277007e0794083822d01860edc240841500f200a42b080bb00fa0ebc051c4a70ab501f630284c5094e01f203cc22903661204116803700f102562b08001009e02142b28013014610a40fe809503cd028e00082290ac201440f380a70186028a053c001045204d410181fd0182029c11640c18002079c256856103fa080c09a83850176072c19185de81770ea42bd40a78ac2) (ReplayFast.packedGroup 6 0x10b4001802301ed00962168014803f003400285650aa21534008801e8047000406e80c90161007e0d98097085a014c00a85810c7a018c34180198132183a00ac4bf09a61c0442382d3082a11f4225818f068a150a006c0050aa2003400080930aca014c001829504c600542dc816501121a8200ac00f00220052006c5510aca0014001800d0c4e00642d7400d800204d4002856500a6000c14a800d003216e425f851d0f0e1c041ab85ad01e60cbc03c8324803310b4068819501bd003621680030aee16ac02f80df0cf60bf402d85ee800b007c0338023001a00642b281b10009006601186a1000200642f385d506be1dd42eb809f1082211c26b842b0a6e15040d540198d42026400c400d804600b40a2800d0aca00ac14f81b106be1e2c26b8029082a009407c8385112500360a2802d0aa21594011803b0362011400181f7012e06cc13b800d015100b609a802300561cec2a4402b8bce17942b781b10eea20d42eb8385059900a62dc883f0ad9008e0818109011e154200ac0010006080c2b28097036602dc06880a302ce005406b401f8912000e0338002803b0b2c036401b80620002001c0030acd004e17081f70025000e01480030046000408a8011005a0a5c0158565084602e400d40038052007c0014009821a003c0fc803b00e20124150809f02c204e40b6888d0011000e00880030036007400780710069007600e801b0ab60d8c28e879d013e0062016c0030452043419f801b01860f14328812307010076000801d0059007e014801b003e004444c8035813e156c28e808a806304a42ea401f8002004400f802d852e1594015c003067e006c0d082f70182020415f83490701007e001833f0aca068417b842d003d00a60198028803f03ec141801e8053000c01180110036156c013c36304521474366856f0bae0ebc0f982b10bbd0076001822906660072011c7870022006c1b1855a8043027c301401f8e1a03d200ec0c30c560b3a001c56700360a64001801106be135c08a842b0ab61e5c05781d68007007c00d8299003a00441af878705460d7c2ee877309ae1e5c00184c109860b442b2803f01950076000801b003a160c1af8030803b159c00f801100360d7c0108787003a00e2010c01b00460004256835f0dea07742ea885f0be100760d880c109ae10540558217003a0082011c1f9004e021c030401f8a92007c00dc09d0ace006c014833f020e098c0118135005600b41148113006a15442378057096601cc1e282ed04560b2402080cd070617e201ac22903420bdc06081050c5100b6011802d023e22642f2402d897e0cfc0d082f7085a030415f828308f60e14225818e805700ac011c135005a159404c8022805b098c00881a105ee10b412682b511a500a604e8567005204d42a8811d005604f42a4402b8022026401a40298036154401581350a9a041c16b8029017d00ae09a802d006e1594015856d0656169201bc42309a2124c088402b84c6015c083804305ee10b420a802a805b00b42d685a5009e0ce40dc805d063100b6083802d0aca108c2688099098a0044301402d80860bdc2168415050600ae06480ad119e0b243808036805300040fb804d008610b40d980c901ba09da005c03b03f2002c0d8807c804f07e40438301004e1122010c70d0176010200dc0990206159c1ac86bc8033175409385d6801302f404180688003019c0198019021e0084008800901b203542b285570002055a00cc00900950006000802b00590026010810f0012006c2b38121001e179c2d180290bb600640388095035e1792014c0110bba0d8c08585e5101e175c3ce809e803700240878021001e0044084801b022e00a42b388070235006e008821d0bb9006600885dd013e022a004c10f0042003c004801b013204d400c803c808f1cac306403d8bce00be2f285090bad006e01d82a480130024010810f0aa200bc2b38135017e03fc0fc826303aa004407080990036015c01e829307da069c0db852e807b07e40078087066a01d401e84108037006c053402f8ace15440108135021e003c0178359055100be08781d50022029c34780a5037a0c4c30140098042043c004856701ca0154085803b01fe07e4007802f04520a8409a807f02be0464039402f821600bc0238565057604d2023c00f0022046c09a402f83f203fc023840d021600442ee8135005e0aec2f240098ace00840488009018e040c2b28899025d002601087fd0956043c00480a580220e1c31940918956008408780110bba00bc010810f002217742b980910bbd008601080110ab602942a4801104b90086010856680ab081402a4021804215440818363002221fc3c0408b901e175a010c10f0116004401080cf0aa2036c06a8135016a046a06dc5510022156c3b185488043043c01081030aa202d60088111037a026410f408b8116036c2b3408b8022022c2ab81090022043c04c8551016a18f43e78548816b02d4073812e816b12fc255801101de02d42d640e7913212fc25587010f0e0b4c20d83550a6e0fa42fa40cf828603a4073800d03ee0a4c45c80eb019d02d60fb80b4819f033c4404123845200dc0b482ce822700dc12683c480eb193419a807481db02642aa40db8022201c2ad40d5839a038406a811305ee036c076824a82431474081411f88de159208dc5ad08de)) (q (ReplayFast.packedGroup 4 0x7c01181590002007c00182950bce006c10985d70996000424a87cb0042177a011c001003e11342568003052a098c04d81ed013e183c265849509be0494010c3850c69007e028806f003e19941098046803f014c08e8151018a0e0c2fd82430fae0b8a008c015001a00140088899002204d40008495003d004600880fd0aa100462a88565000212fc25680a10d420044171401d82b2179a00cc07700010056006855101fa0052008c0a3085a08e4124805909c20bf4042400d801a00442b2854d000a025c011814480231254000400d800a1544006801d0042153400780111132006401280a70bf6019410986830bd50096000824101e2180c109863c8033000403d85b9001e17ec12080188043026c2b38135003f000425f87cb06ae105c1b28542803b0004006844d0aa2001400a801d0a92017c0e4849702ed007603d80110002113444c85810c7a018c134801d0f06063c1a2838b06d214c429d4015826a026c2a880110ace12fc26983630af21ab4010400d8aa200142b28053085a003400f8015066a04342b2842d00a6000c13180250b7200442d6805700d60f2c0fc808705fa1042012c0970366009414340158c9216bc04b81b30029007e00685650aa2007c2a68005012e06cc011800500a600a42c085630bf500a600280248047) (q (ReplayFast.packedGroup 3 0x55c0818001095a1e4c0028551000e1a82004c009028a000c00580e30aa1002e0008103000a12b4059400980ce159c0818001095a0abc1f3400580660994001c557006600140068003028a002c0cb80670016003c004813501320312005c10d0016003c2668009026a0264080802e8007003400280030a9205140cb80110026005400c807b0426005a00cc01d0b71005604d81350d5a027c30740038002000c002800d002a0a54013855b011a00642ae40158aa20514008800d000a0b5c06981348023154400881470a9100462a88011026a1cac07640118a9a15940068005028a000c01d80f6801b001400680150022) (ReplayFast.packedGroup 0 0x1980030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480437 : (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) p2480437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  intro h3 h28 h44 h52 h58 h64 h94 h122 h123 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1434,Z2685,Z4053⟩,⟨Z523,(R (R Z1735 u2 2) u33 33),Z2909,Z523⟩,⟨Z797,(R Z2059 u103 103),Z3300,Z797⟩,⟨(R u71 Z1163 71),Z2380,Z3958,(R u71 Z1163 71)⟩⟩,⟨⟨Z181,(R u94 Z1537 94),Z2767,Z4077⟩,⟨Z579,(R (R (R (R Z1844 u4 4) u44 44) u52 52) u164 164),(R u122 (R u121 Z2979 121) 122),Z579⟩,⟨Z879,(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),Z3551,Z879⟩,⟨Z1213,Z2435,Z3980,Z1213⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1566,Z2795,Z4140⟩,⟨Z652,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3110 57),Z652⟩,⟨Z948,(R Z2270 u124 124),Z3820,Z948⟩,⟨Z1288,Z2482,Z4001,Z1288⟩⟩,⟨⟨Z453,Z1603,Z2850,Z4160⟩,⟨Z754,(R u101 Z1939 101),(R (R Z3233 u64 64) u191 191),Z754⟩,⟨Z1002,Z2346,(R u3 Z3927 3),Z1002⟩,⟨Z1373,Z2594,Z4028,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u94 Z1475 94),(R Z2694 u124 124),Z4059⟩,⟨Z531,Z1754,(R u57 Z2920 57),Z531⟩,⟨Z801,Z2117,Z3310,Z801⟩,⟨(R u71 Z1172 71),Z2388,Z3963,(R u71 Z1172 71)⟩⟩,⟨⟨Z186,(R u94 Z1541 94),Z2771,Z4107⟩,⟨Z594,Z1849,(R (R u122 Z2998 122) u124 124),Z594⟩,⟨Z894,(R (R Z2220 u105 105) u123 123),Z3661,Z894⟩,⟨Z1221,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3984,Z1221⟩⟩,⟨⟨(R u71 Z365 71),Z1585,Z2805,Z4145⟩,⟨(R u94 Z697 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3117 57),(R u94 Z697 94)⟩,⟨Z961,(R u101 Z2304 101),(R u3 Z3895 3),Z961⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2486,Z4010,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z467,(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2858 u103 103),Z4167⟩,⟨Z774,(R (R Z2034 u8 8) u39 39),Z3257,Z774⟩,⟨Z1019,Z2353,(R u3 Z3937 3),Z1019⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R (R (R Z2619 u19 19) u35 35) u52 52) u179 179),Z4033,(R (R Z1390 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u94 Z1529 94),(R u101 Z2742 101),Z4064⟩,⟨(R Z545 u67 67),Z1799,(R u57 Z2924 57),(R Z545 u67 67)⟩,⟨Z805,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3324,Z805⟩,⟨Z1182,Z2414,Z3971,Z1182⟩⟩,⟨⟨Z284,(R u94 Z1545 94),Z2781,Z4113⟩,⟨Z598,Z1856,(R u60 (R u57 Z3003 57) 60),Z598⟩,⟨Z904,Z2253,Z3668,Z904⟩,⟨Z1225,Z2465,Z3992,Z1225⟩⟩,⟨⟨(R u71 Z369 71),Z1590,(R (R Z2830 u23 23) u39 39),Z4149⟩,⟨(R u71 Z739 71),(R u37 Z1911 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u71 Z739 71)⟩,⟨Z970,Z2329,(R u3 Z3903 3),Z970⟩,⟨(R u94 Z1331 94),Z2541,Z4015,(R u94 Z1331 94)⟩⟩,⟨⟨Z478,(R u94 Z1636 94),(R (R (R Z2880 u52 52) u64 64) u184 184),Z478⟩,⟨Z785,Z2050,(R Z3261 u125 125),Z785⟩,⟨Z1023,Z2366,Z3943,Z1023⟩,⟨Z1421,(R (R Z2644 u113 113) u123 123),Z4041,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u94 Z1533 94),Z2758,Z4072⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1818,(R u57 Z2928 57),(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2165 u105 105),Z3470,(R (R Z859 u89 89) u113 113)⟩,⟨Z1200,Z2427,Z3975,Z1200⟩⟩,⟨⟨(R Z298 u69 69),Z1553,Z2791,Z4135⟩,⟨(R Z647 u69 69),Z1867,(R u57 Z3013 57),(R Z647 u69 69)⟩,⟨Z912,Z2260,Z3746,Z912⟩,⟨Z1231,Z2472,Z3997,Z1231⟩⟩,⟨⟨(R u65 Z418 65),Z1595,Z2839,Z4154⟩,⟨(R u71 Z746 71),(R u101 Z1934 101),(R u122 (R u94 Z3197 94) 122),(R u71 Z746 71)⟩,⟨(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148),Z2341,(R u3 Z3915 3),(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1363 u19 19) u28 28) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4019,(R (R (R Z1363 u19 19) u28 28) u155 155)⟩⟩,⟨⟨Z482,Z1712,Z2902,Z482⟩,⟨Z791,Z2055,Z3293,Z791⟩,⟨Z1076,Z2370,Z3951,Z1076⟩,⟨Z1426,Z2677,Z4046,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1437,Z2686,Z4056⟩,⟨Z525,Z1749,Z2910,Z525⟩,⟨Z798,(R Z2060 u103 103),Z3304,Z798⟩,⟨(R u71 Z1165 71),Z2381,Z3960,(R u71 Z1165 71)⟩⟩,⟨⟨Z182,(R u94 Z1538 94),Z2768,Z4078⟩,⟨Z581,Z1845,(R u122 (R u121 Z2980 121) 122),Z581⟩,⟨Z882,(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),Z3613,Z882⟩,⟨Z1215,Z2439,Z3981,Z1215⟩⟩,⟨⟨(R u71 Z361 71),Z1580,Z2798,Z4141⟩,⟨Z665,(R u101 Z1891 101),(R u57 Z3111 57),Z665⟩,⟨Z952,(R Z2273 u124 124),Z3823,Z952⟩,⟨Z1296,Z2483,Z4005,Z1296⟩⟩,⟨⟨Z456,Z1606,(R Z2853 u103 103),Z4161⟩,⟨Z758,(R u101 Z1940 101),(R (R Z3234 u64 64) u191 191),Z758⟩,⟨Z1009,Z2348,(R u3 Z3929 3),Z1009⟩,⟨Z1384,(R (R (R Z2615 u35 35) u52 52) u179 179),Z4029,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1499 u89 89) u125 125),(R Z2697 u124 124),Z4060⟩,⟨Z535,(R Z1760 u97 97),(R u57 Z2921 57),Z535⟩,⟨Z802,Z2135,(R Z3311 u124 124),Z802⟩,⟨(R u71 Z1174 71),(R (R Z2404 u15 15) u39 39),Z3964,(R u71 Z1174 71)⟩⟩,⟨⟨Z187,(R u94 Z1542 94),Z2773,Z4109⟩,⟨Z595,Z1851,(R u60 (R u57 Z3000 57) 60),Z595⟩,⟨Z901,(R Z2221 u123 123),Z3663,Z901⟩,⟨Z1222,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3987,Z1222⟩⟩,⟨⟨(R u71 Z366 71),Z1586,Z2806,Z4146⟩,⟨(R u94 Z698 94),(R u37 Z1906 37),(R u57 Z3118 57),(R u94 Z698 94)⟩,⟨(R Z964 u67 67),(R u101 Z2311 101),(R u3 Z3897 3),(R Z964 u67 67)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2487,Z4011,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z469,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2859,Z469⟩,⟨Z777,(R (R Z2035 u8 8) u39 39),(R (R Z3258 u123 123) u125 125),Z777⟩,⟨Z1020,Z2356,Z3939,Z1020⟩,⟨(R (R Z1391 u89 89) u123 123),Z2626,Z4034,(R (R Z1391 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u94 Z1530 94),(R (R Z2748 u113 113) u125 125),Z4067⟩,⟨Z546,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2925 57),Z546⟩,⟨(R u65 Z840 65),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3328,(R u65 Z840 65)⟩,⟨Z1193,Z2415,Z3972,Z1193⟩⟩,⟨⟨Z287,(R u94 Z1546 94),Z2783,Z4132⟩,⟨Z626,Z1861,(R u57 Z3010 57),Z626⟩,⟨Z905,Z2254,Z3670,Z905⟩,⟨Z1226,Z2466,Z3993,Z1226⟩⟩,⟨⟨(R u71 Z370 71),Z1591,Z2833,Z4151⟩,⟨(R u71 Z740 71),(R u37 Z1913 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u71 Z740 71)⟩,⟨(R (R (R (R Z992 u19 19) u28 28) u52 52) u148 148),Z2332,(R u3 Z3905 3),(R (R (R (R Z992 u19 19) u28 28) u52 52) u148 148)⟩,⟨(R u122 (R u94 Z1332 94) 122),Z2548,Z4016,(R u122 (R u94 Z1332 94) 122)⟩⟩,⟨⟨Z479,Z1641,(R (R (R Z2881 u52 52) u64 64) u184 184),Z479⟩,⟨Z787,Z2051,(R Z3262 u123 123),Z787⟩,⟨(R Z1070 u69 69),Z2367,Z3944,(R Z1070 u69 69)⟩,⟨Z1422,(R (R Z2646 u113 113) u123 123),Z4042,Z1422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u94 Z1534 94),Z2762,Z4073⟩,⟨Z575,(R (R (R (R Z1839 u35 35) u44 44) u52 52) u164 164),(R (R (R u57 Z2929 57) u58 58) u185 185),Z575⟩,⟨Z864,Z2170,Z3472,Z864⟩,⟨(R (R Z1205 u8 8) u23 23),(R Z2430 u103 103),Z3976,(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨(R u71 Z320 71),Z1554,Z2792,Z4136⟩,⟨(R Z649 u69 69),Z1868,(R u57 Z3014 57),(R Z649 u69 69)⟩,⟨Z915,Z2262,Z3752,Z915⟩,⟨(R u57 Z1239 57),Z2476,Z3998,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1597,Z2841,Z4156⟩,⟨(R u71 Z748 71),(R u101 Z1936 101),Z3211,(R u71 Z748 71)⟩,⟨Z997,Z2342,(R u3 Z3921 3),Z997⟩,⟨(R (R (R Z1364 u11 11) u28 28) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4022,(R (R (R Z1364 u11 11) u28 28) u155 155)⟩⟩,⟨⟨Z490,Z1726,Z2906,Z490⟩,⟨Z794,Z2056,Z3294,Z794⟩,⟨Z1077,Z2371,Z3952,Z1077⟩,⟨Z1428,Z2679,Z4048,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1442 u124 124),Z2689,Z4057⟩,⟨Z526,Z1752,Z2911,Z526⟩,⟨Z799,(R Z2061 u103 103),Z3305,Z799⟩,⟨(R u71 Z1167 71),Z2382,Z3961,(R u71 Z1167 71)⟩⟩,⟨⟨Z184,(R u94 Z1539 94),Z2769,Z4105⟩,⟨Z591,Z1847,(R u122 (R u121 Z2981 121) 122),Z591⟩,⟨Z891,(R (R Z2217 u105 105) u123 123),Z3632,Z891⟩,⟨Z1217,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3982,Z1217⟩⟩,⟨⟨(R u71 Z363 71),Z1583,Z2799,Z4142⟩,⟨(R u94 Z692 94),(R u101 Z1892 101),(R u57 Z3112 57),(R u94 Z692 94)⟩,⟨Z954,(R u37 Z2278 37),Z3854,Z954⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z2484,Z4008,(R (R (R Z1309 u28 28) u30 30) u154 154)⟩⟩,⟨⟨Z459,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2855 u103 103),Z4163⟩,⟨Z770,Z2011,(R (R Z3235 u64 64) u191 191),Z770⟩,⟨Z1017,Z2349,(R u3 Z3931 3),Z1017⟩,⟨(R Z1388 u89 89),(R (R (R Z2616 u19 19) u52 52) u179 179),Z4030,(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u94 Z1527 94),(R u37 Z2703 37),Z4061⟩,⟨Z538,(R Z1761 u97 97),(R u57 Z2922 57),Z538⟩,⟨Z803,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3313 u124 124),Z803⟩,⟨(R u71 Z1175 71),Z2409,Z3965,(R u71 Z1175 71)⟩⟩,⟨⟨(R Z189 u67 67),(R u94 Z1543 94),Z2776,Z4110⟩,⟨Z596,Z1853,(R u60 (R u57 Z3001 57) 60),Z596⟩,⟨Z902,(R (R Z2222 u105 105) u123 123),Z3665,Z902⟩,⟨Z1223,Z2462,Z3990,Z1223⟩⟩,⟨⟨(R u71 Z367 71),Z1588,Z2811,Z4147⟩,⟨Z700,(R u37 Z1907 37),Z3158,Z700⟩,⟨(R Z966 u67 67),(R u101 Z2317 101),(R u3 Z3899 3),(R Z966 u67 67)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R u57 Z2490 57),Z4012,(R (R (R Z1313 u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z470,(R u94 Z1634 94),Z2862,Z470⟩,⟨(R (R Z780 u8 8) u15 15),Z2048,(R (R Z3259 u123 123) u125 125),(R (R Z780 u8 8) u15 15)⟩,⟨Z1021,Z2358,Z3940,Z1021⟩,⟨(R Z1392 u123 123),(R (R Z2641 u113 113) u123 123),Z4035,(R Z1392 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u94 Z1531 94),Z2753,Z4070⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2926 57),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z843 65),Z2154,Z3415,(R u65 Z843 65)⟩,⟨Z1195,Z2418,Z3973,Z1195⟩⟩,⟨⟨Z289,(R u94 Z1547 94),Z2786,Z4133⟩,⟨Z631,Z1865,(R u57 Z3011 57),Z631⟩,⟨Z906,Z2256,Z3689,Z906⟩,⟨Z1227,Z2468,Z3994,Z1227⟩⟩,⟨⟨Z386,Z1592,Z2834,Z4152⟩,⟨(R u71 Z742 71),(R u101 Z1932 101),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u71 Z742 71)⟩,⟨(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148),Z2335,(R u3 Z3907 3),(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148)⟩,⟨Z1341,Z2560,Z4017,Z1341⟩⟩,⟨⟨Z480,(R u94 Z1647 94),(R (R (R Z2885 u52 52) u64 64) u184 184),Z480⟩,⟨Z788,Z2053,(R (R Z3263 u123 123) u125 125),Z788⟩,⟨(R Z1072 u69 69),Z2368,Z3945,(R Z1072 u69 69)⟩,⟨Z1423,Z2674,Z4044,Z1423⟩⟩⟩,⟨⟨⟨Z87,(R u94 Z1535 94),Z2764,Z4074⟩,⟨Z576,(R (R (R (R (R Z1842 u4 4) u35 35) u44 44) u52 52) u164 164),(R u122 (R u121 Z2977 121) 122),Z576⟩,⟨Z875,(R (R (R Z2191 u35 35) u44 44) u171 171),Z3475,Z875⟩,⟨Z1210,(R Z2432 u103 103),Z3978,Z1210⟩⟩,⟨⟨(R u71 Z321 71),Z1557,Z2793,Z4138⟩,⟨(R Z650 u69 69),Z1869,(R u57 Z3015 57),(R Z650 u69 69)⟩,⟨Z916,Z2264,Z3756,Z916⟩,⟨(R u57 Z1242 57),Z2478,Z3999,(R u57 Z1242 57)⟩⟩,⟨⟨Z440,Z1598,Z2843,Z4157⟩,⟨(R u71 Z749 71),(R u101 Z1937 101),Z3231,(R u71 Z749 71)⟩,⟨Z999,Z2343,(R u3 Z3923 3),Z999⟩,⟨(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4025,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155)⟩⟩,⟨⟨Z491,Z1729,Z2907,Z491⟩,⟨Z795,Z2057,Z3298,Z795⟩,⟨(R u94 Z1119 94),Z2376,Z3954,(R u94 Z1119 94)⟩,⟨Z1431,Z2680,Z4049,Z1431⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1469 u30 30) u157 157),Z2692,Z4058⟩,⟨Z529,Z1753,(R u57 Z2919 57),Z529⟩,⟨Z800,(R u57 Z2067 57),Z3306,Z800⟩,⟨(R u71 Z1169 71),Z2385,Z3962,(R u71 Z1169 71)⟩⟩,⟨⟨Z185,(R u94 Z1540 94),Z2770,Z4106⟩,⟨Z593,Z1848,(R u122 (R u121 Z2982 121) 122),Z593⟩,⟨Z892,(R (R Z2219 u105 105) u123 123),Z3635,Z892⟩,⟨Z1220,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3983,Z1220⟩⟩,⟨⟨(R u71 Z364 71),Z1584,Z2801,Z4143⟩,⟨(R u94 Z695 94),(R u101 Z1901 101),(R u57 Z3116 57),(R u94 Z695 94)⟩,⟨Z958,(R u37 Z2281 37),Z3868,Z958⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2485,Z4009,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2856 u103 103),Z4164⟩,⟨Z771,Z2028,(R (R Z3236 u64 64) u191 191),Z771⟩,⟨Z1018,Z2351,(R u3 Z3935 3),Z1018⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R (R (R Z2618 u19 19) u35 35) u52 52) u179 179),Z4032,(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 Z1528 94),(R u101 Z2729 101),Z4063⟩,⟨(R Z541 u67 67),(R Z1763 u97 97),(R u57 Z2923 57),(R Z541 u67 67)⟩,⟨Z804,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3318,Z804⟩,⟨Z1177,Z2411,Z3968,Z1177⟩⟩,⟨⟨(R Z190 u67 67),(R u94 Z1544 94),Z2780,Z4112⟩,⟨Z597,Z1854,(R u60 (R u57 Z3002 57) 60),Z597⟩,⟨Z903,Z2250,Z3666,Z903⟩,⟨Z1224,Z2463,Z3991,Z1224⟩⟩,⟨⟨(R u71 Z368 71),Z1589,(R (R Z2829 u23 23) u39 39),Z4148⟩,⟨(R u71 Z736 71),(R u37 Z1910 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u71 Z736 71)⟩,⟨(R Z969 u67 67),(R (R Z2325 u105 105) u125 125),(R u3 Z3901 3),(R Z969 u67 67)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u57 Z2499 57),Z4013,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z477,(R u94 Z1635 94),Z2863,Z477⟩,⟨(R (R Z782 u8 8) u15 15),Z2049,(R (R Z3260 u123 123) u125 125),(R (R Z782 u8 8) u15 15)⟩,⟨Z1022,Z2359,Z3942,Z1022⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),Z4038,(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u94 Z1532 94),Z2755,Z4071⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2927 57),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z849 65),Z2161,Z3420,(R u65 Z849 65)⟩,⟨Z1197,Z2421,Z3974,Z1197⟩⟩,⟨⟨Z290,(R u94 Z1551 94),Z2788,Z4134⟩,⟨Z635,Z1866,(R u57 Z3012 57),Z635⟩,⟨Z909,Z2258,Z3743,Z909⟩,⟨Z1228,Z2470,Z3995,Z1228⟩⟩,⟨⟨(R u65 Z415 65),Z1594,Z2837,Z4153⟩,⟨(R u71 Z745 71),(R u101 Z1933 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u71 Z745 71)⟩,⟨(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148),Z2339,(R u3 Z3909 3),(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148)⟩,⟨(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4018,(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155)⟩⟩,⟨⟨Z481,Z1657,Z2895,Z481⟩,⟨Z790,Z2054,Z3292,Z790⟩,⟨(R Z1074 u69 69),Z2369,Z3948,(R Z1074 u69 69)⟩,⟨Z1425,Z2676,Z4045,Z1425⟩⟩⟩,⟨⟨⟨Z179,(R u94 Z1536 94),Z2766,Z4075⟩,⟨Z577,(R (R (R (R (R Z1843 u4 4) u35 35) u44 44) u52 52) u164 164),(R u122 (R u121 Z2978 121) 122),Z577⟩,⟨Z877,(R (R (R Z2193 u11 11) u44 44) u171 171),Z3548,Z877⟩,⟨Z1212,(R Z2434 u103 103),Z3979,Z1212⟩⟩,⟨⟨(R u71 Z330 71),Z1560,Z2794,Z4139⟩,⟨(R Z651 u69 69),Z1870,(R u57 Z3106 57),(R Z651 u69 69)⟩,⟨Z945,Z2267,Z3816,Z945⟩,⟨(R u57 Z1248 57),Z2479,Z4000,(R u57 Z1248 57)⟩⟩,⟨⟨Z452,Z1600,Z2847,Z4158⟩,⟨(R u71 Z751 71),(R u101 Z1938 101),(R (R Z3232 u64 64) u191 191),(R u71 Z751 71)⟩,⟨Z1000,Z2345,(R u3 Z3925 3),Z1000⟩,⟨(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R Z2590 u113 113),Z4026,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155)⟩⟩,⟨⟨Z522,(R (R Z1734 u2 2) u33 33),Z2908,Z522⟩,⟨Z796,(R Z2058 u103 103),Z3299,Z796⟩,⟨Z1125,Z2378,Z3956,Z1125⟩,⟨Z1432,Z2683,Z4050,Z1432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480437 ok2480437)
