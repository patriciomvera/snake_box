import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2485851 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11274936360) (lf 286725) (lf 286725)) (lf 58827831877675) (lf 62128917192781) (lf 110016382146554406048989228)) (node (node (lf 2951695242168969035784) (lf 138551351017536) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 132503030849705) (lf 136903762043093) (lf 2039991)) (node (node (lf 102815008792731) (lf 136354877866086) (lf 102815008792731) (lf 102815008792731)) (lf 138550948757660) (lf 69825364418591) (lf 3211543)) (node (lf 123705863938201) (lf 125908377247941) (lf 62129454243941) (lf 12214919222))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (lf 59376648142860) (lf 5839151123) (lf 1957999)) (node (node (lf 14295441555) (lf 16912449603) (lf 14295441555) (lf 14295441555)) (lf 3959873587) (lf 8255168603) (lf 8523849851)) (node (lf 1810589) (lf 69823216705567) (lf 53332555800609) (lf 3309867)) (node (lf 1400995) (lf 468422745127436356) (lf 8121098345) (lf 15436144742))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 11879702699) (lf 52232775720983) (lf 9372026984762366017742)) (node (node (lf 84023517438318590189256710) (lf 16644694136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288719513) (lf 68725987057741) (lf 16980484317)) (node (lf 10671579287) (lf 140200551866527) (lf 1013431976714698912) (lf 3195219)) (node (lf 56628540203047) (lf 1925315) (lf 1117020816129425576) (lf 10201194520))) (node (node (node (lf 1302673) (lf 126456320278586) (lf 1302673) (lf 1302673)) (lf 62125695688745) (lf 66526963769431) (lf 132506789224625)) (node (node (lf 48380659310600) (lf 131955757547606) (lf 48380659310600) (lf 48380659310600)) (lf 549471593488007194) (lf 123709890928797) (lf 3227907)) (node (lf 35736342732817) (lf 680003) (lf 59380608049220) (lf 3260783)) (node (lf 57177826205734) (lf 15906513101) (lf 68727060930667) (lf 10469531676)))) (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 7583965201) (lf 139104127639781)) (node (node (lf 11879587985) (lf 14362001475) (lf 11879587985) (lf 11879587985)) (lf 106114751766673) (lf 136904298930389) (lf 1892567)) (node (node (lf 837756402579759250) (lf 138554572243056) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356244527) (lf 140202833862875) (lf 3162395)) (node (lf 106113677861009) (lf 6912925767) (lf 66528037642343) (lf 12886007872))) (node (node (node (lf 1368199) (lf 126455380754476) (lf 1368199) (lf 1368199)) (lf 1417357) (lf 414379549934633028) (lf 62129856897071)) (node (node (lf 14228324498) (lf 14227767375) (lf 14228324498) (lf 14228324498)) (lf 1499191) (lf 14832853147) (lf 8523833451)) (node (lf 4228128799) (lf 96114251527134608588390430) (lf 436900847076180000) (lf 3277119)) (node (lf 15369347235) (lf 468422745127436296) (lf 132506789404901) (lf 16644104312))) (node (node (node (lf 15944059559941) (lf 131953610063926) (lf 15944059559941) (lf 15944059559941)) (lf 11745452199) (lf 52232641372183) (lf 62129856946281)) (node (node (lf 100615985504407) (lf 17047347326) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297241) (lf 51132995575837) (lf 69826438225983)) (node (lf 14966841503) (lf 1581121) (lf 7181475939) (lf 3277149)) (node (lf 100616656707747) (lf 5436448837) (lf 8255283307) (lf 123155503644696))) (node (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 66526426882073) (lf 1085498367650955440)) (node (node (lf 119307280507017) (lf 125359358771296) (lf 119307280507017) (lf 119307280507017)) (lf 104466155389082) (lf 139103053717661) (lf 3293443)) (node (lf 53328528744465) (lf 1613893) (lf 1892455) (lf 3252619)) (node (lf 11879653543) (lf 14832738445) (lf 68726792478765) (lf 125354795368476)))) (node (node (node (node (lf 1597587) (lf 136350717116456) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 132505178579089) (lf 132507057823917)) (node (node (lf 1204243) (lf 15301640259) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 1117015867454570708) (lf 8121024600)) (node (node (lf 50579682598938) (lf 139654889193596) (lf 50579682598938) (lf 50579682598938)) (lf 35738356211743) (lf 140202833862815) (lf 3326235)) (node (lf 7084274890716363292816) (lf 5436399685) (lf 66527500754985) (lf 14228185172))) (node (node (node (lf 22541666164741) (lf 139649520484396) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 50583441154116) (lf 110620845065368920025317422)) (node (node (lf 30238247673875) (lf 15033172047) (lf 30238247673875) (lf 30238247673875)) (lf 30239925518358) (lf 68725987057755) (lf 8255135803)) (node (lf 6375596059) (lf 106115691405471) (lf 123710025212113) (lf 3227975)) (node (lf 15302230184) (lf 12175328519692063703106) (lf 132506789404841) (lf 85772107743256))) (node (node (node (lf 42333143932933) (lf 105565599039546) (lf 42333143932933) (lf 42333143932933)) (lf 16040452263) (lf 423386749323493398) (lf 508967238281003088)) (node (node (lf 7895918115861830975622) (lf 126458065109076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614182553) (lf 105181121531399715726917660) (lf 69826371108926)) (node (lf 35736342749213) (lf 4362584096) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 6715398561535624495238) (lf 7315497029) (lf 7449960491) (lf 136349643374616))) (node (node (node (lf 2214731789) (lf 13893107776) (lf 2214731789) (lf 2214731789)) (lf 35737416572945) (lf 8120901717) (lf 1007667)) (node (node (lf 7969822190145161576584) (lf 138553498501216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550774941) (lf 1826911) (lf 3178765)) (node (lf 87046201075363972919820304) (lf 6778691653) (lf 61029808136231) (lf 10200743943)) (node (lf 15637815465) (lf 909391) (lf 68727060930637) (lf 138548935098396)))) (node (node (node (node (lf 4630618117) (lf 102266124582956) (lf 4630618117) (lf 4630618117)) (lf 59926403964941) (lf 5839167571) (lf 139104127590605)) (node (node (lf 1237139) (lf 16107044931) (lf 1237139) (lf 1237139)) (lf 450611) (lf 6241869907) (lf 8121024600)) (node (lf 10805813403) (lf 34638576148527) (lf 9371950412022486253726) (lf 3227943)) (node (lf 6644097059) (lf 5973254153) (lf 62129454227497) (lf 15033491552))) (node (node (node (lf 1677860873) (lf 13087719478) (lf 1677860873) (lf 1677860873)) (lf 7449468971) (lf 14832804037) (lf 140203907735787)) (node (node (lf 47832447000599) (lf 15436734566) (lf 47832447000599) (lf 47832447000599)) (lf 12819292327) (lf 68725718605853) (lf 8389607532)) (node (lf 10805829787) (lf 140200686117047) (lf 123709890961569) (lf 3260747)) (node (lf 30239724216359) (lf 1925325) (lf 136904835899561) (lf 102264782405656))) (node (node (node (lf 9887797121270329483268) (lf 116560715481146) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941189365801) (lf 5973401685) (lf 508966138500743216)) (node (node (lf 48930482233367) (lf 139652204838996) (lf 48930482233367) (lf 48930482233367)) (lf 1116994424628641944) (lf 139103053766869) (lf 140203773386943)) (node (lf 53330676293663) (lf 12953526449) (lf 486445941139456068) (lf 3309923)) (node (lf 26940786663433) (lf 7315496973) (lf 16040943787) (lf 94568469331996))) (node (node (node (lf 5435957257) (lf 125357211287616) (lf 5435957257) (lf 5435957257)) (lf 91882494582086001678942224) (lf 6510288921) (lf 67076786634802)) (node (node (lf 50029725442067) (lf 136354743648356) (lf 50029725442067) (lf 50029725442067)) (lf 16980123821) (lf 53332690001951) (lf 3244303)) (node (lf 106113677910169) (lf 46734412128261) (lf 495453140528185382) (lf 11275395112)) (node (lf 32438747504683) (lf 1958095) (lf 68726792429613) (lf 102265856147496))))) (node (node (node (node (node (lf 286727) (lf 13892911144) (lf 286727) (lf 286727)) (lf 10994736874783114616866) (lf 53331750395921) (lf 132507057873125)) (node (node (lf 10805715081) (lf 139650862661696) (lf 10805715081) (lf 10805715081)) (lf 132504104607919) (lf 136904298930391) (lf 2089191)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 138551351410844) (lf 105784551419033653416149022) (lf 3227927)) (node (lf 106113677893777) (lf 116561924366530) (lf 66527500755045) (lf 12482723847))) (node (node (node (lf 581639) (lf 117659287601196) (lf 581639) (lf 581639)) (lf 59376849494028) (lf 102157552558725185994768402) (lf 62129856929895)) (node (node (lf 14295474323) (lf 16913031292) (lf 14295474323) (lf 14295474323)) (lf 3691405347) (lf 6376087579) (lf 8389615723)) (node (lf 1302559) (lf 69823216672815) (lf 53332555735073) (lf 3326251)) (node (lf 11476983971) (lf 396360752371892232) (lf 66528037642281) (lf 16107044871))) (node (node (node (lf 83572548509830) (lf 123157516910646) (lf 83572548509830) (lf 83572548509830)) (lf 11879702695) (lf 48934106488855) (lf 8855513644349823500462)) (node (node (lf 84023517546408279781031942) (lf 16912449615) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136902151184567) (lf 53332555702301) (lf 16980476124)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 1013431976446263456) (lf 3227987)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 1925227) (lf 13892780056))) (node (node (node (lf 1433745) (lf 131953878499386) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 53332287348761) (lf 1085498367919587536)) (node (node (lf 10805780631) (lf 136353804124246) (lf 10805780631) (lf 10805780631)) (lf 4501284809600976371738) (lf 139103322218701) (lf 3252619)) (node (lf 53328528777233) (lf 811075) (lf 130307766132933) (lf 3285391)) (node (lf 57177356419080) (lf 14832738501) (lf 62129722712109) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 125355600674856) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 62128917192721) (lf 139104127639725)) (node (node (lf 14027071633) (lf 14362894422) (lf 14027071633) (lf 14027071633)) (lf 132504104607917) (lf 123709622493337) (lf 1892535)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 35738356244511) (lf 123710025195679) (lf 3195163)) (node (lf 123705863905425) (lf 98531217821735768159698950) (lf 7584161895) (lf 1597575))) (node (node (node (lf 1630343) (lf 131952938975276) (lf 1630343) (lf 1630343)) (lf 1941677) (lf 50583441154130) (lf 69826572574767)) (node (node (lf 14228357266) (lf 14228774996) (lf 14228357266) (lf 14228357266)) (lf 34638307581975) (lf 122060556427418) (lf 8523833435)) (node (lf 6375612447) (lf 96114251522628260181950494) (lf 436900846807679008) (lf 3309887)) (node (lf 15369347241) (lf 468422745127419912) (lf 136904835916005) (lf 16912539772))) (node (node (node (lf 24740152582149) (lf 136351656640566) (lf 24740152582149) (lf 24740152582149)) (lf 12819226795) (lf 423386749323591750) (lf 62129856946225)) (node (node (lf 118209782161559) (lf 117661971955796) (lf 118209782161559) (lf 118209782161559)) (lf 106115288604825) (lf 68725718556701) (lf 69827176546398)) (node (lf 8191210140627843104918) (lf 35738356162593) (lf 6778806307) (lf 3211615)) (node (lf 100617059377319) (lf 6241787981) (lf 7315742763) (lf 125354526933016))) (node (node (node (lf 927837191354318982) (lf 12885450816) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605713) (lf 6510288981) (lf 1085497268139327664)) (node (node (lf 12416458905) (lf 126458870415456) (lf 12416458905) (lf 12416458905)) (lf 12953542829) (lf 139103053652125) (lf 3326211)) (node (lf 53330676293657) (lf 5704884293) (lf 61029942616163) (lf 3187075)) (node (lf 11342766217) (lf 663631) (lf 68727060930661) (lf 126454307012636)))) (node (node (node (node (lf 1597603) (lf 138549740404776) (lf 1597603) (lf 1597603)) (lf 1053944578930204834) (lf 132506252353681) (lf 139104396091597)) (node (node (lf 1812127763) (lf 15302418532) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 1117012018962530456) (lf 991336)) (node (lf 414348759850500108) (lf 69823350956087) (lf 8265145767599913156766) (lf 3178785)) (node (lf 8264866511433774596240) (lf 4765294601) (lf 7047274537) (lf 14362001415))) (node (node (node (lf 1677795333) (lf 102266795671606) (lf 1677795333) (lf 1677795333)) (lf 4228259887) (lf 121510599237829) (lf 110621361578709332567638062)) (node (node (lf 47830433718291) (lf 15034081376) (lf 47830433718291) (lf 47830433718291)) (lf 34088551759894) (lf 53332555816989) (lf 114248139091603012690067514)) (node (lf 4228112407) (lf 140200686117051) (lf 123710025179345) (lf 3162443)) (node (lf 1368103) (lf 1695949) (lf 136904835915945) (lf 92369177608216))) (node (node (node (lf 42334217674757) (lf 12482797626) (lf 42334217674757) (lf 42334217674757)) (lf 16040583343) (lf 999917878962077846) (lf 508967238281003056)) (node (node (lf 7896026205551422750854) (lf 131955623329876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 864792845495894168) (lf 123709890978005) (lf 572024230268092478)) (node (lf 53328528793629) (lf 35738289045536) (lf 1876069) (lf 3342687)) (node (lf 8486285992611741450374) (lf 5167947789) (lf 7181459499) (lf 138548666662936))) (node (node (node (lf 3288473613) (lf 116561118134336) (lf 3288473613) (lf 3288473613)) (lf 62126769446953) (lf 5973385241) (lf 811091)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 16980074669) (lf 53332690034775) (lf 3195149)) (node (lf 87046201075363972919787536) (lf 5704818693) (lf 495453140528414790) (lf 10201653272)) (node (lf 128104984289417) (lf 1712335) (lf 68727060930605) (lf 139648446742556)))) (node (node (node (node (lf 37384200716293) (lf 105564659515436) (lf 37384200716293) (lf 37384200716293)) (lf 59926672416781) (lf 6107603027) (lf 139104127590573)) (node (node (lf 1269907) (lf 16107724912) (lf 1269907) (lf 1269907)) (lf 483379) (lf 8255152219) (lf 16712016089)) (node (lf 1286299) (lf 34638576148511) (lf 1843297) (lf 3326247)) (node (lf 6644129827) (lf 7046995977) (lf 8121032805) (lf 15301640199))) (node (node (node (lf 2751602697) (lf 12214460470) (lf 2751602697) (lf 2751602697)) (lf 4228243495) (lf 120960776315076) (lf 140203907735783)) (node (node (lf 47832446984211) (lf 16107044943) (lf 47832446984211) (lf 47832446984211)) (lf 12819292311) (lf 53332555767885) (lf 8389607516)) (node (lf 10805829783) (lf 140200686117039) (lf 123709622460577) (lf 3293515)) (node (lf 56628003282983) (lf 1794255) (lf 136905372803241) (lf 105563317338136))) (node (node (node (lf 112161730035853) (lf 117660227125306) (lf 112161730035853) (lf 112161730035853)) (lf 35737416622125) (lf 66526426882133) (lf 132507192107241)) (node (node (lf 48380659310614) (lf 123159664394326) (lf 48380659310614) (lf 48380659310614)) (lf 1531963) (lf 139103053766813) (lf 140203706269886)) (node (lf 18143888220177) (lf 869299194036617376) (lf 59380608049250) (lf 3178861)) (node (lf 57727649128487) (lf 3984911095072614285324) (lf 130857723322538) (lf 100066027552796))) (node (node (node (lf 3288604689) (lf 126456722931776) (lf 3288604689) (lf 3288604689)) (lf 91882494649641645491191824) (lf 66526963769369) (lf 2089209)) (node (node (lf 50031738724379) (lf 138553766936676) (lf 50031738724379) (lf 50031738724379)) (lf 16980123805) (lf 69825498701855) (lf 3260687)) (node (lf 123705863954585) (lf 55530505150469) (lf 495452590436827174) (lf 11543085063)) (node (lf 58827026571307) (lf 1712209) (lf 59930162339885) (lf 105564391079976))))) (node (node (node (node (node (lf 286739) (lf 116559507521576) (lf 286739) (lf 286739)) (lf 10994736881380318601250) (lf 7584096337) (lf 139104396091627)) (node (node (lf 11879456905) (lf 14227767363) (lf 11879456905) (lf 11879456905)) (lf 106114751766697) (lf 123709622509721) (lf 2089175)) (node (node (lf 120407194820755) (lf 139653412798566) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 105785658228184424664121374) (lf 3277079)) (node (lf 123705863938193) (lf 125358017388738) (lf 7047274597) (lf 12483354682))) (node (node (node (lf 1122439) (lf 123156845821996) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 1744981) (lf 69826572574827)) (node (node (lf 14295474329) (lf 17046683715) (lf 14295474329) (lf 14295474329)) (lf 3691405331) (lf 4501428942933745877018) (lf 8389615707)) (node (lf 2214846491) (lf 69823216672799) (lf 53332287299617) (lf 3178801)) (node (lf 11611218083) (lf 468418346409820168) (lf 7584161833) (lf 16107233392))) (node (node (node (lf 92368641532038) (lf 125356540198966) (lf 92368641532038) (lf 92368641532038)) (lf 12819243183) (lf 52232641470487) (lf 9372022478413690945710)) (node (node (lf 87421443301523) (lf 16913129596) (lf 87421443301523) (lf 87421443301523)) (lf 101717107875993) (lf 68725987057693) (lf 2089087)) (node (lf 12819095703) (lf 9371810785588751483038) (lf 1013430876934635680) (lf 3342675)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 7449976939) (lf 116558433779736))) (node (node (node (lf 1302663) (lf 136351925076026) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 8120901719) (lf 1085498367919587504)) (node (node (lf 10268893321) (lf 138552827412566) (lf 10268893321) (lf 10268893321)) (lf 12819325099) (lf 139103322218653) (lf 3260675)) (node (lf 53330676293661) (lf 1614019) (lf 15906676933) (lf 3309935)) (node (lf 468400752277372936) (lf 15906480325) (lf 68726792478821) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 126455112319016) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 101553901350691461298487312) (lf 139104396091621)) (node (node (lf 14027202705) (lf 15033172035) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 136903762026649) (lf 1761463)) (node (node (lf 51129505521677) (lf 138555109113976) (lf 51129505521677) (lf 51129505521677)) (lf 69823350956091) (lf 140202833862871) (lf 3244315)) (node (lf 123708011454617) (lf 963883583311200390) (lf 62129454243881) (lf 1695879))) (node (node (node (lf 1122313) (lf 136350985551916) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 48384216547396) (lf 69826438324327)) (node (node (lf 14228357272) (lf 14362001487) (lf 14228357272) (lf 14228357272)) (lf 34088551858214) (lf 1810525) (lf 8523833403)) (node (lf 2080595991) (lf 106115691405495) (lf 436899747296051232) (lf 3350935)) (node (lf 11544101026) (lf 745549) (lf 128108608659625) (lf 17046683655))) (node (node (node (lf 24740957921293) (lf 138550679928886) (lf 24740957921293) (lf 24740957921293)) (lf 16040452267) (lf 423386749323591702) (lf 62129856913457)) (node (node (lf 100615985488019) (lf 123159530176596) (lf 100615985488019) (lf 100615985488019)) (lf 136902151184553) (lf 68725718491165) (lf 69827176546366)) (node (lf 1318945) (lf 35738289045536) (lf 7181492323) (lf 3244383)) (node (lf 127005338443943) (lf 7315529805) (lf 7449960547) (lf 126454038577176))) (node (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 66526963769429) (lf 1007715)) (node (node (lf 14563877001) (lf 131956428636256) (lf 14563877001) (lf 14563877001)) (lf 12953542813) (lf 8265136760400524181660) (lf 3350935)) (node (lf 53330676293649) (lf 6778626117) (lf 61029942616103) (lf 3219847)) (node (lf 15637749927) (lf 647239) (lf 62129722662989) (lf 131951865233436)))) (node (node (node (node (lf 106663500726406) (lf 139649252048936) (lf 106663500726406) (lf 106663500726406)) (lf 1417261) (lf 1008921229322190992) (lf 139104396091565)) (node (node (lf 5570224147) (lf 15435874371) (lf 5570224147) (lf 5570224147)) (lf 132504104607889) (lf 1794139) (lf 991320)) (node (lf 50579481247756) (lf 69823350956079) (lf 9371954918371161129118) (lf 3277089)) (node (lf 1335331) (lf 7047012361) (lf 66528037642341) (lf 14362402902))) (node (node (node (lf 2751537157) (lf 105565330604086) (lf 2751537157) (lf 2751537157)) (lf 7449485359) (lf 14832836821) (lf 110621361574202983892762670)) (node (node (lf 30238650343447) (lf 15302516836) (lf 30238650343447) (lf 30238650343447)) (lf 12819308727) (lf 68725718605909) (lf 2072701)) (node (lf 6375596055) (lf 106115691372719) (lf 123710025113761) (lf 3195211)) (node (lf 30239321546787) (lf 1679555) (lf 136905372803301) (lf 94568200896536))) (node (node (node (lf 42334217805837) (lf 12482895930) (lf 42334217805837) (lf 42334217805837)) (lf 8781505959783715651750) (lf 1777753) (lf 508967238280806448)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 1116998273120780456) (lf 139103322218715) (lf 17114718399)) (node (lf 35736342749209) (lf 4362469408) (lf 57731139264581) (lf 3195235)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 4501501009324950700074) (lf 139648178307096))) (node (node (node (lf 2214731785) (lf 117660629778496) (lf 2214731785) (lf 2214731785)) (lf 62125695639569) (lf 66526426865689) (lf 811059)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (lf 16980074653) (lf 69825498701915) (lf 3162383)) (node (lf 106113677910173) (lf 6778560517) (lf 495453140528414758) (lf 10469212167)) (node (lf 8560118009301034123400) (lf 1695943) (lf 62129722466349) (lf 94569274638376)))) (node (node (node (node (lf 73735) (lf 13087637548) (lf 73735) (lf 73735)) (lf 26391299309580) (lf 5704933395) (lf 139104127393965)) (node (node (lf 10403111059) (lf 16643981379) (lf 10403111059) (lf 10403111059)) (lf 417827) (lf 6241869851) (lf 16712016057)) (node (lf 1319069) (lf 69823216705591) (lf 53332690051161) (lf 3195179)) (node (lf 441380254091886627) (lf 7047094281) (lf 66527500738601) (lf 15301927012))) (node (node (node (lf 2751668233) (lf 13893025846) (lf 2751668233) (lf 2751668233)) (lf 7449468967) (lf 1761367) (lf 132507192058031)) (node (node (lf 47832447049751) (lf 16107823216) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552431766) (lf 68725987057749) (lf 68727664902236)) (node (lf 12819112095) (lf 140200686117023) (lf 1013431976714764496) (lf 3342667)) (node (lf 56628540153895) (lf 1925327) (lf 1117024664621465828) (lf 10201096216))) (node (node (node (lf 9961593105864873607174) (lf 123157785346106) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688749) (lf 48934106603545) (lf 132507192107217)) (node (node (lf 48380189523976) (lf 125358687682646) (lf 48380189523976) (lf 48380189523976)) (lf 549473243359494186) (lf 123709890928845) (lf 3187075)) (node (lf 35736342732825) (lf 565315) (lf 57181383442500) (lf 3309933)) (node (lf 57727112241161) (lf 14027432133) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 5436088337) (lf 131954281152576) (lf 5436088337) (lf 5436088337)) (lf 132503030849709) (lf 8120901657) (lf 2040039)) (node (node (lf 10404368998033204142098) (lf 139653278580836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16979959965) (lf 69825364451415) (lf 3293455)) (node (lf 123708011454623) (lf 55531042021381) (lf 1071984270166769830) (lf 11543830572)) (node (lf 32438613270563) (lf 6510223437) (lf 68726792233005) (lf 11274838056))))) (node (node (node (node (node (lf 548899) (lf 117659019165736) (lf 548899) (lf 548899)) (lf 129204361732267) (lf 6510223377) (lf 132507057873069)) (node (node (lf 14026940553) (lf 14228676692) (lf 14026940553) (lf 14026940553)) (lf 132503030833321) (lf 136903762043033) (lf 2089143)) (node (node (lf 120409073901723) (lf 136355548954736) (lf 120409073901723) (lf 120409073901723)) (lf 35738356244535) (lf 123710025195735) (lf 3326231)) (node (lf 123708011454621) (lf 1630279) (lf 57731273498665) (lf 12885426183))) (node (node (node (lf 1237127) (lf 125355869110316) (lf 1237127) (lf 1237127)) (lf 1450157) (lf 51132995625029) (lf 69826572574823)) (node (node (lf 10470228114) (lf 17047249022) (lf 10470228114) (lf 10470228114)) (lf 3959840803) (lf 14967087323) (lf 8389615675)) (node (lf 2214846487) (lf 96114251527134608856825886) (lf 436900847076180048) (lf 3309873)) (node (lf 15369314467) (lf 468422744456331272) (lf 8121032745) (lf 16643981319))) (node (node (node (lf 92369178402950) (lf 126456051843126) (lf 92369178402950) (lf 92369178402950)) (lf 16040468655) (lf 47834326425623) (lf 1974385)) (node (node (lf 100615582834835) (lf 17046683727) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297257) (lf 68725718556749) (lf 69827243663423)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 6913040483) (lf 3244381)) (node (lf 88859811120685952352403462) (lf 1679437) (lf 7315742819) (lf 117657945423896))) (node (node (node (lf 1433735) (lf 138550948364346) (lf 1433735) (lf 1433735)) (lf 26941055115281) (lf 5973401625) (lf 1085498367919390896)) (node (node (lf 119307817394327) (lf 139652339056726) (lf 119307817394327) (lf 119307817394327)) (lf 12819325083) (lf 139103053717709) (lf 3285391)) (node (lf 35736342700049) (lf 1630403) (lf 129757943210180) (lf 3342703)) (node (lf 57177826205704) (lf 15906611405) (lf 59930565189677) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 132506252353741) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 136904298930329) (lf 2039929)) (node (node (lf 17594132414476) (lf 139654620758136) (lf 17594132414476) (lf 17594132414476)) (lf 35738356211759) (lf 123710025162911) (lf 3277083)) (node (lf 123708011454609) (lf 1035941177349128326) (lf 8121032807) (lf 14227767303))) (node (node (node (lf 1140924421) (lf 138550008840236) (lf 1140924421) (lf 1140924421)) (lf 3288719403) (lf 50583239802948) (lf 69826438291503)) (node (node (lf 1237015) (lf 14362992726) (lf 1237015) (lf 1237015)) (lf 34088551858198) (lf 53332555817045) (lf 8255266875)) (node (lf 4228112411) (lf 106115691405487) (lf 123710025212121) (lf 3227973)) (node (lf 15302230178) (lf 876621) (lf 136905372803303) (lf 17046757502))) (node (node (node (lf 24740957888517) (lf 139650191573046) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 396364601467912214) (lf 62129722695729)) (node (node (lf 6715326495144419672198) (lf 125358553464916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136902151184537) (lf 105180088500219139439820828) (lf 69827176415294)) (node (lf 18144022470681) (lf 4362584112) (lf 6913024035) (lf 3277151)) (node (lf 127005875314855) (lf 6241755205) (lf 8255299691) (lf 131951596797976))) (node (node (node (lf 1140957193) (lf 12885549120) (lf 1140957193) (lf 1140957193)) (lf 62125695672337) (lf 53332287332377) (lf 1007699)) (node (node (lf 119307817394313) (lf 136354475212896) (lf 119307817394313) (lf 119307817394313)) (lf 16980123835) (lf 9298154428528259072156) (lf 3227913)) (node (lf 87046200935750735069642768) (lf 5167947781) (lf 61029808365607) (lf 3277179)) (node (lf 11879653513) (lf 778319) (lf 62129722662957) (lf 136349911810076)))) (node (node (node (node (lf 4630585349) (lf 100067101294636) (lf 4630585349) (lf 4630585349)) (lf 59926672416811) (lf 1080978823360118928) (lf 132507057627309)) (node (node (lf 369322658980085779) (lf 15436636262) (lf 369322658980085779) (lf 369322658980085779)) (lf 8855234388183685070992) (lf 6376104027) (lf 8121024600)) (node (lf 50579682598924) (lf 69823350956063) (lf 9371954918370892693662) (lf 3211559)) (node (lf 2886000675) (lf 5436383241) (lf 7584161893) (lf 15033171975))) (node (node (node (lf 22541666230281) (lf 12214362166) (lf 22541666230281) (lf 22541666230281)) (lf 3154468903) (lf 14564368581) (lf 132507192090855)) (node (node (lf 47830836387863) (lf 15435874383) (lf 47830836387863) (lf 47830836387863)) (lf 105015642742935) (lf 51133398294557) (lf 68727664902236)) (node (lf 6375858207) (lf 106115691372703) (lf 123709890961617) (lf 3244363)) (node (lf 56627600613411) (lf 1794253) (lf 132506789388457) (lf 100065759117336))) (node (node (node (lf 9887797112474236461060) (lf 13893058618) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450033) (lf 53332287348821) (lf 508967238012370992)) (node (node (lf 18143619768329) (lf 138552693194836) (lf 18143619768329) (lf 18143619768329)) (lf 1116998273120780440) (lf 123709890977949) (lf 17114587327)) (node (lf 53328528793625) (lf 12953575601) (lf 59930430971973) (lf 3228003)) (node (lf 1384489) (lf 6241755149) (lf 16040960235) (lf 92369446043676))) (node (node (node (lf 3288473609) (lf 123158187999296) (lf 3288473609) (lf 3288473609)) (lf 62126769446929) (lf 8120967257) (lf 679987)) (node (node (lf 32437539397651) (lf 131956697071716) (lf 32437539397651) (lf 32437539397651)) (lf 12953428125) (lf 69825498701911) (lf 3211535)) (node (lf 123705863954589) (lf 55531042086981) (lf 468430992672604198) (lf 11274616839)) (node (lf 1400875) (lf 1827023) (lf 68726792429645) (lf 100066832859176)))) (node (node (node (node (lf 188423) (lf 13892943916) (lf 188423) (lf 188423)) (lf 59376849494058) (lf 6107619411) (lf 9298226494919463764140)) (node (node (lf 10537345171) (lf 16644595832) (lf 10537345171) (lf 10537345171)) (lf 417811) (lf 6376087635) (lf 136904768684216)) (node (lf 1286285) (lf 69823216705583) (lf 53332690051105) (lf 3244331)) (node (lf 1368227) (lf 7047159817) (lf 7047258153) (lf 15435874311))) (node (node (node (lf 79790579942186610048679940) (lf 116560447045686) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449600047) (lf 48934106587159) (lf 140203907735727)) (node (node (lf 84022336846697872777953286) (lf 16643981391) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288719529) (lf 53332555767837) (lf 8389492828)) (node (lf 14966595743) (lf 140200551866543) (lf 1013431976714764448) (lf 3178833)) (node (lf 56628540137507) (lf 1794243) (lf 1080992019110461608) (lf 13087473688))) (node (node (node (lf 1187975) (lf 125356808634426) (lf 1187975) (lf 1187975)) (lf 35737416622121) (lf 6510288983) (lf 132507192107185)) (node (node (lf 396334361072549896) (lf 126458199326806) (lf 396334361072549896) (lf 396334361072549896)) (lf 549473243359494170) (lf 139103322218709) (lf 3195139)) (node (lf 53328528777241) (lf 581699) (lf 59380406698052) (lf 3211631)) (node (lf 26391030841352) (lf 14832771277) (lf 62129722712165) (lf 105563585773596))) (node (node (node (lf 5436219409) (lf 136352327729216) (lf 5436219409) (lf 5436219409)) (lf 106114751783081) (lf 123709622509781) (lf 2040023)) (node (node (lf 10404369013426501148690) (lf 131956831289446) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105565599924380) (lf 52232909938719) (lf 3326223)) (node (lf 106113677893785) (lf 97926681115943859833552900) (lf 1908841) (lf 12214255623)) (node (lf 58826892337187) (lf 7583965261) (lf 110016824881924623630630988) (lf 13087604776))))))
set_option maxRecDepth 524288 in
private def p2485851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe00e803e8717008c1c5440d87d61032061c01f0185030600f80c08c8b0fdc4ee438386ca0e0a022c0250089010e0128042882b0fcc20a40d1804e0342069c02701a5033e01380ce83a700a40e9464387f2190a0e8c02903a1075601481d48c832a5448d451587ee14521c2c365070914661fc86408a2f0fdc28c451387ee144a1c6c3f70a2d0d9e1b3838c871f0fe4322424d86ce0e3a023c025008d08461268210929b009c4a64ac58a8e15d2561c33906b52b0620c80b908992afe38286fb8df6017255ec0b910b51b7e36f8008957716742d188f6848b022412247358d421ada386c4cb131109f6146827d00d51b8607e80090dc21c3238ec3b10c621cd43b6875e8e171db4385871d01fa00141014ab988ea1a5255bc63f0ccd1e1642b8784956b0f7c1f38666956716243484ab18b361a5a557c1ab11e92ab619986da9557140427e8954955318ec3324aa7954e01721c8c5270722112a553c6f50ed61c4a552c6210cc92a8e0318061068d2a861fb83f30a852a7e0de8a9d8c4e15e254dc31d12152a6600580aa8e53098413a8327864e1ca402e46fb8ec61bea54bc46d08ea1f2254ac46d08b6236a549c85d10d213dc42d4a918c2e199a547c061031e0bac1444a8d821613ba545c8070b3a1a5a399c7330d752a2653783e900b52a1e20c842a950b106422d842a95070cdc19a806a95030c1449e4a7f85da1f6a53ec5a70b1e203253dc471137529e60908a77813202aa4bdc28f12f529d61ef841787e6105a539c5f30d7d29c6238869494df01040474931877224c2536c4710d2d29ae1fc83f30cd129a620c844e94cf17e42f988f694cb168c3494a6385da2172530c6a10d75297e148835a8f0b1e1403542118bb20842279c41f09e6112a52ec6a10d9d1cbe3b4872e94b717ac35f4a598172037252bc4610d291bbe3b486ee94ab184c361497d857e25f2529c5bb0d3d29463538a4f898a1aea39ec73d076128fe20c8a3e949b0b4c34f4a4b859a1a7a524c4d90955291e20383a8948b106422c8a229487162c1b98a410aee15cc0df8623126929062a6854f126928fe25e842a947b02d4058893894770dc45124a39871215da515c4791455280623c8a00946f17ac35c46f78dee017251ac0b9055d28ce2a38572946310ec1b4855c945f0c141ad4a2d8b2a1a62515c4050a591cde39b83b0945305741a84a2784e600f40f34a258a8e1562511c3710859288628f80da943f0dc42cb8560943b06cc0f04a1b88de05ac06d4a1984ca0d5250bc371142b1574339842c942712fc508c46b1415283e2378a00941b0dc44ba4a0b86e210c2504c26d06a928060af8a00940f0da42184a0584e60d52501c473140300f407049ff86e215724fec2f9106127ee23889f98b1e1a5a4fbc2910cd51ce63a486e787621b9c39c49f58d7a19b42ad49f388fa1a624f8c5f3125127be2bf85608513018c144834706b527b62d0869693d7007c01082b093d3156c4f3c66d0d7127962c389e3837a07824f0c1bd0b26078a4efc189051e0b2c1ad432b80ba0cac394c6fb0ec61ca24eec13f011201aa4edc6930b1e1fac34a84650d121f924ecc63913af181433149d5831a1512140c28100d5274e2b686cc93a3168434949cf88ee1a524e6c295050601aa4e5c6b70e6719bc21546dd8dba1ccc1d849c988ee1a624e3c62709ee1b424e2c2af055a02ec0e081bf1271270e35086b8938310642264079874e01e41d049bf8d5a0b724dec66d0ab926ee2d38698937312f44c349b784a2091c0fa49b5863a0aba4d9c62d0d951946313865093631cd41d849af85420c1c16f433f867e0d0403549ad90f2183443e49ab88da1a52376c31310d10cc638383b10dda1cf2197c32f066126a627b86ce934f0bd448649a582360ba24d1c21d0446172c10249a186760cf4035499f8a8e15724cec19f03e9266e14081f4933302943f74997895a1b0a4cac3e507c61b0a4c9c48f0d3d264600781ae931f0c1c1a6498d8d42262e2fc86b893131a9c35d4987885e19bc35d49858be6088a4c1c18d091e03c24c0c5470b061572198c33100d525f60e5897c92ff072415e4245848a04f4035497d866a0af213fc27f039607d24bdc27f00d525e6262811692ef116c4bac419085925ce26586bc92e31654349496f8e0225b63b6870a92d725ac142828710f925ae40d8291105525a63b6871c910f221c00a496788b61a524b2c2d1059621fa4b1c5890d2525863c888ab00d5257e20c842e92bb21e40c688e892b70a443324959852207d22b7c56f0d99255e18e86ce92ab01741d886f70eda1cd24a9c313069d254625f81650a51253e07982de929b050404e80ce929705741aa494989e21b2a0a1c1430955251e26586ba928b0a440bc835a928715d433a82b08dff017437686fe9283115434b493f853224f60de82ac927705ac1a849398012017436f876d0ded1b8e00486e18dc61b821a1c06100c60d0a49bc5470ab524d600483b10dc21da439b493389be1b0a498c3c309dd24be2b2843a925b104c14986689257160c34949298d4e1ae2493c05d04f21bd43b58724924b217c42c83710851248e0d0821107830f0400a4921838218a42ba491f8802130c296491d896613cc294491b91961184466491988ee119446d4917922e23d42c488f6922f16542c188fe922b0c1c489c26d069d) (ReplayFast.packedGroup 6 0x2d1e33e890287a7293447d40a981520f4c4324ad18d0e243a1e9c3d30fa223544838a4d165e23e21e9c7d111aa22fc3d38b4710fe09cc1aa815502ce05743f7834f05fa0c34184882d121e1bdc34286f311c6117420c83d315a2088a5a3c7d1168e2bca5a5c4f11693189c3654b4784d22bfa2efc5df168b15242ad4b43883612bc2154b4186421b3a054c03101522ce6340883e965b09cc59340a980622c4c5968b39035a003c0544b3f84d22bca573c87115cd2ce617c868110692cb65138b2c949b11cc5264a1788e6285a596cb2d04ca2ce459ec681102d2ce6501815d16621b0a596cb2d1672217c59dc03d16652ce61a7830d166f19ec59ac681109d2cce2cf81e696630bf430a87ec965f18343614b2d8d861834595c68110912ca600f801d01b90f4e216801907a6015a593c16b06a92c9618a83170dd12c8e0ae8b21861a0d4258fc6ad061a26a258ec16b02ba1f9a58dc83d002600443b44b198d5a26a258bc6ad03b12c560cf81d096271a043db4b118a8e27fa587c4af09761cf2586c30d069d2c2e1868b0984e60d3a583c4f107f615020ecc6270d9900c601887d310ce24340ec867b12212bf60de858715c9288605c841908de2882572c5470aed28864ee8a21085529362cf8a168e8b02e456541d9863a1d12018ca4d0062214443288590f720a6417c881905f61f7436185dd03b20b6633f885a8063293415482a115ca21fc44e88d50fa21e9c45f8031060a0c7418d8319121e0be441682fb05b21fbc1ad868511c6117420c80b915fa0764216842b01b612dc0ad86ff04ae08742e583d10e7900c63e8887f054200c44878b05946a2c0e34288e295a3177436140318fa223543568ad105f220b436780310d992b463e888bf113a0be4568882c96030bec3f74aff85f220b257dc4f509f6255257bc03702d20382579c03d15e52b965268ae50e8a0c7457b831d0d8617741508aef05f22be457d8aff03b3117405c8afd056203740ec8222833b07f42a7819c95f70bec57d4aff8cf619fc4734afd88ba106405c842b021a036a57dc67b0fe52be633d883095ef19ec46c4af584ce01341114ad184d21e745688af38b4a079a3a2c2a1146a24f456440318f2206e44c180b501620a8449e8a350d5a26fc16f82010c621d14251874f0e1e140c07e846f0a36057c0184af180221d5a577c67b11052bb633f887495d310742154ae7802600443b14ae595ca0c7433d87d495cb0a845724a4d949a24343e88865060e28a456d87ef05fa20b2526c34905520a6457387d310ce0c1c51a893d069e0d44472890304e605ac48488f10b5e120c5264ae795ce1ee4574881904ca0d3c1898aeb8cf621a2574c8550f060bf43ee815d06a20d5418983110e52218c30a86c295cf0a645738307127a2b6c33e882895cf0a6457382fd060e24f4514867d0fd52b9e183829915cb24f4571c67d0f99287e2f78a1e95c3017456fc7650c61100620089548013002456ec721040525be07e896f01812b6e132834e95b30c741508ad9130500c607080db006200dc56d84bf0a5a10c41f5835d15b12b6e44688b115b32b3c156478d80261e32567c1b9159d2b5e3a7850293630c644d84ad5802600443b54ad383f224e2568c03700620a8415689b1159f06d451e4acd86e610c2565c03d01b919661368658959319f4563c67f11bd0a5e030829695830134203808093630a840dc82ac914f13140b28110914723a42ce8808913f20043fe89389137098c2f08954912f104c33548938dfe1d4a447c76d08d21d82445c78908f61db2443c47d0f6d21b623e87d49073119423e87c6903b11dc23e87c88fff114c344824c8f7f0a7414f86e28f57202c2f5880e8f3b0a64157479185320ab23c6c0110ef91e2e23b89ec802b1e9400a47898f321efa3b7c7ab0edd1db63b9876c8ed71ea43b547698f021da23b1c7890ec51df63c888868ec31e543b047598f421d623abc79d0ead1d563d787548ea31de43a8472d8efa1cb21e2c78d07890d9e1fa8366849b0fd4126438b87da0d7c1c543c58f160f12009c0130789004600883c4802b226c00a47bf911e00523b7c8a300291db63df80148ed7227c00a4769907200523b1c86d00291d8644580148eb3225c00a4757912600523aac8a700291d463ff80148e5b207400a43bf877e00521dac3b500290d961b280148dd71cb437547238e5a1c8a38dc72d0e351c4639687108e0f1cb438343b18ea20ec202ec75100b900263a880088dcb1d8c37247458ec61d823a0c7690e81108e3b484228e331da438c47038ed21c0a398c7690e611cee3b6873a8df31db437c47438eda26c236fc76d0dbd1bce3b686f28deb1dac37a47098ed61c22359c76f0d6515463ac85508e831d5c2a8473b8eaa1542211c74308451bf63a284228df31d0421143b18e760ec202ec6fd00b91bd637a805c8dd31be402e40098dd20022372c6e500111bae375800894870dac521439188be0e42394c2730e5128f600f8a3c944f1694513428980c20a2238ec3f10e3929061b18a40952b161c49b49dd88ba2b024a2c2cb128926d62c1893693070a844da427f857e09fa48dc2cf1305071e01081c6838700840e140bf803e02fa0e2c0210389108e1b084228aa30d8c2a8463387e218ca318c3f10c6118d61f886348a070fbc281450587de14121bfc35d06fd)) (q (ReplayFast.packedGroup 6 0x1aea067c099019d311e0ec866d0ae51bc61c1856680af1bd43788056988b03c404c80d2988709dc1aa4c41880a14aa61cc6a9187130fe13981e0987b05b41aa4c3b8c4e076436886a915f530e63558954986f112c61ac6730ae530ce35586ca8803102c2004c038b1615ca5fac0b908c628d433b844c93df300c42889ef17ea1ee4618c85d0cf61a044348833185f0c4c49d4c2d8ce6157a123c5b50ace0f743358663048e0e3a615c5dd152930a6256852898430e1c2284b8f8cee2e3a5facc1d1842218c6018851185221642468c2b14a61a045fa4c2b9806214416882c917eb1fe4419867b0cfe2fd44344c299842218c21289ff10be309e2da860d181127fe2a3858513fd309620c844a984702e406d4c2193de217433f885b0cfa218433d88691806214434088330626271a603c4050b4a195a3eec0a50fb9300e33f885b180615fc34088330cf619f44348861180e1fe42dc85bb10be218c60fc5470c4e305e1c48572980f19fc42d8c030afe06f4603885f0b6a218c608c3891539301e0de867f10b6300c2bf8a398a8e28e2601cc1d0d0220cc14c8c03059e0b343dc87f9037a2f2e5e582d898071a0441989ef10ba19ec34f867f10b62a4c1c482fb0fba115460187b9091a216425f8a86980702e422849ef9806217c4f788590cfe291442d4c03980619f417c8861103230442bf85b50b72218c3fc82690d02301a608cc110cfe216c4f7885908b219f4430838908321a0434f8833091e1ee405c844e982327bc42c8c03059e0b3416187b90ff220cc239803d01ba02e416c49ef980627bc16687f90d0220cc60887b9053219f433f886110b606f45e549ef8912137c34f86c3087617741b4856313de217a608c4df0912063416785450d3e1b0c21d83e10ac60e12601c851182e19fc42d8c0310b2122434f867b0d0219f4434883310c20c4c6084c1d8cfa218260cc3050f39300e33f885b1832300a608cc110f72306e05c879c982f300c60b88590cfe216c60cc851148a217c306861b10c62064136867b0d0221a44a98832982f300c24484df0876158c1f28384982b137c21d4c03980624cc42c4c13827e145a608c2d1127e1fe2601c6c3180612b433f885b124b106421284591249303e1b8842f181b19cc2ae4c0398061fe40d582ff09ca1b0a605c0b9141d30265ff85668ddb19ec376893c9807214433e8c0310c1301e4f18832980b09cc4a94c038cf61a04434883318030a64189893c97ff26541c14bfd82ca0d525fdc1bd05612fe60af80da97ef02bc27887fe97eb216c1c48411862610425f9c31117e305641a84293802e10b2140c293050116ae2d588130b7223ec5228b06942f037403a814f142300cc49c4a0f85320c4c15745ab941e15fc50888fb0b56240c01e8a03029a285c583c67f11c9285e239841907122f041d4844b095a2c1a508c57f142d16fe2b485be941f035447887d31422283c4094a1191e212fc2dc8a1111f52fbe1c2843a97db13742078544968b179c5a24beb883e108449a42e383fa0b8a27fc44f08a21084371873709fe1ba2548c0b7016624e2151c2a3054a1b7a208c593082219d449e4411837a15da146c28d08222a425ddc6a117752fa60de8be785322f2a5e7cbcf0a7d2f963508a3697c706f40f24be18d420c4c3674bdf8b260e241d383690acd2f7627b86ca97b711ac2188b4306d625525ecc03d13c12f5e2fc855a97ab0b7c04982dd05be172c07e87110e792f4e0ae8a0297a312d435d4bcf89e2112a5e6c5f30d712f2e05c82b0979320945e3c2f70fcd2f1622e8974978709cc4a54bc188ba2a1a5dfc0f5029e04425dec31d16312eee25e86b697730a845dbc31d12792ed618d83190dd1129607d84a49767132c5304b9d91622e725d8c41d08590c2e2788a5c824b0c2c1a8812505bd2ebe11a871c975b15242ac4bab8a9a19e25c5c2a1016a2e2a5d4c6730aed2e9e39b854b0dc52d4e3a18b7516a625525d2c25f062a0d3a5d1c9690ded2e861388954973f17144aa475d854224f2393c31d0d9909ee393827a8c0318041d8875c973b1e5c4468954972709c45c947398e72133a5cdc12d05bd2e6626385f10d6d0b8e099812d05c52e5e4f5877e972b152c2ad4b8796522d944aa403180622e1c4028ab90f652e4e0b38354972300e40704b8f855a2b3c1574b8d84760ac25c5c31b055d0dde2ef83770bda1d0a5c4c8c5002600443b7478d91561e325c3c031170b169c3494af196fa2bc25c1c26703cd2e06573861310f92dfe01b815b01c12df6306861916f722f4009801100292bc647b88b50c26004c5784b798fda18343f44b7784d209cc40d4b75864a0c8c37b4b7382c614b25b8ca970d292dbe0b2835096db0c3456d4b6b96ae0a8441b4b6987d60fc432b4b6787d60fbc295474988560f3c21644d18dce1d242684b6586c20d742164b6382aa0c2c1a8430984be0c241a74b618e96140a5afc155026a036a257c41b092e10aa252c41b095e13d42524b5d825204ac3674b5b954e05c25acc3f107de1b2a5abc36106c619e25a0c6ad09f62d025aac6ad063e2d4e31586cc86ef177c2b083770e8500c60188b5310212d3e4018b4e96a71fe434087f716a619ec40a4b53863a1ecc3ce80b916a319fc4034b4f802600443a84b4d8dee10b41b5874281530c3458b4031806202a442686811219) (ReplayFast.packedGroup 6 0xa6424488c70f5a229434f857f0b6a16e42b1890b102a24cc0de8911189212e4266893d056215e409986290c46255413a81e09a2719ec33e89050cfe239c1c48b37095a137c21c8911189234462b385dd0d7d31262bf85b9102a06f46244d099a12285a687c0610082343606980f09a13122433d867d120a23f42c2867f11ce0e242a385730c423422685c4d309ba004a684c8c91462156c63f84d309ba177448880130bb617e410488308247053406a802d00ea03c406981230dd21bbc01f8d0786ea157250bc67b0fe619fc473867d120a231c3d688a5166e1d5404880a10faa02e45f38d0308ce07040df8a169a0b2f9c3ea4d0388ce036a680c8c9002600443aa4cff8a8e16142ad4cfd88be33ee34688e299f3162c1c48c35986a113a67bc0a30fdd33d63458900813b1a3404e4cf395fe2432678c1ab104133be0d5881699db162c3138caa95cb16145724ceb880e14aa674c5851471339e1b683751269339627b89a90cde112a552c5dd154928962c28a2499c7010c4db4ce18d421b2a496c6650cd20f84045841484a30a4412881f50086018c4968413071e175c33542518522094429d841306b6093c0ea80431339337e2a381bf0aed175631182010ba931ce2f78c7299bb1f6c17b88169897057c6254ba99752113a0a0c5dd0acd027604e814099b70c5466cc62f0d99335e17782d899ab0bd416c4cd38d420762668c6210af9333e439826d104133360d588e899970bb416c4cc988de28fa663c31d162d331614d8678998717ac63942518cd619a412885d7071d33061b0835d085d32fe37d870f12aa03f435782de997b1a1c346890f09ee238a0a0c14101a132ee01980e0997301140784cb788e61cca65ac4cb178132ce4048a4d11d10d9e015836699631f543e98a4f8d42293a657c4ad085532b633786ca99570e2427b85730cda1b2a654c29b0d4e0b7a653c8c10c12186456a4ca59182184c3028ad49947026c2554ca18d46179435c4c9f8b061a5a64ec4b309ea14a25d3c549174d326e23d86948ddb12e43764c97896613d42934c8d858a0324078472585b221942cd872498ff137c518407f846614b4294807f026e1ba2636c59d0d2530c62d4856697970dc44bb4175830605d40354aeb802e0dfa392c2d90d262192208c5910d250b6664687f908221a0441982d915d61c94166885106261e7406bc0d706a127be12b89528e4b2bac4f788670e4a270a44dc25703e91c9664687f915d627bc43386a10d0220cc392885106261b3463f86210bba226c42f85f90bd620644318b9f850e199244dcc8d0ff22bac4f788670d421a04419872510a20c4c3668c7f0d3e1b14208867d10c230c40ec85670912218c1c183b9048d1c965758c8d0ff227bc433872505220a144318c7b10311c9616c802d191a1fe444d81f503661c9244dc9ef10ce2bac3508c8d0ff22e7c35c47258d0220cc14c8bcb082109e618783110dfe1bd4392889b09621304632873d04f2307635185e90d71226e37a87250d761afc35186a5113625542fe82788f0705341ad42d98f060b62549c4bd08de1cca3c1c78308221a04419885b88ba29623c1ca930cf621a442c885d0cfe216c2448c8d0ff23074525878310a1307664687f90b7631b44314a938cfe19ec28d841110b61a0441980b9152630742318c96993309dc44dc5f11135325e1c48450992b1d2c2824c93837206d449c4c91851618442b3866b07ba0e0a646cc8d1839323e1b4843a991b1a044198bd90821322e1b9842c990f11cc6434c89856219de33b844e990f02e4642c38914d1320625a895485470a8c1584c4f807a079261ec145068d10463dc84110ff219ec61e4b9f93de219c2dd85b9189e218a3c1c681106627bc433878310a62154189834f06a201ec35086bb13860f54350879114ba1b345ae823d092e2e7a61ec2d1187a320434f4c83880a117c2934c818b76218c434867f18da216a61ec9ef10ce123c2468c3c98ff16cc2dd88610c4e218a630c6bb0d720f5425887368a3f0d4435086bb0a3e2972628c4b10ddb1a9435d44118f72104433e86ed10c130f662888588ddb1a044198299059e1bb4428441188221ee25e7c34f06aa2fcc187816d12a9104616c841118392a761388c3c924b0dcc1b58a408fbb16d434f44118d0220cc3ee8851071219ec20888688fbb0e242c989ef10ce31844928859153a21743ee867b179e21a254ec18d0d3e19ec4348a9d095a2f3e4f78a6110cd2a763408833037a151421d83dd070a16d454e8862924b31841c485930d0220cc0de841908b231fc42e818d124a12b45e749258d3e0e24492885f0b6a218c33d8a9d10d131fe22c84190a3631fa630c455091e21742468c6110b131fe1c4843d0cf62a4c22549258aa6249263ec15d01c131ee3508bcc98f302bc534499f8b0a267a63bc7bf0cf115ee0d9857a98eb12f45304c738b0224da638c59903c131be2ee89c298db15fc2d985b910c2307c42f4c6b89fa2d22634c315062e2552633c5770ce6112a631c5e118c53196131889b12aa318e35186b898c327bc51f886698bf18ac312895498bb1a845a44c5b880a162c3284c59836615e262bc03b0812314a62ac4050a4d314e2c583890751314642e84bd14c221a23eec4c50fb928ce2c086271465313e2f5885e989b12f435f4c4b898a14b2624c5770cda))) (q (q (ReplayFast.packedGroup 6 0x63455041ed8bba22f41dd83bd03da22d45788aa70cf634b20f6c1cf0456154c0eb81b0839f22f440181cf03da230414385bb14d507b645e81cf0c2222d440181ed1a6a24ac45c41ed917a073c401828707e60fe40f641cf839e200a1d9c26b12a9073e1d988bd07e60fe40e78871052207b60f68668839f22f41d98d331182073c45a85b71a5d073e0e788c90d0634da0e7c92b117216c40e78a6b13de20f2699c3b3117a16ec697c1e914d5187e14c831305590ece45e83bd076634e430f8d2f1a8234cc4604d419a6a34ec45c4d338b6e34ca69fc4550d2934f63a1825b04d61bda69dc58f0d2534e645e83bb077a2bc469a8d379172177467f4d358b620fd2699c87114d6095c340883d1a63254c0374d2f8b6e0a445354aad87ee0fe45564d0985423422696c9c3119134ae4078abb120d349e6938d298d262402693c4110c4e243a692cbe910e919d633a82ac9a4723e448385eb1219348647f8d1f9802212268ec80904e623b268dc6471a26165c4054d1990ee21f44418ced10f5345e27b8a5c9a2b211447a8c0110f1344e2d2859f11ed291e01d8a469a130c741564d0589b2139c58d4d01897a26221f0c66907c21992673c46d0d213306367823f0d9532f602e876499270b3c4c94c6b8bf21af2632c5f91891317e21c856698931a9c35e4c3f99d62552618c6fb0e0a030a60fc8fd0626211260cc5f71813130435f4b898d4232844e186bb0bee12c44aa4aa78c1e180c5c4416f954e05ba5fdc29917f52fe6178872897d712fc20c845708552f6e24782d114a5040e08184aa971f136436142478c1e091a57dc03915f50fd61fa83f90af92df613b8c6496a72d645a94b3799822f6a521c35d148501fe5b3807e95f711e45234ad586ba339a200c3f118bd0fae1f58400958300846494aab86c22e3a548c01f152128fe1f78aaa94770fbc57d4a398d5631aa50bc36117d5281e0b18ac0913f1ddc44f45818b02307a171c2a705c51ac63528bd0894b1ac4252419d854e06724d2c585147522963408cbc90cb183461847ad8c122df2126c8c115a900ae015824c8e530b64432424b8496094c2ed45cf965e18342568a070acd0a4e0d181d280df19ec03788d90cfe239c1498b370cfa321c482449b8b1a30fa221c4cb08550a4e33d849b102a19f448285930e52191c33d867d120a2cdc24d8815037a01bc46c82990cfe239c20c88c70f5a22944d2893d0562078c11980bd017601dc37486ff0ece173c2a7854d0dc618cc2bc84430525173e33c85750b9e18ca4d2c67b0cfa241459b849b13c62052394c67b1216126c40a867f11ce19f44828b37037a0a641c482b1017602f446387ad114a16340de893d0aee07840f187290a9e09d401a86e31769267e04c80f08937269433d87d505a201bc46c8b370cfe239c33e8905118e1eb4452838908b2267c47e81a70eaa024424d8911132623cc60486190c1a18244858d01092a290c07f449b8cf6267c47e806f0faa26940d38755012219fc47388d908b219f4482838905a2231c3d688a5166e285c1b485670bba28e4479848f14a6242c52186bf09361ae251cc67b00de236433f8a3f11cd285e037867b0cfe239c46c845912e9267e33d806f11b20dc433e899f1209269633d806f11b219f448285b913fe23f2490ca53121501be33d867d120a2cdc4908815037a19fc4738d05014a01ba490c921166e19ec33f88e700de02943ea80b901461d540d08c191349248633d88690cf601bc49080a30ea9248659b82a10cf601bc05287d50cfe239c0ca81a5106228d433d892111fa2cdc33e89050cfe239c03783190b0a0e242a388c70f5a229405287d50172119c06e8cff1a0e00e42f385fb09fd27f6183879c924301bc33d80a30247069c3aa406f8cf61a0433e8b370cfe239c3f98a1700de23cc51c89fd03ae241446387ad0b921f5424680a117f2220c525857f0b7223f41c4845f080a151c51883a9124212b4091852c97f319ec59b867f11ce1fcc50b88f30b921f54050875500de28e44fe816506aa09b40d2883094730b442e487d493fb242c47985c90faa123452945c98172118c5fc40ff880a162c1d0406f8cf601bc4888b370cfa241433f88e7102a31240de87f3142e23cc3c880ff02ca0c1c16c82f3143220c207fc299037a0ac405c87d511060b3c34f89fd0afe06f407f88fd0b6a242c089c26903c103fe2bf81bd147101be33d8b370cfa241433f88e7102a06f414c87f3142e23cc46387ad098a03fc0378791056202f42e48113037a0964387c59303c1172659b867b102a19f448281bd00de1fcc50b88f301fe220c262867f11ce20c417585c9136221a22e4c299118e1eb43c882b1017a044e4c4832680df19ec3f98a1711e6205407f8883098a2cdc33e89050cfe239c62481bd0532058c15880b90faa0b3c08b807300de07942bf869e81ff131433d8b370cfa241433f88e7037a0a6446387ad114a05945f9875d0f220c3c15880bb01fe09c41aa40ff8df61bfc38786bf0d761bb42e480ff0e7a0f64089475d860e1d72624c48d17d21f5250bca17001e3424053867b0fe62cdc14c8195091219ec33f88e70cfa241446387ad114a344c21d836918920b4416780eb102a220c2a283fb0b2606f41c4893d05620e94099830f017624e601d80351271312633d867d120a19fc4738389166e) (ReplayFast.packedGroup 6 0x1fe632080a51b621a3452b87f89b631904052868d14ae377440349a78a8e161c5eb47f991ca293c3f246418c821fe439488d5061a1ab440887a7117e0a6c5b68b211b6205640b6809f0d9a336c02e876b137e18b4390819504051fe64d587f88c831a3432088e311aa115c27b8db7134e1fba320c68d0c821a5270fcdf311a93876394830d014a386e5b787ee9b5f1fbc0b28daf1c33293c48647f988221fe44028b21014a05943eb4e1790fe10443fd49a798ea269a70acc751101384e530890c9c2336dc3f74db19b622042707ca3f169138362dc85bb11d216044764e0b813e1d62704c4f712a2381e67687ec9c0b33b44694e0386a20d3c03d825b02dd1c5e69f88ee83871b7c38b81c299cb297467288e49c030e246ffc4f708a137f61628ce5060a25fc6fdc0a10ed50cc6316833099cb0e246724df98d2a24026fbc68111dd37d663a89029be731d44864df19a6e1faa6eec2f31bb937be17a8ded963e1ca26f5c8e3091a232a149c249052537a61a7835104e205ba6f3ca4f11ad37961af8361111213dc2254de385e22082382c705017d378603a816e9bbf1ab414d8b21061204940b7830d00f60d3a6eec7e51b72208a6edc7f9163e201a6ecc7491871375e36686d10d4213dc4724ba39746080a6eac16319d5374e1388b249ba305440b086e89b9f0bc442e4dcd84e200ec0f34bf1862e2fc26e5c4f7184937261af8ce51111371e00f802314d21e4a6e2c3e31b870e0c43243bd91ca235c1de87f09b8317942fb8dbd0d9936fe17a8b1f05b136f65d2871c9983330438e86ca9b7708540d64db982ca28626dbc95111a936d62cf8db38bf227a26d8c7ef02ca2c843948bb3121a36be1798dad943220b26d5c6ad05360c3416f4bd597362f526d4c1a70ed1369e2cd89c89b4b2ac43e54da389ce36360098d8c9b4311dc4dd4d9f94a21ca26cec70d0fdd366e2fa8055044536660c4817900d52e7e2d88b9e9b2f20b430b86070499365630786030499364e046841489b7136c3f74d91834e1daa6c7c99911a935f61688d7c9b1b00443b64d8b861e098c1a74d898022004c3ab4d8796de1f5a6c2ca1f11a9360e04686649b03029446a4d7f860a188427886da9afb121c34f4d7b88d6117c4654d7985fa205a6bbcc750fa535d62e28bae9ae7027c3b54cd1897a23542628998870f06cc1c38cd09ae331d44094d6f814a1f92275c0990ed5136e26d84eb049935b6051876a9ad706ac4164d6989ce358a6b3c5a10b3623da6b2c01100261d826b1c01100261e226b0c0130359357e1c083c50022004c1b24d5d85ee20a26adc01100261d626acc4e70c321b0a6abc45311c52c06580890c970321f43028b809aab18fc0354d53804e00a415e4d518266037a6a7ccc3119d353605781b3060a0af26a5c84d05f2205a6a4c4e715cd351e26f88c49a87119c46f4d338b3e161440645638ac61b0a685c16b141125ee01c80de839f073c4bd4cf7839e342a0bac1cf02e90a060e782808023073c0084013839e004a541c1cf150509160e78244867f073c19f49a1839e268213ec1cf04f927360e789cc865f073c197406b839e01aa40fc98d103e1fba550c2f31059288e26c84e70499231621d899507092306179881687ef05ac1fb48b9810e02340fa48b588e6288a459c5b30d3d22be67b876a91570bdc3f7485785f6240a41ec8cb149a237240fc2f710591f0e6988a308283270c1b4814087ef2c8439443f3921a23c424188e4879714a41e5852a83a324042dd88fe839f074446083f31156073c1fb858911721a244b388ae87ef074434988c087e70fcc0e888c1039e0fdc45786891a850fde0e888c1039e22cc23089ec87e7207c46283f307ee137c29e845503a21a5446041d1903e23141f983f7154222cc0e888ab0912215a0e8c67d117234cc55088b303a21f0c3408c871079074603781d1039e0b444c9867d0b7222e41c48a3311692a865508d3300de33b40e74d458b160e2423380b91869310e183834e81ff0e2407f4b7382da310a464c40b16e5200e327834e83a30744401481f9a8a232435081cf03a2200c35c85eb0be622d40d5881e9a8b1b140e7806f0d0623046a1c963117135062f886be9a7317c426686be813b027415e41d183a2230453281ce98e30bb43944b9585ea1ca20e3cc71172a071a698c4ad14c134b62cc88bd8bd627a2438c16514090ef627b895083a301bc45e887103a21f0c33f88af077a34b445941d18d0220f433e867f11722fa445741a383460742696c1cf19da2a8633e88b8943b0bbc39448bd9a5a073c1398d30877b123c1de43f982be03820e7ca1d039e22f41f983f9154216ec3314aa1943a2a846964d37883213dc69ac38908952a864018a1d117a0fe41f981cf0cc616bc45c8aa1116a34bc699c67f115d34be1c48afc9a5b1a0441e4aa1839e22f41f983f9143a16d43314a1d943a2a82556c59d03cd2a861fc83f3039e198c45e4a6b860e2dba50ec3f5118127be0b686fe83db095c0f341cf83da23040e783f58afe1a4a1ddc4650d2d073e0f688c1039e22f41dd83f307f219a412b83f513de22e21fac8b50b3a28741fa49ef925622d242bc4df0a790eee0f688c1039e177445e83bb0c221eb440f88c510ae21c413289ef1192254c208883d0d1622e24f7c683082222e242bc9c311922ab44948856877b)) (q (ReplayFast.packedGroup 6 0xc4c34a86bb0a3a29721c3c6c71c2a1b1c3af896f06260e2c06a8b6f0cfe35ec3548c75077a0b64178838692df1904712475f8d8e1d7a293c2f110590e1e41788e509ee0c4c2938ce50b720e1c6fa475f98ea26ac48646c78d8e25bc439838b0ebe0b4466a8a5311a621cc1898b4110e60bd417e82d9199e2c3266ac48711960c4c6df8b4196de1f8a4b7cb4112de1d7c22a84871c6221d25a0c96f07161d7c1688a53116634dc710496f88d61b1c1898b6f0d8e0e2c3af82d1168222cc69b82d114a603543548cd512dd34de33f875e968303542438b408cb3165c2f784050cb12d0635482d905ea1f9433e8df092df1f9470487ea8d532c7c4b7452786261e7405e84f71c820a644f58dc90c3e372c4d486d10d521aac11e85710cfa0fac47a8a1f1c5e149a3afc75f168237f443986c701aa38e43f182f512de21625a0ce2d0ebf1d7c55fc9ab10fd1d7e3638313071603543af845708da2dbc55f8e1a8ebf0c4c3af82fd0d2a386a3afc3130ebe12fc34a87ef05ea1ca44d6c6ad135225ba3afc9ad13561d7c41649ad8d2a26b44164abf85ea2afa3afc45709ee0c4c3af861f1b961b442b889010b5a16c447c8a1f120d2afe394896f8d5a0a641898a0f05be2d043678093094625ba1bec37d086126b657487a7117e0c4c507834f17e609ac12d8abf018125461f883ef0da11d7e27b8313070e187c6e586d10ae22402363ce350c8220fc33f884108ae19f469b88468b9b13dc22b8950871717341c588771012190471988428b9b0e2c6ed451f970a23ba223c3130ebd100e2ce86008717100c2238e230715111e28f867d0806190441a838b0a3e361c2e6829910ea1fec43d81bd135a2bf43638447056126b643c8da110fa26b42da8c5f165d319e22f85930712319a6d0c6471a31320e27b8c828d8f161c2a386790d8e2b126c3c67f0a3d2fde5fb86ce8a3f36dc201c4030c8239246c38313080639245b7851f0fe1361e4268a4f0fb5230645086a116ad100e320840307161fdc18980a51b0d100e7288da10716100c46082d906262c7c3c881bd0cfa237a460c0a505e60c4c56d8b6f0fb1100e1c586410806384405287db02ca28644604e518cfe3682727cb0b0fd9100e0528b6f0fb50fae1f586310e3a1d9c20186fe9c9b0abc5fb8a5c9b27364c3324e4b89b2357a724c0a5071536be52b88409b430e2c32080a51b421fdc71c87d69b430e2c32080a51b420c4c5b78d7193b61fba1c5c38b10e638541c58641106a35c418e885110e636bc43a82f517d61f7a6d7c67f1b5d391633e887a870f115c1c34d718c8236bc1c585cd8ff620d433e893f10f50e2e320838b0fee0c4c5b7838b100a17346b84d79815e1e722e6c38b0b9a1f5a630c67d101917361c585cd1b5d1cc620c841d0181173633f8dbf100d0e2e1c58e39071636bc32085cd149e21322e6c1651642286446082d8871736bc1c587310b991d7e0ec867112791cc627b86498cfe1f922e6c38b1af236bc3f1831318ea387c56d87f105b20bcc3ec438b9af20c4c2e68e4511ae1a8452e8d170d9a13d446b86a1115222143c783131802270c53085c50a3a130463087430f221cc43af81b9071618c451d8649148d39162e68daf1c8a13dc63a8b069c8b35e42e68e449c8f0df42164e4597c20c4c56d882f1b5e387c17882d88b9b35e41898daf0b9a390e33e893f11a136ae302878c8b9b390c27b84fb09ea0fbc6bc83131b5e035414c82f505b21ab43668b0b1c6e260c4d8893d0b9a19e420e896f1b5517362e686310ece27bc5904e439b5e35e418982f51c3e0b621c3c7911b960e1c3684e4187da372c4564d799b5e190441f87db0c82389417a82d916da35e271fc2f1102d071e2cc85ef18e6071a70fc6ad0d9d2b160de8ac49b5f36bc70f81651c6a0c4c1a84e1f9c3e1f8c4d587ee9c7b08f41564e2f89761c7270fce2f139e387a717ce2f1c6a0c4c71f847705fa38f271fce3506260bf434a8e3d95b620b26b4c4d91ad136866d0884a86a709c40b0835293df05644f74e3b8fde38e61898b6e9c6f007c01082b29c6b190442589ab107d38ce600867d11d538c633e8d3710f52d1e49f8b469c5f20444d588049c5b1a5446a4e2b94fa164c4804e2987aa1582713c2ad055e02ec5604e2598ea2132708c313061a20ca320c6810c8223cc487868d14ae239a700c6a7198937f6230845711a937be0d288a48c831a043204ddd8b763842320c6411bba23ba6c0c68d1231229605087888c8319046ee890d114a293c3f748a5921a31d46c046418c8221fc345887b0d1a21d423089f88c831a2c320868d1bde389448088e3114a37f47004e2594ae3894346892b11bd38966f7868d0c82377448088f911c6229470087a919da241c2db860d0ace069c05083649c230a040fa4def8d1a37746f788e29bbb1a346ee4e0191aa115c7084dfd99fa38040578dfc9be337c43f14e239102029452787de9c43346443a4e079c0e1faa70ecc7511f5190634086409c2f33b44654ddd92321a52320c6411bb723bc6e9cb851011352626c8d489b6f21fc23b869510fd36c6099844c9b5f21fc4d588728c8336bc3208cf49b5f3684320868b1019190632088ef0822202248ecba51ba20d446e983548c83190470b47f9879624744aa46418c821fe470e87f90d1a10446ed47f98c8202943fc8daf1021) (ReplayFast.packedGroup 6 0x152c21289490e3e03840a680d50d6a057401887e88e3f0bd463e87e88a9700f423980d50d6a10942a582d901c205340ae8e4f00631394018454b85ea2f4c51387ec888f311c0a08425088e2524340867d0a3638a43cf88b7112a23d4423859f06e226f418982990aba19cc2a58549141e187c2b081b916661c7c4144b3386e2099459985fb069a00ec093816f1c422552714cc010b2638965888844929316d430685670706138c52a4447988e050433e8447091e1a0469085a5180a20ec3bf8837108e189c05482d905ea1f6c179881715b60c5c18a8273188e0d543298657029a05842fa83fb187225242a144478cfa1a042234e238bba194a38fc2f305b20b7416f8203025a024c38f87030dc6030422c8e469c4312dc2174ae18c3e06e4189834f0d9e1b34138813515c1111e3e787b7088e1f325a3c67d17d2240a0a0c14110261a044268313168d37c61c182478772091a0a0c1410cfa1a043fb880d12de10645a84c8193fe20320a0cc81028219f41a48473149a00f43408d150b6a19fc710885b1be2211a0a0c141190137261f78dc89c43210460088de9c370bc441441418cfe0502704c2f10fb505063408e070cfa1a8420c8b590c8e311c1a48a451a2a05047048363106e385614c86789c131a844e18a61098e12d456d86010b8a1b320a0c5b508b22ecc28d83131c22211c41d877f0fb6164c1c48e3f062e0c545d98141143201e40b74e07908230045644c6f98de159a701c4c712a937f635086789beb17dc2f28bae9be331bc5ef4def97d221126f4c6750aed04ae095816e9b7f36fc5f04de385ba376e0cb81c49b932f8441d4c818cfa32026e2c07503cd35062638d40993332644e14db784e636da2bac6730ae9079600e802103c932063408c811026242448184471099320634086a119021fdc407880d06260762640c6811a4232046d7cc05108d320613984470efe20ec41b8b09062a0c5c640844710761dfc313858d04e62ecc623851b06aa36bc03e86569b7f2e941a8812b1bd136de18a8317190136be1398ba516120d5418b816e9b4319a43358605071d361e1ff8a3e97ff2ffc6bdc5b70c1a159a6bbc58f0b26204269fc35f06c615ca69ec41908b234d204dc09b05d10e661cc842e988f1b14212834900fd30c60b386f6964f007c6184abf847615d203fc07f018703b43dd887710e62afc340883514422bb203fc0ed00fe030c62387c5119a235c49d830d05b20c5418b88a9110a1e3c5938a4f14c21f8c26084b11bc60ece60e83b28847108c33c4c47818601fc6238d3f11e234f435086cd06a20d3c4e18a61046a059c0aa83d50b8a12d45ce4d6f8d421b341a88ba51726270c53081550dee0f542e284b50e8534fe03f80c3188e2a4c49d83130d022132640c6a106aa059c5308b9918c63202623c0ed1aee1f22061c07f01da030c3e288cd0d0230bc41f40c380fe03b406187c9188e34f61898d378d02210a68ccb2f1b8a2192623c68110862fc660d89d296e3106c20e80fc94370bd44a587e68b9b2c741a840c380fe03b45b8846f02d62c8416c8bf106260c5c17a8355188e286c0708b6700ee2c9438180c30d021f6a061c5cd097e030a5f8c93b16e301fc0768b7106262c4a5b8c07f01da26b65b787b105ea1ee434089ad0f6d01fe076807f0f8a233464d88d480ff01fc0768bf116e223ba5f8cd77152611bc34a890c952f106433c407f81da2a5c3e888ef11aa05ac590872900fe12fc294c2f50fdd01fe0768a970fa223bc46a846f02d61e9c5f8893b06aa286c294831300fe13dc38180c395d2030a54bc0ed152e2dc44664a9781da2a5c34a4ce586c20d74216888499ab0f3c7144c47803e1e3c50d8770952f11ec54b87c4961b2fcc69e8bce870f17e435f41238142048a076c0ed00de0e1a24dc1bd0935190601d8ac0870f03b447989cf121d03b61c380ed11e221dc3208843161a23bc33e867f11d6236c5a0c6a1062615bc3ce844514b92c3669f829906261e643ce8a5d1c9a236c220869493a719fc46d496f8d4215be14c83130cf215bc30f48b38626274c30f46fd86260d445ae8e0281db03b41c388770c82210c189838b0dfa1234168867d14a619fc47588ed11b622962c5889b87121d7e3138c468dfb19041c3884310ee03b41c588ef0d261bf44748583014a1f9c6f783130f2e22c40eb88250c3e0d3c1a8823104d6054437481af0e3206540e246fd834e2292076c38b01da1bf41688a5311660e1c47588ed10ee1d7c054885c8ebf0e1c320884310ee23341c580ed0dfa0b4452988ed116623ac31383130f2e223445882f50fce0d440b081510d9a362c33f866f1872236c22c87488e2f06cc44d46fd870e23bc1c383bd94e22332076c641070e210c43b88cd077a121c46d838b05a2115418980ed0c3e28341a781b311d2095c2dc81f48dd709b458643bd8e2e0e1e1de838707161bf443a86eb091a0b4433e8a531a311bf633f86eb877a36da363c6eb0df90ef61c3838b0c820ef424682d10cfa294c33f86a9014a38e424682d114a619f47038d6e8d53211c28ec84919da21021dec3bd070e029471d8387014a0ef41898b6f13b50ef61c3838b0c82212c6d78693014236a442285830d12211a1c3c38710e6190441f83130d8e235c1de8d1711950ef63208387107e21cc36383bd0cfe23521dec8d70d42)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca413989530b32213417a87db05e6071c40b47538e1219c440186c5069203b438585470d02214c3a9881290a70d242a386c501da1c2c2c389c70b0e151c49f8852938f0c4c429cc7f10991c2633888030e12214c362834901da2f6c47b8c7b104e02840d2875690a719c440186c5069203b43848bdb0cfa214c5f288fe90a71b141a480ed17b6330c050898d1056069400a470990a61c2440583490ad21a0468a485390a619f4340880d108e1e7c45b871a935b2f9435089c30dda3702429c68110a6224e3fb867f1682201a429c5470b0e19c440186c506921c2c3e143538d422a546508a5d19b617dc1a98a3e90070d24362867101da00c4340883f10a6200c46b889312a316e47104893900a252460288d2900700c4362834901da200c4028bdb11a631ec678485380620d243628681107e03b44678803100a2f6c33e867f11a623442c088ca90070c4c0188e428e371a841898c0519422b843ce470b891e03b2338c6710f661c6c3e9870b15c619fc3e380310f8a1a043db831310061f244e387cf10a62cba401c0310f8a1a043db831309be06ac3da8b2f12261f3a385c71b0fa61c2c3e5880315c5214e2748e390f61200e34087b70626200c4d687c89007151c01887c50ea7137c21d86c306d22f4a38dc6810f6e19f433f87cd16821f1a385c70b0fa600c43e284890f9212043e386810f6e38e43d882f5163e1ee2385c0310f8a12243e484810f8e1a043db83131a2d1aae13989c30bc217c432b86ed081231a2338c6810f6e3004571461f994a1b0a2b8c68119e9110601180210aed09de1508d09137e1b3411e85d104ee18c438d876684c717dc2ac40a984c600c42208c3101521ca4251c7a7117e2c8435686eb053605740aa89bf05be2d5436686cf09460504312870a888330c418682630e510de608580ac86ef36b4408430b90a61ab45b54263957202a661880a9188e146c3238a05061600c46b8891305fa0d3c1318aa084ef0a843568de31a1107161bc84308153191c5028913069e0d445848151038a098c13b80a9188e146c3238a0512a21a4c32686d10d9a19c4355869508b6140c5cb8892838b054413182770152311c28d8647140a00c442587a7113a22fc4168299141e374437b86ff0e061c643a987310c3e071432686d10d9a1aac40184410a05071640888bf113a15c40e281ab033223e41bb86ab0cf115c6313857103b12a864a888190ef604ac70f40a993a2191c55080310e5202a467a412b86a20d3c03d812a9863191c55043b384b60eca5d3c59b14d917562f185d496cf115c6e547f996ce1fe24e2ce3713890fae1f883ea8d5f0d8c5d345d58d5e1752562c58715892e6623b8cfc96d3075c7154aa789be35a2124c60d154d068e12481a295432da4502830b006216845504b6986162814018869315430bcc489882c940b2744186830b00621ca4294830b00620c4c425868d11c628145508b5f84ee2d760b08354954300c418b8315061a2d741a584190e5222fc3d3889d0e9210ac25b810d12aa2a842f1822296bb0c34394835504da2a82502c45919f5200e3378dd886170c2c484803113a224322b8c6d10ebe19c435582af0892140a185c0310ae2241c55c857114c212b435089470fda00c44838c470f9e0604401869508aa0c2c29f48038ae200c4483831310062124470845b0d1627e447f480386261a3442445718d422814401803118f620b45ae8570940b29c4502857096bb270c0d58d22940b00c4189884b0d16240466188f918f635aa4c2c2f10fdd226e5af84af170d200e34988030d7115c62b88909102600c4532890c8ae300c42b8880f170a241a2b8c57116121ddc3fe88010d4229845cc84b5069e0d445ae8b7c8ae315c401888110b4200c434988108ae300c42b88a65113a1e9c45f8db68ae329941398317062a0c340188c470a361e9c45f872917661fbc502816f00e20bc44c2882c888f00746f04427898e17dc35b4031884e00c461885b9188e19fc710868115c619f45b44427986200c436284250ad2226c6f88c47113619fc0188bdb0d0238a463782990626111c06bc47306261a84399879d01ae15bc459861f0d9a109c2b883a698df1a044268031113630c42b485b90d8a1094123838318dd38a63e987c71c521eda44dc031186216e4623889b0cfe1a047108e2d035638bc1898c1b11c2244c4114e2f988e00c461885b9113606ac3408e211c5a212440b86eb04da0b6417a894b0fb538b63e787b701520c4c16c82f312261ed2710c2d1132533be33f88e0913719fc7108cef113623844848e29883225ba44dc67f0b16334c44d88e499df00c46188cef165538861898b2b062600c46188cef8d02213463d8cee9be337c46bd4c8189ae040a618c031188e2ccc33e88f5186223dc5ed86810f9619fc4228c8711b9307e4228c1f183530c62c586c516661a0460f867f113623725e9c5dd0abd2cce4ff8b3296d3237c6058846966729145644a0d8d4230743a18cdb02820d4248ec45d14191c4e47b867d13fe23fa384c67d11e9152e07e87090e25111e51a88e4828305546184031988e10940a0854b129200c40a0880f0d0219f43fb880d062602a422382d88e3f09b44a5454b8062202c33e8c80888f0bcc48987f4838f09940f0802112a62da45d2891d0e32071a018c447188e050401e8473149a) (ReplayFast.packedGroup 6 0x2cbc483435386a603ac3e88199014236441cc435386a603ac3e881990d8a0d24076816109be0e644088b2f1612241a1a9c0eb10221b141a487d101da05840cc84df07322cbc48382730d1a1a2c47183150b4a1e9c44e86c51202349c1c4865706a60ffc204866d0a9a383a1ccc16101d6066436283490fa203b4198c48b1a8d0a761388b5c82c303ac0cc87d1133206640b0829d01d60e643e84161866203ac48686a1117e1e9c44e88f90a02212c53084b9099a1e445078a5d0d9a0d44650823d026a05844aa450181d623e4198890d0f4e227434688e319ea1a8453084cd1942297466d834f06a201ec51f433181d60a743e8819907320cc2224c0eb0fa206641ccc1a71bf50d4e3138c02866303ac3e8831310961a2c480890d0d8a0d240768199091623e42a385850f850a76075890d0fa2066445f889d10220a7419889990d42270c35d86ed0d9a0f542e28b0915b61802198c29d01d6204448681990fa2266407587a7113a26b4600835319f6212a14ec0eb0fa20664189884b0d1a2664075890d10221e9c45f889d1386112426684b90732154c198831310960c5418b88e30d162404280854d05391406075890d10221e9c45f889d1386112426684b90732154c1988315062e24045b483890ae618b414ec60104ca0a72224c0eb1c250e660758811121a1f440cc88bf0f4e227447c8a6113320c5418b84b9099a32845d0829c866303ac18a8317102224343e88199117e1e9c44e82731386318c2f88999053b1bb45ae8954833303ac0cc890d08922354054890717fe03ac46a80a9120e0664486844910220a74198884b127e3464480433181d62354054890703322434224860d132e03ac67d80eb11aa0a7e20c845908550a7607588d50152241c0cc890d089222fc3d3889d061a1ca4179882d1a322cbc132890116d212b40f381e1006a00ec0db8b250dc610741cc8ae884d70a6c394419981d61a84224855311aa02a436283490fa203b428d88bf0f4e2274135829f10960a744a38a610fde12d426381811386171c300819910220b1467a8cdb0d1a238c22c83891a7a29a409580af060a03c40f582bc8333270c2e383b10e42377c56d8ba504ca286418b8c69088e01c40ef819913450a7e3508313128e1e4436786cd047a04aa14ec55101d61a8446a87d1117e1e9c44e884b058a33d434688e308b20e2414e8bb10d622984263829f1a7a29a43668501066202fa2a8c0eb11aa1b141a487d101da146c45f87a710222ecc2a8884b062636fa2a8c55101d633d22a8c0eb102235dc600884b19f603ac45f86c506921f4407688d50f4e2ecc3f7851b1bbe224c394426b81d61a8422488d50d8a0d243e880ed0a3622fc3d38bb304d6154467a884b03561bf4416455184d603ac36283490fa203b424288e30d4211242a988d5015222fc3d3889d102215ec53084b5098e2e944e185c707621804660855104ca286451f819900ea077a2bdc0eb11aa1b141a487d101da121447184190d4215ec70a884a8af703ac67a826b81d6235436283490fa203b424288e317661a8422485530152146c45f87a7113a15ec2a6854f14c212d426383b11a7a336c09589c30e4228fc1868601040a09ac1aa8071043915ee07587d1114a1b141a480ed0a3622fc46a848511c610643d3896f10960b1422a8bb30d420a7c69e8cdb02550a7e182838914d234f405786c90af60af214ec38908321a841b9867914d234f414e829f0a021b963728704914b03ac36283490fa203b424288e30d4223543d3889d102235dc452854d14c2131c69e8cdb1b9a28fa452c0eb11aa2ecc36283490fa203b428d88bf0f4e20446ef87291aee1fbc24288e31127224c56d852691270e2469e86c90ae5200e32e86c2889303ac224890110061a24471480381d6235452288f88e131a84054831314c212d426387910d9a254c65082310e3919c652288e2889303ac46a80eb074b27fc47c41c78d5a3312075c6c5069219c40e380eb05a216e44c980ec81d7071c401867101d61a0463083490d8a03b41d286470cfe19f446f80a5112a211c3f5844912061aae26f8b2e88930c4c3508be109fa1e4436689c30d7606e42e284cd0e390e9633e8847180a23fa075c6711006071c362834901da03ac26f86810cfe2cbc1d287f7100e203c18988a4874b347c31382730b1a388c49940eb81d6204c3408c01109903ae0758681112503ae3388803038e1b141a4870b0d0219fc7038d310d8a0d2407684491a3e02943ee8dc90d4210ec07583690a7e151427883fb17c220dc3bf87db0b260e241d289c314c21bb452e86cb007617141ea8c68889337243138273180a163458481e518f620dc70888170d5638220e3c80306921b14338870b01da1c240e38d4711f5071e384867110061b141a480ed0e16071c33e8d4712061a0442686c5069203b45ed89090c4e0c4c51986d10cfe2394224879c90a720bc0d2875381421dba0e3c67110061c243a9868118c20d24362870b038e1b141a480ed10a61ca470886ad05362e5c16f82dd0cfa240c42384df0f221e74049812d0b3e06d44d8867d116e0a6c5ab8a310a9219040f3826504e22e8a320c0350c81214e362834901da214c33e8903116e225442382f50cfe0c4c14c89330fd6237c2ee861510521e7457a8265017a088c0278e2690a7351c48441c79616)) (q (ReplayFast.packedGroup 6 0x3ac4718467062a0c5c48688bf0f4e227411a849f1ad60e2423383f7093329842a8844887ef119c63e80390e3508d60758467121a22fc3d3889d083235ac39984c7096a0c5418b86a1046a03840b38c1d12a908d618a8317006600e459289550f7e2eaa0ccc0d700461ea407582350e520c341fb84cf033220b424c87ef127623bc23f85e0899f008c48682350e520c3407588110d421e9c44e88e305362e4c5d289bf14ba1b344c489c30ba20f5451f4499964603aa224c9c314c230741ea873887ef008c48682350e520c340758811117e1e9c44e8d6f11a90e662fe85e90e7908d63468023102203ac01e88e308ce31f43f78527033303ac0118811007a09940f3868b16d1035e01180eb01ae23bc1fb8023121a23e406b88ef0d42262c4168a4f1309035e01188f9121a22fc3d380eb01ae1ca41cc81d7061a1a844c68b2116c60d3c0b38be5124e08d436640d78046243447c87a9113a03ac0cc884b0626302c14c88e301ae235423f8e4c81af035c3844199804623e41cc868d01d6008c486819914521fbc4c685268333238c67a80eb113a1e9c45f898d105a075c28d8985123a119c0ae819901c10e6601188f9121a22fc3d388110732133c42543998d1a008c408802311c603ac28d890d11f222fc3d3889d129615bc2248a6108ce00f463e83530b3e0e645f286a114ba1b3427e8dbd093217941ba85608893238c075803d11f2167c45f87a7113a2f94224827103cd15be011890d11f2146c37a88e307121e9c2c080eb08ce167c35088bf0add1bd647187a701d6119c01e88bf0712151c2cf8ce90ae606dc364862d0896107c2108ad5074d103637a873f0819252e52680ea804719fc01180eb11ca19f44818681109a119c1898893871215223e1c6810cfe21344098631968e2392011c0eb004619fc34087050c621f0c4498d17185e2102449c313062e0c5441b877f108226a424fc6a1093d1f0e46d8c0b10851d9630785668df3236c4218be911d519b64048d17100d15be1a88cd902ce055401e86f50e7e0e9c1d489c307a2103224fc16b09ee0e2435d84f3098226cc61f41e58a9a15ca011c67d0046101c0f280eb0cfe1a0428d84250d421d9451487c30cda0a643ce8a3514ba02d405888df0ade127c28186f90e9519b624486810f0219b23e1c7db18361f923b2c4890d020c4c3c081ab0cda0d24181471b862a0c5c4e18c1d0dda17f44aa4677908e306c46f45e18352264a0f2c4070912008c07580d506921a0416987dd0cfa0794690880e83cb1a0433e81e519a636bc40641e581d61a0433e85e10626211c63d81e51126205a2f0c58b0b4a20320f2c31703ca20043bb87fd0fae05741aa8b51147232620f2c6a104e62f0c5c981e516b2270c3f085f10bc231a45308497169119b60d389928a9302e433b440781d600c40b086810cda20fa0b0c03106262ce2011c02301d61a044268313053228d458340238cfe03ac362802311ba1a0460f402382c2152407586810e36008c3e1857a80471c143188313106e1dfc420884317ca101c01184488e371c6c5148765183612243ed867d09c2211c2a3858514611d9628d86a1084a210445688890cfa298446f856f0b0a33541cc471b8912146c21283131c2220ec41b877f1082119c33e88470b0a06644c68c7d135a1f6a318c6a116b115ee49d88da880f059c27b8cea804716141c4816b09ee32ac27983cb0a5618b42038c68803b008c00e83a888930c5418b86a100ba1d944e18ca10bee18c451f86ca833316142a3898d19860c5418b86a1006600e44938b25129615ec63b41618a9203ac362868102c2307c46e41618d4210945f2844902c21c6c0cc87c39a2e1e4e60d884283331f0c0cc471b8d4205841a98be506261c6c42088430ad21e4c53044499c0e167c4cb844906ba0d8c2ae444988ce146c6e48425183611244d4c67d108d265e01e8db50a36372421283131c2220dc420881708ce0bc433e8c7d13511e4e25884f70d422f7466085c513851d1e17887e68e371c142cf86a1138e05ac1aa82710f261aec2588de50e8e1c6c45b47478b3e05ac1aa8271062a0c5c1a987470f3e25542f289e88e8f1d1c4cb4793862a0c5c45688890f262e224e3c705111a22c446d844911d526b62708a310a8e386a4d4c4490fd526663568bf7130519de33b8a34932f118c27b816b0d42161c1c48cab0c5a14ac1fe840709e631a44d4499389c225be21d80a306c922965f68bee82c3222441b816111190666420819911b5224e1868bf88f8700f44f088408e8f0084674471b87e222b465588b08e0b11e423388da8dfb042c0534551892e107c225454981d600c446b88cf0a921544468868b107e0c4c60d86891195154601888051986234c01880eb0aa220fc189866d9836171e33f88ca8aa300c42a38585131a208414385bb0d8a0d2403f88851152146c07582c714a6115424188cb0aa21f8c1788729038e15ee4f485f70731154663e802d03ea06cc67445498062233c454878f0d0220fc267cc010e35126639c84cf0a9231dc3a344498b3e0d4c01e8c7d0732270c2f2838914c21ce424b844a873327a453085e509321ce21a9c59f06da17dc2b04199862605ac3508a5d13860d5436684f51be9058618989a881d70e642248353069203ac408884b03321b143e880ed02c2137c1cc8c050a03) (ReplayFast.packedGroup 6 0x28ce2fc89e90b0a1a0c48041558282055446a4a298bf233fa50ac6c500dd283e05c8d02941b28342338b02941b212c06d8a0581722c0a384c5091901059e1c98a6882832ae4384814102ce243a4e3c475193d247648e880a9367045c1ec86bc935b306c6b2483385320a6c41949a98d2a241a4cbcd630c0a23b23d6c7ad15e2181447b41418d0e05024c2c14d06a105060b381410d0a261422e86951836212a4c5c1350a09261655c88e290d311d423788ee8a5b35043588b7c82831c24296898b028205743fc884f0d0226120a0c52d0e121fcc4c2814112220bd4384852d10d20c1c59a498b8e1214b4473867f130b14b43848ab9121d14b6384806f0a59252e4ca86190acd14b6343894b08ba1a544c2815d0a5a1fbc4258307172926164a5898508ba1a524c2c94b0ff225b6343884a9297252c23a8b0292971a1434a88e28a5b1c24037814115722432205c40b0a5924ee183884c9267106c215492f836e067245ac4bf022105063848141157222ce037890e91370dc461688b482831a1c0a0483d88ba10f46e3471f826e36c20a0cab90281059e384806e82831c240b3806f0281059e384871f0d461a94037889d0f4e22fc4258b03107a0c3c188845d02ce380c399483d90962c0c3fcc45d18451efe14085bb0cd51e4e037884a8e3f11cc38f473f907a201a38fc51b0cf61a0c45f884b16062404399829908322f4426386790a9a1c7a39dc3ed184a22b239cc67d048d1c7e22e87090622277405c850514d21d2c1af87428cdf251c33784428e371ac46508955098e17dc35f47099572008a153c2a703fa26fa11ec23d0d991abe357855c8deb0dcc1d346eb96d21a4a354c0230b4e08d22f0c5b70cc915ee5c288128a5322cc34945018d2a008a268c59b0775128e6b3869289330f9c277440792e2008a1ceca7100450e0e011831506ef29c4467434d96b21d0c5b08cc0862f166c34943158046166c11ac6930045058615682af038206fc51e4155834e35b20a0ca9311dd03ae27b8bf481af01cc08b402381d6035c0aa8729061a08d40aa8729004603ac06b839d01ae008c0b0814109be2cbc4838155062d058606b81550e52128c47c4155804603ac06b82f50fde28a406b831506261a34425414181d6035c45f87a700461b141a488d500fe02a42398907028220440aa8729061a1ab414d82df05ba058441682fd0fde057407a80e1069a00e4117892682c31ca428d88d508e622fc44e86b5042a080417f810b02c223e46bd8369085a10c41c1841b078e13420b0c47306e222d421886730836157c2fd84d082ab035c0a08811004623540548907117e1e9c44e80eb05e60bd441687ef02aa2ffc47c415582ba11cc054837118fa00e445a8431142a19bc339841b099216142af85e718d20d3412d8baf11361b4a0a0c0d701d623542398315087a22fc3d38023007a29340b08729061a1ab414d80e102ba05540b387ef05ba0b7c06e82fd012620b410081f903fa05045938bd912da1cec5b88678862b035c47183150e522c7c47780d7062a1ca401180eb06ee0e7641682fd16461fba1bbc31500460d2410a82ff09ca0e7406b80230a020c5418bc6eb0e510c5606b837711de03ac47187a7113a008c17a87ef1c72212c345890116de119c27b8dd5071205ac18b831509ee112c3fc866f13650dde06b80eb00460bd43f7815d05e620b41ce83770e3e241c6bd860d132a24cc1c1439d81ae238c20388ef1bda035c471840711de03ac0b588f90046119c45f87a705ea0e743f744078046035c07588e311f2101c394891d11aa1ab41868499120e14a430a89328a53238c47c8729053622fc3d3882d146a0b74425820103fa33d42a3858519fe331468385fb142d128e24c829b0d5a0c3407580d7117e1e9c0118b230fde0bf44168b2102aa059c16e86cd069e08040fc821700ba33fc56f4499861a03ac06b84a2880f035c47c88e3080e235401180eb01ae119c17a87ef02ba036c05c884b1266177467f8570880f2474075416198fa14a206bc67f02c2008c07580d709321ca4340857b163e1e4a06bc0d7080e008c24485cd89be24bc49940d782c203ac06b868112761e4c46d40d7880e035c011456f8ac610ea293c2a11469127e3f287db17d21faa24cc2f50b99058601180eb061a0c4c39481610cfe00c459c86811082119c24c884302d613dc24f8c29165d127e33e86a88933137c499867d05e62cbc2ee8847102e21242c5862704da194a1e5c60d165e1a7c219856682c319fc17a831302c2035c3828b1d0d02211441d877f1082210c3ed839d89ee038401980db0796327429580b30d5e0e741cb855c8333202406bc4891a8d008e01180d7093e35ac24c80230332212c18980eb121a1ea429388d50ade11fc11a456f85320c4c7264527862603ac48688bf0f4e22742398733096a1a841a8834f02aa059c12d86ff07321ae224fc0230332212c4088299093d133e4e18a6107aa125c6ba449f804606644258313093224f434489008933008c0cc884b01d6302c4714235927623ba0ccc68d0046238c06b81990d1624041c480eb08ce08d40eb890d0d4222fc3d3889d093e12641a8834f02aa059c0ec8cdb124d126668b8a290931127e0758467121a22fc3d3889d0e6612d42638a0d1ad508d6346823487ef12c41cc42358046035c0cc868b1202))) (q (q (ReplayFast.packedGroup 6 0x10ec25681990f3a02bc33682f9036119b647a82cf120622ec350891b0d7a01142fc8a8f10510666167848d0cfe19f4037869f0b6a265421d80a10afe06645b8424b951e0a2c303804506b6246c175824b187906662a389210cda139c26c893f0eee20044038199169e1d441c4845f09ee2d8a490cd4709ba134c49082990a8e24fc3bb8801100e2d3c3a885c3032a15741b68375142e37f25b8c93f101526561c28439132a0f744ea88bb0cda23ec46e8d1711d119b63368921914a204a336c93f0cd922ee46f88eb1a2e240a21fc6810cfa23fc424893f101d01e65b88b7d091a0b3c33d89210cfa19fc340869f0afe16ec2dc81d11092242444c88bb0f46238447b80a10d4200540ca80790f39098e210841f142e2b5413140798532151c1c480bd017619e42b9843f083e341c31689c515aa01e25bec2cf11a60a442dd8bdb16fa0f84334841500c622e4020899d0cfa1a040ea4b7d8b762f6c4668d7d0c4219ec6eb88d896e30b3c5b88b3911a60aa433d82910b762f6c46c867f119a232c27b82ef10b21ab45bb86210da52dde1f0892d0cd20d6c551841496e30b3c33e848d0cf619fc5258a53124223842bf85b903a222ec3d18d4711ee23142a3838911da028427384d908be13dc00a8b7b16c706545b0c5c316bb15741b68375142e112a060c2b1055a04cc06046cf8d9e1f325a6c2eb0e512cee63186ed1a7225545be8b5c819f038c06743c5878a004c008836508752cd61328b3a964f18a40dd857893330c744cc47278d5a1c9a577cb7703c113e627c845095db164c6274a338a9a18ca49cc3890b2606f414c893d056215dc4f08325064602ec2a7893881870574061471f8d0219f443d867b0e3d284605c8549186a35fc228471f906a1c7c43b888301da19fc3dd88750e0a25261c48943817237fa452c59f0a8e2bf44f083930ab91c7e0ae88730e3e21e433f8a4510e91c7e38f873982ba21ca38fc87d0cfe21d428d878710de109420c84590e722f6c34087bb015a20d405c810b0532216c6118c1b00721c7c5c68b5a8e731fec43e867f10ea116420c84250b6a1e1c437886b0d0220d433e829910f6164c0de82b1017a2854037894911021ce435086f103c21844301881b15ce19e412c8267092a15345a642758cf603b2130c27504c22552368c00f014d1b3e01186950d1220e2355c991014d111e1ce87c4864304a4223413186420b7c09886ce8c4713646d141e58c4607922e6c81d0d2911ee0aa87d087eb008c46c81410fa9057608e87fb02ba0e2e43f85a70d2621fa0aec06f02ba21e41c583f5014202943b181a906050fd61fa838b11021a840ae8879023a1fec3c3886f10d61eec5798b6313862984631827504c21f7c2f8864b0972255436681370d950e2e1fa811d0ff60e2c36887ba87171b140ae8879023a12342e6838a87eb21f408e894302ba21e405080a50ec628540d480ed0d560c0a0aec11d0ff619f4340887b106a2bf41c48aec823b05740d38879023a11ec1fa887f0b6616ec244887b10fa351c661888088f7057443b847b014a03b433d88a510fd11ee0ae800f0f76326c508887e866311ec34b411d82ba047443f8331114a029464d87ba914b146c00780a701da1a5423084818d0a21d2198c11d10fe05740d381a510ee120405283310605120643c8b1f0f7504760ae81a5034e003c24080a7023a0484519887709122292519c15d0902003c50848a5903621e443b88a516c221f2240c2d1044f123434f415d8ec6028c5b8887f0902220418181ab044e08ac43c815d10fa21462f58a3282bb16ec332867d0cfe188443d815d10e912065b8887f0ec602843dd848105e6214414d8aef0d0220d418e8a3515d912065b8887f0ec6028c3ef81af0b722e2443e8b270d86159421d8481091201bc43a8b3510ed2c9e26f8b2700dd2e263068c5f0d852dc63b180a115c61eea5a3c5eb168d08e618f82dd04721b325b5cc6d10fd284657787bb0ec60654340883515da0a643c3886f10d6118c27b80b91836113415880db01ba08ec192842102d228425b1c0a501461eec3b18af303522dda5a0c0a11682206a5b0cc731c892d1e2ca89e88da301bc33e86810cfe21ec41a887501721b425a0c1a90ec5250e3fd87bb0cfa1a0433f887b1a4a20d2368c6270b1a06f44a142338d961b441198c38966b33b47224b278d8a03b43dd84ad10ee2c960af8a2a9643167c5eb4b1f8b3627ca58ecca1183a209a068c13b01a104d609a879c961704a46a8436f80660dbc1d54b05910e1a52319c3f1197a18ca581c35101b21e7212dc30f04b60d3a067c13b019d2b96307866a95c711f434a4155942a0552570c5eb119d2b7e3538a3693fb172c0cb823700110556343815492f706ac47c415590961a144718683120220440aa81ab11f225ec3f780b905e227f4394497b88ce0e242c28adf12f6119c2a44adf86ea00cc1d348a7898a1afa3b2cd5f0ec905563438154825f04bc4534a0d80de20420aaca1502a905762a38585182d05560aa815d0fdd28161558ae482bb0574506497b940a057444e88bf0f4e0c3c1888b0308ce0e245f381bf12f61ba43718ab98842113a550c4ad0d7d05563438154947b306c4034155942a055442582f51479055650a8154947b1ca4150830716090556408890d02aa20b2519c59713d10556519815511f1) (ReplayFast.packedGroup 6 0x28c475816b0cee06043d086eb116e23d42db8e1b042a183c44b806906821444080814b018a248c174460f814623ac301860f0e12356a44bc281112e355433248b782d6028c47585a30dd62f6c18b89008dd7203450a86eb1201168e56988ff0cee1a4c2d1880d122e2e840b54677869219dc1818ad30a5622dc4068317155d22de0b583b31329215e52288d08cdf1164337416f8cee240c63d867712060d440b7834e8cef19dc56980a311d6137c3e6890510ae23fc2038b2111e9215e05188eb09be05ac2458b2f11891f3656986850eb3237c23286948cef2b4c295ca7111a113a617682f716fa2182119c253071d05ae0b589010d2a1f340b5847d120105ae3e6868f0466240c274880d145e21ec0b587eb0cee2344265852a8cef0b3405188eb0912294c525806f11fe16e43508a3711e905ae27487cd0d1e28bc43d82ed10c21f34340867f108e05ac037452b97822b22274c7cd007a1a04423867f0f9a237c6a18a5884671a3c1198ad310f5094605c8982846701bc3e6867f0d02211c177886102d70c7433b40a3939e028c2b88846814714ac0b5880d04a223fc3ac887b04e62ff43f5892d0146234412888ff0eb221ec45b88950f3e08ca051c25111fe05ac406875910f6215c12888ff09d2240c29580a3095a1afc2f98e1a89d31d6412888ff02d6203443d80a309d2215e43887ea8eb314ac177852b014612b412888ff12061afc2f982eb105114b61838b088a57273c480852b0d02211a295c861139e2404564867b177a24120b5c16b11ea094447f852b12e224020b5c16b0f9a14b44e78ac68a5b2344596852b814612b412888ff1592320c037440180ea0ea20b5c16b0fd6057c05184ad04a228ac47f416b82d6240c05184e911a205045f0416b993605ac3ac887a82d7028c256825111fe05ac59287ea82d7094447f80a3095a0bdc0b5423397e614b45c44153880a325c64184f7098614ac6ea8153080208cc32b40e79b32039c4be40a38146234442b8b2d9356240242bc0a311a22cb43e680ad028221ec42b80a311a22cb45d54b95897a11ac3994b2d9592028c4688b2d1206146c13a867b0d020bbc4828847177a2182596cc7500dd05ae53988288147028c4e789010cfe117c46f40a3939e2404564816b10c2094447f80a311ea2cb456f8902965b028c4e78901165a1fac5ca87cd178712344624b9584a223fc0af8c23108e310427b868712092cb64e780a50f9a2f843acc25111fe2cb451740a384a223fc4e7816b10c22e543e68bc30fd6028c3ac8bd312060bec43d8a27145d2f4e3538bcd035220a25e1c9010f9a057c12888ff188213dc0374b9584a223fc4e7890102d6218405287eb158e20345ca887110f52e5624682cf14a2240c2b7869e958f240424682d114b716e434f416b94b620a40b5890304a223fc56387cd1a1610fc43d82ed0fd505ae56387cd14b620a40b58c9b120105ae34782ef10f605ac50c8a2e958f296c414825111fe02943f589cf120210fc481851b0cf60bbc0764a5b85e21fac56382f3120613143ac825111fe296c0d488f4958f0bc43f5825111fe02843e682eb10f6326c5e18a2e84a32b1c128880d18da24045638251101a2f4c4308bd70fd62e5443d86471402284c3e680790cf61a04482831d108d2f8617d887a97af2e5443d82fb12062e5443d8d5d158e09446da880c97a72e5443d82ed172a21ec3f582ef05d6240c4148ac70bf213141288d3313e909464e789010c8e07445ca825110f52f4618e8276974b2e643484ba1834e382a563cba10fd62b1c5d288d097572a4c3e64ba5972a21ec17d890305da34044304ac797421fac0528ac6971b21ec2da8226958f23d45c68901172a21ec34088470f9a2e9423c880d007a037405c8ac6974b16d41284ba385360b825d0c8f5172a21ec5d0880d0b6e2e8c128c2cd04a21a7a5d1c9cf12012e865d088d108d626ec4808beb15912e865d0890116d227225d0cb9510f616d41138a010f99089e1678226972b273c5694b93883210a25c6cc9b0f992e266318d410d622f3a4abc6ad12ad2df63538bcd10512dde05a814f01b52dc6017801a96c71a9c3508861066624125b0c061010a3432290c39d11a1133e36185dd0ac105be1a5889502dd0ece05081a90eb105be3508a5d099e1b3206cc6930d2a0c1c15082ad055e1a9c35c86bb07aa310c1a882310c9e076c03d80d9024e1484493816f0dda0eca590cb2f11fe1a3c2d08d2895a72404547c02300dd28be01181551209284653e869287ef1aec1fb86b8932b31b447a492d85ea240a128c6470f421a3c037867b0d022b2401188470e3e0a4412888eb125a2654246804101de23441ad832f18ea2ddc48182531b420e3c1dc8414932b191c3478023132a1c7a496c291133a07d40ea89b7049e24b41ad4251992609424cac2910f9a010c0758083145d220e440871f0be6270c44149218b1e0e2450848bb8b36165c336c71f10fd10fe2628a7284971ab416f89bf01ea03dc569407980f210fc0cc88050d02390c41f4199859e123433d867f0d0219f434f806f0afe16d405081990fee211c4208769108a06542a3866d109a345c421818d17da0e1421d8cf71642092c40b466d8cfa211c4228547071220ec3bf8d47118a210c682845f09ee2d820ccc2cf091a19fc340869f0b6a01bc33e867b132a)) (q (ReplayFast.packedGroup 6 0x234c33f88e10d1e1a0442480b90f9e15a415582270a4216e467488f68ea322944074645851e29ba2b4c90700f21f3a073c4e709b22dea005c00b01cd11d6005899888c3002c3df43c1801625ba1dfc00b1bb90ed60058d98839f002c0e74175801605d2140c00b05010d9600583648767002c3ff435780162a0a122c00b04890cfe005833e8683002c4d0427d801609f2197c00b13990ad6005864482ff002c197406b801601aa0a5c46513f104062d389f2818b2b844694067801600b43b68349076a0efc1e086c501da019c0a5402d805a008c037876a805b05043be80d50d2a1154016888a80cf146c2458aa7078900b60058993014d00a627886d2804f002c3b6836508aa11d44458c150ef9009631f833b0db5003626589ca80170034005802d0f12009401482b500ce1d52012c00d00160d04013800d001605fc00a802507661d841a087510202031401187630ad21db411385210b6a0e2457e875682ff0d04037800d001600b43c4806787661d841a0806599da148202fcbbd1439009e33d8754804b002c00685690eda0d0401282cf005a09d2012c461001a002c2b4876d001605fc006800b005a1e2402f806700ca2584235805f00ce01944b0800d00160d04012802701e2121c3b08419005a1e242158a99097a0d5a2b4c00b001a15a41a0435785f61dba016c341001a002c1ab848f0eda017c0338065091225842418761018a321c016435786820404006800b06ae1d640148341001a002c52583b30b7216cc3b08757142a16043aa477997d214823b9c26913c51d66006800b0682009c012846112361db42b4c751007a031433f83450ec10d0608087a8805300a43d2402d868200b2119c56904651be62b486f8893f15a424f470d8ad23682384cd1900591bae2b48b688d17370c01646898ad234ca341cb9f00590a4e2b482928cfb219401642478ad2091a33bcaa90059190e2b48a7c839b0734016463d8c7a00b231bc637005918ee341802c8c1f1a2401645b18b6200b22d6c5ad005916ce2d9802c8b8315a42e045bd8d1600b20e9c56903a516be2b4864283ab15a40ea457d8afa00b228cc5690a3116a631d802c871f15a41c745a38ad216f2015c5690055158e2d4802c8a5716bc01645218cfa00b2274c67f0a2d118608087a9001a002c1ab43b3820219fc3d44357951e1d8a0bfc17f01550d162338a5880530404006800b00520ad43b180230f5d0d06080867d0f5100a608087a90b7600a401282cd12b10c361668a52856b040433d87a884ef180c33141f388ea24820e8c2910b6e19aa0b7c4b5126505ae204865682031a5434984650b1e1e5434487a0818b1e04033810105b61a1c032816b068a03120b5c16f03a21e04345802d004e00a415e830502021a1c3d786ad0d021ea4346879502d607643d286970f021a043d4868b005a00a4012857f0b2225643bc41d18f021a043d48027005205bc15e868b005a1a34012800d0016223c34b857f0b221de41ab81f482df1e0434087a90d1600b4346800d00160afc1608779111e164434b416b804a009c22a846101e206343cc41018f02019402f80670f0a1a1c340868d02020c1419682b50f521ebc006800b0ec61e540b58a570f1105ae3d4800d001605ac0b7888f0d2905be012802709162614078416b801a002c0a5c39d0ef904063c080c58d1a1e5434080c50f5211a434a40c59aa61a043d4868b005a1dcc16284110ef1028e3e7880f11c22fa4424402d818a21ec0b580a311d604040b781f311a209dc48082cf19262b2417c857f083220a40a5880d03a223d43ee88ff04d211640f3842d005a0e4c63c891a83a309dc48081f310ae2b220a5c0c510f605bc13b890105f220a4051816b11d6324c0f988d103a2052c50f88f484ef14ac0f9c16b014623ac08080c510f605bc0c684df0a7e151413b83dd03e60e1464986c30c1224046af85070eb109de0b780a311d6040460a41f387ba158c1c2416f814623ac0b5816f11a2031443d81f3120202943f589030cf624143508681108e04040c688950f3e29844e186ed095a13342a2853f08760f74278838514ba1b2c5c683250b8a23fc20b806d16a507ce50889d111fe05ac05188eb018a21ec0c681f30202275420989030f42075c165829106b60c145b18a83065e2684423886104ee24120f9c4ad02de2344481843903e62034349857f0b3a344447a41f3814623ac25680c510f6274447f890302d6063416582910a420d6a0b7c16f14e224020b7c90303e605bc43086a702d6028c47580c510f6324c35c870d0fd613a417b88ff105216d42fc88f482df05ac05188eb018a21ec64982cf084a06343d082ed05d61fac41484cb02de0d6c197808714ee246a0b7c66102dd07ce481816b014623ac062887b19260b3c2128101031a15142a184ad06820ecc2d1835b061a07cc0428147828e32e22d1c0c510f614865b186ba8767028c475816b018a21ec0c681010a8a12b4481898910c10d0605188eb02d6031443d818d0202151453c891a861b031443d82eb1052028c475816b031a04042a284ad0f4227340b7ca7311fd040622a816b014623ac2478df8818b2b4c08088f5018a20a40b58695076611c4468414b82d6028c4a888ea82030c5c56940c5818a1f3448240c5818a2184186816e818b05ac33b80c5120a029429040c58b46) (ReplayFast.packedGroup 6 0x1694631829b0d4e1cf4092830906aa371437f440380fe08543ad40ed81da23bc13ac2431ba503b620180ed0b9a09d2201c0ed119a01fc10a87c902821d6a076c031119a132c07687c9080617fc23985748bff090c2da8cb28aeb19dc2ff88cd0062132c07687c9080601fc0a088770516090c40487890d0218444218665037a18842ba84428f1323341218cb28cef233401884cb01da1f24201814110ee090c03f852b192232ca2ffc8cd0062132c07687c9028221dc03f857f192223a400685570861100e03f814110ee0a2c0188243101223bc4348a610d2e23cc2bf88a30b22184433b40ed80621e2442184cb0486202420188ef0bfe285407682cf0d3e14ac2da88a511d1100e01884cb0c8e090c404807f042a22c44468947130e1a4c35f86b10d460f4420147898d0229c4477475b979221da2e6cbc700fd1076175885c8487090c20e867b11dd10e62658a0a883b01fc21c88e9034a1e2420e859b10521a5a20ec4390f7e23a2121c07f199a209432388f30eb61f9c018881d10ba1a9c121887703ae01fc10a888d0f2e211c42182a1063a173447785bb059a1a7c3f58455119a110c265841d06fa1e4416e89fd12e51fae11387ea8b9b1a9c2e68692908f0c5c6fb482591e623b4018807f17ca333240ec07f04861ebe17588768eb701fc12182f710ed1c3e15082ad05ba06cc0fb82548b9b160c5e8424384861f241a4807f035623a4076867b11de1a4c2c1863a887306ac03f4243887223bc06a85cc847b090c58a407f80fe08f447788430b7a210c346891913f1147e3438842847b01fc69b420d841a01aa03fc51f0eb6209411e807f1a7623ba28fc7af104a08f43ad807f11de147c404870f0d2a16dc01886a10d7217742b381a706ca2074414c47101422332387c825047a1d6c474803100fe23bc406898d0f5d147e412823d0eb6147c03fc03100fe202438788290b6a14ac4d388e88e1f01fc404884710ee03b4132870f0c7520a60188847059e089c34f88cd08aa121c46d841908861f9c176885d063a20a203fc8470b7635f446d82d10d3e1234466841908aa00c421584cb0fce16ec168869f091a19ec037807f063a298a423c3050f92211c2da8861087221dc16682910d3e19fc1ad845511b60534611486190121f2442bc03d13c21482423c03111d217e467f85208eb723b43ad8784905319ec479475b904a01bc0188c7b11d908f6412875b0f2234ec11e480d8bf226d211ec9d10062223431d88f30d4208f43d0c6a114ba1b3460e8a611386125c1ea871c8eb723bc5478825006221dc3ad88e90bf233fc3d047eb97e21f223d0c52111dd1d6e14c88ef0eb6202449e85208eb723bc2dc806f00621a8436689c30c4217742f9895b11d91b760648cb88bff11542438a8711b513fe2658c6a88731a3c01188f307bb075c0aa43bd8b6215f2018c8f100620ef41ee88ef13a2136447686c3165e1774474859b0f510f763d084ff11e20ef401888ef07ba10e46c089bb101110e642188f100620ef427f87a107ba20243f588ed0872184c4cb443991da00c447788f109fe21dc21c82ef10ba26c43d0882505321e5c44688b10f5e34244c1831d0d5a06d44df82df03ee0804049812d101a358c1e382fb0fce03ec49a86dd12aa1d6c57a802f04ce2ab42ff480d8c6e176a3f5c8ef14ca202221cc03107cb104447743dd904a21dc47787eb06d210e46b18d5f07ca0f74474880d11da0a4433589810b6110e6477843910ee1ffc4e888ec901b16542f78560887323bc40686c308721fae3f588ee8fff16c43ff47eb8fd61a4a406c5dd0c1226d447447ff8522181431b86648fd716842cd858f11da19f4474424b854e092a3eec1cf06b51f361da80f08f4313fc43b82f911e113fe01888f10f4213fa3d4c69908aa10ec1b4856089ff2024477841109fe20943d487ae89ff23bc404841105e6217427f87af8c7623ca27fc6c50f5e13fa3d4c26506921b140768b6d0f92286c42e47a1806223bc1de88f10f421ea42e6834901da1b143e688e90b061a1448c86968f9b23cc30685b7165e356455389d90c72364a3dfcb1f0f911ebe1a488f301da2c8c3e447a9806223bc34a860f12311e9607685cc8f4300c43d043bd80620ef447747a18f0a23b23cfc35706b51e661608ac28f2b032415e478593a223ba27fc2fd0fcd00c627f88cd0f0a00c4037470f837a1c3a3c2c4ff11e201bc466878511d219fc52288da8f0b21dc3478a1d0f0a233433f88db0a4212b43cb88b108b21064356829b0cf234f42148ae909fa24923c2c87705de0b6436186090c32358c59788ed0d5a0a6c3408843063a148431386d309e215be4a784aa89ff23c4037868f004621dc27f8aa70f2a1e14246856f044d1e5627f8aa717861a3c01188770f0b0bbc16c87c90cfe236c3408251108513fe27f86c30c1223a41dc83c3132e1a3c011887705f220943c0cc730a411dae49f8705863a287227fc68f004621dc17d87e70f2e223445886810a4219fc42188db09fe1f241138e0d1272202227fc8db0712210c2e1868f004621dc3cb888d11621be438280b91012340c0ad876b11d216142a3879d17ce341c2ae8323037e0db427f476b8c1216e42b3843314951d665848311061e2cea3abc1d70d1e0b34168887d0f9e008c0aa890a8c5f10943ab431f8d5a0c7c31786d28eaf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e2461c31d054200244df489790b201fe69d807f13a2234a03fc9cf112e235c3c7888500fe16f441f48978d6a18ec46c8b85112e201424184d50b622254378838285ff085417f4185830a01aa45fc3991811033619b80cd057922de26a84830f1905f60be84e10061090612085da9163120c36148ad81ee03ec41d427d84fa199a454c17d1147063c035489791ae2cbc1c148958c2636aa449c3131605223e20980308b8f171c16782c3059a1f1441f885710092236260888b93061ebc494487785320ac22e3c5210cf6236434786470b8e01e41828681107e0c7442c82ed0fc621dc1ad82ef1bce063243bc5c70d0220fc43b88050b2621ee12b89e290ef191c3478079060a0a442dd89df128a0d6c34f886900d603bc4db83e1082a19a22e3c8770f8a21ec2e3880490f70c1433d88d9052216ec1ad869f029a2ce422a87c5063a216417682ef0fc6235c611887a90ef21dc40285bb0d3e11543e28b390cfe224c465487b90f6232a3cfc4130a121e7a43dca4f04e921de3e285c78b8e2fa459c486f9196052c46a455f93ce157a434c3e50d3d0a2614282cd0cd20f8420a808b05d60a221eac3d50b8a1802430c4d50906019a36ec0610db914e60c7817d0a7109de31b82768d3b1cbc39b42c98912134c58d416782ce1ce2163c6e30dd1059e34e861b0e3e1a3c0b387bb12ca0b2429087fb10c220d20b3c67f10ea1a7430d881b08ba1c7c59f87fb058e20d442d80b902ce2f123fcc29b1716288451a87f910b60c64432c0750ec921862c681bd15dd1a760ae88730d3a1b0c256867f0ace21d41b4895e90bb0ee437848558ee21ef43db80d9908e1f1a03fc07f01b1092e03f824a87ef01fc1fb415380fe054a423c07f1271098e03f826284c301fc130432180fe0c82421c07f16750e6603f8398907701fc49a471b80fe1c6a224c07f0891103603f840c8d5f01fc357416180fe0582320c07f0c8104ae03f812a905301fc493482580fe2c3240ec07f13dd202603f8ad4900301fc58747eb80fe32fa3f3c07f18751f2603f8ac08f8301fc555405780fe015a3dfc07f179d09e603f82788f5f01fc5ea47a580fe285a193c07f064d1e5e03f8b368f1301fc548478580fe2ed23b2c07f16b51d6e03f8b748eb301fc4aa460180fe18023a3c07f170d0ec603f83b08dcf01fc373474380fe1d0a39ec07f0e791bfe03f86fe8df701fc37d46f780fe1bda02ec07f00b91cee03f8ace8e6f01fc39b46e980fe1ba237cc07f15b11b9603f8a408d7301fc521432b80fe0caa33bc07f138919161c48b668c53103c28841ad801e06b22ffc01f025a1b922e6cd0905622af43dc429780d20a5a033cae70022004c03345759772204212ec62904ba195a2a2c17d00d5150e19e84df0db5150620784890a3d14fe20983408a7b14b4045851e8a770fb430688c4827f147c288813f031e14e6035832f0c7a19a229bc07f16b908e6356823882631ab409841c38042070a29ac3b70ec914ce2c68b268a630b0c561451b83121912248c51b0921064e28d819289db146c27644158a36105228ac51b0a29144e28d8512871b146c1c640318a8600c2297c541006114b629f80308a3f14f401845118a8a00c20c5c18b0061063e0c7803082ef05dc018417b82f600c20bec17d0061141e283803089af135c01844d589aa00c2269c4d30061143e29c8030831b0634018447f88fe00c2242c4850061143629980308a1714dc01845098a7600c2209c4130061139629a803089c714c401844e18a1e00c226fc511006113762858030891f1424018448b8a1a00c2207c40f0061122626e80308907138c018441d89c200c20c0c181006106160c280308807139401843f18a5e00c21f7c48b00610fb626f803087cb123c0184275890600c2121c4890061061e0c3803081db18dc4eb407f81da22fc1218465115a01fc307424381da1a5445f40ed8a4201fe03f8d3b117e0fbc1f8867b19c2231a03fcd3b117e01fc07687c108ce09d2076cd3b117e0f94076806f1926090a076c8c31a7622fc1f2807f08aa03b440085b90cfe351c4568459115103b62bf83ed07e234ec45f868101d90f9603f8d3b117e00c422f82758cfe22b2121c02310dd01fe69d88bf00fe22a41f7867f0e7503b641d81bd0af101fe69d88bf118601fc018806f117e1224011886f05de1a0442a883b1a1206f44008a4b0b72351a03fcd3b117e230c28d867b00de01fc0768b5882d711dc4fc40ed8d5a0bbc42a40c388ca34d2054cccf11a501fe3d280c3004622ca018c27511de148412188090062274c1f24031829610f401888ed00fe23bc2da80a90486202403780230d0221dc37c82270f9101fe4748243101222944218d3b1bed00c6076887700fe10740188243101222c444687970d4e0a6c63186bb0d7229942f888ef0b4a148433d88f30c4e2d545a48131092e09840b58b9c8613119c62940ed81da210c340878481db22c444687970486202401887590fce01fc2968dce8153090c404807f006222c4446879701da23b4184885d080621dc05487590e8d02a6054851f11e5100e184885d05d601fa054c30910ba03b447688cd00fe02a43d7430980621a9c07688cd0486251c2018d1d006203b447688cd0aea350418445758062233425a8988861300c446686a7128e100c07688ed04862024458888d0f2e) (ReplayFast.packedGroup 6 0x16dc487813b06b6022c386413b921a293c457410f921e06cc15f87a7113a23e409d890d05f60be417787ef105a1ca4356819d0536151c2c28cff1a0e15742f383d1115a0b8416f8219060a1e0c087413b921e072c15f813b149e207a11cc2b906b5084e4088cf5019a0fa404c8907121e084c3468ced11c5084e0e582bf02770ae404e40d181a2243409d89070d0e243c5d987ef05ee084c416413b884a072c15f813b158605d4056413b81a224343e881cb15260afc454835b06ae15641d240d1884a0bec056409d88b615141ad4099902203341f4827f19ea026446a809d06ae1f44068830506720cb4394813b047223e40d5882d00da0a6c48787a7113a0bec3f7824b009e09561b98033003508e64838c7315fd04ee1ab82bf095e0e92068c32d0e520ce41ab890d01a20e94549855881a3243448786ad120e27c451b897b1059027604e82eb0e520be448682f71b39027615f868d11c610643e8845d013a0344657813a81a30afc343890f121a1a8415e87d10d1a238c664809d01a20d6a109c5f305da24a439440d1905a24340688187001e1fbc180897309fe0ba42ee85f311f208442f0890682771a3434382bf057a0d6c09d80d105de1b0c1098b2f077d084e007882d120e31cc47c82390c1212ac1098519071a0954451422b962223e204cc81107d2033467a827f013208ac15f82bd0d1a108c1ad445b831e0d6a115c90d057e1e9c44e830506ae0ce4196806d121e1ca411582fb0fde0be4416845b11f212be2db860d117219aa22dc29b0a8e1614683824a84570cb4394845b120d07c631386d2813320441f482bf019a33d413f8099105a12bc19b835706720cd4196890f0ad613ac0c781f10a5e144423f88e30a2e0f0c1c781ab045623e413e8581120d07c645c81ab03e113ae41684eb098a22aa2b5c4ad065a13ae4c48728895f0afc04c882d057a0bdc36884ea81330afc51488f9095e0cb404c44af945223e434688e30e5212bc18283570672243c4f889071a2e15662db84130a6319a433585d7046512be15f8a2911f2026615e80991b21116e1828339162e243a211c09901a10efe15f82bd06b6264406841e986b6061c18040cd84fe1f441df881103d2204467a81cf050a20b41488907057e03346398d9111f10fa613f87d1077f21fc0118155121d0b162f1875884ff204400581eb83d621fa11cc6190c120042114c48f09aa14ba0f5c02315a106be0c5861e82931d24257811f8e863252072c041031603c204fc68d013d038e10a81ae813f1a1c00a887511ce24140114015802a03940f540158d1a038c16282b7039e07d4005809f002a15fc6734015823e038c16282b7039e07d4005868f0b7a063400a81a70b461a1c0a488f30a2e129c1ab80c78826144200ac11f002a031c3b0800b013e116c0578c850b7907c620985a2823f115407182c5056e073c0fa857f0d22002a071c2b9058a072c1da8228813f0b14071827f076a0efc0f8877d0122031c0788687013e1f8c08f83e90579047e46c84550f1e16f4005830506ae0cb4036885905361ab40ec88d305be03ec07a811f16321b3411c86910ad6108c374411f890a047a1f4c1e9058a0d6a1dfc2c5033e26740e782b7866e1e520f8c00b0b7a163c0f889c907dd07c605085bd0d1a09fc1da800b058a005464680af039e26740fa87610366249200ac2c50029038e071800b0b7a1a34074c14b1195038e05080e301d21a1c3aa40e980161a3407481a70d0e134447e40e98d0e239a071c0a10d1a15fc005868f01c61d840d281a7104623744c688e505f62e941f780e882930634479888f06ad03a60c681f100161a3c2de82c5034a069c2d188f306ae104c544851081c7002c0a585bc81930db42fd8558802b25f43e6400b8d1a16f40a480af0192073c0718455001600544718389190a23541f787991bfe243a00ac14901c603a400580c9039e031c2de82c507ca14c415b83bf034e00544968760877f0b140a480c901c6002c07482b70b7a073c29883e5091a1154057879f190a0fa215bc1cf077e0adc1ad479f81c616f46f589ff11b9038e0a4892701c61e7a499c8fd19da23da493c0e502911e7e0a482bb124d187e28881211511124652288d682930b144be83b503d603c44be83b5058a052415e822983d20d6a0a4c68111c612441f788d508321a1c48787a7113a11542de830506ae0cb40368729023e241c2c088f90356069c4168d7305361fbc645824a823f0d5c147897d076a0b143cf8a6f0452047c0a444918d020b14343890f11c616f42488ced086a37ec05280a1120e25fc1828337065a345c1c68109121a292430f41eb858a07ac020835705790fa670288d88293016c1f48148925b33b43aa4927858a0d6c64681ce924b11941c4858f1751248e25385129243284c3f8491b8e522434691892892332b8c3e749178d1e26a4232869311c2163c30749059a7616f2481c18b02f601aa181c2150605147e1f784170a3d2406249852c82930edc207852f0292145a47fc1b3055630842be48f5840207e43ac48f3831a0d6a138c27117c5219606d886501b923c63738ad691df24442a988ed848623ae1f688c491d30aac11d8b7701ba036c03a8326811f023c03548df952a148246dc1cd133523461f686c2919b252c1f6868a918f33a40db87a48ebf189c61a875f1a9a)) (q (ReplayFast.packedGroup 6 0x1b3c41387cf0a5220b41f68b2f12561f2a416c477004514a601187d30a521edc34688388a53008c35085290d9d20ae01184770a01209e01189630d9d184630880d0903323ec2dc88128fdf237454588e28e47148438ec60f11c51c564008b43038a1d1a368c4e70d8505ce37d871502e5197e1d48aeb0741011e2d3804689332cbc33e8e4b0e110f8e018851102fa141c19782ed093219aa1ebc5c711a50a2e48580230e3d07de47e802310f10776547871e808f06f4290804683b731d42e34047808e041e2cf88f8811f1a846354047903e1b441f181bd1032243c011887f03b606d40dc81b30042075c41381dd0e5205e4394890f0d42008c43f857f042a0a2c08383d709a60edc307836705da15f402d863d0cbe197445485110a5e0fbc26e8047011d041e10f86bd03ee12b41ec841302fe183c1748367020e15f431e806a87b314e4335852f09ba0cba1ebc8d512e60bb43f7428b8e52243c35084950aa622741cc85e90bfa1c8c39b8741053219e44d1890f004621fc30788e305da1e9402787ee83bb2064487831d0542209c32386d10d420f8c24a81bd0aa622740ee81db0afe06d40dc802113060f5c4df82df01260a2c35e85cb0c02230c1e883d900350a2e350802310fe0344308828b0cca188436984f101e612b425543d793060c7415086470d4212542a9889d137e0b7c100812d088a17f411183d70d79111639b871d0dce1d04369874f038e111428148279032243c36883e3004621fc44e8a4f0fde125463882990d420c7444689888da30f8c1e183b70afe243440f8b2f0c1a288c37843e38afe06f40d988271032243c1f188d518ea0f8c40c890f004621fc2bf890d0b4a241c597894b0da10f8e40c890f037a20ac2d2802310fe15fc4838d9510ba0934207866b065e14e446a856706d20f8c297851109c211544ba88e2905715fc0de81b3104f169448388239b2a159c6af88218c6e183c1b3857c85fb0bf406841a98352034240fc5a5120d206e6b987ee903306f431d42f185e2034240bc1410f951fd660e83f70d4a22fc3df47d98f8e050446547cd8d1e19fc037802310e918c6426867f0c611f2631387b584d2301a3cfc4f70d0227744264799933e343a3cac1bd0f1f0be408980d08f0706ac068477d8c421dee33483e10ea91d86166867f0f8e13dc2dd86810a420a4435086c505121f2c12387550cd218843654755882a22e4031808703ab26740ea42898b761b142c2898d1956034431082888bab00f43fb44018a9a175203ec07d08011cb6150831d137d1c661668a5a85470c943ad87c905451b4617d84ec8d3b2d3406846918516034230fc4e714a905e617580d0828f01840bc81468bc3034418e8b4c85e70bcc06842f785ee03422ebc9db0fd221443f887e90fde148417c8c7301a1168e17c80d086ff0d7434e837e8ad71b8c05e86e88ab30e2469a8451083e02dc3ac44f58bce17ec3a1416d89ea30ca0acc15902da1bda2a8c23f157d15162de884a830b11fc23a417782ee061228ccd83082913ae27582fb10e513fe33f8e1689d70bec0ae44af88f211dc3e8442392662372205c09910950fa61878e3c87bb0c44157413b82da102a068c13b14e2034209dc13b10410af638c86e8839325341d9413b82760af4068847d0f6a169c2cd87f5104e02840e443bf8d961b34192850287570f441e683aa871b0094454852e857b1a4c068424b88fe10ea0e4c1a70e5904ee34a80d0821f163454f40d181a2092c411882d021e02e459e410f821e0af43fa410f8496208c416810f105e04ec06881c910362cf40378a4f177a31c43ec42bd849604ec068882308c62b2a087c10f105a03440378b3d0cfe208c0e5c0b90e0a1e7209dc2bd105a0efc34f813b071a1fd42dc85b3104e19fc0e5806e871b20b406886810cfe0e3440b43bf827620b4290827510461154068806f167a189c1d2c0b919f10e363bc8822857b20b4290882d021e0b0c40b82cd0fea03445f4838c827720b409d82bc871b20b415ec67f1045092e33f882c827720ac416810f02761fd416685bb0a4220b434f8243104203446438b3c827720b4068813b0ef2205a087c10f1059084e23383890aa2113c69a8743016e325209dc681105903464168b3d0f6a20b409d852104261fd4125802301a2206a125c06f105904ee3da882d0276084c3fa85210b1a1a0433f8817104601bc10cc1bd182104ee4168b3d105a1ed41258487104620bc10c882107ca12f422a82130fea1dec09d81bd0712164c5c9837306d62ea4279857701761b9215cc9ff0a55092e4168b3d105620b43da82130fea043c29081bd059e19fc34f88230b6a33a441342198f6a20b410c824b105614842da8827105a1a0440b8213114a1fd2068c2ef01a2206213fc4d91189092e3da8219105a1a0440b82130fea14840de867f1046148433d88310afe304210cc82d044e043e087806e842720b457c813b105a084c2dc88270b7620ac33f81ca842704ec41682d1042619ec418869f1afa1234411838916ce2082109c8691059072e2c088228393008c1ee883082771484416410f8046206a068c67b05422edc41840cd8c1a16d412386f0809b013c02682a104950266343881104fe33d406683e90132034446a81c903960afc4878213021e16dc15c809d043204ec597870d09ce105210cc2bf013a) (ReplayFast.packedGroup 6 0xaa438d835b01de236c4db877a8e3701e418683e5052216ec16881950552094c3bd852087bb02f41ee44ef84ca286412d8199903a1fd203cc68f0e361ca40cc876909de065433d8647124223f403c88fa92431a3c38d872903321da427781950c8e2484037868f00f30c74680807892432c1c4098d2f0a411c6e0cc876909de19ec32382ed02f21c6c1eb892111fa24444c287f29243248470e498588d625fe2fc800c92432634490471b8ed205e40cc8195044e19fc290806f0afe0a64460871b0a8e156c2fc8b071a5e204a38dc79b1016211c46e41998ed2065438d819900de0c7466b471b832a1da4290867f09de191c1eb871b101623740de867b11fa2fac684893199961fa238dc6470ed219d659983d689df1a3c32384ef03b9198633a8311061e1c6a277c3e5032a0aa433d82cf031a1a7c295866111e60c140cc897f08262a8c018851105da0bbc253893109de08cc55a497f859e0f9434f866111e60c140c681951af232e2274c045133d06563478647032a0f943b482cf061a1a7c2bf852b0cc223cc1828079130a06541f28769059e0634186869f0cc223cc4bf867b082600c428884a709d126161ab8e2492ff01840a28cb88cc306341978661028e00c20cac5210c8e06543b48681108a1fdc186848d12fb27fc1eb47698d1e191c0ee419583ae01bc340867f108a1dfc42085470d120e2422f84f70c8a20fc050855d0ed2112c1b68375032a1e944bdc62d186d24d62da893492eb06fc0db87f692df17f44124965971e1b4401649618aaa23422e2c593182d11062a3858708820e246748573036e17143d2495f8b6a16ec405495993fe202a4aac8dd1bde1f2a49ac3650c22159a0eac1d503e9228e16788a2924f28f43d945318a620d6a407c12b101d00b6009802c841308242ed48638c3222c240bc4d515cd1db65ee8727108109f613e88ce805b00440164713909a1c4c3e9449f893e1ec2016c02d0ed91c4e5f488e484fb205c43c42158d1e2a3a0f4c21503d106be10a81ae81a309f40684297842a0a5a054c21501511a0e10a8d60835b08540d6462f8d06034230ec2151639186e64880d08c2f2cc40684211842a0842103c20701a1089611280d080b7085402d420b84160342104c20901a108b611680d08c17182c0684285850a0342107c215041d185630e80d0836308540d84301842a0c02303c60701a1174e30b80d08aab185406844458c360342143c28701a100de01b8b8285f31ab418e8d0913061cb40e38237032e02f42aa85d308890bae242852c8257002c48b8906823f04ac09b811e851727fc2de41ab97f20342005c00b0d1e19ec145400b8d1e0d2417581ab0f9e002c49c87ec83570be40d588f685f31a3c17588630c5d06ae34781ab0e520bac317847306e20bbc3ab890883570bac31784730e2603440d588f706e21d5c17c89088eaf132c21847138c5e0bac34787131212132c63289348e271a3c175862f124e1c4a317c2eb06921a3c3d187ed0c5e0bb4394868110921fe447082750ead18be31782fb121118be34782ed0e523404175c06f0d1e18bc39482ed0fda0f5c29082ef05d624240688a4f04861c6451488f68c5f2cac03783d7063a18bc3ce400b8d1e1f3c005884905da1ca44aa85690cf62a6a4aac68f05da1ca417d89090f9e1d5c68083e48eaf1d5c38c869f11ee25462bf8b110b65253e1f28945806229d4296492d925a218c50988f6927324d443e8a13125b241c496893590c623da496c5210a8e0dc416783e50d3e15fc2ae4863920e24d443e892d1212249c3e7867f11c22fac1f2871910c524b64968906926b2a3c4834863901e241c43e892d0a421a0403788491772218a496c4cb0cfe0a7c4704927920e249c5f58cee924f241c493827511c2287414d806f0d02212418e8a34924f1a0438c852110922f644074925920e1b1414585f912120bec3f685dd120e1b1414585f912120bbc39486ad0536148433f86810a8e2384424867908320c741eb85690b92234209ac137026906960d280d0921f20d404f87fa921722045c088d0920b1ec405c87e48e0f106c39887070e79230e59783ed14f621ca431c863121122fe30688d09157233c05287e884e300ec13848a3876a0d6a13dc05d04f5218e1778862911b0bbc42f485d836615f2367c7a5000214da0c9c06300d2064a35cc2a10cf1118622387ba885b141c29640ed885a1f4407689d10f9d10b621687bb088e01ba216c46104ea090c3e387c5085a1aae36184ad053d10b635587cb08c2090c3e282750f8e115407687cf0c3218246c68495162614841c484190ee2113c05d86b908591aae2d18461048603b43e78a1f0f89118634087b701da1f3c17782f90f7220cc068867b0faa148418e8c730f961c6449e87b281db20bc3ea84470f7603b417c8b2f05f61aaa076c0ed10ba1f42076c8a30d9e181441787d5088e1eec17787b901da22343d984610b760a44034870c911b1a0444640ed8a5603b2451c82f0faa111c3dd850b10ba1f4418682ef0a421ecc34087b9111b2ee43db485d87da20b41f687c508e21c246d248318b6e1bc2417c6850c761f1c33d814b0fa120b64fd87c4904f27ec31d422f93761eca092c2a1060e1a9c1a88c4300f60b74092822f10511b3e26a84831b190a3614680d08a5318143098066888f008c34a8023088e))) (q (q (ReplayFast.packedGroup 6 0x1c7c16682c30cfe033433d81db0fee1ff43bb8815100e119c1c48c870172152422784510646107c2248c1d14c21334611815b147d076e00682c3069219fc06686470b2600f44f088410efe119c1c4817507ae280c534812700fa32d40f1818383761d920bac0cd001a0b0c2da867f1082119c01e82430712164c5ef8603074e0b2464740d98b6a186a066c079001a191c347867b0faa008c38f82cd0f660b0c3db87bd0ee2148433f80d8801b19fc0068079019a1ecc3e387bd0ee201bc2908681108e1eda066c079001a1f1c2908647042a1c7c0068079019a01bc3b0830d04860f5c20c81750f620a440c3835b060a1a3c176872903b616ec33d8531081e143428581830f961bc43018d8d095603cc654418386e217e451241758c8e085438f800d019a01e40378761061a090c1eb84550885003603780cd0c8e085438f868f001a05d44c681790e522944066806f001a05d42908647042a1c7c33f81830d1e26340bc872903ea1f943eb8681051107d62c28479152a293c2f285f70fca1dd43f084f707120c7c13541838c8e085438f80cd00de05d44c682f682eb148434081f50cfe257c03780cd001a0ae40ba8a4f08f21f944a487da82eb191c10a871f001a01bc34782ed0e5205d43fb8bbd100d05d632382150e3e19ec123807905221dec3aa853102ea060c67142b980de03340068647042a1c7c46e8845149e2ef449841f58cfe164c01e806f019a003423c8647042a1c7c03c868f03ea1304262849f05da1ca44f0877f108220dc27b838919560c7c316826b948e15620fac06f14c20332006c647042a1c7c03c800d0b8e19fc12185210d021a7c2da81f512aa257a0fac647042a1c7c00685c70cf619fc121869f0b6a064c256857f061a1a04290806f019a01e43478547011e05e43948c490bee07d42ae8e01114a0dd4220884083eb1fdc2f08926832710ec1c283b7081e15046098510801b03340c9800d038717e444d400d83260dc4006869f04ea11cc06681db148a1d5c3f24193801a109432382150e3e064c30d826a8327191c10a871f001a1a7c13a868f03ea1e6c46e8193038507d615c85210b261a04006869f04ea064c0fa87f7100e216c1cd8bc483eb191c10a871f0d0219ec2908247001a109437886030d3e033403786a10d6a1a3c0fa42b98c8e085438f800d0d3e09d421280cd00de1a8435a867b0d1e064c13586810a42091c37885dd0c060ae40fac29103ea1f6c58d82ed030e135c394883303d214c4182850d0add07d632382150e3e0a44006869f04ea01bc06686b500f219ec14c8c870fca0bb42e681e903662a8c02181f485730ae46438bd9100d0ae6239877f10821f6c2ea8b1b08320e241768a69092a1af439480b3098e380437a86e484d7064c32382150e3e003434f82750d1e1e6c46e81c38fd20bb439487f9032b1a044224193801a1a7c13a80cd032632d446e4193819a109403786a10cf6148412386f10bba25ca006c473019a08542bf85b50b7614ac15c880b0f36224401e819301c203740b781e3006e049c0dd86ff0eca0e6400641938b7616d415c880b007a22442bf8473019a01bc32382150e3e1a3c348819303b605e43f487290996110c0708c49083605341d5860106b6172c18289be8327191c10a871f0d1e05e413540cd8c8e085438f807903260c3434f852b019a03be409867f0d021c4a066c647042a1c7c0c9869f0a5603342a980ef11d625f20c9c0cd01de191c10a871f048619d2066c0ef0c8e085438f80790cf614840c985b50d0219fc34f824307ae03343e9884d190e23920c9c52101de01e40c986810cfe25520c9c647042a1c7c29080790f96202c18686810cfe090c42288dd190e0f5a077c647042a1c7c03c806f01de064c1eb81c3184e1f2c23786810cfe21140ca88dc8387191c10a871f03260f5c037807907c21f4a0cac0b909ee27020c9c52100de01e433f81930fa623943408463129221320c9c67f01de148403c8193032a070c34f86810b6a25520e1c0ef0326065432382150e3e0bec03c81c30d8618345bc8a010f95070e0778193032a191c33f852100f2136421987ad0d021a6c2b38954832b202c4af83ca81df01bc07781951666167c32382150e3e171c33f8193100e1484347868907121b3c177872908c60e2427b831f0d5a1ddc3fe85470b4603242258d070842107c6748c37038637fc57d862d05c61d62367c4631285064e32382150e3e148403c867b0b760a4434082fb0c3e1d5429881930e19167e32382150e3e14842a3867f01de204c47285bb05221a042c2877d182d0f863cf8b06832b03bc0378647042a1c7c03c87d30f66148418686810cfe1edc3e384f708aa151c03c85a30ee216141c4844b19be03244bd86ce81df01bc03c80ef0a4219fc340885481df01bc10a852101de076c500819483b7191c10a82f70e3d065632382150e3e168c3f840ef8a8e19fc526859f007a11e40eb87c309d628043ba87e509ee0e2406483a706ea0e2454a844b0bce231a03cc68f0c8e077403c85b50cf6191c167822707ae148434f80cd07ca01bc0778645160d03be03c85b5059e1a7c1f2822703b601ba03cc0790b760b440ca82a90cf61a3c323806f00461c7c186829107ca03bc4518521076a0a440ea8531008210541dc823307c103be03c830d07ca0a442dd82d1032a) (ReplayFast.packedGroup 6 0x75c0328527008a003409189090a4233b458344978d1e008c006887d0ad21c14484422782460864290800d0cfe232c46983890d02043c41f421982461a3c011800d101e086443988050cfe14844658ced07ca1c642c088ce8433048c347802302ba003440782190b4619fc2908227100e1234006880f024633b40224227891a148433f800d0e3223ac63984228433048c032800d101e148433f822711ca160440c406582461a3c10c848d07ca0034469848700ca37aa10cc1230d1e008c24b850d043221cc091868f004614ac5f288788a57048c34780230d6a220c5a0452782461a3c011815c8433048c24b850d0d420034167818d04321a0433f80450a4202846878b4b129d086610c8497059e1a7c091850d100a1c646a785b28433125c091850d03ae011429082cf0d3e15fc340867f107e08644654045859e19fc340818d001a028402280f101a601840a3894e808b011403080870a2200c426985168a1b1a3c011800d01aa203c469887d0ad21a041678227031a0c1442485210afe21ec1ad44978246112424b449f99da1f3224bc1230a42003427f88d288df31ec0bc442d885a1afa224ca61085b131405243c1878205d220fc3fb02e9107617b817487f7362c421815106220d421acc4cb196d048e09188b285c717ac171412382460d621fac4d508590f8636185dd0f51048e0918b851029048e091831711f9048e0918a7111b10f56178817487971a0404c42ed85da05d21d5c00d074731cc40740a5814a05d21c2c2f502e90d664368694863f10740ba430d85f605d2171c4cb13e903fe22f80fe859309a46cd42c385fa05d20c3c18702e90ae63e988e50a4e219a144c57f0b0616542ce880f082616a4334426b831e223a123c9c30d421b3452e849707a905d60ba8d7083bb0e2408741758c92148433d87f302ea1f5c34087db037a00343f6858d1821072e59f85a282eb05d410a87de82eb05d400685d70fd905d63478175151e1f7a0e2c4bd14e505d62dc877506920b3433d87f302ea0b6434f86810cfe1f6c3f281c507ca090c3d887f90fc5071600687ed0a42189c33f87e50d5a2f720bac7830d1e008c3ef800d0fda0bbc63d87f081b318dc4ad40cd881e2b9203cc47f09a62fba006c6470d1e0774066800d00f219ec16182cd01b207140e5867f048e05d43ea88e708c61d120bac1c505ee191c33d8079001a033416182cd038a072c123867f01b205d4350898d0f96224446e8a61017213dc26084b117f618746604175838a05d4212834909d601e400682c301b218c43e9424782161edc427884519ba0bec4c687c28397003416181c5019a19ec34785b50cfe0bec0e5884f108221341ac82ed0d421ca45ee8aa51251072e33f807901b219ec0e587d50ee21ef43e388470a41072e42b80d8838b071403c800d0586036406681cb14021eda0e5c67f06ce036406680790cf61a3c50087d50ee21ef43e38cb109ee0bbc39488470d5a0c7429586d30f22188442e41c580f20034161867f01b2033433d868f0fb61fcc3f28905093e0d9c2958877036615f431081c50fe20bbc3938728838b13dc670417582ea072c03c87b1038a191c06683d705de2a4c3f841cb85da071634787290cf601e400680cd0586036432383d702ea064c34781cb048e1ec43f987750fc211bc18e879d016202d44d88d0915ee2d0c3f5873b09760712123c2fb05ee2e5c1238d010fa5091e4d8846f17162bdc67286ff048e244437c872d04021c52123cb43097a0e644e541cb8fb60bb417d87291a0221320c9c29914fe20ca0bac07906f10366066800d059a19ec40a80790f6611e416187f70cfe201c05c8dff07121482066c0cd03961da406c8192819b091c29080cd17b2064c3b4824702ea1482123c1930b6a072c3b486910c2219ac1fd800d058609ac290867f0352033433d88150fee201c05c84670712159c49a83690122152443b8323064a0e8c4ba80330072227a0edc31d0e51064e33f80cd0c8e1da40c983d704d61cfc48e80cd0ed2191c0c983d7149a033400687690586191c0c983d704d61cfc22e87451089064e0068769058609ac03c85210cfe064c34489551015064e0068769058609ac290867f0486033433d81db10161fdc3bb88070a8e119c1c48be7017225d4227841f0842064c2698489169e170c404855c83b701e40068769058609ac29081cb0b4619fc0fa80cd12aa151c12384ad083a127c452877f106e210416489f519d2119c1c485c30bee06ec0db8d070f4a076a123c5210a8e090c51841db889e2dfc3c441cb80f219ec347864703b6091c0e5871f03ee008c47783f48397072c00682c3051219fc4204289851214845ec80cc8513072c1358b5083971484135800d0586091c06680790cf61a3c21e81f505120ae40e587f685a7260c39442b980f20034161826b0a42091c21e81f503b610f400682c3019a01e42c9803d12aa119c1c48a4d074e171c1b4824307da10ea144c84f17d22052123c521048e09ae006868f0c8e0b340ee424783b60334006867b0d1e191c12382c30e3e07dc0118b351029091e33f8079001a0b4c0ed826b0b8e090c33d806f032612b4123808f101509ae4ac8247934e25520edc00d00f2191c33f82150e3e0b0c1668521048e076c0fa42478b6a183459788bf09061bc20fac7131025076e0068647042a)) (q (ReplayFast.packedGroup 6 0x4e408380130afe23345974139801a1baa044c0130112190c009808902721c240448013027a169c405413d8b36004a09cc3ed165e169c2cd880a814f160c2c8880a8113004c2c78089069210942758291002615fc3ff81770cd6103c0088085014d0226009864701121ffc09e80890ffe0a44009857f0cd61c24207859b1b1102262c7801385f605d434980130c0a234400688d5011220443ff822b023718141dc88308113042c30288d103ae168c0d680aa8027003400980890499009e0ad8b908027004c01389f301d9009e241818d128218a2009c01300221a64013808508e21e32042c3ed07de0f12041c00d0c8e021408d86130106122c2478d65194a1344578411988d21a62041c13901060e3429f811882ef191c09ec59b15e104e6360811b810a0034468811b081e1b0c26a81768237020c09c818d11a2003404282290322020c08d8139001a2cbc1c684df065e01ac333866b0b521b644ef85c08273020c468882f027a046c4548139105e04f4041811b115208a44688085001a06462418177916e209c126413d91a20214006840f0c761a1436184d5116e149c343824d03e62c6a09cc00d071a1444245849282370a0c55b4083810602262418a5481070214044800d049a020c468878d023612b43428a850a4d046e04186c28113020c26a86c281070224041800d194a135429d813911a9022604480830a76119423886851195022655886130c1a020c0428d8909aa14ec09c88ce8107021400686470106123c1f88b2f0112184c5c0802d07de225408d863a8113020c1f886c28107003404184130a1602241f78119067e064c09ccb2f0c760034361852b0bba26940a588f8823709341208d888233200c36d40898c760034044887f02961202044c6850106103c042802d0a16104c284800d120223444b08a490cba1b6c19f811b05fd020e04281190d0a1b6c31f813d010601ac044850f120604e452a84ab0059022622a80850111020e22a8685010a020c044c52f045212b424183ed0a4e2a1c3c6408388aa046434286db0c7e1a1c31d800d029a143c481808901062cbc361882f0cb60b5c0ea849f02ee2fa43f741778baa038209ec63b001a21fc0a588748233021435a86470232018c0c882250a5e062c0bb820f10e62584485813d05fd083e417800d10fe18ec10789c710f1064608c863b010a00340c8814101da062c29782290569064608c808503220fbc0c588b70a5d064608c8455010a00340c8896511aa22dc597852f04fa0914144869683230464031863b010a00342ee860d0c261554016822902ee0bfc09e88d5136a09f209ec2e714910466042800d067e0a040c983ed11a20fbc2978613027a064408c84eb149200b2140c63b010a003414084d5056b120c4fd824c850318ec0068455165e14bc12286d50cd215fc4ff869711f109ae5e58874844b13542418ae6841f02145978863102d021631c8605010a1b0c112850b041d089631c80850db60894135834084830dc44c04225810a18e4006860511a21b6c2ed82e503261aac295419391aa225c43940858a620fc431c8605044a199c26f824100d6021415a8281065e1a14006868705aa064c26f86390c0a0894333832f11a2276431d8685001a15fc417886f001a0504536887e8a63181436142258c0a138c361420f8c0a199c12086db0bb60b9411281a18342083a295c00d0d0a209c471452789aa120c6b2407180e2088a28ecadb1226203a286c849113213bc48444e9804621fa24fc8111562202a24bc811090f00344074423865e23ca0fbc4d3169d077631d812281c7109408585530156003c0714193933e2d82022c0450a4106061d88720808b05144ff804482cf0f944a8869e828f06040ba4145828a0f942438045024600340a388e10c8a14820a3c147028a059c38583e5024614843e485a282cf01140a2848707ca048c2908c7502a5051e0a2848707ca00340a388dd126614820a3c3e50246003440780450e16121c34785210c4e07dc00a8783028e0bbc39486ad0ed9051e1f2848719da23942f98bba828b0114091868f004600340b38145101e04ac43e82cf031a148449c86810cfe064c4248423037a051c28b82b1094e02bc28880f1010e32e20a2c521024605140b386a10c4e077433f868f004621e400682cf0d3e16fc00a895d0d9613c44a7848d80821e620eec1230d421a3c0118681091a1f3441a81dd0ff62f343c1448d82461a845a58423831a0b3c33f8681001a253c0188061010e311214bcbb9044f31c40ba4219949e10720b3c123008a31d40a2c045001a048c10c814502ce19fc290829708461c641134297801a1a3c496830c844f168c31387b503ef33b44034167828a1a3c09180230cda127c290414584321a3c0918023028a21ac3c381f702ce148433f869f10ea16e434087fb108e20d20a2c2190d1e0034091818d0d0219fc290814502560bbc38c8729108a1ab418e81f109e2253c55189de828b0b3c0c6800d0b4612340a280d3133e089c274414580d2051414b809c891b063465c80f1044f018c042809d05de2a8a10cc68f0246008c006890911020b3c290867f0d021a7c472884d03ba20620a9cced11c9019622f8152808b089c246821903ae019400680d50246149c16780450a1a1a7c340867f0afe148428e8795092d1436113848d0432) (ReplayFast.packedGroup 6 0x8c40ac422599361f1203fc0f911aa34ec03f421188222012105c9ed122d01fe03f81dc81f301fc037409781f2025a03fc383046a008c03f820b110a154c107883f0b1e16f2107c6a106261aec12386a106261b3414c879107d215b43d0420b80461a4c011807f0d4216242de883f0626254c32686cc80ff008c46b807f002602a64e8891680ff235c03f885905ea05d41c18bfd04ae1aa440288d700fe2164362834905e602a4009860d0b6e0bd4597866b0cca0f7c27683c30952069c10882e904661a2a103c3c9079a158203fc07f0045080e353829b16ad07f62458122828b23e433d814483e7004c55d869283bf146433141cd920e0184091841301a219ac2e085a883271efc12f875882ef18f4127857c808f169c08380470b261482023c5a70dd6151402381770b4e21fc09181f30b4e064c02388d5103e05dc43f87a7113a1bac091857f1a121ca41778179121a21dc3c88a4f0d42132c099832312e60a7c2ee85e90bfa238c0e681fd03be095c13386650eb218dc24a824c83fb00f41cf8707085507362bf840f019a14e412b83e303be11541cd8430839332d417641ad89b22cba0d5c1ab02e9064e0c985930359064e2d381070afe003437581c903ae05dc323866d0246064c0e685711096011c52781f39a12089a0e6c1eb039a183c1b341eb8ace18f431b88a91abe134c1ec841300d6137421b852c839b19942be85710479068e0d185da8393169c08385dd0326270c09141c38446087c02a88f4820f344c00681068327164c0c981ad8b4e169429089068327169c2bf800d0dd62434009867d0c1a12641c086370a3209da0c8c7ad049224220c0c4bf061905de09185a70045050e46886190c120212096c507039212aa038c2cd0fb9012635a87a7113a154c43f8103120e348c49487290092244c1368387179a157c188830f06aa1a9435183cf00e21d62024c87f0206241c3d3889d05e2107a012c2dd05be080c07d818080370034425829902061a442098013121a009409186a10f4e2274272835b02f20bdc3948175063a050c3e882cb10221e743c889b1137e0b7c0968093036a190400480fb06ea006c02480510eb1050e4258c1b11c61384387806a804b040c0068013121a150c0a1840f082601ac012848f049a18ec5148607040e176a0a1c1030a860cbc334857f0cce177449b863a8207003427481230d0a00340bb884b0b7a00340bb884b0132075c0818143049a103c47185530b8206443108c2b0cc506462a385c482ef05dc081800d0286093420788e30026243451485d30b0a0e242a3800d1a5e15cc4088621050e199a0bbc00d09d207720a1c00d0026243427488e30286212c09186390c7605dc0df8ce882ef16142a382990b8600343d38a291a0e098c30386790bb61a9c1058728828700340f5413d8d0e048a08ec68511c625b405c8bfb0c75040e00683b70aa602b446a84d302060fbc5f74103801a032e27481230c761a14471887f0fa211ec5f4896c8187141c17540ad801a0dc4009890d015a1f4406184ad09ae129c0ba8103023a048c27481790e521d5c22a845911c60ecc05780cb1306212a08ec00d0d0a19c2081c5f9185a10ba061c00d015a1f44061872902060634176800d0026243408e852d08aa25fc0bc4103801a004c48684e90246123c34288e308321164081844302e9030e0068013121a1a9c14d80c309d2048c31d86850a8e2a5c47140c3801a02b43e8818d001a030c296811d8a0e19c2061c4850ce102b61b8800d002624340e1814108e621fc3ab841c80cf18f4332401380ce047400980ac8107232c05c883e80cf0bec033401380ce0bec061848500261354006811d165e04f4041817481c713740a1408381861154558801309aa019c04180c3090a115408e8b2f092a048c32388cf11ba223420c8891085626ec264880b002a25dc4fd869705f22112061c00d0026135459780670b4604740c683f50a5a1374288841305f604f403584f106ce038c46788dd08e210644dd80c3101618f40e683bc81c705d407184d1119504f647c88e3148a235208ec01309aa2cbc08e817700ce004c17788d10bba13540068b2f0106048c076813d11f21ca44718cff001a09442a241778026135459783b708fe2fba09ec0ed027a115400984d5165e019c041812305de1a5c2c785bd0b36217c46e8251108904f600984d5165e09fa033c013027a1354597806701da04761f7827e80cf020c091800d09d20474009806709aa2cbc0bb8b1f108905de4498694823b004c09e800d09aa2cbc041812309d221e41f0859d023a1fea09ec00d002613545978083024613a4044838310e622ec53640678106048c09e845500cd04f6346808302460034274801309aa2cbc13f8089070609ac439413983fa080441d4067801a1a5427440138106048c009852911a2020c091800d002613a403381390279019e0338b2f0c1a158c24183ed0de1019e0418123001a004c2748067165e0fb44308177073a104408d880482ef020c091800d165e21841f684e90236230c3fd413982462e9c04440678106048c009813900ce218452a41398106048c30288d1027204f61c188728273020c091860511a20224006824109d102261c1887880270034009857f0112329409c82910cd6103c12687ff11a2161408d88f88273003404480131022)))) (q (q (q (ReplayFast.packedGroup 6 0x132410981c70dca0dcc5e240a790160f8c3e583e7014e0cc440581f307cf202c2d188f9001a23dc13483e315e61f2a1f1c80b028a029c34943e189aa063406140a79576029c079416b8f1623dc0b580f287b329c447c43d7827a21121e7c06f11f100c60188510879b0b5429741ef830a2372092c8450f362e140924041831a010417c81ef06b509161fe8244878f24ec43342479ace091c2cb88f8862b0f1c18a88fa878f20ac0118013122e274401143af834e15ea018c1910062199c253830105a90de6160824f08450cee3328191802601fc19d8647032223ec18b808e835f23cc010817f082606ba19dc0ad0bba12b439a40e984c21fea03fc0ad0bba12b439a84d30026235c05685dd095a1cd4074833b09a602b40478013075e01fc4408611011e004c23883e71376204c14882cb00b723cc010805b02fe104c28d40e98676134c1bc40ad811e02b44fd81dc815b0f9c056860301d20adc6b281dd0296023a074c08f09a6077415b80e88777250401843af91f62e9c46b40ad811e02b4131c1dd0b1e0adc1dd88dc815b004c04780ad056e134447240ad8bba2a82047c08f0026003448680ad04ae23e42ee84ad13ea16140ee408f80260034056825704c612b404740ad801a0ebc05688f8877b04f442543b3856e238a1d7c00d002624342ee84ad04ae134c46a829f0d7a238c35082b6815b003426980ad11a9094e323847108e606620eac2530626075402082f8845b004c17b82f90042104c116851a85f30bec17c806a811f243404788f8824306340098357082600c42538121151a0fbc0c682f506ae0cdc2098031073b1a3418040f381e607721c8ca4d0331019e141806686db00ec1338a06848b17ec261805506da0f6a079c1df073a004c0068647075e22743d388f905de168c186872905360e442bf8107102215143ff8a23048a1b0c2ee8495063a1ab439682df009a0a9c10081f901e603dc07a82231012292427886d3175e0fac26183da848b00343ff82ef0e520c74148829b0d5a168c18687a7113a004c122824d0cca0f1c310872d05be013415386d3040207e407b80fb115a28ec4048b7087230ebc0ef800d11f2151417787290536168c186800d0f4e2274009802f863a1ab439682df054e2d140fc80f701ea03ec40485610bf6085c3578391005e281a1d7c9cf0025077e00984990c1a158c4a5863703bd0e962d889f6873b1c24009800d073a23546d388ce873b0034384839d073f0ddc47c439d8026284c18643918dee1d6427a8bac871711fc0fe83b286eb0d045b5426186820e2a0ecc38908ce0e9a09bc6a10c4e2d240ec813704c20dd2075c0b909ee118c075844d0c4232b2075c0b909ee03ac47f8876871f029411a434186821ce21c6c579070313c4310812284eb09d422984f118ba07f21bac58d15da318c32b81bb08121d621a3c599037a2b1454a864b03c10d061a0823d0f750d0634088350a421c7c03786270f9a11741d2421387120794109433f8c0e034219ec2e70ccd0c0e1b186608217042c18142ff82160bfa055c10b0155016e085805a8213042c0844175880605d219dc4d702e90486090817486731b141a343338d8a1452189c6c5071d0c06362851682471b6c09142fd89be048a17dc33d02450be619d812285ef0ccc09142f58672048a178c6d702450bae31f812285cf18e409142d78b52048a16ac6d902450ade342812282932d940a442b596522192157c1410ff102ce0598ab884530a8411442898bde2492140c12b0ea109f604985fe814704ac05142778b4608d2135c4731599098e0068d968323154c0c84257801a3652127c2c1056d01163438044849308dc6ed4247825634aa122c00d1949041e2d3810684830f5c11a407f873a01fa11ec67b0089002e006800a846b01fc43942338c12176a115c58d0ee6212a10fc299060e1a9c4c489af12520abc24e85f10f5d03e6265898706ba0fea001c0f9043e0a644f58002843f0714426421d93e21ca20aacb3f120d0476571802300de04745718023024605545138906823b2b8c011812302aa003408e4205899a26ca0cdc7a7001a1e8a027cca117e6013a09dcc1b11c5014e2478122805b014c016847d0d2a00b60168b8f00a600b426c8555088a008c0918155144e241c30b88c51402090a029c02d088e064c26c86c3088a15543e589710f9d00b6029802d0c2a1b42029c2fd00a604ea0ccc7d1001a1f3a09dc175004604ec0c9c06f0fa104ee30588d10046048c500815480af2274006889880a7182c4e788d0809f30646288192808f044408b804f1159008608583008033011c375863a800b0ee429a4003800a0c1c0014005801a1472001c0070e520034001880f143205940ba82f50a19000e136807f000e00841aa830f06222dcc0cc86ff0456008c001830f06222dcc1368bfd06aa1bfc37b822b12d2268c0028053003210c42178525083604ec41240058dee25a44d1821d00ae0ebc1024003861e0c443748703053209b45fe81410002001410e819703fe066c43b80c10e62115c33c842900060e4210ec21f043a17d402b422b9002148c09dc5e30caa174410f4021913a003444c8913060e1ca4006889904da2ff40ba82f5038a228200fc01f004221dc3bf4007935601fa001c0070006128435986fb0dce12ec09d4229860e0ab20acc9eb055a) (ReplayFast.packedGroup 6 0xeb425c80fb18ca016408a410983ae102c14c87a706920b6c15b88e30172306c16882b080db01b400d8089008a01bc3e882cb031a0d6c142807185220424095406d8036075c044804500e201bc205830505ee0be40a0806d0275064e16e82df03f2092407a82bc80db1ca40eb806f081601b439482a10d4e2274010879d039a235415682dd12e6109c0cb82370bca0092036c06d032611fc18f853c83270a8435387a7113a235423983710f3a2ec405a82ad05ba05bc21382370fd5050602282f9031e006c0eb808900de02643e882cb047605040c982d78112011416b841c84770114038806f05f20bdc39486a7090a08ec29e8d23095a1af216bca2903b90b4623388e880e307f4044801b00e201bc47181d7081613c4157c0b908ce0d142268451072a0e4c606407180e2006a0a0c18f08aa0a743e882cd02810a76165848c832712341f783e5087223520a0c18f08aa12340c94071808a0bf41788071031a064a038c1cf00e20d6c16587d08037050400d828b963e0222131c58303b907de209805305aa0a3419f8b1a82d704f43db41418362006c0a08813082207720a0c01b008a022414582630f662d1c0c683ef101e1a440a081e102d6048c29682e703ed05ae0f08053169e05ac5f741e1891218a20a0c18d05f6050417c40778552007c3c881e103c60c6c03b428b803602241318ba71009098e0f9801a8283104c11d81fd0061006e0a0801a839b02bc05c838b11c5006e03783bd00de243440887a7008a0d2404482a904c617742f585e51a46006c2a381bd127e161c5fd89e50aa2078c099807780ee09ea00dc0450d22022416b8667039a0be400d812284c720440448a9503b9059e2cc82e2828302240378811121a041c6d94085907a0aba022c04500930c5c0444045808a01240a080a7002604ac0428089021331cc0ee408591a20b0c179860b0c2a00b4042805302122922024c049014e04740c94049808a075c044823d013201220a0c089008a029c11a81670282004c1074141856e0504076823d0ce1059e053804501120adc0b3423b8316223a0b3c1670fb208d44b3814103de21440cc4167846a0a2c18b8049001a08ec2bf816680930124486423b85a221a20b3c23b121a0b440b3423b917a04aa024c0491095083e4b8812a82130fb41f780a10211040e16b862e814f022418b8144808b0224022806f062e204204bcc6d014d0116022823b14ca245c044859d0d2e004c15b846511c9011602281030111011610780890b32011404b813d0f25025e13982a909360a641a7830f0622007c0f081e70bbe0a7437f82ab0ece18d432986570bda0e5c4de855d16ae19cc3ac80970c8108ee0f980891a5a040e081821f80de241a109c4cb0112041c607420f86ea02220b5c2e705fa138c19f4045808a05ac3fd811d0f6505ae0f9816a83df03b43e941b99a5a02220b5c045028a05ac08e80ec82d70514044811d0fa6029e08e8d2d0331011602280a7071d01165068145008a02240818107071e05ac04441af870a1ca20b5c16b121205d41b884ce82d7166406a827303ce0784584835504760c820a2c34110fd01161c78045014f2e9c04440458112040c02288111a5a241a04fc089020e165c40740458682022408180a5046a0114044809f0fee34b4424409f87ca0a640448147013e22643d1880f020e0d4c1b889e9137a15742f28dcd0d621aec1818743095a06e437b852d07ba07f4470409f811217ac68d89e88113022447c89cf013d022600688f7014e23ec044809f098a08f459287ca813f05140d7809f10f200543e581ef043d027e0d7814502d6047401187cb013e119428041af901606bc3e5821303df1a040a241af9016041c11e8376828b0f5c47c8145014e23ec1eb8845011205ac3508947119e098c0f7820f079e0a4416583ef035d0f5e0f783d702d50f3e0f783cf02d507be42281ef028a211405388fb02d6098c044817910be262425686a1128e233c1f7834912ba14b41cfc4f112ad07be0b582630112029c47d88f902f2178442f823d0f960d643ce88cf017207ba1bbc69311f1098e05388fb112221e40118693038e254c32789c281a70bf4069420f894623e20b5c06f04c623e2092c2c111e502260b5839f024a022400a8144824b083c1ec812482d7202c0b588f906ee04043e54377814a0dda0b5c20f07ae0492044c20f10f205ac04443d991f20f5e00683d6873f083c092839f0f960f5c006821e87af029c47d8a6713850e7e0528125108a083c1eb82ed10be0f64006839e87b3029c47d812513e223da1ebc0a711f6224443c8c7b038d0f3e05388fb101631ec47b800d170a23e2107c20f0f9601bc10fcae311f1084e08088f8841f0294467806f07b1071e011820f0d2504960e3811d0f9602940e3834901120f5442f812507ad07ce0838692832b191c2514125832a029c47d88910552087c09241c7883a21e20cac8f9083a2a3c43c416b884a047445587ca814f029c4e7816a82f709b45fe41098a5a05ec084416b802623dc4e880a78d6a029c43c8315079d029e0ca816b014d065605380130945051657187ca814f029c47c800b0a42065433f88dd028a2114676813c828b06540a287cb061a057c47c867f141e23720cac1450f9623e4290867f11ba23b44678c87032902ce2338389016610642c5842b096e)) (q (ReplayFast.packedGroup 6 0xc000898d01110006044800300020034243828911bd000608580890336000c011866d120e004c07982ef0a8e1ca400d8587005e001c3468b9911c613dc1c480c9089604642f385370002110208cca95011100be5dc80028037042c00180230cda0bbc39480030816008c33689070536022407980130036066c02b8585005d006e00d806981122634001401b8006008c336830d0215002e12088d4800701a400580030036022408c84c502f22624392413b834a37ea097c2ed0f71029e07387b3059a1f42034c0a700d2002c2d180028233002c20e80028217243400689088207201400a883e8017002c0ee40e785960b3c408404785421e140b0400b8216022408c800b0b0e011c639800d0205011e4d3890c80170464005800300360224073812f18e600342c385470f9e015c0cd815f168a156c2ee85fb05de1b0c39284ad125e011a097c5870f4e1f4401b8b4518e604bc09e8006825f24fc5628bfb047e04cc3194119811204bc1d58118825f002c00d808901ce0e8c2a38647001a015c0cc840b095e1614683815f05320fe42ae80db00720e4c50281608017042c044800b047a0462005c0890016000c0378c7303360bbc39283bd127e2b144f08a95047e0c6c01d85e70c65002e0448c730112000c00d8497090e203c2c2812f001624342fc80e5898a27d2005c0890036000c148812f1426235467f85dd00161b0c1d9843d086a0392097c30d023328a4486410b8112160c4e4801a820736cc48440e7861a000a072c01503120a72001c01b0006051404bc47715620222005c6c309ce288c20a833c8007006c4e7800b012e006c08e800302f60662001c0970112006c001800b021605945048a13046a0bfc0ee812b03ae08f420587a70a8e161467f8d07048a2d142ee86c314460b9c15b85db11c60b9422f8ce9024606fc27887a51a69002e00580a7811224ac0ee400b828a002c04b811d01ca066409e80a70f6d039604480a5046a27fc0ee40a792260c1c0d7400b8092025c00181d7003602240a280a70016015c0cd890d08160e1c26084b119422092053c145012e006c32c8088812f000c00d8089012e029c072812b0aaa040c49582c30256155408182870016075c0cd840b01320bcc3928073046a1b0c2738a2305ce199c20a80610686048c15b892280e7059425f8229116a045c4c781c101ea01cc41440e5814e000c04480e512e204740b581d7047a102a072c0a70036025c04480e505e629ac39240a7812e000c00d8089028a029c09585550206160c07383310f75039e095855503ae039c48781450296040a073c12b0aaa040c4b582a901ce08d41798b8f0d86139c6a482e70cce1054030834302460adc28940e7828a160c67340a7814e1ce2072c2c3012d029e00d814508da28b40444097814e0474044831700d2029c001801b011201c4072859b012d03964e480978016075c02b819b08160a6404b823501ce17942fb8c510e861efc0728351060e09e4394807312f20f52073c42d0331025e04b8c4d0aae26e204bc19b012d03961a58158812f12f4235837106fa2ba435886bf0bee1aba038c089009f165c45e8088805b22ec349400380061fec08e8089062e000c408823d0f65000e0d88003009e08d4130801b005a0b0c4e78003046a006c4388071171e1b0c273821f001a021612682e7041237ea038c5550c16241c0738bc2809f006c0448a130586000e001811d01d1000e0448317009e006c4098811001a1eac453804f000602943d9404f809e000c038808918da006c3e9890d001a242443880a480e3013c0018089012e022463680891a5a066c02b801b014a041c4f485f70bca314454e8b6f17fa097c0978758809f02241ba87fa800f212c0068848800704f4044801b01d2001c042801b046a0034038800d003603a404480031212212444c87a3009d000e00d823501d2000c5844085921a2044425889d0f4e013e54e804e80070214006807104e6000c5fe83d4810b0b6468083c680e3204c3d58c4c80db1ca4471884b010a235202cc8e31782235200dc13d003501160aa88108037006c02280890026077402c8c731091011600d85a3008901660098c730501006e09e8089008a006c02c811901ca01b403887d3163e01a2038c18d00e20d6a036c0e502320224022801b00b201a4142835b031a01b2072c089008a006c02c811905f201a41318305109a04ec07289f30fa503962428d7901c904ee42688e5183607bc0a08490823301640448045003601a4165806d963e1f4a034c06f12190166036805900360114044813b02560a440c781cf013a23cc1ad806905d6048c27281e90522199c09181fd00a6098c19f85d31aca04646c641cf80b2006c022808904c61a5c1658195856e20e20c7c1dd101a05e209dc19500b101b6036804505f2063c02c80890276098c20983ba8277016400d820f011101b602282f700da008409d4141831e073a09dc06d008a0be400d82d500a607f417d82f505ee0c1402c808902760504095841303ee0a3419f89ac82770114044813b041d073e1f7829c82832b7c392413b85f6073c17c84130cce0a3419f822d1b190426123869280db011420e8059011220340ee405980da011400d81d7011201bc20587a705ae042439482b711c6306c18c8b8b068a0abc01c80330dee1bec379874f0a0a) (ReplayFast.packedGroup 6 0x6401e81ed0cc906b604f88ae80a3212c3238299138630742fe81ad00a2089a0d6c6a118a2330427b871c825f04bc0d68b050c8e1a845278a61099a12e460e86950e86330441c874b026a10f428141ad8d422f3448c412f8d2a115423e8839110e11d409741a9835206b448681b193a224220d6c1a90d4206b4483884b0fa2002440881b1149e298426684b918c6270c3a1803d068a2bcc3a5864b077d06c608388ae80a30c7402841ad8352274448c41a9800e06a400d890c835308640034001875e00020d3c1df0001000e00181c68237046c0004005800a00020a1c143000106960d68000833707ac0004199846600020cbc1d1000103360668000831f095c00041898006197a0c2c823000105ae38c800082cf3644000416580060dfa0aac5ad000105162b18000827f1bc4000413b9b520002093cd5f0001042e2e78000820f06a400040e5994e000206bcb2f0001031e0018600818b000c3a040bf8c12000204fc1a70001025e30c80008113159400040718ace0002032c6110001015e2db80008093183400040258b720002004c7830001001e00085630c221a440f586648007154c000c0490002000c01185a30092025c02b823d011200240038065033200942f580e480cb019403880091402001a038c04907950196038809f00ca213204fc049000606240114071813e012400180230002025c03885a30012000c0038089149e01241a3810a80e3000c02480230002168c0018007009200240388a4f004901c62438071160e001c2e48008813f148404bc003009201940b5802280f3108405f4065800e000c5278008805b00d41d34009800601940118065001208d405280650059015e006809e809f212c11e87b6804b1f4c11e890c8013001c04484250012025c2ce800919ce001a004c0090112284c00340098002000c212804e800f00040038009031e00240038001009223540018383028a0034062817912522162004c009047a0092027c3830349009602480010006001c1c1814502f200040018007070601240a2841d0092000439480250006001c1c181450b46084c4864025809222740008003000e0e0c0a2840b0b46243420e8089099631242f285f7004900260018007070601240a28001083a000c0038383009205140008179011201243948009009e059c1c8404f80921ca40048003000e0e0c0a2800103de168c1e940098112012400484cb189217ac2f285f70406121c012840a8013000c0448007070601240a281ef009e0022012c29b00061ab4000831d1a121cb411b8024809f00040018007070601240b240099026243416685ab0d3e29141f940078006001c03c8022800f000420e8009047a06341f7804f000201e467981b9120e1a440f080070582031a003c089009e0004004823d00f233cc1f7818d0372001c14c80030d422274083805701ae12b44fa85e502f21ca418e872d1a1226c4012c1970049035e14c80030d42000429684f102f21ca418e872d1a1226c436981970ba2009202bc5f702a901460c28a3511c50026000841d0112013c083800300121a8403c83490002014402b819b033200f40f381e3046205e4394812708ce035c26684b90276151c67f81b71a0e179445683b115ba2e8a09dc29b0275035e5df827b02b6035a09dc0030d4202244f48ca10dda04c42fb834c824f00045bf80e101ba049c13d40518112013c6968009800201e4679800d00a21a04004841c80a3168c484400983de013c08380790002000c6a58299003e04ec394830b0112177c00186ad00020c744c18d090e5a26c405881b5001200942f6837b19aa081c02883da82430ac415982a50545042605d856a80f307cc027402380460512027c079021202240278003062a0572084c0790c8e048411e80010b46042409d891a821301e40848120827700040bc41098c8e08f4084412180f2000c04484070002048409d81450796168c00081790e52000c486884d063a19fc15c413b8242022403c859513e607ba090c07100f3022403c8317092d031e47983570242031a03cc487000601e402484e8805b000c2308089023a00b203cc48700f20124000813a80f3203c0d884870092102c3e8819b00ae073c2d88001000605e40e0872911c60c7423f8791027e06cc03c88210499073e3e88425038202242c285470532000c3508001083a05e43948e01063a1e743c882df1a0e02c40df80fb0d8d0706000800302f2076c60d41b1901e004c24380011026214c009890d05161f4a09fc489081e04fa0c7c27711ad025e04b818e834b10740a2418f834a063c29088d4834b000c0c788d509fe121a0c7c08900060e0c0a28a1300c9062600085a282d7000467941658b460512032c41d0003000432384a300c901a60fd81ff058d019604480010f0201a40018023028a0594486806507da05ac0eb80010c8e01140f7818d07de14b413f82ef09e21ca40c4884b05821b741ce418992ae000a0b5c165121a00043238247000602242f7840b00ca0fb40b587d10ac2156c1b486730496238c23380b9068a0e4c227416b87da008c0a2818d07de0566177852d073e1ca2032c0010006191c123808918e605643d3889d0c1e019447141658002361404441598006008c580814482ab133435b4119860214ba064c6ad0d7100be09c872c8037326c3e940018092))) (q (q (ReplayFast.packedGroup 6 0xbbc2d18a2300d6188461b406b8002187c024801503320a4c127832f0cce105403181a080bf000c00282a900be1f44075840a80bf00040018005095e03140008ab3057e04ac02b80490522187c3358415011608e445c40038002000c02f821111a9017e0008003000a0aa403580d50d1a0204038889d121a238c6bb8b9900f2017c394407980021a84074838909e601e2074c5fd09821ada03cc001053632ac31687430e02000427b8389026234d403c8dfe810301c410c890c80e3000434680a5149e052c472406b80e200040018005055201ac3d3889d121a1f4420586a108f200f46bb800101c205a40ab81e307ee06ec37f4071800a0aa403587d10816280420e406b800203a4001c005002a075c0018098800b0004002807100d603b4040884a81db000403880e900d7273c03588d48193000409580570092035c148866b07be1d52038c00500e203243e8881101d7280418640c9800203a4038c0050192000c3d3889d0fa2235442580710b4600042c584050c4e057c23c80db01c202d401c816d123e194412e82c480e30004015812b00ae012406b8291034a187c17780710cd61ca42198415063a01843ce8c1b066602bc6ab40c9861a001600280c91c3203a400040c98192363c000800501d3190c34940c9800a000406487d101c7212c06ccbd91021032600084af018b190c34c4005800a273c46a4005800a030e03580a99a760002002c0a9000a3862054c0030359029e4f1800081031dac408407f8002203c3e78591066101c6024807080eb331c000c5210001019e2a581708037262c53440018b7a077403a884b113a1e9c033800109d201fc00985a3061a241c04482990036039412682ef027e170c394857f02aa0c74356881104d21e3c0da82df03ce0b2401a88ac803701d403384e900fe168c00088d51096020444e849507c20bbc4718729083211643a4831d00360322017c31d08b210643ce80bb191600ba040c0750fa2019c03f84e90026241c18685a3109622743d38299167e0bbc394831d0d5a3424026819302b600e4204826f010101fe03a890d0d42000446a884b113a0a6403f80a70e520c744a38989096a030a053c07509d211bc0548075000223542748067120e05140c780a7018a093420780cd065e0bb4265829f11c612140be40c5828a18dc0d18820814f01d448384e90002235405382ed0836094c22140a980ea212c14c86a10002235444e849501521ca418e89471312030e263888a815301d4274846f076e01d4350800111aa13a4483814505da25cc2ee813e814f01d448384e910962044350800111aa22743d387d102f20bb426589730bd217f4129874304d6110c5bf875b0f8101fe03a890d00fe029c39489f10011029e03a86a109d22f340bc409789e2328a03fc07509d201fc0aa807500ce241c14880cd049a063c06c407f80ea019c274890702aa0a440668001012e01fc09f409780ea212c27480970e520c740338907052205540eb860f11c60d9c60d87d1014e23cc0bb80e30671025e03a890d00ce241c00481550002235404b87d10c1e0724471409780b60bb2044c0971161016e1658291019a016a016c373005901d653880010d2a119430788ca80cf07744e780750e52212c00088d508d6019c27480f3120e1e9c04484bf18aa13ec393862b0c4a23243cb4089939e13a4186806680371cb41538201003501d64e784e905de019e00089cf11aa2e54486405f949e0bb200dc0c50e6d0016527801a8003001411e85bd03ba0014000805f07da0fbc033884b09d206340ac405f83ba019c00084e91096183c02f88e280d301140a140678002069c054400180020772022c05309a614b2000c5bd000100c60308413052a00c2000c001106e0a6446040058a4216f400240078396241a002c007113a00144508069000e1ef444e800511420d741af84af023a21ac07988990b4210141d0400783ba001c03a884b09d21f4402283ed11a2039417780890e520944471404580ea001c27480f30fa2212c033804502aa03ac3914045808a1f4203ac00700ea01a2044c47f025901d603a84af045e295c3078101100d01d625780071936118407989ed0255019e002806719e613a2033c06700d303b4009847d0415019e64d84470b460572002c1dd000a20dc1b183610d423852002c6b50009015e02b812a80a308541a0400580020772001c4af0d2900060028023000e000c00087528007001c002802300a2000c050813b00d1000e03a8c7b0142000c074809f0ec501462248007800a118408e815c800b0144033890d139e063400380a10ede027c0cf881313a224240a2800510421a0c4dd84d308ca030c4724007939e001c0d8406780a2019c044890718f602460838dfa8113019c054407587de041c53084ad01420d9421d406780a2019c224814507de0634003806b0c1e0d9c6dd819f030a15f4269819b0cba1442035c0a102cd019e033805080d32e143fb4067828a270c34986950bba119403880a10b4e0d9404f860f100d014602887d315c62432028c1a90d4204bc3d3884b0fa231ec4838051149e019c2ee8089031e064435e824b092a13344718c1b08ce0d1461186fd06460c9403a8033021a02443ac80690441019e0a281b3028a019c038895b074a059c31b8413024e01ac26984dd020a12aa0d9c8110336) (ReplayFast.packedGroup 6 0xbb446a872908b20a6c4978d3d14d200b413e82df060a1b2462c8378800f000400180050152212c00b858b006e1dcc0008003015200140c6884b000e005c01b8c7b121a189c323881101ce0bbc39486ad063a00e446a802f007600a44a2403b851e00ec22d402f80020c74356889d0f4e115424288e303e213f4017403b80c6018419c402f883210ac264802e807302240c683ef00760fb40a084170a2100de0008627000e212c44e85a3121a1a84023893f064a043c3658389006d005e000800301520014003884b0532035444e87a70692241c009890d0d4200e400b88111aee06f44f189e104ce09644238035024224fc19286e902e61bfc38182050182024c04a81110cf212e42a6873c8073212c00488110d3a2ee40004007800e204404f881a800f000414b884a800b02a400187d1000a026401c890d0026001a01cc0a9000a00e400086270d421f4404c803d0dd622743d386cb0d1a238c1c48467007e0c2201cc0050067000405480330fa2000c04c803d0dd61e9c34688e30712119c070814f02b607641d481e3079206ec206403381521f440018001013200f437587a706921a34471838908ce038406e807d03c602dc0c14005800202a43e880030056212c002890d0026168c186890705de1ca4000831d0d5a162c3138299113a1e9c60d879d11c602bc05a80b108020b7c15386d301f613c428188f108a61d341ff845506de1b8a002c00101521f4407180010152212c14c87d1113a000c01581d7000a05340c38011141e203c47180330072235412987570886038465d80db004e19cc1cd839302c20aac2bb403988fe033c22940338a0e13940c78196800b02a4425800500ea31ec34e40118002189c6a2805e800b00040eb86a10d6a02a442582990fa222743d3880f000a00cc471801111aa094c3ab897302de2ddc013837306d600240b085e906461d1a008c1d7101e015c0048011004100ce00083890172119c60d83451912113c5bb8027064600cc0df8421058d0046054800308fe00440bf8413032e023c28840118002000c23f8291019a02a40158011011e134c19d8197049a138c2ec8453129a0ba2008c47f0a2214b437e8413025a138404d820d002100160eb880f0d4202a442582990fa222743d380030692107400288d504a605bc1768729063a260c01c8b8b05be0a9c05880fd00ce1b84388804b00f60e641114005800a238c05c82ed05a5017e00086a1169204d401b405d800233e4465405b800233e4472405987de01a2024c18d00ae0b2c0958a5f0522012202ac6b5069202e460d887700420b6c474404985f2104c0cb8669015a0f3201fcc5703ca14cc6c3403b87c2050a01bc6ed18c634e447840178026015c02d400588fe0c7c04f83c08007000400b803b0092000c2d18005027a08aa00bc03b00920c34002803700ba2fac00082ef0e52168c2c58401061a0a6c202805f00020bbc39485a30712100422f840b061a0354202889d0f4e314c07f84f3002e059402a803f02c6045a01fc001007e1bbc3c280590ced017e000838908be227425984c30e6e1cbc0c4405d8076000c1d94059817a13e2024c00500762434024843f121a01240bc8d9e80932434024841c808f00244084037800a00ec3e884af006e168c186815f167e0bbc39480398002102c14c87d1113a1e9c06d80e1016200e4019804702c21b8c155819c80930bb410e403b8002258c002c003027a000401d8003000a0bbc39485a3109601243e8805f102235dc000829b113a1e9c4f08035125e01c45fd80bb07650126002803b120e035c2568003009203ac4088057052219941738a23056e016201dc003027a001401d805f00d6000201dc001000a000c03f84af018a012406b805705221994173800115c6188c41640058002000c1a489cf0f4e22744868907006e04f44258005053220446bb81bd00ba131403b89e113c600d401d825917f624f409983270dd21a9c0ce86e30d7a03dc10d811480ef00044e78003120e00dc09e8005102235dc42581bd069205e439489b100ed01c636f870100022a0400081bd0182319c1c4838c80bb000409e884b037a0a6444e87a7083a0bb44f089e30e5200d401d86a7033a2fec49e87850dc6334404986bd042e0b8201bc9cf0fa201c404c8a010002273c3e88071013200f437582a9095e243444e87a700060d2420e82ed0e520a6c353803703ce096403c86ff00ba1cac19482dd0402085c35e84c109621cf203cc15716162e6c06f4071939e1f442578003109601c40af8c23076501c600089cf10961f4406c89cf00061f4417681ad00db0adc036400580020b2c02b8291000a1dec17583b480d7190c4e4400580020b2c02b829106b61dec17381d48007000c002806b00e2227423585a3003b00042c5801c80e30004001806b08d622743d380050b460c340c082ef0e520a6c356807100f2005404c8d77094a24bc574843108560dac1b9867302721b8c5d1836d05ba03d42a886e880f3000417787291096017c2ba4071920e11ac3e88a011022015c085401d8002189c0b6840518b6007432b825d0bea178c13787e70eb228ec0948c4080d726ac001405f85960322002c9cf1be6000e00282a90006235402f8b850205017e001822511a9000e0008003000a017c00a868d139e238c5cc8d7719da0e2427b890701ae)) (q (ReplayFast.packedGroup 6 0x340038385113a007400d80350021001e00380a9000200241368bfd001a06bc05480070002003c42589150013001c0548001001e212c00480228003001c054800f1096000400580191021002e00180a9001a003c4838013001600bc1d9400b8152241c06b800b09b500060548007001a003c483801310961e9c16182f30e520c1c0188000801b001c054800f121a212c0068811002e00661328019014d005e00180a9000e003c01083d500761ca2006c0a9001e005c42580090152000c007890d0042001c054800f04b6007c471801d0066307401680a9000e000c007889d0f4e009c012800c803f000c15b40178152003c425801f002d008e01c8810803f001c054800f121a008c3d3803d008206aa00bc0a9001e24344258017102202a4007890d0152001c007889d0f4e007c62886bb0d7e1a8c27780a9001e007c44e80c707a200a200bc0a9001e212c0548007003e003c44e87a718a21aec35f80090d4625ba001c0a90005004600b80108043008400840419a020042011c1c50021000600880730001000e00180228017002c08d4005828e001201fc00305fd00f607c8010801b003408f403b8eba000201cc49b000100de2d78000806b07940004033800234f40084031927e0002017cbeb002100b639980108057000c1a14029930e0042013c4c70021009625a8010803f12f4008401d88b2004200dc389000100562c580008023002c00182348017005400180a90046002c008401580060014000800f015221fc44e87a7004624340528dfb002a0fec205801904e62d7c5848355020e05442f98113125206ec1954015800602a40078023077a000400780a9003635dc00a88108037001400780c2802b000c000800f0152008c15b88e3071221fc3d381bd1bd20c3c18885790aee09c451940118112001400583ed0026050c02c80530316147a005c003001e273c43f8011001605ec002800f139e0242005c003001e002a008c0a50009003e00180508017001405280a1139e21fc6fd800b1b72041a005c167092d00160058005032a1a52006c11d000d002e0018007042a032a003c0070002000c1a0887f13f608d2003c00302b90016001846115c6008a001c00300de000c11e8005000e002c0068c7b03dd0036001868100020044003800300160014313800d001e0c3459f8015100a1fdc3bb87fd08e60a6401382ef05b20c740b0804d04a9005600080110006002c00280070c4e0034007830d0b1605ac33f8455003e34fc00a801b10820bbc05982d88037000400386270022000c002800b001a003c33f816b08aa0c3400a80270b1634fc00f8089004a04fc05f85dd059a0a645bb8c871aca0bbc24a82d9007617340e180430e2d0056041805c80230004003800300160014313800d001e0c3459f808904860fb446882ef02d602fc16c87f7078a1ab418e86fd012e07c2007cb3f00061a3c409868102d619fc426845507e602e402d400d801631ec003400b800a002c20e800d03de2ecc3e2400d8002000c00485a301de001c001800b083a00141ac888500222ce2005c001000e000c002868f00561a04121816b001607bc02787b317f6043c057838904ea1f1a005c00100060014121841d02d61a042d18007001619fc0fa400b8002162c005803d0cfe00343bf883710820e2423381e51472314c1ff8136801b1de4444801080171fdc3fe8010800f0004001800d0d0219fc051400580061a0400080050006003433f80a319da1f1c4448479003900160008003001a19fc051841d19da10143e384791896168c0a94003800a04f400380050152000c425800f0016006c00a88d50052238c337890d05de1ca4000838908b2100420c8a691a7a02f40a44017883210ac25b84c9002d00a600282b6802b000400d800b0b16191c425818d056e0fbc00a881101ce01040a080f1133e034c4a2401b801e168c486809100422352005c001001e212c44e87a70092241c4088d77002606f4486802100160adc00d88e313c627841c4826704b200d45fd85770a9e0422010c4cb053e0eca00dc065031a0fbc02281e10109003e000889d061a2434007841d0be6029446a82b711c60e2422c82ed0e521a9c20086bd096a131c00bc6e70e9e006c61240158ee60002007c001109622743d38349009220446bb81bd083a278c4f0826704b200d45fd893f02660c9c15b819d0212238a003c005027a000405487d1000a212c00780a90fa2212c00380050006000415b88e308ce0e240e6879d060a33e41c08450801f235464383b2800f00cc05489070fa2212c003800f0152000c009890d000a1e9c15b88e308ce0152007c0a90fa20014176806d0152001417687290006212c3e88349056e073447184670f3a0c6c18c82b4800f0004054884b0fa20014004881117d20eca002c0010152000c002800701320b04375800f0c8e005c010801501120b040c683ef07da144420b808700c6023407882bb0139008663d890c802f024400080990dd60b0400ac8d50d1a238c1c484590ebd003e0008005000e0b0400a8003031a02a44838013002e00a4010832d024a0de4211828303a61b7400783ef015500a6000868d002606340328691024a0cd419b8357082600c406883ef06260ee41e18a8d0231005e00089070d1a238c1c48013121a1a8404c86eb0552035444e80a5083a) (q (ReplayFast.packedGroup 1 0xc007800d0002191c00380890012002c01f800502ea1b0c07280bf00a614bc20b8063005600dc091400b8152000c00783b30152000c000800f002a) (ReplayFast.packedGroup 0 0x1813d0152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485851 : (runProg 6 (evenMask 217) (s2485851,get4 s2485851 0) p2485851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  intro h26 h28 h36 h58 h64 h74 h82 h94 h100 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u136 := (R Z3393 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2485851 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3988,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1032,Z2025,Z2776⟩,⟨⟨(R Z360 u136 136),Z4077,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1215,Z2252,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z628,Z4159,Z628,Z628⟩,(R u94 (R Z1551 u90 90) 94),Z2401,Z3424⟩,⟨Z797,Z1755,Z2648,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4008,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1101 u18 18) u30 30) u150 150),(R u57 Z2080 57),Z2806⟩,⟨⟨(R u74 Z470 74),Z4099,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u57 Z1248 57),(R u37 Z2290 37),(R u57 Z3106 57)⟩,⟨(R u94 (R u74 Z697 74) 94),Z1569,Z2448,Z3524⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R u36 Z1839 36) u164 164),(R u36 Z2664 36),Z3930⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,(R u71 Z1158 71),Z2177,Z2853⟩,⟨⟨Z515,Z4127,Z515,Z515⟩,Z1426,Z2343,(R u94 Z3204 94)⟩,⟨(R u71 Z742 71),Z1595,(R Z2485 u128 128),Z3699⟩,⟨Z935,(R u101 Z1899 101),(R Z2697 u100 100),Z3949⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4060,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1189,Z2229,Z2904⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4143,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,(R (R Z1472 u30 30) u157 157),Z2368,Z3321⟩,⟨Z772,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2567 u18 18) u58 58) u178 178),Z3822⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u101 Z1934 101),Z2755,Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1056,(R u36 Z2030 36),Z2784⟩,⟨⟨(R u71 Z368 71),Z4087,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1222,Z2261,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R Z646 u69 69),Z4163,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1555,Z2411,Z3441⟩,⟨Z801,(R u36 Z1773 36),Z2652,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4012,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u94 (R u82 Z1119 82) 94),(R (R Z2138 u58 58) u170 170),Z2813⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z4114,(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,Z1341,(R u101 Z2311 101),(R u57 Z3116 57)⟩,⟨(R u7 Z713 7),Z1578,(R (R Z2458 u64 64) u176 176),Z3610⟩,⟨(R u82 Z897 82),(R (R u36 Z1843 36) u164 164),Z2674,Z3934⟩⟩,⟨⟨⟨Z258,Z4046,Z258,Z258⟩,(R u71 Z1167 71),Z2188,Z2860⟩,⟨⟨Z525,Z4131,Z525,Z525⟩,Z1430,Z2347,Z3231⟩,⟨(R u71 Z751 71),Z1606,(R u57 Z2493 57),Z3746⟩,⟨Z945,(R u37 Z1906 37),(R u37 Z2708 37),Z3953⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4064,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1195,Z2233,(R Z2910 u128 128)⟩,⟨⟨Z581,Z4147,Z581,Z581⟩,(R (R Z1499 u89 89) u125 125),Z2374,Z3325⟩,⟨Z776,Z1712,Z2594,Z3854⟩,⟨(R u82 Z997 82),(R u101 Z1940 101),Z2762,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),Z2053,Z2792⟩,⟨⟨Z387,Z4091,Z387,Z387⟩,Z1226,(R Z2270 u100 100),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z4167,(R (R (R Z675 u10 10) u30 30) u142 142),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,Z1559,Z2418,Z3449⟩,⟨Z805,(R u36 Z1819 36),Z2656,Z3922⟩⟩,⟨⟨⟨Z155,Z4016,Z155,Z155⟩,(R u7 Z1135 7),(R (R (R Z2143 u10 10) u58 58) u170 170),Z2829⟩,⟨⟨Z496,Z4118,Z496,Z496⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2332,(R u57 Z3124 57)⟩,⟨(R u7 Z720 7),Z1582,Z2463,Z3645⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u37 (R Z1888 u5 5) 37),Z2680,Z3939⟩⟩,⟨⟨⟨Z265,Z4050,Z265,Z265⟩,(R u71 Z1174 71),(R (R Z2195 u59 59) u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z541,Z4135,Z541,Z541⟩,Z1440,Z2353,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z761,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2511,Z3756⟩,⟨Z964,(R u37 Z1911 37),(R u37 Z2716 37),Z3957⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4069,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1199,(R u36 Z2237 36),(R u57 Z2925 57)⟩,⟨⟨Z597,Z4151,Z597,Z597⟩,(R u94 Z1534 94),Z2382,Z3372⟩,⟨Z782,(R u36 Z1726 36),Z2613,Z3895⟩,⟨(R u82 Z1009 82),(R u37 (R u7 Z1974 7) 37),Z2767,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4001,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1086,(R u57 Z2067 57),Z2796⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4095,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u57 (R u26 Z1239 26) 57),(R u37 Z2281 37),(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188)⟩,⟨(R u94 Z681 94),Z1564,Z2434,Z3501⟩,⟨(R u1 Z827 1),(R u36 Z1833 36),Z2660,Z3926⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4037,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u7 Z1145 7),(R u74 Z2161 74),Z2834⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,(R u123 Z1385 123),Z2339,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z733 71),Z1586,Z2474,Z3666⟩,⟨Z922,(R u101 Z1892 101),Z2688,Z3944⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4056,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1183,(R u36 Z2225 36),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z553,Z4139,Z553,Z553⟩,(R Z1444 u90 90),Z2361,Z3257⟩,⟨Z768,(R u94 Z1643 94),(R (R Z2562 u58 58) u178 178),Z3773⟩,⟨Z976,(R u37 Z1915 37),(R u101 Z2742 101),Z3961⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4073,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1205,(R u36 Z2241 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z606,Z4155,Z606,Z606⟩,(R u94 Z1541 94),Z2389,Z3385⟩,⟨Z790,Z1730,(R (R Z2619 u59 59) u179 179),Z3900⟩,⟨Z1025,(R u101 (R u71 Z2000 71) 101),Z2771,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3989,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1046 u5 5),Z2026,Z2780⟩,⟨⟨(R u71 Z365 71),Z4078,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1217,Z2255,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z635,Z4160,Z635,Z635⟩,(R u94 (R Z1552 u90 90) 94),Z2404,Z3425⟩,⟨Z798,(R (R Z1760 u66 66) u100 100),Z2649,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4009,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1102 u18 18) u30 30) u150 150),Z2086,Z2807⟩,⟨⟨(R u74 Z473 74),Z4100,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u57 Z1250 57),(R u37 Z2291 37),(R u57 Z3110 57)⟩,⟨Z705,Z1571,Z2450,Z3525⟩,⟨(R u65 Z849 65),(R (R u36 Z1840 36) u164 164),Z2665,Z3931⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4043,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u71 Z1161 71),Z2179,Z2855⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,Z1427,Z2344,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u71 Z745 71),Z1600,(R Z2486 u128 128),Z3701⟩,⟨Z938,(R u101 Z1901 101),Z2700,Z3950⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4061,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,Z2230,(R Z2906 u128 128)⟩,⟨⟨(R u74 Z573 74),Z4144,(R u74 Z573 74),(R u74 Z573 74)⟩,(R Z1473 u157 157),Z2369,Z3322⟩,⟨Z773,(R u37 (R u1 Z1678 1) 37),Z2579,Z3823⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R u101 Z1936 101),Z2757,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,Z2031,Z2788⟩,⟨⟨(R u71 Z369 71),Z4088,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1223,Z2262,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z652,Z4164,Z652,Z652⟩,Z1556,Z2412,Z3443⟩,⟨Z802,Z1791,(R u36 Z2653 36),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4013,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 (R u82 Z1120 82) 94),(R (R (R Z2140 u10 10) u58 58) u170 170),Z2815⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4115,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,Z1358,(R (R Z2325 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨(R u7 Z714 7),Z1579,(R (R Z2460 u64 64) u176 176),Z3611⟩,⟨(R u82 Z903 82),(R (R u36 Z1844 36) u164 164),Z2675,Z3936⟩⟩,⟨⟨⟨Z259,Z4047,Z259,Z259⟩,(R u71 Z1169 71),(R (R Z2191 u59 59) u171 171),Z2863⟩,⟨⟨Z529,Z4132,Z529,Z529⟩,Z1437,Z2348,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z754,Z1614,(R u57 Z2497 57),Z3752⟩,⟨Z948,(R u37 Z1907 37),(R u37 Z2710 37),Z3954⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4065,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1196,(R u36 Z2234 36),(R Z2911 u128 128)⟩,⟨⟨(R u74 Z584 74),Z4148,(R u74 Z584 74),(R u74 Z584 74)⟩,(R u94 Z1528 94),Z2375,Z3327⟩,⟨Z777,(R u36 Z1723 36),Z2595,Z3866⟩,⟨(R u82 Z999 82),(R u37 (R u7 Z1962 7) 37),Z2764,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3997,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1074 u69 69),Z2057,Z2793⟩,⟨⟨(R u1 Z398 1),Z4092,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1227,(R Z2273 u100 100),(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R (R Z676 u30 30) u142 142),Z1560,Z2430,Z3469⟩,⟨Z806,(R u36 Z1822 36),(R u36 Z2657 36),Z3923⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4034,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u7 Z1137 7),Z2154,Z2830⟩,⟨⟨Z497,Z4119,Z497,Z497⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2333,Z3129⟩,⟨(R u7 Z722 7),Z1583,Z2466,Z3661⟩,⟨Z917,(R u101 Z1889 101),Z2682,Z3940⟩⟩,⟨⟨⟨Z266,Z4051,Z266,Z266⟩,(R u71 Z1175 71),(R Z2218 u105 105),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z545,Z4136,Z545,Z545⟩,(R Z1441 u90 90),Z2356,(R (R Z3237 u59 59) u191 191)⟩,⟨Z762,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3757⟩,⟨Z966,(R u37 Z1912 37),(R u37 Z2719 37),Z3958⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4070,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1200,(R u36 Z2238 36),(R u57 Z2926 57)⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,(R u94 Z1535 94),Z2383,Z3373⟩,⟨Z783,(R u36 Z1727 36),(R (R Z2615 u59 59) u179 179),Z3896⟩,⟨Z1015,(R u101 (R u71 Z1988 71) 101),Z2768,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z4002,(R (R (R Z61 u10 10) u18 18) u130 130),(R (R (R Z61 u10 10) u18 18) u130 130)⟩,Z1092,(R u57 Z2070 57),Z2797⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4096,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u57 (R u26 Z1242 26) 57),(R u37 Z2284 37),(R u123 Z3086 123)⟩,⟨(R u94 (R u74 Z684 74) 94),Z1565,Z2435,Z3506⟩,⟨(R u1 Z830 1),(R u36 Z1834 36),(R u36 Z2661 36),Z3927⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4039,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u7 Z1146 7),(R (R Z2164 u105 105) u122 122),Z2837⟩,⟨⟨Z509,Z4124,Z509,Z509⟩,(R u123 Z1386 123),Z2340,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z736 71),Z1588,Z2479,Z3668⟩,⟨Z924,(R u101 Z1895 101),Z2691,Z3945⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4057,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1184,Z2226,Z2886⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4140,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,Z1447,Z2365,(R (R Z3261 u125 125) u128 128)⟩,⟨Z769,(R Z1657 u128 128),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3810⟩,⟨Z977,(R Z1931 u166 166),(R (R Z2748 u113 113) u125 125),Z3963⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4074,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1206,Z2242,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z609,Z4156,Z609,Z609⟩,(R u94 Z1542 94),Z2392,Z3386⟩,⟨Z791,Z1731,(R (R Z2620 u59 59) u179 179),Z3901⟩,⟨Z1027,Z2011,Z2772,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3990,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1049 u5 5),(R u36 Z2028 36),Z2781⟩,⟨⟨(R u71 Z366 71),Z4085,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1219,Z2256,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z638,Z4161,Z638,Z638⟩,Z1553,Z2406,Z3427⟩,⟨Z799,(R (R Z1761 u66 66) u100 100),(R u36 Z2650 36),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4010,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 Z1104 94),Z2117,Z2808⟩,⟨⟨(R u74 Z479 74),Z4101,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u57 Z1251 57),(R Z2299 u173 173),(R u57 Z3111 57)⟩,⟨(R u7 Z707 7),Z1572,Z2453,Z3545⟩,⟨(R u82 Z891 82),(R (R u36 Z1841 36) u164 164),(R u36 Z2666 36),Z3932⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4044,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u71 Z1163 71),Z2183,Z2858⟩,⟨⟨Z520,Z4129,Z520,Z520⟩,Z1428,Z2345,Z3211⟩,⟨(R u71 Z748 71),Z1603,(R Z2487 u128 128),Z3706⟩,⟨Z940,(R u101 (R Z1904 u69 69) 101),(R u37 Z2703 37),Z3951⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4062,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,(R u36 Z2231 36),(R Z2907 u128 128)⟩,⟨⟨(R u74 Z574 74),Z4145,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u94 Z1475 94),Z2371,Z3323⟩,⟨Z774,(R u101 (R u65 Z1692 65) 101),(R u82 Z2586 82),Z3824⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z1937 101),Z2758,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,Z2035,Z2790⟩,⟨⟨(R u71 Z370 71),Z4089,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,Z2265,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z667,Z4165,Z667,Z667⟩,Z1557,Z2414,Z3445⟩,⟨Z803,(R Z1813 u100 100),Z2654,Z3920⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,(R u82 Z1121 82),(R (R (R Z2141 u10 10) u58 58) u170 170),Z2817⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4116,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,(R u57 Z3118 57)⟩,⟨(R u7 Z716 7),Z1580,(R (R Z2461 u64 64) u176 176),Z3613⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u37 Z1875 37),Z2677,Z3937⟩⟩,⟨⟨⟨Z261,Z4048,Z261,Z261⟩,(R u71 Z1171 71),(R (R Z2193 u59 59) u171 171),Z2866⟩,⟨⟨Z531,Z4133,Z531,Z531⟩,Z1438,Z2349,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z758,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u57 Z2499 57),Z3753⟩,⟨Z950,(R u37 Z1908 37),(R u37 Z2712 37),Z3955⟩⟩,⟨⟨⟨Z334,Z4066,Z334,Z334⟩,Z1197,Z2235,(R u57 Z2923 57)⟩,⟨⟨(R u74 Z587 74),Z4149,(R u74 Z587 74),(R u74 Z587 74)⟩,(R u94 Z1529 94),Z2377,Z3328⟩,⟨Z778,(R u36 Z1724 36),Z2601,Z3868⟩,⟨(R u82 Z1000 82),(R u37 (R u7 Z1971 7) 37),Z2765,Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3998,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1076,(R Z2059 u100 100),Z2794⟩,⟨⟨(R u1 Z402 1),Z4093,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1228,Z2276,(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),Z1562,Z2432,Z3472⟩,⟨Z811,(R u36 Z1828 36),Z2658,Z3924⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4035,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u7 Z1139 7),(R u74 Z2156 74),Z2832⟩,⟨⟨Z499,Z4121,Z499,Z499⟩,(R u123 Z1374 123),Z2335,Z3158⟩,⟨(R u7 Z723 7),Z1584,Z2470,Z3663⟩,⟨Z919,(R u101 Z1890 101),Z2684,Z3941⟩⟩,⟨⟨⟨Z267,Z4054,Z267,Z267⟩,Z1177,Z2223,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z546,Z4137,Z546,Z546⟩,(R Z1442 u90 90),Z2358,(R u123 Z3255 123)⟩,⟨Z764,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2544,Z3767⟩,⟨Z969,(R u37 Z1913 37),(R Z2722 u181 181),Z3959⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4071,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1201,Z2239,(R u57 Z2927 57)⟩,⟨⟨Z602,Z4153,Z602,Z602⟩,(R u94 Z1536 94),Z2385,Z3382⟩,⟨Z787,(R u36 Z1728 36),(R (R Z2616 u59 59) u179 179),Z3897⟩,⟨Z1021,(R u101 (R u71 Z1997 71) 101),Z2769,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1097 u18 18) u30 30) u150 150),(R u57 Z2074 57),Z2799⟩,⟨⟨(R u65 Z424 65),Z4097,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2285 37),(R u123 Z3087 123)⟩,⟨(R u94 (R u74 Z690 74) 94),Z1566,Z2436,Z3519⟩,⟨(R (R Z833 u18 18) u145 145),(R u36 Z1837 36),Z2662,Z3928⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4040,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1148 7),Z2170,Z2839⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,(R Z1388 u89 89),Z2341,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z739 71),Z1589,(R Z2482 u128 128),Z3670⟩,⟨Z926,(R u101 Z1896 101),(R Z2694 u100 100),Z3946⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4058,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1186,Z2227,Z2888⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4141,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R (R Z1469 u30 30) u157 157),Z2366,Z3318⟩,⟨Z770,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3816⟩,⟨Z980,(R u101 Z1932 101),Z2753,Z3964⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4075,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1212,(R u36 Z2243 36),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z621 u5 5),Z4157,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1546 94),Z2394,Z3388⟩,⟨Z794,Z1732,(R Z2643 u113 113),Z3902⟩,⟨Z1028,(R u36 Z2022 36),Z2773,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3991,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1053,(R u36 Z2029 36),Z2783⟩,⟨⟨(R u71 Z367 71),Z4086,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1221,Z2259,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z641,Z4162,Z641,Z641⟩,Z1554,Z2409,Z3430⟩,⟨Z800,Z1765,Z2651,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4011,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u94 (R u82 Z1113 82) 94),Z2122,Z2811⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4102,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R u57 Z1253 57),(R u101 Z2304 101),(R u57 Z3112 57)⟩,⟨(R u7 Z710 7),Z1577,(R (R Z2456 u64 64) u176 176),Z3550⟩,⟨(R u82 Z894 82),(R (R u36 Z1842 36) u164 164),(R u36 Z2667 36),Z3933⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4045,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u71 Z1165 71),Z2185,Z2859⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,Z1429,Z2346,Z3226⟩,⟨(R u71 Z749 71),Z1605,(R u57 Z2490 57),Z3745⟩,⟨Z943,Z1905,(R u37 Z2706 37),Z3952⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4063,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1194,(R u36 Z2232 36),(R Z2909 u128 128)⟩,⟨⟨Z579,Z4146,Z579,Z579⟩,(R u94 Z1476 94),Z2372,Z3324⟩,⟨Z775,(R u101 (R u65 Z1698 65) 101),(R (R Z2588 u113 113) u122 122),Z3825⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u101 Z1939 101),Z2760,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1070 u69 69),Z2051,Z2791⟩,⟨⟨Z386,Z4090,Z386,Z386⟩,Z1225,Z2268,Z3052⟩,⟨⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z4166,(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,Z1558,Z2415,Z3446⟩,⟨Z804,(R Z1814 u100 100),(R u36 Z2655 36),Z3921⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4015,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u7 Z1132 7),(R (R (R Z2142 u10 10) u58 58) u170 170),Z2824⟩,⟨⟨Z493,Z4117,Z493,Z493⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2330,(R u57 Z3123 57)⟩,⟨(R u7 Z719 7),Z1581,Z2462,Z3635⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u37 Z1876 37),Z2678,Z3938⟩⟩,⟨⟨⟨Z264,Z4049,Z264,Z264⟩,(R u71 Z1172 71),(R (R Z2194 u59 59) u171 171),Z2872⟩,⟨⟨Z540,Z4134,Z540,Z540⟩,Z1439,Z2351,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z759,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3754⟩,⟨Z952,(R u37 Z1910 37),(R u37 Z2714 37),Z3956⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4068,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1198,Z2236,(R u57 Z2924 57)⟩,⟨⟨Z590,Z4150,Z590,Z590⟩,(R u94 Z1530 94),Z2380,Z3353⟩,⟨Z780,(R u36 Z1725 36),Z2607,Z3870⟩,⟨(R u82 Z1008 82),(R u37 (R u7 Z1973 7) 37),Z2766,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1080,(R Z2060 u100 100),Z2795⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4094,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1231,(R u37 Z2278 37),(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1563,Z2433,Z3500⟩,⟨(R u1 Z823 1),(R u36 Z1831 36),(R u36 Z2659 36),Z3925⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,(R u7 Z1141 7),(R u74 Z2158 74),Z2833⟩,⟨⟨Z500,Z4122,Z500,Z500⟩,Z1384,Z2336,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z725 7),Z1585,Z2472,Z3665⟩,⟨Z921,(R u101 Z1891 101),Z2686,Z3943⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4055,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1182,Z2224,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z551,Z4138,Z551,Z551⟩,(R Z1443 u90 90),Z2359,(R u123 Z3256 123)⟩,⟨Z765,(R u94 Z1634 94),Z2553,Z3769⟩,⟨Z970,(R u37 Z1914 37),(R u101 Z2729 101),Z3960⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4072,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1202,(R u36 Z2240 36),(R u57 Z2928 57)⟩,⟨⟨Z605,Z4154,Z605,Z605⟩,(R u94 Z1540 94),Z2388,Z3384⟩,⟨Z788,Z1729,(R (R Z2618 u59 59) u179 179),Z3899⟩,⟨Z1023,(R u101 (R u71 Z1999 71) 101),Z2770,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1098 u18 18) u30 30) u150 150),(R u57 Z2076 57),Z2804⟩,⟨⟨(R u74 Z467 74),Z4098,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2287 37),(R (R Z3104 u122 122) u128 128)⟩,⟨(R u94 (R u74 Z695 74) 94),Z1568,Z2439,Z3521⟩,⟨(R u82 (R u65 Z840 65) 82),(R u36 Z1838 36),(R u36 Z2663 36),Z3929⟩⟩,⟨⟨⟨Z162,Z4041,Z162,Z162⟩,(R u7 Z1149 7),Z2174,Z2841⟩,⟨⟨Z514,Z4126,Z514,Z514⟩,Z1425,Z2342,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z740 71),Z1594,(R Z2484 u128 128),Z3689⟩,⟨Z932,(R u101 Z1898 101),(R Z2696 u100 100),Z3947⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4059,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1187,(R u36 Z2228 36),Z2889⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4142,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1470 u30 30) u157 157),Z2367,Z3319⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2566 u18 18) u58 58) u178 178),Z3820⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R u101 Z1933 101),Z2754,Z3965⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4076,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1213,Z2250,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z625 u5 5),Z4158,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 (R Z1547 u90 90) 94),Z2395,Z3390⟩,⟨Z796,Z1737,Z2647,Z3905⟩,⟨Z1030,(R u36 Z2023 36),Z2774,Z3986⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485851 ok2485851)
