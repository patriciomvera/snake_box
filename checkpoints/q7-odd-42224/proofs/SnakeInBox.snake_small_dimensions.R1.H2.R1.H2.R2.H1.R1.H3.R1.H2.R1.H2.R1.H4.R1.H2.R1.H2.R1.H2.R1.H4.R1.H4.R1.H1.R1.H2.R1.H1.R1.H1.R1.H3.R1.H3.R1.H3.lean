import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (lf 93469629776035) (lf 680003) (lf 16040943787)) (node (node (lf 9887797121270329483268) (lf 1572943) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727112241161) (lf 14027432133) (lf 139104060407996)) (node (lf 99516071190661) (lf 12819226795) (lf 53332287332377) (lf 3490077)) (node (lf 120409073868947) (lf 94905178115550791936065562) (lf 6913040483) (lf 3244363))) (node (node (node (lf 2483101701) (lf 13422878792) (lf 2483101701) (lf 2483101701)) (lf 95119098552483) (lf 125907840344261) (lf 139104127393965)) (node (node (lf 5435957261) (lf 2064579) (lf 5435957261) (lf 5435957261)) (lf 1044931881915941000) (lf 1958095) (lf 16980385985)) (node (lf 47830433718291) (lf 97318390276241) (lf 136904298930329) (lf 3408169)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 130307766132901) (lf 3490135))) (node (node (node (lf 319495) (lf 139648178307096) (lf 319495) (lf 319495)) (lf 6641602578041397330052) (lf 8486430125394151096454) (lf 7047094321)) (node (node (lf 1812127763) (lf 16913186902) (lf 1812127763) (lf 1812127763)) (lf 1053937981860438178) (lf 1744981) (lf 3514795)) (node (lf 100615985488019) (lf 33538930286613) (lf 53332555767885) (lf 3506485)) (node (lf 10671579287) (lf 103915996946589) (lf 16040927463) (lf 3309923))) (node (node (node (lf 110510650499205) (lf 16912842796) (lf 110510650499205) (lf 110510650499205)) (lf 100616656707747) (lf 7969930299079227113608) (lf 2089191)) (node (lf 29138736029701) (lf 8707709976289488486564) (lf 990910679573102740) (lf 3211543)) (node (lf 1269787) (lf 34638307581975) (lf 69825498701911) (lf 3277119)) (node (lf 106113677910173) (lf 106115691372719) (lf 136904835915977) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 55528088969251) (lf 1613893) (lf 7315742765)) (node (node (lf 112711552966797) (lf 15033958496) (lf 112711552966797) (lf 112711552966797)) (lf 89464347826474012186542088) (lf 15906480325) (lf 69826438225983)) (node (lf 117108525670533) (lf 1450033) (lf 119311441764553) (lf 3522847)) (node (lf 51129505521691) (lf 104466222637226) (lf 6913024035) (lf 3457357))) (node (node (node (lf 4630814725) (lf 2031751) (lf 4630814725) (lf 4630814725)) (lf 125905692565667) (lf 125908377247941) (lf 7449960551)) (node (node (lf 5436088337) (lf 16913072200) (lf 5436088337) (lf 5436088337)) (lf 58827831877675) (lf 6510223433) (lf 3162371)) (node (lf 30238650327059) (lf 3691421747) (lf 9150593986187843141784) (lf 3522857)) (node (lf 4228128799) (lf 103916399665325) (lf 129757943210148) (lf 3391835))) (node (node (node (lf 1368199) (lf 13892812828) (lf 1368199) (lf 1368199)) (lf 8412526040113757855876) (lf 40136939708425) (lf 1657384043480219696)) (node (node (lf 10403111059) (lf 16644866148) (lf 10403111059) (lf 10403111059)) (lf 33538393350187) (lf 51132995510293) (lf 3227913)) (node (lf 31338296188951) (lf 11363446580124630417428) (lf 139103053766869) (lf 3424567)) (node (lf 14966841503) (lf 9298023808193998979228) (lf 57731273498697) (lf 3457381))) (node (node (node (lf 92919001391241) (lf 139650057355316) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 12175328519692063703106) (lf 1761463)) (node (lf 46731190509573) (lf 1433647) (lf 12617996333166656897046) (lf 3408153)) (node (lf 50029859659795) (lf 11437260579666835849238) (lf 69825364418591) (lf 3342661)) (node (lf 106113677893777) (lf 105015911309471) (lf 136904835899561) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 24741763391493) (lf 46734143692805) (lf 7315497005)) (node (node (lf 1302673) (lf 2064576) (lf 1302673) (lf 1302673)) (lf 92919941079177) (lf 15906480269) (lf 1720444884026638398)) (node (lf 7822122132367603810436) (lf 3288703017) (lf 119311441666201) (lf 3359011)) (node (lf 85837127537679366701088780) (lf 104466155389082) (lf 57731139018789) (lf 3424597))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 8412670172895966150788) (lf 8523735087)) (node (node (lf 11879456909) (lf 2064591) (lf 11879456909) (lf 11879456909)) (lf 10994736881380318601250) (lf 1008921229322191048) (lf 3252619)) (node (lf 84023517438318590189256710) (lf 3959873587) (lf 6376087579) (lf 3440941)) (node (lf 6375596059) (lf 139100906021037) (lf 1892455) (lf 3375457))) (node (node (node (lf 40133852209157) (lf 109962437656616) (lf 40133852209157) (lf 40133852209157)) (lf 30239724216359) (lf 99135754527527676485877828) (lf 811091)) (node (node (lf 29138736029715) (lf 2064632) (lf 29138736029715) (lf 29138736029715)) (lf 90673421184014633310388236) (lf 12544200348022960848916) (lf 3326221)) (node (lf 84628054252200188107210760) (lf 12617949332) (lf 139103053717709) (lf 3359035)) (node (lf 53328528793629) (lf 69823216705567) (lf 57731273269289) (lf 3408231))) (node (node (node (lf 6198790635083801870468) (lf 16912924726) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486285992611741450374) (lf 1925315) (lf 8523833435)) (node (lf 99516071190675) (lf 4228243499) (lf 1777753) (lf 3522841)) (node (lf 102815008792731) (lf 104465886920854) (lf 53332690051161) (lf 3342663)) (node (lf 8265006124671624741008) (lf 9371810785588483047582) (lf 1117020816129425576) (lf 3506545)))) (node (node (node (node (lf 873787397950718084) (lf 12214255623) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528088969221) (lf 55531042021381) (lf 139104127639725)) (node (node (lf 1695903) (lf 15301640259) (lf 1695903) (lf 1695903)) (lf 1044931881915957412) (lf 909391) (lf 17114800353)) (node (lf 7822230220957885309060) (lf 97318524526761) (lf 136903762026697) (lf 3227943)) (node (lf 121506572230805) (lf 33539064438813) (lf 13134550210374361710628) (lf 3359063))) (node (node (node (lf 13221798021) (lf 117657945423896) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 98531217785703672605851654) (lf 7449976881)) (node (node (lf 14027202705) (lf 16913170516) (lf 14027202705) (lf 14027202705)) (lf 129205167038635) (lf 5704933395) (lf 3326211)) (node (lf 118207768879251) (lf 3959840787) (lf 1810525) (lf 3375413)) (node (lf 86441664369572614550798358) (lf 139101174472885) (lf 13208364209916567371846) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 16912810024) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 128106595131529) (lf 2089209)) (node (lf 46732801122323) (lf 130303739125901) (lf 120960776315076) (lf 3260687)) (node (lf 972865490711134356) (lf 1499191) (lf 8265136760400524181660) (lf 3195197)) (node (lf 53328528777233) (lf 106115691405495) (lf 7047028777) (lf 3539303))) (node (node (node (lf 24740957888517) (lf 16912957498) (lf 24740957888517) (lf 24740957888517)) (lf 22542605918217) (lf 5436448781) (lf 16980484317)) (node (lf 117110136283283) (lf 7449600047) (lf 53332287348809) (lf 3326235)) (node (lf 120409073885339) (lf 31339638497305) (lf 12986944728738600517712) (lf 3457353)) (node (lf 87650737709102135901454371) (lf 12953460897) (lf 7315742763) (lf 3424627))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (lf 1351717) (lf 811075) (lf 130857723322538)) (node (node (lf 86321394720901) (lf 1695936) (lf 86321394720901) (lf 86321394720901)) (lf 57727112224777) (lf 14832771277) (lf 2089087)) (node (lf 117108257235077) (lf 16040452267) (lf 48933972287513) (lf 3522845)) (node (lf 981871590655615122) (lf 94905178124557991190806554) (lf 7181475939) (lf 3260747))) (node (node (node (lf 4630585349) (lf 1695879) (lf 4630585349) (lf 4630585349)) (lf 99517145063587) (lf 125908377215173) (lf 1067481769849749676)) (node (node (lf 2214731785) (lf 117661166649416) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 1712209) (lf 16711950529)) (node (lf 30238650343447) (lf 106114751766673) (lf 136903761928345) (lf 3424553)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 128108474179749) (lf 3539287))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (lf 8412526040113757855906) (lf 8486466157489704943750) (lf 1657385143260479568)) (node (node (lf 82814444134824463330082835) (lf 16644833376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1053944579064430763) (lf 51132995625029) (lf 3547567)) (node (lf 7895918115861830975622) (lf 93089501971846011145191444) (lf 53332555767837) (lf 3522869)) (node (lf 12819095707) (lf 139100905971885) (lf 1071984270166769830) (lf 3375461))) (node (node (node (lf 92919001325701) (lf 12886376500) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 8560226109437932765320) (lf 2089143)) (node (lf 46730922074117) (lf 8707709976289488486540) (lf 1761367) (lf 3227927)) (node (lf 32437673631771) (lf 11437260579666835947558) (lf 53332690001951) (lf 3350935)) (node (lf 106113677910169) (lf 106115691372703) (lf 136904835915945) (lf 3539307)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 29140078338083) (lf 46734412161093) (lf 59930565189677)) (node (node (lf 918820095555379332) (lf 15302393956) (lf 918820095555379332) (lf 918820095555379332)) (lf 89464347826477860678582280) (lf 13758931085) (lf 1720444884832075870)) (node (lf 117110136348821) (lf 3288719405) (lf 136903762043093) (lf 3178785)) (node (lf 15944730714125) (lf 104466222637210) (lf 106993846205060452603936802) (lf 3277139))) (node (node (node (lf 10000343173) (lf 2064391) (lf 10000343173) (lf 10000343173)) (lf 125906229436579) (lf 125908377182341) (lf 8523735147)) (node (node (lf 5436219409) (lf 2031695) (lf 5436219409) (lf 5436219409)) (lf 10994520702001000833058) (lf 53331750363153) (lf 3187075)) (node (lf 47832446984211) (lf 3959857203) (lf 9150593986187708924056) (lf 3195179)) (node (lf 6375612447) (lf 103916399665309) (lf 127558718357668) (lf 3490139))) (node (node (node (lf 1630343) (lf 16644276252) (lf 1630343) (lf 1630343)) (lf 1368103) (lf 57729796874311) (lf 1007715)) (node (node (lf 84672462880915) (lf 16913301604) (lf 84672462880915) (lf 84672462880915)) (lf 24741897609229) (lf 12544200349672429731908) (lf 3326217)) (node (lf 31338296188949) (lf 11363464594523139899412) (lf 121510733455517) (lf 3473719)) (node (lf 8191210140627843104918) (lf 1564735) (lf 57731273498665) (lf 3506533))) (node (node (node (lf 110511187435657) (lf 12886392886) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298467) (lf 1794253) (lf 1144050660230742198)) (node (lf 46732801187861) (lf 3288719399) (lf 12617969311018801217558) (lf 3424537)) (node (lf 50031738740763) (lf 11437260579116744491030) (lf 122610245099679) (lf 3211591)) (node (lf 106113677861009) (lf 140200551866551) (lf 128108474212521) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 55528357437477) (lf 55530236715013) (lf 59930162339885)) (node (node (lf 1433745) (lf 17047224446) (lf 1433745) (lf 1433745)) (lf 128104447402149) (lf 663631) (lf 14093884496544365527102)) (node (lf 7822230220957885309074) (lf 3288702993) (lf 136903762043033) (lf 3506467)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 59930162274341) (lf 3473749))) (node (node (node (lf 13221601413) (lf 102264782405656) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 1630279) (lf 69826438324327)) (node (node (lf 11879456905) (lf 117661971955796) (lf 11879456905) (lf 11879456905)) (lf 102816082665643) (lf 1008921229322190992) (lf 3260675)) (node (lf 84023517546408279781031942) (lf 3691405347) (lf 104576584825608357357961242) (lf 3457325)) (node (lf 4228112407) (lf 139100906021021) (lf 57731273482311) (lf 3408225))) (node (node (node (lf 40134925950981) (lf 125355600674856) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 99135754527527676485877768) (lf 811059)) (node (node (lf 46730922074131) (lf 17047683198) (lf 46730922074131) (lf 46730922074131)) (lf 90673421238057828838834188) (lf 12544200349672429617172) (lf 3162383)) (node (lf 84628054252200188107194376) (lf 12148048020) (lf 121510330736797) (lf 3391803)) (node (lf 53328528793625) (lf 69823216672815) (lf 7047258185) (lf 3424615))) (node (node (node (lf 7379382255801213173892) (lf 139650191573046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707295297670) (lf 1925339) (lf 8523833403)) (node (lf 117108257235091) (lf 7449468971) (lf 53332287348821) (lf 3195163)) (node (lf 120407194837147) (lf 31339772813353) (lf 53332690051105) (lf 3375433)) (node (lf 1335331) (lf 9371806279240076607646) (lf 1117020816129196200) (lf 3539313)))) (node (node (node (node (lf 1089541) (lf 1572871) (lf 1089541) (lf 1089541)) (lf 29140078338053) (lf 97926090784102505085681668) (lf 139104127590605)) (node (node (lf 927837191354318982) (lf 2031683) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560081976655523119240) (lf 1712335) (lf 17114800321)) (node (lf 1237015) (lf 106114751783085) (lf 119311307448473) (lf 3309863)) (node (lf 6936696433977169445004) (lf 33538661785629) (lf 13134568224772871192612) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 123155503644696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229502117) (lf 98531217821735768159698950) (lf 7449944145)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082649251) (lf 6107619411) (lf 3350935)) (node (lf 100615985504407) (lf 1482805) (lf 53332555817045) (lf 3391797)) (node (lf 10805829787) (lf 106115557073053) (lf 13208364209916567371814) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 139649252048936) (lf 40134926082057) (lf 40134926082057)) (lf 88859811084653856798556166) (lf 128107668971721) (lf 2040039)) (node (lf 15944596496389) (lf 130304007577765) (lf 120960776315028) (lf 3293455)) (node (lf 972861642219094152) (lf 34638441930791) (lf 1826911) (lf 3244349)) (node (lf 53328528744465) (lf 106115691405487) (lf 136904835916005) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 1572931) (lf 42334217805837) (lf 42334217805837)) (lf 57727112241189) (lf 6241755205) (lf 16980484285)) (node (lf 86321931657349) (lf 11879702699) (lf 53332287348761) (lf 3375389)) (node (lf 102815008776339) (lf 1531963) (lf 12986944728738600517664) (lf 3490121)) (node (lf 11208532131) (lf 869299194305052832) (lf 7449960547) (lf 3506547))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391523) (lf 1614019) (lf 1941613)) (node (node (lf 95118293082253) (lf 14228652116) (lf 95118293082253) (lf 95118293082253)) (lf 89464347826477860678582308) (lf 15906513101) (lf 69827243663455)) (node (lf 117110136316053) (lf 12819226791) (lf 53332287234073) (lf 3359007)) (node (lf 981886983952621714) (lf 105015911211163) (lf 6778806307) (lf 3293515))) (node (node (node (lf 4630618117) (lf 14362402902) (lf 4630618117) (lf 4630618117)) (lf 125905424130211) (lf 117111478853765) (lf 1135037413930401964)) (node (node (lf 3288473609) (lf 125357748158536) (lf 3288473609) (lf 3288473609)) (lf 32438747504683) (lf 53331750395977) (lf 139654890193120)) (node (lf 47830836387863) (lf 106114751733905) (lf 9150593986187843240136) (lf 3457321)) (node (lf 1302559) (lf 106115557187741) (lf 130307497435301) (lf 3342681))) (node (node (node (lf 1122439) (lf 12886179868) (lf 1122439) (lf 1122439)) (lf 8412526037914533249156) (lf 1646665) (lf 1657385143260479536)) (node (node (lf 10134659219) (lf 16913268832) (lf 10134659219) (lf 10134659219)) (lf 1053944579064422562) (lf 46734814781461) (lf 3178761)) (node (lf 7896026205551422750854) (lf 11363464596172608782372) (lf 53332555702301) (lf 3359031)) (node (lf 12819095703) (lf 139100905971869) (lf 1908841) (lf 3391845))) (node (node (node (lf 110511187370117) (lf 16644472884) (lf 110511187370117) (lf 110511187370117)) (lf 100617059377319) (lf 8560262138234951729288) (lf 1892567)) (node (lf 46732801155093) (lf 8707709974640019669132) (lf 47834326425623) (lf 3326231)) (node (lf 32437539397651) (lf 11437260579666835947542) (lf 69825498701855) (lf 3547567)) (node (lf 88521223381137) (lf 140200686117047) (lf 128108608430249) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 55528894275619) (lf 55530505183301) (lf 7315693645)) (node (node (lf 918828891648401540) (lf 15436611686) (lf 918828891648401540) (lf 918828891648401540)) (lf 89464347826477860678565896) (lf 15906611405) (lf 1720444884832075838)) (node (lf 117110136283269) (lf 3288719401) (lf 119311441764505) (lf 3277089)) (node (lf 33537319477269) (lf 855787295844155546) (lf 1876069) (lf 3375445))) (node (node (node (lf 11074084997) (lf 2064519) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 7822338331541218279556) (lf 8523735143)) (node (node (lf 9731940489) (lf 2031823) (lf 9731940489) (lf 9731940489)) (lf 10994736874783114616866) (lf 6510223377) (lf 3195139)) (node (lf 47832447049751) (lf 3557187619) (lf 1794139) (lf 3244331)) (node (lf 2080595991) (lf 139100906021045) (lf 129757741613220) (lf 3539291))) (node (node (node (lf 1122313) (lf 16912711708) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 44535120453641) (lf 1007699)) (node (node (lf 1220629) (lf 16644882534) (lf 1220629) (lf 1220629)) (lf 59927477755949) (lf 12544200349672429731860) (lf 3178765)) (node (lf 84628054252200188107210772) (lf 11363464596172608667668) (lf 139103053766813) (lf 3506487)) (node (lf 1318945) (lf 69823216705591) (lf 7047274569) (lf 3539301))) (node (node (node (lf 110512261177481) (lf 109963377180726) (lf 110512261177481) (lf 110512261177481)) (lf 127005875364007) (lf 1925325) (lf 2040041)) (node (lf 46732801122309) (lf 4228259887) (lf 12617996333166656798742) (lf 3473689)) (node (lf 10404368998033204142098) (lf 12819292327) (lf 9371954918370892693662) (lf 3227975)) (node (lf 123708011454617) (lf 140200551866543) (lf 136904835670185) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 29139809902597) (lf 55531042086981) (lf 139104127639781)) (node (node (lf 1302663) (lf 13423370312) (lf 1302663) (lf 1302663)) (lf 128104984289447) (lf 647239) (lf 17114833145)) (node (lf 7822230218758660702340) (lf 3288670225) (lf 123709622493385) (lf 3162407)) (node (lf 85837127663780156267462668) (lf 33539064504365) (lf 13134568226422340206660) (lf 3490133))) (node (node (node (lf 11074183301) (lf 12886147096) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 56630687899719) (lf 1144045712696787118)) (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (lf 102815948431523) (lf 5839167571) (lf 3285391)) (node (lf 87421443301523) (lf 3691405331) (lf 14832853147) (lf 3522861)) (node (lf 6375596055) (lf 106115557138605) (lf 61029808365639) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 126455112319016) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 99135754527527676485861384) (lf 679987)) (node (node (lf 29139004465171) (lf 17047715966) (lf 29139004465171) (lf 29139004465171)) (lf 90673421238059478307602444) (lf 121510599237829) (lf 3211535)) (node (lf 119307817394327) (lf 103366241058964) (lf 139103053717661) (lf 3440955)) (node (lf 18143888220177) (lf 69823216672799) (lf 7047258153) (lf 3457383))) (node (node (node (lf 1155085) (lf 12886425658) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 1053962173398220994) (lf 8255266875)) (node (lf 99516339626131) (lf 4228243495) (lf 48934106603593) (lf 3244315)) (node (lf 102814874558611) (lf 31339772813337) (lf 53332555735073) (lf 3408201)) (node (lf 2617548835) (lf 12953575601) (lf 1925227) (lf 3359091)))) (node (node (node (node (lf 872488965) (lf 1572999) (lf 872488965) (lf 872488965)) (lf 55528894341157) (lf 97926681079912863791333380) (lf 139104127590573)) (node (node (lf 1187857) (lf 2031811) (lf 1187857) (lf 1187857)) (lf 1044928033423917192) (lf 1695943) (lf 16980582625)) (node (lf 17044108140563) (lf 106114751783081) (lf 136903762026649) (lf 3326247)) (node (lf 8117414157133615939732) (lf 1423171021246464044) (lf 13134568226422339960868) (lf 3424599))) (node (node (node (lf 73735) (lf 16644243480) (lf 73735) (lf 73735)) (lf 125905692565637) (lf 127008023060679) (lf 7449747505)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 129205167055019) (lf 5839151123) (lf 3449251)) (node (lf 118208171548823) (lf 33538661834789) (lf 53332555816989) (lf 3424565)) (node (lf 10805829783) (lf 139101174472877) (lf 13208337187768711561254) (lf 3539297))) (node (node (node (lf 79791760533807327459983364) (lf 12886310956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88859811120685952352403462) (lf 128107668906121) (lf 2040023)) (node (lf 29139004497941) (lf 130303739076749) (lf 118761551593620) (lf 3326223)) (node (lf 972865490711134344) (lf 34638441930775) (lf 53332690034775) (lf 3277117)) (node (lf 10625473221738958618640) (lf 106115691405471) (lf 128108608659657) (lf 3391851))) (node (node (node (lf 9887652997286160605188) (lf 1597632) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 26940786663433) (lf 5167947789) (lf 16980353213)) (node (lf 99516339658901) (lf 12819243183) (lf 48934106505241) (lf 3391773)) (node (lf 120407194820755) (lf 94905178124558541550665770) (lf 12986944728738332016672) (lf 3162443)) (node (lf 11476967587) (lf 565315) (lf 109412288176133265261609002) (lf 3539315))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 29139809902627) (lf 1630403) (lf 7315742821)) (node (node (lf 95118293049477) (lf 14362869846) (lf 95118293049477) (lf 95118293049477)) (lf 89464347790445215167578120) (lf 14832738501) (lf 69827243663423)) (node (lf 99516339626117) (lf 16040583343) (lf 12691792317210438467608) (lf 3440927)) (node (lf 1286173) (lf 855787295844155546) (lf 7181492323) (lf 3342667))) (node (node (node (lf 2483200005) (lf 2031623) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 125907571875973) (lf 1957999)) (node (node (lf 5435957257) (lf 16644636744) (lf 5435957257) (lf 5435957257)) (lf 32438613270563) (lf 6510223437) (lf 139654889996480)) (node (lf 47832447000599) (lf 864788446912544912) (lf 9150593986187843240088) (lf 3506473)) (node (lf 2214846487) (lf 139101174472891) (lf 129757943210180) (lf 3359067))) (node (node (node (lf 1237127) (lf 13087506460) (lf 1237127) (lf 1237127)) (lf 8412526040113556504708) (lf 44535120453701) (lf 1657385142991847472)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (lf 1417261) (lf 48933972254741) (lf 3211529)) (node (lf 1253401) (lf 11363464596172608782356) (lf 123709890978005) (lf 3408183)) (node (lf 14966579351) (lf 139100905906333) (lf 7047274597) (lf 3424613))) (node (node (node (lf 110512261111941) (lf 16912908340) (lf 110512261111941) (lf 110512261111941)) (lf 127005338443943) (lf 8560262142083443769480) (lf 1892535)) (node (lf 29139004465157) (lf 8707709976289488437388) (lf 12617996333166656897094) (lf 3375385)) (node (lf 50031738724379) (lf 11437233557518980268054) (lf 69825364451415) (lf 3178821)) (node (lf 106113677893785) (lf 105015911309487) (lf 136904835899593) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 55531042054213) (lf 7315693613)) (node (node (lf 9961593105864873607174) (lf 2031808) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318121824421) (lf 14832738445) (lf 1720444884831944766)) (node (lf 6641530511650192507012) (lf 26941055115281) (lf 136904298930391) (lf 3326241)) (node (lf 51131384569877) (lf 103366643761306) (lf 55531981545509) (lf 3391829))) (node (node (node (lf 10000375941) (lf 92369177608216) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 8412634141899923931268) (lf 7449927727)) (node (node (lf 10805715085) (lf 2064463) (lf 10805715085) (lf 10805715085)) (lf 10994736881380318609451) (lf 114912724066449) (lf 3227907)) (node (lf 84022336846697872777953286) (lf 3557187603) (lf 6376104027) (lf 3309867)) (node (lf 4228112411) (lf 103916399599773) (lf 1062977070777794724) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 12886278184) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 48933166948361) (lf 1007667)) (node (node (lf 15944596496403) (lf 16913317990) (lf 15944596496403) (lf 15944596496403)) (lf 90673421238059478307651620) (lf 12544182333624451366932) (lf 3260685)) (node (lf 84628054252196339615170568) (lf 12617949348) (lf 139103322218709) (lf 3522871)) (node (lf 18144022470681) (lf 69823216705583) (lf 7047274537) (lf 3359079))) (node (node (node (lf 110512261243017) (lf 16644489270) (lf 110512261243017) (lf 110512261243017)) (lf 6715398561535624495238) (lf 1794243) (lf 8523833451)) (node (lf 86321931657363) (lf 7449485359) (lf 999917878962077846) (lf 3490073)) (node (lf 10404369013426501148690) (lf 12819292311) (lf 1843297) (lf 3293511)) (node (lf 8264866511433774596240) (lf 140200551866527) (lf 1117020816129425608) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 10470088732) (lf 1597603) (lf 1597603)) (lf 55528894308389) (lf 55530505150469) (lf 130307900350637)) (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 792726454291169416) (lf 778319) (lf 17114833089)) (node (lf 7822230220957683957892) (lf 11215841098488869093392) (lf 136904298930389) (lf 3211559)) (node (lf 85837127663781805736230924) (lf 33539064504349) (lf 13134568226422340206628) (lf 3539285))) (node (node (node (lf 13221666949) (lf 116558433779736) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 98530627489893313900199942) (lf 1144045712428351662)) (node (node (lf 14027071633) (lf 16644735060) (lf 14027071633) (lf 14027071633)) (lf 129204227498147) (lf 6107603027) (lf 3293443)) (node (lf 100615582834835) (lf 3959840803) (lf 122060556427418) (lf 3178801)) (node (lf 6375858207) (lf 106115557138589) (lf 56631493189671) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 16644374568) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137507) (lf 128107668906181) (lf 1666398938913718322)) (node (lf 46731190509587) (lf 130303739125925) (lf 121510330671253) (lf 3244303)) (node (lf 720660063086346376) (lf 103366241058964) (lf 139103053652125) (lf 3522875)) (node (lf 53328528777241) (lf 11732412989545260630046) (lf 57731139051561) (lf 3506535))) (node (node (node (lf 24740957921293) (lf 16644522042) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663461) (lf 6241787981) (lf 8255135803)) (node (lf 117108525670547) (lf 7449468967) (lf 48934106603545) (lf 3277083)) (node (lf 120407060603027) (lf 31339772715033) (lf 53332287299617) (lf 3424585)) (node (lf 2885984291) (lf 12953575585) (lf 7449976939) (lf 3391859)))) (node (node (node (node (lf 1409359877) (lf 1597575) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 117111747322053) (lf 130307497500845)) (node (node (lf 1140957193) (lf 2064451) (lf 1140957193) (lf 1140957193)) (lf 1044931881915957384) (lf 1827023) (lf 16980582593)) (node (lf 30238247673875) (lf 106114751766697) (lf 123709622395033) (lf 3375401)) (node (lf 8117414157133615939724) (lf 1423171021246398492) (lf 130307766132933) (lf 3473751))) (node (node (node (lf 188423) (lf 16912678936) (lf 188423) (lf 188423)) (lf 125906229436549) (lf 7896134315035445444742) (lf 7315529777)) (node (node (lf 1543675923) (lf 16644751446) (lf 1543675923) (lf 1543675923)) (lf 129205167022243) (lf 102157552558725185994768402) (lf 3482023)) (node (lf 118209782161559) (lf 33538930286629) (lf 51133398294557) (lf 3473717)) (node (lf 12819112095) (lf 139101174472861) (lf 13208364209916567142438) (lf 3228003))) (node (node (node (lf 79791760605864921497911300) (lf 16644407340) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 96218610196643) (lf 8560262142083443769540) (lf 2039991)) (node (lf 46731190542357) (lf 6936768500368374268044) (lf 120960574849172) (lf 3490067)) (node (lf 972865490711117960) (lf 34638307680295) (lf 69825498701915) (lf 3326269)) (node (lf 10625756950164884652048) (lf 140200686117051) (lf 128108608659625) (lf 3457387))) (node (node (node (lf 9887797112474236461060) (lf 13423345736) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57728185999399) (lf 100344827939109294114897932) (lf 139104127525053)) (node (lf 117108525703317) (lf 11745452199) (lf 53332287332425) (lf 3440925)) (node (lf 120409073901723) (lf 94905178124558541550665754) (lf 12986944727638820388896) (lf 3195211)) (node (lf 11476983971) (lf 581699) (lf 15906726059) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c2594143893612c2023c0470285051602381448c6b0bfc47c4271809209c2137c04904dd09ce0248272885f101421744a1894218d22b6c4a10c6d127e24f856c8887101c221443f880e10fa220c407088106660cc89aa94ab18b44cc4a53896a049c27446d98db2023a4cfc005133e1b823b0c68d0c8a0c343458645036e0c541ebc76107ad1ab6356800494a31d4c403880c8eaf1d943ab475190161d42527c6530b2d1fd640587f4949b0ad41c44a4b826a032a357c16d000a1abc37a495392a60d1a524c48d091e0b8a523c2b9071115a62b485671259291626284ca888f15e422384e68e17023c0ee86d310061c2a521c2550c5a16fa3b0c761011d1b663f286d894830ca44db4a3f810a066a51ec3490e4a0a1251dc3cb0711131632884c50b3128e625a84cc946b10cc51a4a37890e120c22f43e187c60f8404d4a358812117a47ec32911f925461928950946704fc0ae4a3180d202ea517c3a5071528b625a84ea945701341444a29846e16a2513c221056a0b7a512c2b504011aa640186a90009288e17586449443049c0a74a1f80de0a7a364c7ff0d911e7609381d709d215ec35ec6bd0f3928761a3890b0999286e2aa84de8f0f1e1c2344a1987520d5250bc2170baa0a3250ac1530e760d1a509c6050d0128461948366941f142426d4a0d8a9214da505c4ab08a528261b8829106a5281e3da857e940b12b405286489407148c2f6806f08c928062c3858911c927fe32684cc93fb048c08f88f093f7085c4fcc3290691275e20789d693ef0d244a9c65509991c964a9872493eb049c1b2438782e20e1a39bc3230636026a18bc3170e6e023a4f9c1d70afd1bae37588010f6a276e28289da93e30ed41a749c58a0a2712378c8010dd51b0e36186f08dab1b5404743438656085c1bc834313df1cec0a949ed886a27ae2c085b893d30ee44f3c10506a123b6476834a93cb042c1a846bf8d7e1c924f1c2fb05851c8e400872293c308d41a749df84760d524eec0df1389276e254857e8f031e0423449d982a61c943f786ec93af16042ca49d58ae605324e9c40f0ba616724e0c0c91381274607589cf8a86272a4e6c5990ca2133a4e5c4ff081e134a4e4c8d30d3e224a4e2c1d71389271e28189c580b6054a4e1c5df0b511e0e07284ce8423084414646b588d21ad43c149c183820612377c7bb0ddd26fe21385aa93770e544dd49bd87620ae417249bb865623f24d1c5df134526e62ec84a908a526de12a8362936b177c14c49b38b96095414249b184aa174414449af8a92137a4d6c0e506991e66405879884930f641c542438486002c12449ab818e14d40c149a987420d3a3b0c6d90fca1d824d3c4230bba16aa4d2c237085616aa4d1c2250b512026404880b0e711df608184dc8d571aac3be8468934318b42b08690933f2014356499d895a19224cdc4b509d109a61258269119a26662c085ba932f19cc1be49958c9e1a3a4c9c8ed06892646432821711911e464008790930b0c7c4c2498f879a0d924c6c3e7013605c41f4838a87cf0acc1f3498b863a0fec4c4c305053d1dfe21185a68e0318b432146c18efe11a21f3c3e707110fbe360870087db0fb41f7809a930f0f34449498584420a5a4c1c2b5071d260607f86e58aaa136a35dc6e508d21aec3c3497f85760e224adc3db12b525de2b0868e837706ec0dfc38b071e06fc4bb497d92ca2222499c69f107d07ee14f81fb05411f3e49987ce92f7242c267497992160d2a4bbc301013525d6025896892e70f0c113835492e308ec4b7c61d0b5125b6113896a8dfb201c37e496b87860d3a4b4c65b0cba110a4b3c4230b55259634e889092c7098414b49618032257e202840708c92576476859889230b7c17084910115256e1ee809a8f931f243f7879292af09944ab495984c20dc24abc3e106e1255618e8265053d254e35f873e8e071b0c38147338fde1cca4a8c31d0135253e324859d129b1fa43e2c8070f89252e150829f03f6091a4a4c223069d10c62338465090210c235ec6bd0f69251e25a84ce928b1b84379c8050de5250e1dc8350925715fc3c7c92b0f1d25060788350927f146c079815a8e572014395493d8a46146c45b47c790021f1a49dc86310ce1a7c43249398a46144445f49378d1624d648e87b09267202c3f34931879a1a3a497c14d0e8b1d1440586e6925b023c23486d5100a1dfa3dcc7bb0f7124ae40387b2925319143458927923a1f9a492c0f906a1248e33d834e8fa720043e9474f8d861d3a490c5e90b51247e3e1891d9016202248dc7d31002203a48cc5610af5245e2aa8680922b203c3a4c8010e91244e45489118d3e21fa487c80f121b20043ce47438d861d0a39dc73b100e1ba2485c7950e81242607984da920f080c15047f58fea195a482c08f00be1b4c40186c49207042c1aa49018b76194c1b348ff8ee21b7604786bb0db923f6107834491f708741a248f983fe09ca47bc2170689228e28988a28f2b1b043ca48f590161f3a479c80b0e8923c6002808f0d5a201436a46b1800a1abe35886ae91df165c476c73f11d71fbc3e448e986520d1a473c8070f1d239600284690d5e1ffc3c0473d8d7a1cf2471c179071d2386403873a8e6f1b4c401873691bf0ed4116834e91bb07f4160847188e2006246dc2590c5e16ea46cc4a70a8a15fa46bc42309b1) (q (ReplayFast.packedGroup 6 0x199c45f88cd0ac224a62e7862d12510b6e350869707720d441a7803512da1f0406388ad0d02186431082db11f20fec29b83e30cd2127a551c9270c892a8630a8680953f16643e687cb0e861e541a486550f0504761078379135a1cfc399874100ee0b54167807b00f2039419582a7054a0aa43c087870d621b7425c8165023a030a524c8831491271e4d6873b138d1dbe006876e90e7196432f8872953b00fc01e814e88fb1e0c012847d00fd2a6e3b287fb086e0d242dc8a998f5a1cfa4ecc37913b2285a54bc5810b96165a54ac2130b2d2a4e062804695231ee42bd4a8f8f321b9a546c69f112e2a2e32f886a951325343224a7394e6191a543c0f50f752a1628080df0a861332541c31110b92a0633989768bb7176c2d44a7f8026002c0884a7d8ce628ba53dc0d901da239253cc3bf034529de345890f09cd253e188860f0952253a53ac53b0a821e1a539c7f10f7215fa538c62b0d8128be316868c912f225c41f8a2f10f129be35b87650871275609384b50a021ce43a087990dde1e544ea47778eee1faa536c2550b0216f24dcc0e506ee0d2439f86bf00b626c4072837706921d0439f86ef0ef61afc1bb850114c2016c2ec89c7051226e40e98251103d27564ba89d50999297e2eb840f139928be468889106620ddc34d88d5079a19cc35188c5145e26dc32d88ce912f225c43a869f10ed225e44b888f14be0f34535c69711a529a60e181c90a6d23e600688f88fff1ffc1a446f7811e1b6439786f7055a05b41c14a678c3a1a0252fc83d111e1a84461869714be234a532c55f0aca24b2530c05503b6054a52fc33106ee19cc53088150e9e297a531c05b0bb20a32530c68f0d1a15843168a5c94bf27d44db8a5d917e19944664a5b86ee054c0a68055131d225e44b89dc8dbf0a9c2c486de80ef0c3c03b82d494b312e426649878cba221a44bc987112d295e34f8a538d2a224a524c017002a00343dd489786ee0cc434f88bd0d2a224c3398897145f1d24407868f0d1a15843168816930f1a7c34a8986940318b444649fd84a218c41b189150d19277634f8834937b041c07a87c0935703941a3498d844e0d3a4b4c0f506a12516253892c89df156c21984ee800b001439782ac908f03040b68945026106ee0eb85430a02211c0dd476f802e00543b7489d84a22272357c5310d5d23e600b80150f8122f634f869d1111228615288f0913b09344c74897936e225632d888c88231044269487d8e9a1e84275484789521bc4503482586221922411c64910431c8c3f5481f892a23fc21d48178cb6197445e480b8b5616a4244842c900b0704064814486370f641d1880707f60c6c39b813b1009201e18f83fa900b0dc43338389056a09c2401ca470029200619487e3068e1ffe4708746888313bc33284408ffb05e447c47fb865a0cbc35847f98fde292417187f78916137a3f7c48d0912137a3f6c7df0715117622e84dc87d70fac1c4438787460c6c19183868fcb160c3fa4135826a05ec065438792b60e1c04d47e386520d923f0c32906c51f7e0c0846e8fbb101426f47db8066022a3eac8830572003444182b5057200543dd4099875e263204ac0950131127624e8968803320b400c47c190521f023ddc81d0f751ebe41287ae8edf205c3b7476390421d8a23ac82308e9101e0258406896312742584635809218d2221c49d088510fe24e843e88831274220443b892a10ea21cc495087110de24a843688770ffc21d443987fe10e221bc3ff086d11d640f8474802f005c23a400d801a11d200ac01508e9006645080188f83227400c47bb90fa00623d7c89700311dbe42380188ec7225400c446f88de0062203c4070031101620280188d731d8c35c475f8ec61d7a38ec7630e391c3e3b1870e8df31d8c37c46d18ec61b42365c7630d9511a63d78468811f1ebc04740058f5e00123b6c7af0edd1ace3f286b28d9f1f9436747118ffe1c4238cc7ff0e311b8e3ff86e28ecb1ffc3b646c1900a1b02356c8050d591d6640287588da7200c369471590061c520dcc76503711ca63b287288e6b1d9439a47a990021ea23bbc8010eed1e9e40387a68e27201c3894705900e1c123a9c8070ea51c1e3dd870681871eec06147a18f761e823bdc7bb0ef51e163f7878488ff1fbc23f47bf8fde1fb23d6c7ef0fa91de63f787788f17202c3c54533901614ca36fc80b0dbd1b5e40586d68caf1fec32b47ab8ffa195a3d4c7f90cad1e9e3fb86568bfb1f842fe478b8fb617f23c4c7e30bf91e163ef85fc8e271f742fe44b38f8212ca388c7bf096514ce3d385328e131eb429947078f5614ca382c7a90a6512fe3c584be88ff1e2423f44698f0a11a20fcc71303f11b7e38881f883731c240dc46db8e0e06e236bc7050371030e36f80c2811f1b6c04746d38da6023a35bc6d7011d001635b80048d671acc00246b98d720012223c4f9088d263e01f89fc92bf100c50041bb89fe277204cc099037510c64af8430920b00f4482497589ee294a4b4c40712e923e61ec8a2e8c6f18644de458b8662263a12ec04104b904be01f812e84b7010412d44bf880212fa259c4030b1510761fe841c88370ff420d405f807a017a02ec03d00b910ee021843a8873010c21c4437808610da099c03f026504c601f81308963101c4b4442d880a10b2038c04500e101ce02280728937) (ReplayFast.packedGroup 6 0x133a5d9c53d0abe15ea25fc781097e19bc3fa4bb1895215e2578c58315e12ebe31685ba927f04dc49f4bad831a063c2bf46a98a7a157c2bc441b8d521d9c20d4bab82be06f40ad4ba989b61364066840912ba0d325d3c7190d6d2e9617782eb0b752e8e10686b09743085c2ce4b9f83d2078404d40a7814a029c3244b9d814e028c2be4b9b965621da5ccc9b704aa194c2dd4b978a16136a5cac1db062a054432487bf0dd923c6128824d11e12e4e13c814e86670ccc36a4b918d1e24d42bd47778c921ddc22a4b8f86660d9a551ca2f0c5a2a8a5c6c91d0df12e2e47384ca96eb2dd42bc4b898ac615744964b878f5a1e4a5c2c6d50d6e1ab43fd80d1068d2e0e52783449703103c54f4b7f8baa085c1424b7d8812137a5bdc6310c5624b25bcc4a90b9a1c02162c22f010e0b9c16f85ff05892c1e5838454825f1dec22a40bf817e04ba5bbc7b9088e132a5bac6bd09cd27ae2e3862d13d529562e38a5493db18b44f64b3f86ee2cfa5abc4090b292cae595887896a716ac2d4861b085925ae254857c925f24bc3f149238e9a1d243d0880f16ad1e3e116896a8da71e3c2bd46cd96a6169a03fc6d30d9a01fa11ac235124616a25b9c54108162b1c5b8c78f09952d963378b6496df18c43484b6d896a139a5b5c4510b7223d43b94aaf8c0e2aba5b4c11b02b92d9e3168a2f0d2219bc5324b658ce224b25b1c0fd06a12d8649a857c96bf19442dc4b5d8a92136a5adc6710d151df6212877c928b12b44a24907920e16625acc12709f627d432a84e8938f03944e349c581ba271254bc217152d2d5e274864d12ed2d5621984ec94f714ec2a08a7a96a700e42164b51865203944ea89aa969f249c4d04b47968e191a5a6c4a90bb2191a5a5c60f0c8923de19488f69693239c2664b478f9e16e25a2c5b90fae1f4c3d0880f09ce046632686f88227044c00481188e8b0d9c3a2814e9687150c5a0c4b5099a139c473879a967f03944ea89fa967b0c44531480181ca2002392c72514c52a7e0728a9e967713a4547814c9627173c12a862d06ce2c4c2dd4b398456259a59bc3b913c12cd60eb814c966724545174b3195461be2597c67d06a12cb61dc887496571a7c43a4b29845208f423844418236156c2204b2789be16943404b258a361372591c90b068d2c863b5843696370bfc58d4b19843e0d22011c02100462c6258fc17507152c764fa8b0912e92c6e0ff82c0953f0de410b8a9f0ca6194458cc97b06912c5e21b87650f012a7e10b8a9e91ff16ec2dc825311fd2c5632e88c091ff23fc21b4b138f5a1d2a588c4d909b600dc21740db809e036c0a94af78c9e1a32305c60b15ed2c3e25d84bd11c90486092812111e10cce19983350d59210e1db8842961b249c3214b0b8de21ed237cc5610d1517e61bb8afe82db165432884ca81830dfc060837d06fe17e40b686f90f0d2c263d0874c926f24dc2bc494789ee251a583c7790f252c161bb886a960713dc51c4b018bf61fd257fc3cd06622a0448a89f495fb0cc41e689b7122a29f257dc16715812be625c84ce95ef160c54a4af5834e06d42bd4af3866e16143d34339867212e43d34af18f0216143584aef847627c2576c7c511ce106410c89cc95d70f343464ae98c561a32573c1ad06fd2b9624984990c852b4e2c28ad295c72a74562892c8c5318a42dc421195c21ac4027821095c3081412682848077021c01d4ab5955a2ad430686c095bf183430385930f0e1ae425c80d3099d2b764588017001a005400c4adb8ab61a3a56cc05503aa054a56bc32b13552b561ea83d30da92b4e104859695a307642bf4a718c9229c425686d4959f14ec2bd4acd87720f144224acb8f7215f2564c30d05ea0be414285930c892b1e25385410af111ee266847b099d2b0e35687168a6712dc0b3853f158614ca562c40107fa133a555c673157a2aac0a64ac3896e14bc2664ac1896e14ec2af8532955719cc0da8aaa957f1b4c36a87670d5a12e426684cf08f6107255ec1a903561a3a55dc499092e1a2a55cc6730aca2aaa538c6490c8a129c5384ab78ce60f3c318868c956b2ab42ce84150d812ace42c889710ad2ac63d4880e955f18343c048978d3e213a08ec897023a0b6c4684a7383ae150c2548a72951b1a6c44842db8cbe21c208ac00b0229047644b8a8d10ee0b6c08e471d8f7e1cfa35dc62d0d150476432832b107a22dc07283791156209c44d888f0d42230c280871d07260ef41df834710be212c3a0831103ae150c37783ef0f2a1ee446c814d03261334554816302ca12d408e81330c121aea38ec88f0d42230c34b871d11a52ab630385830b2d2aa625b853b09992a9631586070c891c7645b883d0a0219cc432832b01ca0de4455882711361a043028aa5119226442ea83490e721d0439f891d0dde1e544758a61139a165c20a86510b02160c2c284cd0a761e1c38e8aa9061a299436e8aab87a21a3a554c3490e7e1efc3228a3d05ee0972552c605116e20f4280867310ca0cac0728379115a22ac413889b1542187430d885f11f2083c1ca8311137614b439c87410e7e04743a886ef0f2a1ccc4258a6105aa0b3c03a82a7054a068c0cf8161018e0dfc08a83d100361b4c35b86cd0d6212e423e42db90de21dc44783b90d2e1a8446988c30ce60b6c5524aa7884217742d34aa590be0c4434086050cd2))) (q (ReplayFast.packedGroup 6 0x18b42e38c1f0fce1ec445588271136092c13481190fa60524092880f0af615f434586910a7219bc33888d1128a0ef41768a130c89307e47a891d04d21a2c348867311a20f2c43b8371074e092460ec66901912ffe5ff829904421f0260dcb6110c92c5e2b0855f162d30662118c178bd6169a60ac42b0b59304e1bc8864968b1f4c4078a7c8b2708342c9495592aa099418e8b45005a0a62608c67b1119303e34f88c0981b183c4f6894d0e01302e33d88c0980f222c5cbc69f11952d8632f87c8887f012c21f4b45812601cc4aa4aa3911a1a7c4674849909201cc14e4a078d3e21624f6c21d0c1e2f723e4c7c9125721941ba886e8f93051c434869f1166219a33dc5cd0c5a2d1211ac869046a08cc33d888b0bd20d4c01b85aa8cf721a411a87c91656196c33d481783ae150c49580df139d1f26119834f075a224233dc86b10e6224c339888d008a21fc2e983cd145e20443d689ed130d08d6448804510e621a4449887f117a1e3c42e8aa306160c4c11a87bb1292088c33d83ad159a2cac605886b079a19cc0eb85051102206c43d860f0f9223644b58a650c560aa42c1868d0f0a20423e4c7b1123a205a11ac04510fe22f4254850510e6224c4358869046a222c2e9860f0f9219f41d68acd1656075c33983cd140e221407c8b97110e15845b08976940f075c2828543180e281a3e4c351069e25a449280cd0406211444289cf0f92274a551c04510fe21cc43488bd0952224c4358aa30f7608d444585d30c1e19243f387e9123a239c40b8b2b075a25a41a88925108a03344e78884902f21ac1e68a7d1502205a11ac8690bd208d2551c949044619ec1d68b2b0ce60f345518c0b9242222a551c5d30c1e2a8c44a44ab895615f2604c037085922ce459883e980f1f1c3c8840f01be2ed2602c7a10cad2c1e20784a9160e272a601c3c710b923b6307821d11da2f72600c4dd09b6121c2174007801e001c00887ba864f0a64424832697ff0a64016829e97fb08bc1504bd1818a137a34cc6990d3622223e7c7cf0c8901160228bd097f7219c5fac69f10c52fce16088e2808b20ec1ba865f00892f9e4be8b318d462cc2022c04517f221a25e8c04512752d3e042819e819303245e84b318d3e231246fc5c70c5a2cc245ac61d058120e60338837846e0a82242c4850935011641d865f008a24ca3cec10717e912c625a879c808b2fec022883709621a7c258878f0bda197445a865b110e223442e81270c5a25f411a888b0b8e0464307835b169e1912258c65b0cba230445c8891105a233c0938519096218b4351883917d6232c27d85c702320d6c4d088110f7e191430788df10c120de5fd865d106e22445f386a311892f9e46084c10d0615bc2b08be712ea26a44868b2b101e2a1e1e68a80906f1974260883717f61a7c54388bd110e0d3c5f9854315992fce09384b50ac213a43cd88e717e52fee4358bf98d3e21c25fbc3ad07152fd6119835697e712d45818a85019a2b341a84bed94ae2242022c65f00892f661d28b9f07f50116022893b10760114434869f11670dd443848398bda108c3bf88d708ca117c246806d17b101165f688390466088c2f68309008a20ec597851911661eec5f7c69f00312cbe442869f117122ce32e865917de03e44928539165e2304438889111aa1a8c1db83a117d6213459584fb0ac2075c33988b297e30f3453e4bef89b6136407c840497db20e441d8a878982197441b8a870ade1a8c4be4a8789822fac5f6869f150e221a5f6c8910d362f9a543c4b50d3e295c4358561150e1e744224beb917a2312024c301058101160228049053d2fa63d8879913352a1e434822304660f14543835097cf235446088b9118a21c425a856106ea25d444888670f36088c11988e700322a144268be5876e25a25f1c0b517b12f8656a86d517bf15943474bdd8b02171c2cb4bdb83f609ca41cc83910752e365c6878c951b049c1e688bb122a25da499c87311261a7c46a48738d2a2a32434cbdb10d520e632c883910e60dd44498869069e0ee446a48b3879a2e4241cc65d0cbe22cc18485ed0532092c41c886b17b6221c1a7812712ca1974443865b111a19644448119111616a433d86a6907322cc2f683090532092c32e865f0bda1a8c34f883912ce21c41ba88c51182158443388b9069e12d41db884d0f3b150c3ce48398d3e197c438869f11962c54462865b024e233c08cc5610c5a20e43eb87d30f42203c08c84e8916720ec32e88b511221a8c45948bb86620f341b548b58d3e22f427d88869167230427d88c4907724cc41a48398b02171c2dd4837906e1a8c442883509ee221a41bc837107222d427d88b29073140427b88ba906f20dc41d84f310712f6e431837510692f66351849a97af17b45eac06f05411e2e03682a08c7b251431e878a97a7198c33488d30ac222fa5e8c1c1008d2f3e07f851b09c10146070805102a5293e527834a979b213c5e5c37910692f264278bc786e621aa5c0c5030bae2e025e2c00900260912424c29901660a723b7c8490edd2dc65b88578978719343454b45886a13e42b08b450c96194453b4bc1915a185430d88f8977f016c282815295b7193456d8536977b0c041828200977708ac1a74bb987320dfa5dbc0c70a6d2e4e5c9836681a3085c19780d106912ed626786510b29164e2c98adf096e) (q (ReplayFast.packedGroup 6 0x16ae0e4854d16a10c9e04c83b3071207f40ff82bb0cda0c9a008c011074a22421efc60f12fd004644888b100220f7c46582250bd216a404c85ab0912189410a8bbd057e0e3c0b8809b0cb6233c3c589330cba22a435188c10cf623121efca8910ce22c404c88610cb6233c4f685810c1e171c3e187c711ea24743f588910cbe24cc438862d12fe236c1ef4a89875625224bfc9ed0b8e2a22490c22512410f7e1d288b101322184008830906261a8c46283df12fe2f621efc89f115e20ac1e583df11aa1c042538b6698b3274c2e987c70fd612a43214a019402224a62bc1b3029930fe61f8bdc98ab095451e4bc7955a1ad2512c37310dd260e17b82ef050d0e1e406868c860f1cec0a642fd978e218a04cc3af13060ad404c830705fa181462b88cb11a20e1c51382df10b2089c433865f10e20dcc32d8389119e0f2c62a8a9690a7175461f8a96870f00444c182b505fa315c42942fd875e004415a809905c60e1c44882b5002202641d782e3070e0e241c782fd0386223c34a899f8cbe0fc2463c0e5107902fe07680d9133e02fa04cc3af01322932452c26314490c1e114830705c9214e1c388908c2f298c254882287db22942e98852860f185c46342dd865227d204cc2b50022260c1d78089010a005c4ad83ed071e070c04c83f1177a0c1c16e86029823222443f8c111125315e3108619002d231e30f801690ab21542ea85cf118d215642985c710a931561948c13136d22962ea85d91149282e02c8a0a98a706740d080af011931461e68362989f1cec1a64983875e05e44c14c4d8a32235a2c9c0e51632164c1a44c4b81ca1332624c0d314b1311e18a830d14c9311638b825c98871a7c4374c4187b60e3261fc62d15112fe65fc886e929f103c4a74c3d857e0e3a61dc179033d30e634782f90d150af61ed82bd071130de394828c986b239c4fb4c3385660b7a618c179071508562ff8388840f085410386b092d325a44a4879d003130be1138239003128961108a24972b172c5ca4c138e9e1f325cac58104aa27ec54c85bc9727150c07584b509e628725a8c1790a6d2c3e0348156960f01545c9494f8426253a562c4ff160d20061ba8800957f0ffc5874abb86ea2d4247bc37311ed012600780488ec32aec3b0463d958a2afa249c4930c792e4e2568b9497130ddc5c9421186ee08424dcc32913712b262ea8ac894e7140c539494f8bb2253a199c03d06652c1e2e98b06896314042584b7b89322dea4a2c493128924be1ba892e96e7125c5c448f1808223c25a9c4ff16e5048601f8120804703b40114569892e15a2299c6770a65299624b8a64962f0fd461747ff86ea1ffa587c497162d2a363398a8c902f140c40b49c786f2271a20dc3fd0835002e0058b52858b002c162440188022c3a068c37901a127ee1b989fa95f719dc57d46df866e1b7a4ebc5c913ad20e62f58838846b051c11a4ac18ce22b0240fc043103d0256048809497a7197c5e948f99826215a3edc8ad11f104d607981348887122c3ed404b8096110a314c4b709721ae43144c2f85f60dc4138c1ff04e118a63b88787086e18a2199c055009e0cca3ffc32901ca1ffc1b34b87818a057227ac581096a10d427a840f0b7a2e1c267435388620404119835298372eac0a24bd18bce259a5b0c2b9071d2d7e39f8b5791d627b258ec42309b922d609384fb166921de0e181988e3b1c7432447ed812201a43e4c14502b918fe209821f0b3118f631f863c89d716042e48596890b0f6c1c781fd058109a62b08b1c80930604009800908e61fb4024838e8297173421a879911ea2d7c27541498f9219a43e48b611836052c43b888f07b2304c42b8269119220a42b78683117e2d5c27d85610cce233422184850f361ecc40686bb0c9a234427483a7023605241c4895712b215ec29c8aa1116a1a02242c5eb117e0f640a388e7186a30cc5e88c2f182e149c242845e985f17ac1ec877f090a118c148837101920e2c616c3a711a12f46192806d08c602dc1fd83a70d49052e5b08c1b0f92304c42b8269119220a42b781470ce630b461788bf09f62d5c2f58667119a110c31686bb102a2034409874311ce1ee461a8225046e1f04619814b00da11942318527094624dc2be853903ae137c07b884a829708c442f8395046e08943e082031052223c33384430bd622fc27d832b115a15bc0a383e1182e30c424d846308be0a44293837117a214e42bd814b069530ce2048423186622da61ac5eb117e259c2d588b7081230ce07289469863186c4684b57917e2d5c4534c2f8cd21f223c5c3250f1530b65b08bd30f9130ae5e088d0985318741734c278cf63012612c1090f81308e0728c21881e133a134cc1f04d12c365868690983f2d5c602c669117d2d5e33d87a98cce2332134c88f028e229c5e98667119a18b42e38c1f0f8627b442f8669117e09a40a38667119a18b42e38c1f0f621f0c4f6885f0cd222fc27d8c21063e160434187a906e2046c064824916ae21dc45b8673065612d4602899a98430ef44684b578ade0fec35281cd037a15ec54985390d02137c3028b568f53199c466862d0b8e051c60f87c313da217c33488bf09f60c7c3d88581115a20a41e583e107b226840368877101e0a5c339832b04061ea45ee84b50c0a234445b83bd0d0214e42aa857b03ae212a134c4fb028e) (ReplayFast.packedGroup 6 0x196c4438b9911192db62b084f917612b362e5858111ea1fd43438998888311043474a35820a219a0e1c38903860e3a17ec5e70efd081e3538885198e221c4478a35079632ac43583cd10ea32f4431884f05fa0f4c1ea8147112a13cc2b0881b10f6220412a85cf0b761ce43c687b10f861f9c1038a39158e14e429d8845196e0ecc445868114ce18145418a709483109c2d742078f621e3439c857916da12b410386b68b7718b42dd4a35946a1a9a3a5c74b148128d64478885109e112c5668cc9195621ac32e88870cb613cc2a1881b10f6223460889a1102620443d087b90f5a266c2bd818f025a076444585e714692e6631689a10b9e2054408874f0f5a2e62566c8451996218c5668b629997223c6558cc910d62f244278a41112933262b08986998f19744474cc596f62d943464cc38f72203c5638a58946b12d4563857909462964406881311ce1e842658a3514892966348868f0ce22dea4dbc0d914b1070e0e181828e971d2c661864f136d330e31685cf145e1d2c48d8b98998319cc32c89150d1d272e27f89ca8e971d24407874b0f5a09542e78685145d32ee0ba8b610029290665d8a40997f0ecc533854d0aae021c11e8637001932ee3168749101e1a42467c5d50c1e27b4467419189722872050c54301d6081c26686f50d6e12e40ec816f0afe02840c8499984aa266265bc21713f6036407684c915e2166265ac2550cb12dde17582ef14172bdc1b149f7886200e423249838ce62e6a4b8c21919691296115823f0f8100ee032803a889732dc2258888889b17744b8444b941613c4655886b109e2214422888f0a26148c443887f0ac232ec4318cbf0ac2150c40d887b11022ddc4fb8891150225dc348878d0f2e1e4443a87990e521ed41d68a45133615e4255834f15ea1294225844d0406260c5b24cbf87960f3443a8891197b0eb4433834f071203c408081fd0f7532ee43f8885168610d444a49f7912212d42b0854316ee2a0443a8a39099a218c0668866840f03ac4fb84cd0972081a65cc0eb11d1282e5058cb78a3a223a584c033085d282e4448cab14162f2443180fd16122242505c84f1122223c2918cab0a2621ac0a38a0b10c603f4584c3c506a1282e43f8887110a206c43d8881030e13c432d888d14162c225b6c57b16da15e2537c5d1114d297e0bc8a6e94170f4c1ea856104aa10d42e88a450f3e1e643bc87ad0f62282c2df870b15aa18cc52f4b09886a29045848a44996b10642cc4cb3980200e426e403b884e08f401d4cb189e622da2ddc8f5123a16ec32586ba91fb23f42744caf884617ac2324cad82061f02477c64f0c9623ba655c65f111d32a63ca881292a315244a84a3f836613a2187c30f147d329e1d6834e994b15842744acf8abe2b3a5a1c0eb1685328e11182330f75328611182330f5d327e38187bc8d0b192c34285ba870f1e9c1c3495391c2239c4a9427185fe09c25b6c0a90e1528fe5ce828c801f003c0ba8a3f013529ee30e85ac94df15340ce4a398a8603ac51c44ab83b212aa52fc57b08ee14ec3604a458ac22db224ac49514dd272e20787c511ce085c2cc89cb14be160c2c28a7a9397103c3e288e7148a272a64ec0f102021f025bbc4b5101a204c47387a116ed326e07780fb00312b9e11182330f81030657380c0993325241a88c99069d0976020825c993300d43e0407b8c2201ec16a4c9780c601bc6004c958856324e11e85ac992307ac0f1809a80d701ac0ae4c8f9902212a01dc0fb0075323611b82250f8125be118896e991714344c04c8982b2057c09e80690135321e07d80ef0f81079603581e502bd309607b8c24990b18643ed4c8398ee223a277c11b09dd32062a685570fb531fe30a85ac915b0e0c15182de8edf13043b788ac83e306740d081bd015e07c263ec3b3071531ee0068240885310ac214847588ea005400b840498f3234c63bc69711a131d6066814e98e7152c2a987da98e3299c42e4c6f884a1382611c503184525462a88a489107220c4a84099910602625ecc88317b12e7e4418b9e801b220c006401591060052401c88310051cde4418736802f220c00b431b91060c6a1f0c88307c106fe44181be92b7220c4ad409b9106026a477c8ef068931b62a68a4898d721141cb8b9a98d30f2c3484bff97fe217a633c4d9006e136a632c5490aa21f6a631c69f110d318605a80b9053d225e44b885898bf142446b4c5d8baa165a56ec8c311a21a844474923916e212c2aa88d088ef15ec23b857c915b22e442685530a962b723b7c5550a9215443b74883910622b2458c5611245220e458888298b7275c4a6c94d0c8522c634f88b098a30ec434047858c561e12568c4ad15a130761cd88e8977b1d7c1cf4ba783ce201a242c48507152cce29c8a12831f095452a418d831e06342bd4a89983a0dc24bfc1e707f509765d3825c92432ccc1f848fd8c9a1aea467cb7f15a6097239dc14f0e7627ea0ffc1ff04dd2316107834c90cf0eb41a846a380ba1b2435b45a38476286222bc4df09b6168c01c8457085d19b6117802f05cd19661988c508b57085c1b9828887e30dcc520433586e623f2193c335023e0d9a008c65b00221a74544865f1266196432e866d01321a7c444888d10ba218c44383270796268440687c513da222c1128921177a186c30a83f10b562922336c69f1105)))) (q (q (ReplayFast.packedGroup 6 0x27e432787fb0ec218ac3c0465787262214444807d0a86211429c805f0bb621d41ca8c708bb72a841e586810c36163e6188a4880fb02e403e447d876611f22b9c9ed111911fe1c9847d10ea0e5442e823114ce2004342447d8bd22c7c00887bb14521a14540868080fb2224333807c870f33242bd407d910a223c41a80e500fa1e5c3a18cbc84ef186c340407d99ae20d202fc0b91112199c23e8835110a223c03e82770a72150c42281f500be21d456b8739123a1eaa02fc84f04ee150c422853901ca0ecc00886810c0a2a04445820d043e087442e8ca10c3229240bc83870c9e2c8c02f43878a76150440d887b11020e1c40a88110e8626ac32987fb071e1e04151878480bf087442e821f041a150c42283b30a02039440d887b1102193c326866f068e1e0c6118a750e7e164436586b90f7e02f43dd80871876073450a8a0500bd07d61078c0303e909de0728cd70f2e1d0c4748a8a80fb223c44480b90cce11f4442883507260cf403e853903ea213c13b88750ce60e5442e8a671116083410f8387101a239c339820d043e0e1c406853b0a82140440d887b110211fc57887a7096a261a23fc3390b1e12621c3c50101ca206c43d88810d1a197c347862b10d615cc53a892f023e1ae213bc88900fa150c422853b0a8214e419e8393103621ec440837b0d020044540888b041a087c10e839f0eb61d7435886b5097219bc2c1862b070d07d610b820f18e2222a03ec33d111202e433388350a02206c43d888100fa21d43398395072e1d2c3c6879111e61d4448e87b515722adc346865f0d1e18ac435855f128a162c1b1811f0afe07d40ed86f680fb02e441a88890cce09dc427850101ca206c43d88810bb61e343cb8791123a1b0c3da807d108a075c5d981530afe236401084ad09522f1c02f866f0d561b1203ec79506f60cf41c98889103621ec44080b9106a061c0088a590d021814540888b041a087c10e885d073e328430c875b0eba1d7c52486b10d9e01f429684b90f0e19bc2c1865680fb1e443da87930a02129c20a857f08fe076c03e4a818c2a186c524817914ce0e3c5f9830118f9296610185570a9a1a14400888b043a217431b8cbb010e1eea400c5e91599176e05c874b106909de101850101ca206c4408217041e222c42e861d0bb6223413b874a8d0b155c63642778c5a173c3c687970f2623d448e86c30f7e2684517869114c2192c342856511fe09dc5a6474b81ca335a333c8350676052223ec8850e9611f44278889017220d4072888f135a1d043dc8739123a1e5466b8543108a150429c850115521cfc475887b11021eac43a83b30d02004433386050cbe21ac400812314b11eae5408cd9110d199e44480b9106a039444789ad0e821e5466b8543108a0f1c29c873f11d61a04533860511162f74446865d110e2aec333886a88fb222405c883501ca223c4d687410e7224743ca8cd70a8621142a085390a022aa439f88eb0e661bbc40d887b110229845e3864b0c9a19cc337887514ea0ecc34086d10c0a11f462e888b0c3a217454182d48e9722143a5884f111e335439c87410e7e1d0c479891d0f2a1ee4475865f10d60ca405c88350fc6048c44480e5111e335c2a188450a8214e42808aa9072621ec4408269110e336443a868100221eac30282c714b3336c4458aa10c3629240bc8adb0a6e1e0c2ad8a590d1e1d9c33786aa99b72f7444a4a59903621ec4458aa10c3629240bc80490a6e1eec2ad801b14b210740ed896a99b329f4332888c8f572174422839310f622041bd8681073e328453386190eba222c52486b502f219bc2c18adb0f55335e581898699ab02e441a888f01ca32f64fc8a8a97e72a8430d8bf314911d2e447865f0e952f1e3468cbd0d1d1d2e447886b0e96225231ec85d072621ec44085390a861504533839f11161d742ea8bc682672e740a840038a0218f400181330ac2251c23b841c99a7013c0a94cd18c320ae41704cbf997e11c2667c539186930ee2a68c3a999b239c55488e1186a0d2429c85410c9e194c3fd868107121e0430282a30c561c4a665c41509a5331e2a084a70afd32f62b28b7a996f254c3d94ca18aae31863108680986b238461a4191865e06422fec6ef0bf930ce338855f0d1d02e605c88929823179c2d44bdb81b22c8c24c4bd180b223c25e4c22104c60a6a514c61514512e6630c83b1057218dc170832101152be629c8b6c81732be4103888f1956196c66388870096304403785ed1406119c240849b012602e45ed8c6095f3223c2898523110e196c6084acd8c2a16a2536c1f504b525ee076841912f628d252fc0ed083228d448584d2832303640c84a3581da2c62515c949193a0d4248dcca106ad126606c8af8892f126424b869089cb0ecc52f43df8c5a0f7a225c3191865081e44486a7040e223c427844b198e221c27288630cb632ac4358a3510ea0f3408284dd111a32dc44589a11236063a272c88f0cb632ac435844b040e223c6638b9906522f24443884f111a012c12a8a6d019a28ac4fd8b950e7223cc56684e506cd28ae445888d0ac2173c60885bb0846179c5e8871f08ca080c5154a6d909e32ac435888d04aa112c103888f198e2e641948bc9110e13742048cbd1116085c2e585810b321f0c47988f5159a0d9c2728a6c997b137465bc42318212e665e4884f10d6) (q (ReplayFast.packedGroup 6 0x1cfc47589ed111a196c44742d7848208ac431803505ae21741ca839b10ea211407b87bb103b004444742d78456218c01a82210f76031c07b889118d60e3c16b86810a9215443ea42418456218c01a881d1506224461f82410aaa15242a8884518d629241cd885d1652238e0638b608483218c5508a670d022174120861b072a0e6c0fe8a4910ea238c4224c3f912208ac447869d1112295c34a8207106a052410180cd0456213c4478863069a30ee61d8738980715546018844987724cc32d865f0cba22344358887024e2402541c84f0456222c4318a83111d30be1a587c70ca63172541c0cd15061ce447a89330cb6197c446818f10d52a0e4fd8a8a940311ac23986228457080c617803501f21eec115822710ba22444278a831116183c44785d519b61f1c3f586450cb61a545004c2f81f2328a611c4e909ce04b424a46df86221b7a480c8f511e618b42e782551201306e345869105da2d92608c87f181b19ec44a4c0391121a0c05c883503ae1ef429c8bf39232261a0f8c0f703e12f6e42f869f10b92f4660d815a978f06f402341b5836a1f8a0f8c3af03e12e8e1188c7e973318846424307860e23a25bec0cd16f92c2658488e88993087c5d1448b8a8214ec264848a96c70684057819c93a708744e94b598a82332a5a1c4b709991b7e2ea821305090816102824f0dbd2c8e2a18192961f06a462b4b09824e0c1a230c04d08c1122e2018598866f0cdc153899684bf097c10041bf8342067404281be8067122c01946cd8d9a16a21b2c21b06990d8e1b1836504b2095c4c7491989f62462565c3ad0d01290621185eb12ce089461284de8d0b03e425243a987522494342834e885b10b42528a410f8111d609384fb08e911f62518aca88eb158423e40b58a32179c016407198ce136420f8474805b108c232845f016a01c40168966932b19cc0b18565132a2ee223ec8b113ea11f45ac4af78bfe0e3a4f7c0dd13dd2bc6101834c95b7174c28280dd13de0d3402b87410e7e1ee4475896b11b22ab453249ef93de0d32566c10d01f21f02547c925193121462e685cf10a1114e54784da807b010c01e84528883247447986730882162a564cc2f10c12aee492810d00312a3e26c8c6701ee1012540c0f3195929ee2f589668f57040c637403980721012029c05317a1152e29080b883e307c42a9854b0f551b9608586e48f53197c3d446578466195a2dec043008216f252cc8f3123a2bdc4fa41a7834e2af4327836494172474479863104a2282a522c91d11e606c40d6899506c928e602484a492d318dc01789689457215c41e8a2b10c928662ef896e8c5312d4314459b8622166a502c4f3147127f62798a44939708a453d4497892e33124e3c5d7139526f62e38c3e8b37172c2cd49ab8b9a316a4ccc3d313f90d4e291835292d311b45cc492f879a3302201c40315e1233e2798b42801f0ebc00748998b8e3032197c32f17b5205e2e5899890030f1c65047fb8762334224ac04309291df628d877c8f570ebc65d478583d62c3a3b4c3b912910fb622283ec8ec30edc5b1474b89162c220ffc2ff03fd1c5e32884d08def040407880188dc7202456b46cf865226aa365c23914310bc642680f505e11b1602d828a8d7304f40ae43538bda01bc24e83528d5701a40af446189461182342c239044e1f0232bc223003118f62e888568bb70ffc20185b889eb172427a459b8426183c61f458f95ce215a216c22b0b5107c60ba81f101950bc6178884c806700cc2164583937a212a19ec85f067a212a23fc3ab12d111f64878994870f038c669433d813226f2178c107003109de2ab827683eb28b40d7ca8f029d030e254881680bf100c1fe859b1131000e353800300be02e444786571112199c41a88850a02039440d887b11020dec061884503ae150c0d781f51116083410f821d070e23844a9833d0a0203944738aa9099a134c62485930c9a194420a86b10e5a1e04315871305e20aaa0fac84f0a86075c28080e5070e07d44a943878f660e1a0fac5e9073625bc42e41af908a080c4428889042e083c0dd888b10ba21fc30e8c1081870f2c1d98b1f0186213c23e80111116296410e868110ba1864310858e8187207410b820f03ea222c42e8685013232fa03ec6211491000e02f83cb01722224333888500fa14e42a18845111e000c4278657076611f431e4003817220d444288890cce11fc4d6873f0f7e23ac35f87410f721e54377807d0a86211429d85410a72017c28080e5103621ec4408a61018621d408e832b079a0f3c1e881cd0dba1b5435b89c7142a05343b486e3009e000c2ea8ab4818702e441a80e51112140433386ef14c21e5440d887b11020ecc34085db0c0a222c2ea8c5d153e2ab456986530ca210645648ae30f021ac40d781b3018511fe44280b91112199c03e888f0a86211429c805f07960e4c2c1884f08fe18f631e888a8caf21d41e68a8a8c7b20d407286810c0a32f439f88eb19b5160e442888900fa14ec2a0805f0172199c41a850101ca220432b888b0baa2a7c261863d10ea19cc19583cf07a20d2439c87410fea1bbc3ca858314c22b8a31ec0b9106a222428085d5153e10641c986670a76150429c83cb01ca206c43d888106f61a0466686050dd21c843f4880d14c22b24355873f11d618f455a83110e2e2b5446746ab8692) (ReplayFast.packedGroup 6 0x28264ab8785179e0f84504815697d7108c0378a7b044a08dc4b080f309b90546373815091872fac4614c4d8c2a306261fc3371119288e1e9863114461f820eac153029e07544c74ac38cb2162c12d811f158530ee195839706891abe1d989168707256c1c54005865603b407580d9000a1abc1c1428586220a124d9c3f511061a8e09d83708b570fec1c5817111050fc609d809a83670e5c1a540a584aa0dcc194836707e206cc4d985ab05da02943514c0d84aa16041b9832901ca1ffc4fc8b95147a049c09187390e7e10dc47a86bf0ee22e942d580550db9097e15d825e98070c945184bed80260ad404c81c297b315842b78475024e0f4c1ea84ed02661254222852909b104fe5e78a3112b6201a04ac95b013602541fd4007800e04fa5d4c007175105560038154837f001c0df4039800e00e2229c00708a5110600384408fbb001c3ee4bcf800e32425e6c0071911220e00388829793001c5ec4b9f800e2e7a594c00716511f7e00387de8e6f001c39b4405800e1012237c00708dd2586003896088e3001c238431b800e0c6a1f0c00707c1256e003895a8137001c04d48dd800e2372446c39911192d7e1cd88c4966b098c2e14a8387662a0a55ec565157a15ea58cc51909b92c5e06e8b34938705841e58bf6919b270c46640a38146233250cca19119916c65e488cc889b113446642718b6209c242ac5b110a92a9e2d88b16914b22944664a33954e23324d1c9a31199269e4d388cc936b26d4466426d84da2332133c2671199098e13188cc84d709ac466443d887a2332330c6611199199633288cc8cb7196c46645df8bbe23322f1c5e3119917962f288cc8bc3178446645dd8bba233231ac5b10c6909ce2d882728b87170c46645c18b8223322b6c5b10ad9012e2d8804a8be316c42f845ef8b6217ba2f9c5b10be519ae2d8866a8e770ddc39d482d96be23ea099c1db026503860708b1890531714204842f0b2a17942c088cc800f001c416869f105104fe037813f1466255c6484ba9877a0c6c1f38c90960b0f641c44aeb895a0c543244adb89521aa45b685610a8a15f425581d116f6306c3234963844a258a0aacc9102aa255a551c3bd14cd2a0e0bc8c5294f32dec60d8644946714445194a6d8d2a1a7c05c483780c620da52cc50d09b5294e195838093df141402d89ee94170f4c50549318ce624c24f9c12719491f2609181cf029902ce04880b30f912656119810d06ad23f62a189f2903b1e4440e48cd9546233244ac3d1132910ae550842b135e003238dc0ff14f110d644788910d2a224c2cd88948447088c48142dd8aa6107c5e740a380de179414e4021824e0394194878d0f2e23cc3cc87430d860b741b38a2d0692053c0a68b0f05ea2e2401080a3120a023c21a871b04f1228619586730fe92236339837f132e058c0b288a08d1b0dcc34641bf82f206fa444c311147909e613c8a6c8ccf1e6448e88fc8a1f15bc34180030a3221fc2878c0d110d16fe3338bec87d718bc12985be82971a7434a814b0bce22220a5c3eb08461dfc4b386150296254427048898cb621fc44988890bd22232524c67315d50a16107828492cb1a7434a800292bb15bc35345d190421742287c50b0a1e000a434c05703b60542362c0dd116901f630c807c8823038c20845d18ba21b1240ec7b512311a364fd873f11d61afc2eb82170b022e544d884490b3119f64ae834a8007000c4494625818e0e2a2b9c9250f7508d611a8b05109d0eae1d588448a9f0d440a5834e879321ac57f85f9046a213a1d8c315061a24b20d8c3d106fe06c434742d7865608741ca834484830c1414b41f1813207c408487ba845709044484207857e0e220a5c88f0762222c16b814b045600d42a780f301fe1eec11483c90d3a1a541038a568a9f03340a583930456218c10182d7179a0d3441a8c3b109d0ec616b814b045600d42c68243178a2fb434183b112ca02e21d8c10f078e224216bc88f0456218c0a582d7044203341c9820307620d3439f88eb10ba0894445865b0ae50ec61d880ff04820f221d8c65f10d10b5e11580350f7603cc16b8cab10d10b5e448888f029600d43dd854f04620ec443a888b02960e4c1158863040603341a68739123a03dc42280f3106a206c43d8a57117a2adc0eb8adb10fe146432f82d710d622341e684750cca221a2a7c88f029608ac01a82470cfa31341f5ca57117a30444c342f3879e0df4179868c85af03341a687430b02171c5d488910a9e300c52942418d2a29220a5c22b10c600d4101824105ae052c11882210f7603cc44783eb10fe196c44688910d3a1a5444488930bd3197433d888687d7222c06680450a3224cc32d834d111a1d0c2c085c71752224434e8c0282970b5c120822b10c600d410183eb044a1eec0798835111e17a424e881d029621fc28c877f189a28dc2ff86790c49052e32e8887019a13f4499865b0cbe223443582350c5a049c1a6814b0e71207610180cd0456218c16b803504820fac11287bb01e620d4447865d110e031c499865b0cbe0e3c446886b046a21d4316834d079a296439c43eb90ba207416b822b10c600d41018247002607f408780cd111e222c32d888d13da1f343a1834b06520cac435887511220fac524c69d0171207616b82410456218c01a80cd040603dc3dd82251116207443a832b0696))) (q (ReplayFast.packedGroup 6 0x8bc42f884b191a232413a858f10ca28a44538007117e1ea445b8159140a2d5c3c9450f92ae2f3c0ab413787b205540fe8c2d071103c651488a7000e22fc0378155040603c449f813710ca22dc4ab8bcf0a1e055c06680ef018e23444258a050f2e1d0c0d98b9b07b20e9c1c541b3865606ca514c66914512c0645f86630cf6234a572cb3111a128a632f8ae30cbe198c46988bf114719ec3d4488d9272228c45345b5866e223227ac4f5114d143e037850f02b90fc62b085ba82ab055434b869b11a105564e4815502b32cc4571415582aa16d4130826502b22f3c33483f10f5215844d988870d3e21945408adf190e32c4425867b140a229c3c6806f16d2199a4d9c65f11a10fc660788be82b32f3c35583f102b116d64d982970cbe1ea4334866300de229c45f88d311a20c6e33d843482ab2b94037815513660a5a0aacae5127a24e43d485230a1e01bc0aa84f10496098418d811b026e04ec3e088831072232408c8c788637098412584b50f52198c0ab88d3193a321c432884b140a1e3447a85b511422e6c18d83d911a20e9c1fd83890c4a295414a8b1b0f8228a44644ae58cd22b943d486630cbe234c57bc8a70cf622fa572c45315c710d44684adf950222da476c39511d91bce379816e90eb2ef43c344bd82fe0e32095c4bd025613a23fac0a90e1615ea343c91d0cde2c0437c45fb923a17ec21c86f90ed619bc36045fb8d0e1fd42da85fb108710e43b287808757210c1d083aa9087210c43a48d78a36235a223c0a9096a132c2238c2295b708dc62b40a9815215ea0c6c9f9031a0d121b0c24b06c22d542e145b5923a1e642b0865109ce192c2da86f8875b0eb45964ad580de146c0af465790b2224432b89a910f102a6054857892e32c2c4b5417b870605ec04d471781d2106438b897094130f64124897f151127264e488d482db239c3e2816c81e303c409b8a088903119c240846489db139c27684bb024a2dea55ac95b07112abe1f1814106e12a6604e8362924f1c044938a7c82cb05940b388e495071d3c2c54a7980da0a6a28ac51511ad29d64ea89f88e4b03743924a7188460f244d780148c330ee457b8485194d0ade056829681030adc30c82e0803b007423c808094db1ac435b47ab86ee2bf205cc0b90f55075605c81d4814b02e4052471b81721c6a52dc0b915b5097605c825c804302e40104a4181722aba1d8c0b9076128ce05c8c1a911b02e4446448b8172122a472c0b911c90d8e05c836280a702e402949ef81722d92201c0b908050f5e05c83d68e1702e438540a181720282314c0b90c51164e05c8592866702e4199431781720c5a25fc0b9097d274e05c8a74938f02e45f049c581722d9a478c0b911e1267e05c8b8480ff02e403f40c181720302200c0b90801048605c812091ff02e447f498f81722b7a4b4c0b914e1259605c8ad4925b02e4496495f81722ad24a8c0b915c511a605c84688d6b02e435a46c181721b023c3c0b90f0d1b7605c86dc8db302e436c46d581721b52047c0b9011d227605c889c8f0302e43c046b781721ada482c0b914b523de05c895e918f02e44c748c381722412419c8c7116d20c64198cb5106122be34f89649103220444248ab8a0603ac19d84a90a86052465b88fc910f0ee41a742cd895218b45bc82cd0c8d043e0c3810e8e4b0de4188820f0e4a2d7a440c69f116d217600b8c7a8f7703d4083885d078226343dd462f8c5e0c2c3234105820a146458e48698bba1dfa3eacae514f11eae1cc8c3e8e37172c606402186ea0082367c37913dd0bce33982f2836319cc0d8430786ea0c1a0d3c1a9034d004600889c68d8b11ac54146a78a322902352c51b17d51a861bc89c48d3b0dd4362463783ce1c6a1f5c5cf07d516fe28288688adf183c4e9455983d6300a2a3c3750d9d14ae28d87aa8a5315bc35245258ade1492293c56f0a5514862b7852683df15bc0f7451f8ade156228bc56f0a51126e2b7849a828715bc0a1449f8ade127a28ac547118507b60f688c28a1f147c46144538a42230a221c517118510d635088c287d3145446143c98c2a1dfa1c9c61b1465004600888aa838713ec0e1424591ee2a6440b41c3824e13b20dfc69d14d902e605c88ae80071a7400140b991561a7c440407d8dce2c5a008c8af117a22ac457856f00071a7c34a86a71186224c44780b9106a06fc44780b91186000c44981c30aaa0ecc287807d0296114c42e888b002210d442741f19822221a0e1c845017220d446181c3111e16fc4c384fb01ba075c5848a8a8387223c46180031126070c1ca839b173621142aa850f0296222c21a884f0022114a0e1c3931186224c4478003017220d442e81c300fa06fe5cd865f0cba0f24443407d8aaa07c434081bf00f9070e42e83930006223c44980b90676230c63581c300fa15242878c6716ba043c5db80c7071e0e2c15981c9133d070e001888f18a215442a489510faa070c3fd82e30062022c0498091133e0e220e1c88f0006230c05c88930a1e052c4458c510a9215443ea89510a7220d442281d701ba16fc22181c30e821ee45f941c3867627e44358bed0712070c1f383e900120c6404d8245016218da221c203042e18dc42780b1088625a426e4b0f961e2f7a365c3b506a10c8608686ca86330c8418c809a84d709ac1004c578bd626fa355c1eb0d55) (q (ReplayFast.packedGroup 6 0xa3e21a828e8523042c26f428f917a223a144caa911c909961ed838a84c3220c50f424784ce287a0dcc1d307aa06e2119c0db1209088e1f48514842b2dcc61141b9824629142b281b8839b27ec5be8ba08073042c111835717ca00e2013c7190d6d007e00f80270511055632281550c85071e58283f9173e0bfc504415581560c5a0a8c555077e18dc07f897f016210ac04641218c5615a427684490242053a0a0c55f0ce22b3c61c80a9157a1c2a089c5cf1485032e5ed8860817b152426c40af866216d204ac857124a25242c78acd06ad01f631982a90f121d5c4cb4047911e2b8c01a8857008e223c3d481550cd2234402588bf04962cdc44383b911920a441498233151e0d4445b8521019a10c427a4035911e31dc014c8d310ae05543d480cb111e011c01488b710ca0994125883d104e226c4688035077a10d40a0814907f607345cf884b01ba19a445f867b0ac213ec453807d1192171c52a811907e21f4c09286e70f621f9c4078153176611dc48c8b9d16661f5203ec61d183100d6132802911a2234c45b883d086a050401a83bf173e0fea01ac85f10ca20f442580dd073600d442581d7074e0e2c58281611636085434086690a7222fc0c98c9f123100d642f886510960e6c41e80dd029200a445b8b9b0ce600d4464866917a622fc35d867b102a229c3a18af114f500a6468883d10ca0394260826104ca092c0148b9b07b20e9c5e484350d2e0fec04a8b051096140446981cd015e150c0a4807d058202f40de88c914aa1f5c5e98a90817b080c1188c3511921f4452a407d87b20e9c2368473042a147c34040298d2e2194195883d01ca0984132824b104e234c3168673086a14040a4807d114e044c3e08669017a22fc25a86f9102a20343a188e70f4e0d24554847b128e00a447b411386f6039441c88c9006a295442f87d9077a0b143a1884b072e2b5a03ec8d3184e10d2023c8570196223c0aa87a90226011c45b8865106601f41f0883d11a20f2c1f283d91736054446481ef038e217a0f7c231056e06f20e3c86511a60e5421a81490dc629f20dec3bd18510546469867310ca0cac413889b0b02171c21a8501029229f440a880d10221d0c47387c50f4e1eb451a834916b2164c10689d70c5101f633488bf096a20f427b88d10cd222fc1b8811b107a01f40e6866311a619a445f843517a6052459d40478226215c44780cb0f52055441e88d1038e011c1b8811b107a19a445f807d037a2f1c04d800902a225540398297086a06f40f7829d077e168448b407d8cc6234c43283fb086a0efc5e984fb0292212c333807c82a30dc4062815105320a5c22c845c82a30dc40628aaf0026002433488bf023620f4147829f009a0544123877f0c3629c20a8c66311a60ef41fd8435039a2f4c27d81490cce0542147c5eb048e0ef41fd843503de15544008456808f20f40e38371023623444328091086a0a540368297053e17ac54486690cc62f4c45f804711a613ec00480130292199c12386e7051e2c5c425429591a20a54453429d8cd2145c54980470012300214ac4350cd22c020e3c8d1086a050643283d917360cac1f288d30ce60f841e588d1098205240a08815101a1d0c3ab87c5038e217c1de8295072e212c49181e9010a068c1478c2502c20884456429586560dfc0b0828f109603741a3428f877a15540f48b4e838f0f645cd832b07ca234c33983e1013a0f2c46884c1104e226c1ca89ed06fe23240b081c71096248c1df81e9033e2d8c05689631849071e1ca832b01ba0d9405c41c18d0614a20a0c3cb07ca29f4469411390ae223c089891f116d044e44781130b1e19a445f866311a6055441e84f717ca212c4768351018a031c1b8824907962e6c33988d1086a2f4c0eb85431721044e351888e8197223c18d88a706121ea40aa8857063e220c192885f11a20704130828f052a221c43281c711922b6c3e081410b5229ec30d8bc10c2a02340be80cb022632041df81e1033d071e1ef8a6a8383215c3d4831b114e234444183e3063e217c1928309155e0dc40e381c10d2e234c49f886507be23242f58c8d053a16a40338bc10c2a1f0429b82010cfe0e0c4f1493f8b1e221a18dc7a9111e19a445f88d10d2e0c6c469491f951e23b61dc88d09143052421a46a3910e2342287c7410e7e1e544758bb486df2814075897883db1ecc4738a0482c718244964037806e057a0aac857000e223a09dc16702c624b209bc06317f903c61f186a2806b0cac47640078cbe28a4453803503ce001c07f8ad4800f00d413a815501e2163c4328c8d11921ea42c08a29114e001c45f88b7096a04dc643822110be27b43e1813b07ca0f6446988a1173504ee3d4827502aa03c42c78865191a232401a88b7026e321c110885f1452229c4f687c30f32001c45f84b512b2056408d8cb117a613a209bca29114e01bc287836f006a28a4453806f0a1e04ec441897f077e234201ac27502aa03c42c788651452229c00388bf0406212c01a8b9b026e22dc07581b30e821e545028158826f09d40aa80f10b1e21941958c8d11921ea42608137019a2b7c11088ed10bd04de51488a702aa03c464688c904ea163c43287a915aa07b43be87c10cc608844698bd310be19cc4f6891f0d7500d60788a29114e055409b80390f8224fc01a8b24927f055407881370f82) (ReplayFast.packedGroup 6 0x318c46043478baa0d1a20fc821169900e610985d7062212a401c403789c6012c32f8871113e20ac598869b11aa19ec2b088a9006e046441f8045024e0d7c27d866711721b9c28c8caf0846013463a8b1886bf11d41e983d5024e158431684f312ea199c48686e70f62203c563813313de1be208cc5ed0a46280c037842108ce126c0f587ed170e1aaa01bc8a90bda232c08c88b906be148c037803708ce120424d435f8cbe21c441f804506be2bfc59541199152197c271841f107e011408c441f8a3217b4501806f083e119c24d81eb0fda03cc35544598da6281222bc74315ad10ae2c08ab10d750d7e2b0889f1056197c43884b102a22fec23f884c82a303942b084b50a0211d40938975065200844ea83d516761e7c4868349099e11ec2c98aa903b61efc40785910fa904664658275113e20ac32d865d0cbe23044388b3109f62bfc23a81270ac22e6c1ea83d30232199c12b835f0dce1ce43d881330daa1d64215893b162e0544070839f133d10ae1d089250cad0fe611880ca87db07ec13943e9845620d21f2c563147d0f8e2b0891d0f321be414a86910c9e19342fd84e6878b0cc41e68996849f16241278bae877b324c06543a38ce60f3465a89150d250dee0eb80df11fa2c2c0a6436d87aa25944788b8e86cb0e8c06540b78da21e1a01bc4670862119405b8036868f1f3c40b431b8d5a259217fc4f309950b76432884b116e2e6c45f839706dd0b5e16b83b70f3a2f944a48bee85af212c164c69f10990b161de80ca8587160420784150c510a761d183bd10f10a46148857e852b157c5ad42918a5e15f2147c53b099509de26584b9096e23920f2c65b11a1071e3a187c5149d0616189899c8243089453d4035910200240658035030a079444788a7038e20f4090883d077e10d434b88d30aaa199445f828f134e09dc55087db0f5221bc57f8b9b02f21212147c0cb1192087441e84350d2e234c2aa88bf051e2e6c14886af083e1fbc06687a910de27e4149c4fb0e721d043cc86ef0f722f62148c69711a60efc21a89170c4617fc582886f07120f2c23a428f95fe07ce3d4886e82431a5c469862d114e10d42aa812117360e541958673105a23242118c5f143622fc06686f915fe20544378743118a011a090c8a70d2e234c2aa86af0242215c18883df11922f0462f87fd0cd5048645383bf086a1a5c469882711361554090886f02a2232421186a709b107960c280351102002406581c70d3e206c43d887f106a196c28c86950296224c44588bd02a22a2a038c51900e10546194862d07be27b42c088990b8e20b4189830b05921f0c3e687c7094e23d448e81b90fd627ac51989ef092615740a84185910200240c281e5110100d64408009006a06140f2c88f10ca0efc4f24185830a146448841858dca2fd201ac009038e00d413a8bcb0d3e072201ac33b03ca00d40c241e5867624440228695109e20bc450885a838f06fc44080ff0aaa002444788a70c6e24f416e852b03ca02320a8c62d086e1dc43b281510e02191405584a70dba0f544e241518c12184455f8b5b0f01002600488808243071c1ec85aa81632cbc45b4009801202c421a81210d3e05440e48c8b0d2e234c42b88bf114628920e4c33b11f220f20a8c27502a2011c0c2c33b02ef24ac41e4151877e1554645863703ce03fc003819d100a1e140ab80630fee0232090c3bf0d3e279443240b18162218c1e289e48163002419d80b1106a223c4398893029222f2058c88f0a3a2602004c009077e0f1414940298006218a004c29d00121a7c01489e910c900a614e8009051e032c014855510ca042c593890280e7141441e402980520fb42548865012a20f44648311042600e6307882314c500a62aa886500720a42004c29d051e00a4004891680bf099c14b4009888a1a7c34b85550fde0024550842b18a6286c214859f0b4a1b140bb87dd00be322c31b843f011a024c16184a100e62e6c058824b11a622fc33d85c28163234c43788bf0ac224ba039c15106da080202fc555088a1a7c3f780090856314c5508a1b08522d740b986c50196145c02f81a3011a024c05886690d2e0fcc1fd405f8aaa2a84222869f0fde286c2148b5d0a2e10ac27885a50b3e102434b81e907f201cc15086050cd2199431e84a910ae0c4432487770fce016c47988311081002650085550c46137c22285550e9610bc0d181a1001207845cf82bd030900a614e869f01ee04243e0829d0d2e0a3c2aa80cb00be00a448b8b9b119204845508bc10bb217340bc8c3110ae12141fa8263136904862aa88c911a62e6c13b8aa10d5e12a400b860516a230c42ad81c907962c3424f862d0cc900a608480ff019a0cec34b839511a620f409084a9122e18140f9802910de0f3423a892714b907ce10783110e3a0d32090c5c5088a23242ec85cd10ae098c112884880bf07cc07f869702422e6c2e982d70e7e1efc4758739123a1d44479821d0b1a183c02f829509d6104c19583950676209c469883d05e612a4324831100522b0c4374121843a16340f980ff019a1abc30284a90ba60b1439c87410e7e1e6437788eb0f7e017c14a84eb0c92190c20684130cca0c4c185882711a620f445f850502410b1610e834913f2194c2cb87c70fd6192418882b7808e21ba14ec9e505270a4c4314295843a1672149c003111d))))) (q (q (q (ReplayFast.packedGroup 6 0xde01b8b148bd317a443f43bb8742279a07fc0ff059107561dd82c8814f1f240db81d5014e230a0edc1db014e054a36cc39b006a0b22176cbcf018901ee188820f00f50bae5cd821718750b26164884a836f06dc32282eb05da1f82367ca23062e1922191c365056a2ad419182e084630c7c118466b91e22dfa31ec6750fc912e628286eb02a512360a088e487db03e433543c1841e075c1cd86ce803f172c00f429f87da0a7a163c0e5172a010c10b871a81af12e406b84cc847308ec2c785ac8223075c116410182020444545422d903a2c0a088c69f05b6040608883e9020204441da869f0d5e20fc4a08018820304443728101107504461168111047218f436c834e845b12345978be70dca03d41ac80cd045a0b1c42288910a86295c3718986845b004c37280cd17ce1a6c34f863d11aa0bc4116854310b20ddc3718b1485930b244224111828e1b94246811107821abc5f787ba8dcb1b2c37242c388320b0a372c6d906a109de556859d139a1664306848b0b0a09da071c41901c6273236cc3c31121123624683c3076a2242246c48d0d36153a2b9c9db16162efa246c6d9091a0f0c0c98573021a08e41ab46d98d3e123624686d9076a249456446e383ae246458588b48db325745f3448d97ce18f44ae448996622242163c23507d1032e244848d09b100be01780ca846308c4065427b858e09ea09bc137019507be0f780ca80130b1c0044035858e00d214ec29d019506f60de80ca8c330b1c30c46d598c2032a040c08101951b4e64a80ca8d971b2c06543218642032a368cbed01950c6618c80ca827f04fc06546c5858e2172357c98d019516c62d880ca8d4f229406546a59752032a226c44d01951a8e47180ca8897112c06546959732032a349cba301950ea61d480ca8d172d84065468798a2032a342ca19019519fe3fd80ca807700ec065400f801e032a33bc9cb019519b64b780ca8133026406545a38b46032a335c9df0195198e33680ca8caf29340654485858e1212024c2c7009118f64f880ca8c771e3c0654637858e2c6a311cb290195188657780ca8c3f200c065461d900e032a2ffc737019517ee3fc80ca8baf289c06545b9948e032a1f3c3e7019516d64c280ca8b5725cc06545a5858e252a042c08501950b6616c80ca85730ae40654087810e032a15ac2b501950f1e1e380ca863f0c7c065408d858e0232160c2c70581168616388dc85cb0b9406542e385c6032a044c0890195164e30f80ca8b2318840654243858e090a170c2e101950b9e17380ca8b1f1874065422f845e032a110c2210195089e11380ca847308e4065423d847a032a116c22d01950c8e19180ca87770eec06543af875e032a1e0c3c101950ed61da80ca8b0f239c3e284cd0ca22a521b6c36d06d115a61e58a9912b512465a28a5488b3025c0f18bcc85f3143417c42b38566032a17cc4d91212319c20242bb874e0aec55a42df8a86158422c402f85be1f8450883cb02362e9c40381eb0922018c017815a85330a5c14c806f0bdd06de17b82f90fc106d60db81b48abb17ac352453185be032a297c66f15d10246402814501220e0a062c15d018a057a00fc255102e085c3ec87430e9e1ca44fd801f014914a6302861d0a521912295c70b198d14a618880ca8a431ee457c45158d3e20f21e1c3c3019513d64ee883c89db0c445a544eb81da2bb223cc60f10490ab655180ca83bb12a436c8a65125a1c344b586a903b908ee11d80ca83ef08fc2ee89be832725b406540b794ce032a04fc397011e24b4397853d02ce19dc0c986fb0dfe1d4439e8a53069a07dc156401d83ae1bbc1f787b902a6065c0c9857b0afe027c00e84790a6202da265c65b14b90bbe32482ef0c8508c62f5823117a912f625a84eb133511fe2e7862d095212b4253879911ea247414a83eb0b761a4434582530c96193433789ef0b721b041f28b2087d7173c31684a9095a129c2b0856511fe161c5328abf07d511ee1ee84bc835f095432d81ae87570eac1a844478baa222a16ec4b5024e27d427b887c835f06bc140c5d5119109fe066810b08fe22da13dc3a1147106be46882dd09da234c447828104f609fc12a824d0082176452e88a7088e22dc56e8561196211ec1dc844d099e132c41e8355024e25d406681ae88f732c445b852d11a6223c44d847a89cb10d4447447b90ca13d423d80cd01b203b407586ad10961dac0f384e508722e6c4fe890f150d11ee19484b513f21ce43a087990d0e1e544fe847b108513d645b883d106629d2265c8d111a6223c1dc84cf094a20f4024849395fe2e6a223c4e30bb2229c468847311a6223c2e284c1044631944b384231546137c46b80cb006a033441e829310962d7c24942dd84aa13d44688bc10b8a09542d3840915ba13b4469888f04f609fc12885d914ba229c1c982dd0772133c2168681107a147c23a8aff07962c7c5cd42dd996222dc25a88d30ac2223c44d82dd074e1a0429c8b71099618ec25383e30f190b764328329116e32c4469856109c6223c5cd82dd150e0efc40688130d02239c3d087b90a72111a27ac5d9114e30ac43442298452032a276c873190513ae5c5879a83eb037c0fa4017802e003400a840689cf0e6c5c944cf87722eec4a08c9d094a0d5a249c68510c9120609380e508ff13dc0fa44778d3a0374627445d824e) (q (ReplayFast.packedGroup 6 0x632052c217014911e6328862882a30dd40a840af873202ba23bc3730e3101f633a807c827f0f4c5bb40bf863e04fa01fc03f017d114e2c68828888f0dd423b42df89e60b7a1bdc50106f507be18f81ee804313dc01044118bd224ca191c229064501ee1cd807a858f2e0416343f58baa11e21d7c5d509d90a3e25b828e8753140447e424187ea09021c8c3d51489077e1bc81de86db04041d443698a06104219ec10106790aee04982ba829f04040a74235846a223a199c6150c0509fe2e7886f116e24ec075827e860b154436a430181ce035447242838d2e2fc44e44281979e14345408bcc83bb150c27f872501d60e6c188820f065606cc39c87410e7e1d4448e8afb0f721ccc3df889505e625a4568807b0c12077213fc329144a083c1888c54801f003c2e7866084df138c222806f111a2f5444181e30d71010601f804114222062111c57513a6191c2fb864883ff0ebc16441f78906050a0d6c1ad108d07d615c86028013037407280090591077e06e8b5e835f24ec437892b11d1068e61882c8829f053c111888e80cb1f040328bd0829f3274365888e815b068c164400f801e0a04056800f088d02b6007869f0baa232a007c00f015a176448940ad801e152a027c0ad02ad003e00785c50b9e0e4444788b70a2621bc0d78453107a2974141893b11da09d4447886f107a0ddc52e860103ee049c45b84f7088a27240fa84a50f820d540668a7f030e013c21984390b861dc40ff870f04de1d3437787a1029e05344ba8055035615840ef426f8cb215341b4404f824e13dc1bb8827113628b413f87a300aa013c3a7832706d907d641e886f024e13dc1bb89c9113609d4009830104de170c2198a2d0f461d3c32c836706d22e6c1e583d507a607d2180c83d10de049c27b83771392024c1998305060219f2199c2e910de049c27b83771392226c13a863f03fe170c2198a2d0f461d3c32c836706d22e6c1ea81f5963e0ccc0fa82c88c7f0ddc31f467d8b8610cc55a8a2d17361e8c3a786588c0320f44378601060618fa300c83d10de1284300863f91a227241dc8435151a11d42a6ca3b1735114e1c8851310de06bc00788b7111e173c4e48a5d0a9a24ec512863f059223441c98435077e209c44d84f30ac224bc5cd84530796256c3f088b1013a1d343a4812d1985114e58f8c3107121f6c5e082bf0572114c3e0463f944a12d443784451392234431f87470f361ecc3f083d315c613cc2b0854315a2308a31fc8e7140a10d22a6c391111e133c46845138b9e1ea21c8c5cf0cb5044606f854302210a0e19481af06f2039409384f70ffe0a0c3a242938de625920bdc2bd02f509ee63982c884470ed4357403587222e6a007c00f0a2617142e7828110d200d41118c2a806b21a44d384230f5221bc2658665111e13044e488d10792163c5e08c65006a26bc46b82c9019a20f41bb85f905262e6c5af827b1275003e2898275001e127432d80b510a9144e289865b0a971764453451384ea2142251c913114d11062a682c8821b0f3422040f981f204343d743bd884e0ef21bec2a70552239209dc37d17720a9409d448988162392233c31d07f5114e21385a70b8a177412a85bb0e3e0a12225c00f0d3608aa18cc699001d08be18c822f0a610e8e117844a8217042c16443538d36272217dc50916390bb634d800e84cf103c1a5867d0e8219443ca8c20801f06fc00741058e8606ca01bc06f143e16c413382ed12c1003e00780370cb502ce31f88e4806f00dc448400f9392041400782fb0cbe111442c882b016624ec0a3887105fb196c316801e85f7216444f882b09122724082800f016624ec45480110fa2197c438818f04fb00443ba85d509fe103c254845500b2114440687b30e8e0dcc13e86310c560a1c36e881f13a62db2143c1b5034e25aa13ec37300221dd42ea84ff081e12a422a880d0fd21d1c10b8c59169a0a54303860d04fa0ec41ea87e08167051c1f48b310202183c26080b3115212a40f281198c5a26aa059c1010b1a0d4c32d859b10b100ee1dd81e4801f003c2a5869f001e144c229852313920eec32d400f84562cc44e4810505fa003c49d81010cb62e5c2f3865d0cbe12743b0869f02320b242a1862d118221c442c84f30ac2095418885cf0b761c7c3d887e70af21914251860508ce16a40268203050d003e4e4810505fa003c01d40998ac213cc3168a0505be07643c6879103a224743da86f913422b1c1e989ee807706fc465400f8cba196c32f849d0d3e18b408c88c110e221642b0825506e6173c1d185bb17361c7c3c68285140a0b240f3803b013202cc64d801907ba0f6c00740b3874a2c7c1fd80b3074a0e0c55a817105f6026a1a3c069018a1fb217ec1bf11222cc438d89c8820b27240a386e5165e0bf449d83e913ce2cc41dc83471196041438dc65b0a3b19741ddcc0b11510d1e0a383e913ce0ee4080831107762e6c339860f0cb618b446f8347118219a443842fd837e272417e88910a3a2cc2386c7a910e11bae3dc87bf14b5147632d867b16290bf6597851d0dd61c3434f88a91196108c2f382fd093a032c22f8be308c91c6612a86d9050a1c8447083348e1b22440a5888a8dd71bac32d46ff900a0e3a375c9c9028e1b94375822b0d3e0b6a375c58106e60ca43168b13007e007e1b9801e8dcb08ac34f88590cb6) (ReplayFast.packedGroup 6 0x3ee32d885681db24ec2df893b088a09d42ba83ad068218cc2f284fd05ea0874003865b03ce01bc41388d1116e0adc45f8cb1077e12d4194856107c603b41a580fb02f903b62ba856105ea087430780cd01b203b40ab811b100a266c0ce879b0f32243429c87c502da1ec440781410c0118ce17a893b043a15d430788990c5a16045ee83df095a129c3e1830b0f3223d448e89eb0b7a176c14a89c5086610dc2b086f9146619341ea83e5056e13cc59744338ed61dc436086dd0cde159435d434192760bd42e285c709fa16fc17a85c70b8a09d449d821d0aea11141d6860f000e196c0f3806f11a222dc15b88bf077e0ca42b084f3096a0f8c219863302fa0d0407dc0fb02ae046c402899b033a1e6c29c8b4881f70eb40f3898b01f61694320c32505b918ce279834b019a055c08d8805133606740cd87a30f3214e403a87350f6215e432082d4886713cc49d821d0c1e23ec1a4817d019a055c08d88050dfe266c0ce819b05461e8c3cc853900ea1cd43d885790c820b421f1c4f30ac2226c1d681e70e721d043cc87b913fa266c563843302360f8c0ab8627166a15b227ec43d09fa16fe41e8003107d13f627183ad127209bc03789f6882f04e43e0437d874213f41a8432787320df41e2425b8aea105c17a4027864e047c12d85bf004d184e319871282db1504309816c840b092c078418b8d822592082c2f5043a2a5c0c581050f99062e06a80e7065615d4339839b05ea087454b87c30f9a1d44102873503161ac403b82a501720f4435b467582121f02335c2211501156604285588cc329845ac8aa912a2231c5c48aac8c7718ec55946598bca2f52148c14d023e231c35881db095a0a44520463f907e22a402d850505ea1cec0938b148c7309542c083290baa085c4fd8a3d0e721cfc47a88eb102e18e462e46298a86085c13a889b104e20f40e4886f0a02175419489fb186a2a7c52f87410e7e1ba439084150f2a23ac3e48ad918922aa455683b10cd5185e43782c71079180e2a180eb0b9627ec3468b950e721d0439f804311e61e5435f88eb0e2e0292300c4030b2d038e28085c70b0227e43a0873f13aa1e544758b5915522ab40718a9b0f0117de41e88a706ee185a07ec3b701fa0d4202fc50d1966325c22c815f1106017c5e745e980de179449e8ad51756220c123410781ea041c23842898a86037c06b82888b8724ec15b8177106627e2150cc9719660a822c8c8d109060eb21a3ca0710ad07ae00381eb068d15d616983ac88bf117c468438181fe2b52169c48306a623420c5c2d303160e022b9c989053d15b607d80ef0f81145e28b8b108ac7207c3b28a4105dd155e57a8563133505b620a816c84cf103c27f87970f9a0a3c52084c904ce03b413b4555810e1f022a9c275056e2f5c436454f91d6257a2a6c2c309a50e0e41388bf127621bc1c188b68a57215c49d8725114d032e0658b108a170ed404a44af8202053c41e41c78f46071c3cd448988120ca41b0448187960f8404e852b092d06b661981ac81131644044441182f210440cf895b05b30b641c643698a0203943f387e9123a239c61a8295136e134c1b4820b09110e0e0728382883b014c146438380422c0a1b3c1e7015a055c0cd844113810bd660388c8819f1ca43618ae10422033c11942dd870605c404d403185c60b84018808a817723242e988a680c3018425780ba84f30bb4468402381ca12d409382dd145a12043d180230e861d3c20e89f906ce1d9c17a871504f1091e1238bce89fb0e844a48aba88f70754042808712b6195c00c81750705118e0ba8018884b135c6044417879a02bc20b813a872b0f3409d42c18e7a1f1c5c1417d97360e5449d402b802a05f4525400d884a0034231802b135d025e2398097058211ea24dc56119622d0208ac47302f201241c1838f03d20b0408a819c88cb087407589cf073625e222fc93b077228aa221c179049100a634f8028882302140cf43ad875a223a1f4c0ff14b10eb6014889086c3085c4c98ba080db119422f806d093507fe0ff82b50da205e41c7423589fa2882115c91d0f32049c2b084fb045613a43138bc284571e6447981270ac211d41b08a1083e3141402d82170baa03740eb86a113b215cc37486f10a8a1f143da8aad188e25aa0a5c1d70ae500a60148a57046a2214115814b0a32142c0f88442845722f411584450822196a115c87f0cb608d444288bd11160fa4080822b14ae261c2cd884f0cbe01144358aff075a153a2a5c6670dcd147e4a6859c8a1f05d434542ff896a0bfa173c60f043a143c4fc408981120b9a11ac2350cb50b265058232846b224452b865f12fa0fa443d881b10d608d41af8986814f03740534187830e147a08bc187022d022e0c3808a8307061c0c1419b83360b220cfc19f059106860d082c8833b067416443c7878e0b220f0c1e10591021604282c8810f021c164408381060b2207dc0fb0591042608482c8820f041c16441e983d20b220f3c1e70591144e2aa82c887670ecc16443a5874a0b221dfc3bf05910ede1db82c881df03bc16440f781ee0b2207ac0f5059103f607e82c88113022416445038aa60b2227bc557059105e60bc82c882e705cc164417182e20b220bac17505910fce34183f2893f1a0c24f44ed8d0615b2250c6830941120e34b89c882770e6409d418d8652))) (q (ReplayFast.packedGroup 6 0x161c2668439071220343c9876b079630cc2a740798a86075c06f850106ee175430785870dd21c84530814d070e227436f407785ea0104109860f0aea0c444de81f30aea19cc17a80410426183c18889bd116e00942a1882711360f3433288bf0ac232c454380771722205407481d90eae02ba03bc57505ea17543078cb1150e161c406405d808201dc49d831105ea15d41ef8445004a226c41384c103e60e6c17a85d50622084c3078373066a0ca402e82c106c21cfc07380d50e621afc03d8ae1083501de012893b0736010418882f504262344413889b088a0eb430788b701d6034c39882cf054601f4076805d10de028c22280251136209c075805d05ea183c109839b0622034c39882d500f20b3c03b807b0eaa15d4339832b03660a9415482a701721ce43a0873f0e8605941e887950d7e097449686dd16fe12dc29f85330e121e941bc85670a0d017617a860f04260e6c18880d30e620b5403c82cf00ee01ec3aa85d50aea0dcc19a8329147a23bc1b087390e7e094412688f30d7e23ac50b860b04b60ac4396872f0e561b24358808f08d2259402e812902d2073c0da86da81db0c4417a82130c1e24ec1cd88b701d6034c39882cf0546209c44d83ad04fe0414051cb9b074e2c1203ec04106220bd4109860f004a0e6c07580d30e620b3c15185d511a2209c44d8575075a028c1ef8b9b00fa0e9c582886e81a71cf461740a381d60cac0d987390e7e1d4448e8afb0f7e06c455b896880fb03ac1cd85d506b20dcc1948629172624e445f843d07c5010646883ad008201f404ac3b9012901f602088d1075a10d4012893b07360bd410e82b7104e226c03e80a3088e2972051c8571136209c15b893b004a0e6c03e85e50aea0ca417a821d0982011c1d6883d0a3601bc33285e9117e0334079810315020d2c2d282630e72220c18e80a3123a078c2d08a8702ba2e6c40281c5074e0e3203ec57506520bd444c83df13da20b425684a706161f0c47a891d14aa0d6c4e2404191a200941d688b700820cec22f843501be15d42a181d70a0208b445f86650a8615d41d683b9056e215c413889b05ea183c03e8b9b10ce329c1018ae7137a2f74312830b06261f0c3e583cb123a1e545ac89c480fb0bd42e385810aea183c33983cd06620e6403e892709222e4425684a704b22992020c8d1075a10d442b82f5127600941cd82b70652087445b80eb06961cfc47589ed0bca15d41b788bf09fa052449d88b7061e0102064c303094101fe0e08574804b0eb40128b31075a2b8c012c3ad004a0edc069810b06a100962ba83ad004a0bb449d844505ea196c44c862d0b02171c1ef89ed095a129c18587c30f3223d448e85bd13d6176c14a89c5086610dc2b086f9146619341f284fb1075009617a893b043a034c2608575075a183c44d882711a2248c1df86d901da09d418885d50b36090c07e81c911de0b043f58731101e0fd41d78aeb154a0b3c16a84a70c620a8c03a8a650d1e0f2c012886f0cca01fc05681a103c207a4064809b04da0dc203fc10901ee09ac3e0402585ea15d419483d506c2009403f40fd8a3603fc3d484e1144a122443740ed927615d41d682f510ae0adc19480ed029220b447d85e50e7208ac52e40ed90ae20f40f3838081a715d407680d301fa2acc17a859b0cb5074e28a883e81fb0b5c1d640d385ea15d41d680ed03a622dc0db859b01fa20f406987a917f1034e2808311104e226c2ba82f50c1e0ddc17888bf0ac212d423a89f3024e0f4c1ea87a30f361e7c58386dd0d6e1ca43df822301a60842111c4b50a020c443078b3b0446161a178c57505ea166c33242e7923a2b044e18c3283a70edc2ea8ab3129206dc34f82f106a106de1db8ab3129223442c1894281db1114076834103a62cbc1a0857501da052417a893b043a183c28080e5008206dc2cd8a9f07fa105417b83490c9e194c62e87c30f9a1f2c3e3891d0d861e543f58b0f14c22a745548b7b075d06de49d80ed0aea05241a08041088a074c31984608083039428082f5043a15d4307835913f20b9c39c87410e7e0ff4479891d0dde1e5447587bf008206da0e9c5750292051c17a893b043a0eb4307889b104e234445b8833077e14042df81db06222a7c20c841503a621bc17b89ad069203440be8653065a0f641c58c5d02c21f0c3e38ac10fd62a9447242f7843a183c3a0873f0f2a1afc47587bf15520a1456983af12be0bdc62241d38a022a7c20c832913f628f439c87410e7e094412688f30dde1e54475866103a624120edc8b70a02051c49d8833104e226c2ba814905ea087430782b7008e170c39c87410e7e23cc48e86ef0f2a23ac3df81b79552165c0ed81b712be192c4e345bf904e226c17a821d0aea18b42cd80e3056d1186457870c868303b417a85c70cb60c3e17a85c70baa15d449d889b104e22dc15b816d82a22972076c0ed088a0bd40b6834101f624ec32d889b104e22dc33288bf196207cc25a85750ac20c4417a821d06e60ca44bd846101b216fc50b8ae10d5a1dac363843900ba27f435e830e8b7f12d42ba856105ea1c7c39087270f32282c3e287b91846122c054446186520dcc10e89fb147a1ce43a0873f04a21e643dc86bf061e308a1f1c32906220874307833506c20b0439f84090fd61afc1fa8461142d0d062ba82f50b3618ca0b6c5d50b8e) (q (ReplayFast.packedGroup 6 0x111405d882711360bd4207814f12762e6c047804d08aa1dcc3ba8751123a239c3e28ab9126230cc2978ab709320014000820d04ed001624c85750ce6009417a800516b2273410f88e4811f079c162808f0ada055c1b381390aa9028e0f3815f0ada023e13185b4807302c401b84450aea0eb401c805d8d3e1472021c2f50b02103c2e485750c5a12a45b583ff008626ac303860d0ce612445248257101a239c3e28339051e02ca01cc2f5006e103c2e48581075a009418f8445005e053c49d82b711a217bc254803901d6150c4e88ac50f260134475890680730b14003831f03ce0fec2b9804d00d211544ad8773173624741414037875a0d1c2518025029e24ec01b80390aea0eb418f802f028e01bc2f2865b026e287c27e85b1048e0adc468824b117e1f0419482c50ac20fec1e5805d023604b40ab80ef05be281446781d90f1a125448e8b6e80bb22c41b54039894615d41d68007004a0c7c0a7893b05ea01bc01c85231272226c41382b711a212d42b0809906520b1421581e70ce60fec5cd857312b6116c2ac403980de15d41d68007004a0c7c0a7893b007203ac04781bf0bda2f5c415889f10e204dc218820301320174025408f8aea0eb401c8543004a053c49d80eb063e00bc17a889b104e0adc04c88bf00ba080c10f820d0532092c52a87d10fae1f4c47387b9101e27fc06b8ad1063628ba017c02f09fe02c2017c02f006f22dc0df88b8805f128c012814f12760eb40a384f3068e00bc2f2865b09fa22fa017c4f3094613c4012814f127600e40758543075a13c401c8037005e017445f81bf118100be0038025063e13c40a7893b0aea0bd41018bd70aa60a64468824b0c6a0b1452a82e10a621f6447a860500ea1d3c38187e7005e1c0419f8577032d01760378575075a00e4012862d006e053c49d80410c0a01742f682b711a20b1403e8b9b011e1164355815b0136256c09c82b3071a1a0429a8182811f0c7c33181170c4a0fdc062407d83662024524405d80de15d41d68007004a0c7c0a7893b05ea04dc2b98a1f086207ec1258635080e295409c87d902b61d0c06381b317360a741c6404185ea16042ba862d17ba26f43e187c711ea24743f589eb0bb616f45d282950e0210dc25384ad086500e61d68007004a0c7c2ba81d503ce1874251806f02be05742b981c50bda15b4110824103fe0fca01bc025029e24ec17a85c50b8e03ec18f8137006e01044534027874e30f443b8206804b009c1d68b31004e01f40128027075a0bb402e81d305ea0ddc01c4025875a009c59880270cb615d41d68025011e009c55980a30cba02bc33d83bb07721da449280f9123502be45483b90ed224944ca87628147009c0128b2f1226009c254865b05ea183c08c857480fb01f416d408f804e0eb4598893b00ba01f417a8575095222640f2407d875a1a7c013405d804e0094489404185ea174c00188a8804f0eb44688435004a229c2ba8027183e21ba013c3ad11a2017449d83b905ea009405d80270426183c188804113ce17da02ec2f50c1e009445384a90176009c18885750c921fcc3a1804111a2130436c8853066a07ca013c04111a20eb404a8435004a229c2548575056e215c02088d1098202ec413889b05ea183c49d821d0db20ca444c8027107a0174047859d0b2e2ab420684130c9619442c2807d00be158427c80a30a7a100c18081c70255028e27c85750ac20bd410e860f00f22db43d887b50f320b041ae84e880fb209c44d80cd06961ce43a0873f0cca24743dc87bf00fa22fa047c2b7065215d442b88a70176209c44d87c30f9a1f2c3e3891d0e861ee43f5834b019a017c03ec4f914b5017e1d6805f117d01e64bb893516d9009e17a84a90aea2264194821d0c1e05242828345058223bc39c87410e7e1ed43f5880f11e61bbc475818505de0a1c2ce8597138e104c2c280270d59017602088d10a260eb41df8025107a079c07f80ad008b1d2c26f4041916e009445383ad05ea2344020894f0869010646883ad086a22dc01288a7075a0bd4020833b036e030c22f4041916e009445384ff095215d415b804111a20bd420780bb11360eb4307893b03b608742b78329107a31643e587c708ca079c318862b0ef61e543dc87eb077e114422a828f030a1924026830907f6011429284e30876207c3b58565158e1b02022c047018a05740e28665028901062ba83ad11a20bd43078025114e22dc4eb87c70fd62de421a4025804a011432d8040808b01e42ba402580820eb45988575075a0174020865b05da009455980450cba1a7c32f837d118220fc2498870804b15d417a85c70b0218b402083ad05da0094222860f127608741cd89ed11320f7c3e184ad094e0c2c47a891d0b7a27ac2ed8295086610dc37c88ef008a0524417405d80820eb402e8b3080ef08b4460405d8aea010401283ad05da197434f88b9107e0444460404180fa07cc03e8575075a234402e8077086a0bd402085d50622209c44d8025088a183c33289e9117e20f42b084fb024e0ddc0eb8475160e0f4c1ea86b7092a033c3d181c280fb15d402080798b360bd203bc3ad11a210d42ba804106220bd4109860f137a07cc02e80771736234417a80410426183c2ba8311137a22dc0128543075a0ee42ea889b088a01e441e8665194e0d4445f80cd193a32c425a849b03fa) (ReplayFast.packedGroup 6 0x130c29c853b023a07840f4809b05d218f44a8409d910e250c1138582810b0134260800105ea175404380050a02051c4688575075a009410b883317022a7c61a88a7082a1ba44068a6100c22e6c1958aab156e0d243a0873f0f2a23ac5548aad12a1018616283e703fe09241ec844302ea05c416e85b90f8217fc04281e900c21f6a043c025075a234416280111276064c2c1835080230134260800105ea001443781470c2e2cfc52e4005804a12bc49d8005009a13040008991107a23441d680110d4a2e6c195839706de3012008c025095e24ec02684c10002001417a80eb10de27ec3a087950c06281452e4005907a15d426083ad004a12bc49d804d00022644468882711360bd40028a250d4a2e6c339832b0baa021c3e28011155a030c04e853b0a82033c40887ad0f5216040658598819f0bd42ea85750ce6209c44d804d156e2ae41d889450f52160431686bb157e2d1a04ec025095e24ec02684c10002209c17a889b010e1f14473883d0aea0eb44688005144a17543528b9b065619cc4c884eb136e09dc04e88110f5a1ea4065c2f50baa15d42c0824f05861e9a04ec025095e24ec02684c10002209c44d80870aea234441e83ad000a28943528b9b06e62adc55c8c0511ce15d433982f5009a12d42b08af3099a1fd401f8be8810f021c406857511a220f401284c1075a12bc49d804d0002001451286a5173619cc04e85710d761ea204ec04d010e14ec468883d004a15d426083ad095e24ec0008005144a1a945cd880d15722adc3d987d105ea079c1628827113612041fd85ff01e2092c52a87a8810f009426084af127601340008005010e2892002c83d09820eb40f3804d00020094257899112762344162882711360bd4002886f0d4a2e6c19585d5019614ec2a0809d11c21f1451a834901b2122a04ec04d0aea1c844068ab71572033c1fd83cb07c2027424b40cf804a0bd418485ff040a2dfa065c04d0982000417a883d0aea0eb4468800510de175401284af12761a945cd832b0ce6264404388e10f8a0d2426287a70b021ea2043c4c1009a021c061ccb11809021e468883d004a15d41d686a5173601344068ab9156e1ecc41387f50ac23012002c025095e24ec194883d0aea13041d681e7009a00044c888d1058a209c17a85d5000a14e40438b9b15fa030c47087c513f6036451a848a818715d440680c31261021e0ff856d010d001602684c10002226c4138025095e24ec05282f50baa0ca44c88575000a32c445f80cb11c21f1451a89fb068a036426284c717421664306864b0b0a100c35886ad0abe1c143ad86e1073e24c40b5881502622a0a065c57505ea1f44054c18f0cc90296026857505ea004413e87d1031d001601284af12760ca417a8a5f009a130400085d51322209c2ba8005068a1ce43a0873f11e6247450587b90d7e0294061857b034e1fd2002c025095e24ec19482f514be013426080010baa2644413889b0aea02a447387c5186a26dc13b84c5082a032c3388004819715d417a804d004a26643d3858508061ac42af875b0e0a0e7c498816b10261ee43fa40a9804a12bc49d832905ea297c02684c100021754413889b0aea1d1c39087b3101a02940a080c3158e15ec0548005034e266438540c3809a15d42b08a5c80ff01fc0264087815a0674043817502f21b443e040bb8a1e1f0205ccad9153a282c3e4892c81670c7c32c40ab85ea08342ba84c90d5a2394520862b0a5e2a9432180ab12c902be012857505ea160431688db02a9029e1da81010d961abc56640a38cba1172047c02509b2032c3a582e4811307fc05684e1033a021c0ba8404809b05641d6404381ee042400c40398202142a01bc0f70ce9001601285750cde19cc43a4001875a0d1c0028001005222e441f82db004a040449d8575113e20ac17a8151162900be4a9880c800b23440028025006e0adc000883d116e209c2ba82f5113605b2002c8b7000220f42808047056e209c44d8575075a009417a85c70c5a001420784a9018626ac0db8607127605dc0728329005e274c3af8039073e06bc197874304cd00e62ba83cd008500be17a85750c5a12a44d586070c1a103c2e385810a02134c562878d0f2e015c47a891d0372236c14a892c800b15d4468862d004a0eb4000883d056e22dc413889b063e0bd4002802f006f18ec49d402f8a86037c0eb85c70a020dd419480e314be083401740058aea18b441e8501004a23441628047056e209c44d82f5036e24ec0bb80e50652054407188bf0406087c1068089000a2e6c33f8c8f0fb605e429b86870ad610440f483f701360acc1c6402f8a8600bc54284d31552263c16187d911ea1b0c3a787e7014d00be2e385810f1a1e5c3c9879111ea1b0c3df87b511b60a42002c5750c5a0bd42e385810ce62924002880d102215043d387ad08f100162ba862d05ea171c2c086731492203440888e70f4e1eb42a64001875a0d1c05880390cb60bd401b840f007211140178025029e24ec2ba889b056e234405d84a90002150c4e887930f221de43df87b508a22b445b686a90afe15e421d81ab0ac500062548575088a0eb405d8025058a0bd4207831f03ce0fec1e580051736000433988bf0a4a25dc0518813009a04ba002c1e70d4e256c1ed856d010a02fc0fb80ac8003009418f82c503ce0fec1e584a90aea)))) (q (q (ReplayFast.packedGroup 6 0x762ba804d0072004e27d85610d3a049c2a54005888a24ec1ba804d0072075c17a80250aea0eb42e3862d10ae0c7c41384e3000a1ce439f88f5123a1efc4f58295086e1d9452080af0aca0f5409183910dad00162848039127603741ba814705ea00941d682c50b8e0ca42c080e113f2080c33f8c650d0e283c26c8c670c0a043c20486250b2a304c2b44003808624ec002886f000621c2002c04312760eb402c80050d3e15d41d682ed06e600e402682f5107e037431f89fb0bc21ce4115801c800b010c49d805906e615d401c804d05ea00141758b9b0e7219cc1e6891d12ee2972002c05f107a016417a8575008624ec46885d5009a209c10b837304ea00e433288bf0ac2004c45384f900d6247400280cd13f61d04375873e80d700e402687390f620632002c04d09f200942ba88d10952158417a85d5104e085c48e800516da1ecc3db806b0f8a1efc6328679155a07d43138691052a190c32383d50c1a0ec2035c7b30f8a1ef43a1802505ea1a1c3028084800b2474479804d095200942ba82f50baa085c1b980390a72151429e86870c0a001426f84091742147c3e58b7b0f720a1a009c025075a0b14000893d010e004c15d82b501222f3c0358ab4810f000449e83ad004a2a0403284db178a04d463285ff0cfd017e021893b00b200e402682f501ba27ec3a086650dde1a7445f4059808624ec1d6805f0aea010c49d803900b22e6c1e683970ce60ca40268857010e20f433288bf0ac22a1c40a88130eae1ee41bf8089094601e427c818912d502261d68001004a17a433580b2810f15d40268043127601645cd837501590166021893b075a016402fc2ed005220fc1ba85750072013442c85e30cba230434e822b0dcd01661d6802506ca00e4000804d10ae234418f86a7060a016441e8a810bd2017c0a184e3010e26bc34a87db05721bfc3c28030810f0eb401283650e9610bc1d180be80b315d41d6802506ca010c49d88d1060a013442b8039028e0dd406e8665117e1a7437186e70a7208ac2f28516808b01342ba83ad004a12a401c80dd06ea075c42b831f104e23cc02289db09721ef43db80570e8606e43df89f90d9e080c302867f18ca1a1a022c91d11e601342548505007203741ba81d70aea0ca417a80250a72151429e86870c0a011437486ed0de223843df87b501c227e4321896b01561a2408f87e2808b23cc02684a90a0a00e406e837503ae15d419482f5000200940a681530f92014408f805708061b3c3f98743008a27e2021c575075a009408084af0a1621bc1bb804315fa0db45cd4043804a040443784af0aea0eb42858377076a01344688665117e17e423a8b9b07960c845fb8389060a195c3ef82b90fb500e61d6803911361a7c44f4039804a0754026857505ea021c021803900b2144c053808912760524195869f104e011c2ea8991013a284c5ee88530f861f34186831511ea24743a1824f157203840688a6c813b1ea401cc043010e00e46218377008600e401280590112021c2ba804d15fe2bf426540398086310c043804300b2009404480a9013a18142ba804d0072052449d80b90aea0f34195804d05ea29f44938815095a1d0c3a780e106c502e6012804300b202242ba8087009a00e40a480ad95fe132a054c575009a009401c814905ea171c32d886f01472bfc52e409d8086009402c851303aa1a02044c51303aa2e6c014868703fe1a5401b841102f20fdc16c81a0808726cc0214045841a132435984be8087021c0a3804d004a15d404e8089007224ec43888d110b222cc0218b2b15fe2c52021c025063e075423d85d7008601140f081e907ee026c15983a308c60e32022c025063e07542eb804507f6066c3b783dd02ea0e1411784708113021c012857505ea21c44688377020224ec19481e50b02028c5894045804a02240568519008902961bf8a51150d021e00884f5010e016204ec0011171021e289802503aa079c07f80ad008a03fc289851b09b502162ea81cc80b30004058400585ea1754026831515d601643f98729142d0006002865f0001004613c883e80030014008802905ea01342608001004a0014080893b10e22cfc163801d8cca2302008c3ad000a1a7c0128005020224ec02684c1000215d417a882b113e21c405282fc800b0134002808503ae037c2a18575045a22fc3348085000a0134260800110de0ddc2ba81d701be150c11688bf0022007457e8664803b01342608001000a02142a181d701be15d417a822d117e027449d8501104e226c4688b9b010e007410480b913fe02a205cc3770f1a1e5c36182c881530bd4104821906ee037c02681d70a861404012857501ae2d642668289131e100c35886550c561cb44cc82ab0bfa08ca04ec2f50aea1f0c47a80a8803b02e404e8ca9003902e617a85d5155a0ddc06f804d0a8614042ba864b13fe31743c687970c1a1b0c05c409d85ea17541bb80df009a14042ba895f003a1e343cb8a0b0d8629844e3401d85ea1754556837701be01342a185010aea009438b80d716b2133414484030d6a11a432a824d0eba1cbc4cc839d055e00740fc4087809a15d455482e70f190216002804d0982000413a80250aea0eb44688087013a23e42808147127620cc17a89911702229c0308b9b06560d243a086ef14c21ce448e8aab0f2a175454f8085082a) (q (ReplayFast.packedGroup 6 0x2344447808501fa02d449d8329114e226c4138015019600c404e86650bea22fc05b856109f22e6c33983cd150e01e440a88130a8a1d5c3dc84ab027500ae46880b51276223c45384a910de226c41380150a5a152433288bf0ac200ac42b800f06e60c4402c8b4d0c9218ac302861101fa1a041d38b9b150e24bc40a824d014b1d0c1808b5e80b30c441b9820f09f215843f387f30fe223cc3cc891d0e521ee40958287083a0a12015c0cb00b202d421f847311a224ec194801509821b6404a802b04c6013459a80c9040100ae45f847308d62a043e0802b093e28340b08181173619cc1e680a4816b025406880b481c3144c1f440b5802a234404a80110a3602e405a80cf01b202f436240b7819601641d38095017e1a04018854909aa101404e81eb02f500563d48014809f144c1e380b6802b223c468810301c2120c07684350a7221bc4538015173619cc1e680790995005646880ed0aa2152408182c501ee025409887c10cca03cc09a861f002a17fc4ad83f705720b8c37f804e812b196c3d480948217040c0768ae301fa14e406e814a81fb144c1df8680812b02542c840c3820603dc0978128812b2344447843511a2223c41e886f01fa030c04a83b9001e0ddc1888137114e042c10185f714c6199450987270a4222fa085c88f012a04dc453805b0a0a0ddc1dc8665117e15841aa80cd021608d40eb8970826f004407080b9026e021456689ae81872344447883d10de03f4260817712761b640a988a70012055406580c304060d3439c822b0995055649d883d0982215c295800f041e0c4449183bf142617da061c5050196030c0428665117e08ac093847515fe1b9c58b83cb17360ecc0d1415381fa130449d86d902ee20f4437801101c202e405a8665010a080c45f89af0456033439c834c81fb040c07d80e102aa03f40a94155820603dc07080fb004a04bc0a9c1771276223c41e8ae310ae229c076805b0a72144c0eb80dd097104be08183c3025e1a0420284d70b5505461078b3c828b0e940bc819e80470e9402440038006008a000c3bd000105061998000826f2ce4000413186460002097c3ed000104b617d8000825308e40004121847a000208ec693000104661fc8000822f3134000411184620002087c623000104262948000820b113400041038b1e000207ec23b000103ee342800081f3133c00040f78da60002077c229000103b61568000816f02dc00040e983de0002073cc8d00010396090800081c706f400040e190d2000206cc3c90001035656d800081a720dc00040d18aba0002067c3930001032e2ef80008187233400040bf9346000205cc5dd000102d64d3800081671b34000402d805a0002058c0b5000102be2168000815b129400040ab90160002054cc7f0001029e33b8000813f19b4000409d88520002049cc5f000102462d18000811f305c0004089982a0002043cbbb000102165e080008017002c00040818c42000203fcb37000101ce550800080d7000c3884065800612ca02fc9e1000101664d2800080ab185400040518b3e0002026c2250001012e11b8000808b08fc0004043884e0002020c593000100e630d80008063169c00040298b520002012c5ad0001007e2d78000803b1084000401188460002006c5eb000100162f3800080071634000c3ad0002226c34f889f0003000405880030cbe007c001800504ea00942ba83ad014e24ec01c804d05ea209c4688011107a07240f8800d114d00462ba8025075a18b4026882705ea00142e580a71276085c01c86a5173619cc1cb832b0cd222fc2b086f90856205440688110e861f143d6834b152e2ab412780e70c1a1002006c01f0006001413a80250aea0eb446882c5014e24ec2f8804d104e00e417a81d70cd222fc02584fb0ac200741ec82490b72195c1828c650fb61a040c0846f0c0a00340088a96803f1ea4001401d8006001417a85d50aea013401283ad014e24ec1bc803901ba075c10b82eb17361ce43a0873f072e0cac1a18751123a1ee4475805505e62ae446c8aad013d004623e87ca800b197c0234003800202c40018871005221ba001c003008624ec00283ad0d3e0eb4008801d1629001617a80030b02010c49d857500720134413800506e6085c2e58639031e18b406e87d90fa21f5c122801f0e521f143dc84a9136216642278bac800b000c2ba83ad009a009442b831f00fe0b14002883d0062229c2f7867b117e14341508a8101e608845ff80810c6a31940474031800a20f42ba83ad0006009403f82c5000218b4021893b10ae0c7c17a8039127a01bc0208b9b072e0f345248491102a203412587570f8a0a642da83c504062a041518bdd0d5617ec30280308083000449e8025075a0b140018305008207ac4ad8657150201945ae861e808300941d682c5060a111418f803909c601043e1804518ca152433c82b90da200c40498280808b1df401283ad058a0c140378001127a0c7c17a82f90d0e13640fd860508a5010617a85c70aea18b402683ad004a0c7c47a891d13d6295414a843704961d9414c8a4104060102002c2f5000615d403f85c70c5a01344138043127600e40a381d706ea037400e88bf00b22e6c00288a700e6011437387390f621f9c58b805113f22ecc46c8b79023e083430388e480b300e449d80dd0aea0e5c5248809035d) (ReplayFast.packedGroup 6 0x14e404780290812080c269890b0b8500b62b4838a802f003404f80048027000c0028013002e0d643348827113622fc41e893b008e158427d88f9005a075c06e8037123215f429c847f01da1ce40ef40378006173c27d85610c5a1ec43de891d07e2199c36189a10df2094c0928ad90ce60f5a016c003008e013c07e83110c0a021449480391305005e00180130982001400b88bf107a24ec437885704aa173c23b83f1009e1b9c34e40178006004c00884c1000a024c09680170b8a319441e893b10de215c05487ab08ee2e6c16286a3021d005e04985510a92142406c80170059004e002811700d6000c13a88bf107a24ec15b8013006d01ae08b800d0022024c28485490aa2005c0364005800a2b92029c2e100a6022a033ca811649019600182550b9e23d448085bb09de044a002c8d105da001200ac6f9126a2462002c015107e001445c80df0a86075c468865d00ee0d4a002c8d1093a02c428c8011000a01b451b84d880bf0a4c591401591a20bb400a405995ea00fa00ac8d11662000c46880590cba127402f83530cbe00545fc88971056227c41f8b2f11820ddc1af405991a20d4c00188d11056227c41f81490cba1274460805f00b222e202fc00500221464058806d08d611b4281807080b30d7c16d405597e2000a026c85700de003445f8939018a039c137404b801a0982011c02300aa0134025846e80ab000c0bc802308e600341d28055012e11bc4418067053609cc31b8c4080ab05e4239800d074a097c16e832514f218dc1c7402b876e11cc01540538c6a29e2020c119001a010405b403781ca00dc13d801109bd000e32d80028093075c16f4043876e0d3c1a880f50159000e3d48002803f010c090801e80730f641d281a28007000c56e402b82f212144d44021873632e200cc941010e1bdc00c4015876e017a005c3db08cd000e468802b11a221bc00a88b7111e000c07c807f107a215c1bb800b114e06ec01080a31735008644780b5004202140bc86188043229c00a88b7111e03e441e8501159614e433288bf096a2db435e89f28017223c468800300fe215c43780f9107a0ddc00a88b70172199445f85610bf211d42588b9b07962fdc0bc8175010a02ba001c86f002a22dc44d882712760ca40488003114e002c5cd817d079a19cc01081470072215c1b989bb0bb21ce40ee88f30ea224742c5837f150e06b201cc00b173619cc43783cd002a22dc00188a70072150c03c4039911e032c0058b9b0ce621bc1e6809102fa000c453893b0652005446888b711360efc02480850a5a199445f84b50ac22a1c5a98815101a1d5c3d383c5066e0aa4035402180162e6c437883d02ee028a005c015116e000c45384ff012221bc49d832911a2223c44d80210016215c10783730622176401c854301d60e6c51e8c350322287439087b3101a19341468abd00a500e6453888f0016215c2ec831112760dcc10783a70952005445b84ff03ce00e434085390cca22fc25a856116da2dd45b887bd089230da01cc039010a110403a4049820a1a02005c3a7002a032c02a8681010a012407380ab0016034c04b888280ab19e408240218006229c048801512762344447886f116e209c41e8177106600c40108857041e29d44dc4031873622aa010c0cb0042323c02a810480430e9c00a868100b20212001c09110de24ec1948015116e11140018b9b02fa297433983cd096a2a1c40a880d10261d5c3d387a1078a0cdc4fe82a908721db40324003888a024449d88d1111e21bc00a88b7000605dc1b988570cca22fc279856100420b7c50288cf03a207643c68495123a0f4c5b7400391a2033c05c8445012221bc49d8329002a223c45b889b104e023442b820f0622199445f8003096a13cc2b084e7107a079c03a8539191e17d402a803108120bfc5b8878d094e12b43cc8a0b042901d61d380730d021f6c3028179028a067403a80cd13f20e3c39f82a30e660b42046c09110de24ec194888f11a2005445b8665117e13cc2b08003107a139c010c06f0cca22fc06a83a7019e02e400a88b703ce262c01085390cf202fc047856d0812055c08d84bc80430e9c03987db00460234073878a800722fc2b08015116e13cc25a80b9088a21bc49d8329104e0e0c010822b04d2049c2a087830dce1ec41e983d502661254001409192762344447886f01f603b442b853906e6024445380c917360f34339807980f22972064c015127621bc46880fb10ae0dcc04888a7111e03b429c88b70192199445f81ed16d9041600a80f78062121c05940c9802a24ec43788d101f6215c1b98091111e03b40818c8f09ee07d42e080b28123223c46880ed0a7203ec42b810310de005445b84450172199401888bf081212d4279856105fe2dc43c684ad0f32282c6114045867a024200cc357008a006205bc01d003d02d6081810507721a040948487084a0d42046c08d013605cc0cf406b80d61e02052ca6903c604f42b5817f039502561d28059822a05e41324015812a112c3d488d100b20054272405991a2025407c888e8057120c44740158b2202d445388d1127612a400a84c10db221bc44d8827111e00ac04280fd016e215c00783110cca22fc02c8b4d0c9218ac30880a517360e9c340853916da1ef43a18334814b15841b98673079a2a1c4978079102a093429e80a4816f))) (q (q (ReplayFast.packedGroup 6 0xc41df8009008e00840a8820f0d02333c3904009800600044538005127620f40e084c11066052400380310b9a18b427f889b104e21bc0088539191e17d41b48009059a00ba008c00310de070400088a7000a24ec41e84c1106605240038031077e149c33d88bf0d0218140428b790fce043404a8b9a800f000c00088a7095217343168827098203b429c800f03ae06ec1bd83a914e612e43d8805711e6247415b8123000d003e00180ed0206000464784f7016617cc18f8119023a00cc071400d800618b414a84a916f200f4323862f0c22182418989c5125a29940d4896a800f04fc18b400580060014000866915ed001645b80030382001c49d8005000221444378857144a2bf423b8b9b058a03b463282b9057a13b40a040058006000431688271136229c45b886f0b9a19ec254800d065222fc070800517360f343398055124e205440886110c121d5c3df83950626191a002c00f01e62a040738005004e3192002c3a70a1a1a04039800509b20c94034805103f5003e1d3850d14b211643558c65057a026a006c0030206013c1628305063e0464071808905c2022c31a80e88013000c316829509522de4323862f0c221824189818b1389001e0e0800102ee001c49d883d114e22dc437885700120f040854009916e00040aa804e800f05dc0e08001000e24ec413889b107a229c45b886f03ae002436c80030b9a12a4316832903ae03742828c1d060e285439c87410e7e048c02b891d0f721efc14a88d90e0218bc0b1400980060004453867b117e03b418f81190a7231944ed867f023a1ec45cd84d50219001e0018177038200041df889b107a24ec45388b710de1734254804f01fa0ca436c80090c0a021438087e70fe623cc48e874300aa0d345cd821b02f200b2002c50d05f2136412f809d014a026a000c0050d3e001421a8013000a03e400284830006000402385cf1276226c4138013000a003445b800f0cd222fc6588007140a1e3400b8792800f000c25a8561008e0c4449d820f0c5a001c1ac889b028e0efc0f38011173605f419586730df224a440a880d102618143a187a70f421ee4340834b0b12266c29c80588023000c1df8561008e173c44d882707b2092401c8b0507f605d40428aa70d02046c29c8c8f0cce266c2fa82070f1a1ec43cf890d0f8226dc56387ad101e006c127848c801f000c00688b70c5a00041ac893b1136004c0a3800501da1a943348539173622fc19586731962158425a86f9101a204c47387a70f421ee426685891336155c01f400d800618b400080470b9e24ec44d882700260014008851b0cd2005400f88bf1736158419586730df2205440988110eae1cd43df800d062201ec32286470c1212b409d83d1079e24b429e816709761c1a006c011014e019a000c0050906000c437893b1136209c3168001001a215c2e78255144a0c44142871f0e4623d42dd87eb07d6191a006c003000224ec316886f001e22dc194889b104e004c0a38005001a01bc00e88bf1962158425a8099077e079c4c5829f0612220c0d2802302fa2e6c1418673079a20544068813102229dc3d3874f0eae1ee43df85b30b6e22ec1e28ac70c8a0a94060853b0fe9008e001801300de003400283bf03ce262c320829e803b000c009806f001a09d4316886f001e22dc271851104de013410180e703ce2f3c0f1813901d60c74025815b00fa15cc31a80c700690006001893b10de003c45b889b104e004c002810302220b140768857144a2bf45cd8001013203ac45f893900ca1ce43c689f90406008c0c3801d0049008e00185390a6a009420484d10c9a0e2c1e58920801f000c009800509820044068851b10ae02f40078085004a11dc0778066803f000c00383a704922c1426c84dd04e203c40cc40178f7e000c316801e802b03fc28984e08027004c21a800480270014009883d0906000c00b88b7000a0ee431680231286221c02180ad03ae150c0638249173619cc3348015117d008e00180050c5a005c45b85011136209c437802903ae150c06f80810056215c2e7837700460c44373871f0f621f9c06d814d15c22ecc46c8645023e1824472402b80fe0012014c003077206dc3d58b9b008a00ac0428acb191e0af42768141057e041c1d54017800a0ee44a180871599004e0028483002600a400b88bf107a24ec02488b6802f000c0148013000a0efc00b8827113622fc41e893b008e22dc6588561029220cc25a862d006e008410786810a72312c61a878d0f6611fc2bc40378006001431684b500c203b45cd85390ce62e3462540298cd2005a010c003008e173c49d8379010a042401c87f302fa115c5cd401f88fe0c4432340178006004c0bb8827113620f449d886f116e20cc1948501002e150c010801f10ae2bf401186e70df61ce43c687b10f922d0c4ff89990141008e00185cf03ae23d423f8a0b049e15fc58582328043000c2a181d70a020ca4316839b0042254c0c88a1d060e1d043d9880d0c9a12dc09183ef15a2292402f8a2e803f000c006800502060b14020831f0232007c02980e2802f000c49d886f065220cc0bb801710ae173c57e8255173600041078888800300141df810301da07fc64780010175005e0018005077e22dc437893b107a005c0148085004605f45cd854710120a0a014c00d04ea24ec41988b70d02) (ReplayFast.packedGroup 4 0x22005cbf9001a0564001862d000a002c007869f0006001412a862d107a00a41bb81bb116e030c18885d11699003e00185cf04aa234441f810106ee016c188841f051500360ac8005156601fc000871b11a1002e00084a2800f247402a4005800a001c1a940098d3e00ea003c0051662000c000805d000b2b8c63c8003000200140e0893b114e19ec45f80070cd2000c44d8001114e13fc004800d11ce1d4c47086fd09521734316882710de0ca4007800b01d6150c1cd834b01ae134c26689ff1552086c105840b0ca224dc19386b111ca159437a86090c2605bc1658194801b000c2e687750f661fa4406800c801f000c1888a2504aa191c41082848017000c0a38001114e12a42e6862d104e003c29c800b102620443dc87bf0afe2ec4323862f0aca0c4c385400b8006000400784f70286323c42b81e7077e229c33d88bf00aa2e6c00584ed02820afc2b682dd064a28c404184170f09003e001885703ce0efc00088a70cf622fc31686810c0a02145bc87e7123a01545cd8179014a14dc441855b18d20fea004c0030002229c33d88bf0cd2000c260800f01da040c000800904ea17cc07b4009800603b4162810310ae0c7c08c80e305c2123c31a80e9052e018c0454007800618b40028001114e13fc49d81c1098220f44198149000e)) (q (ReplayFast.packedGroup 2 0x60018001000e0d6415b8a6f114e20f40028043010223441dc800b116e18b41888a72801700141a789250159002600280f911a1001e169800b0012001c43840098016001434f80f8800f000c002814f00120c44316800111a222a400c831907422d345cd80070fcd00260a380050676000422f83190cba) (ReplayFast.packedGroup 0 0x3ad02b20b4c00082ed00120006000865f000d))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h60 h62 h92 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z859 u89 89) u113 113),(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101)⟩,⟨⟨(R Z270 u5 5),(R Z4068 u32 32),(R Z270 u5 5),(R Z270 u5 5)⟩,Z980,(R u101 Z1932 101),(R (R Z3209 u122 122) u125 125)⟩,⟨Z480,(R u71 Z1169 71),Z2236,Z3456⟩,⟨Z644,Z1472,(R u57 Z2490 57),Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3916,(R u1 Z38 1),(R u1 Z38 1)⟩,Z891,Z1750,Z2799⟩,⟨⟨(R u7 Z338 7),(R Z4100 u62 62),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1022 u92 92),(R u101 (R u71 Z2000 71) 101),(R u128 Z3306 128)⟩,⟨Z497,Z1220,Z2268,Z3509⟩,⟨Z703,Z1527,Z2580,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z911,Z1814,(R u56 Z2878 56)⟩,⟨⟨(R u1 Z398 1),(R Z4145 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1072 u69 69),Z2117,Z3337⟩,⟨Z531,Z1300,Z2340,Z3569⟩,⟨(R u71 Z742 71),Z1543,(R u123 Z2625 123),Z3773⟩⟩,⟨⟨⟨Z180,(R Z4015 u62 62),Z180,Z180⟩,Z945,Z1866,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z454,Z1124,(R Z2169 u122 122),Z3424⟩,⟨Z599,Z1358,Z2388,Z3610⟩,⟨Z787,Z1584,Z2681,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z868,Z1712,(R u56 Z2757 56)⟩,⟨⟨Z293,(R Z4072 u32 32),Z293,Z293⟩,Z994,(R u101 Z1937 101),Z3231⟩,⟨Z484,Z1182,Z2251,Z3467⟩,⟨Z656,(R (R Z1495 u89 89) u125 125),(R u57 Z2503 57),Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3934 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,Z1755,(R u56 Z2807 56)⟩,⟨⟨(R u7 Z343 7),(R Z4112 u62 62),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1032,(R u56 Z2028 56),Z3317⟩,⟨Z505,(R u57 Z1239 57),Z2274,Z3515⟩,⟨(R u7 Z713 7),Z1531,(R (R Z2589 u113 113) u122 122),Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z916,Z1822,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4155 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1078,Z2135,Z3353⟩,⟨Z552,(R Z1312 u58 58),Z2361,Z3575⟩,⟨(R u71 Z751 71),Z1552,Z2650,Z3780⟩⟩,⟨⟨⟨Z184,Z4033,Z184,Z184⟩,Z952,(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z458,Z1129,(R Z2193 u59 59),Z3433⟩,⟨Z612,(R Z1366 u59 59),Z2401,Z3641⟩,⟨Z798,Z1591,Z2688,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z876,Z1727,(R u56 Z2769 56)⟩,⟨⟨(R u71 Z320 71),(R (R Z4077 u32 32) u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,Z999,(R u101 Z1941 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z488,(R u56 Z1195 56),Z2258,Z3477⟩,⟨Z674,(R (R Z1499 u89 89) u125 125),Z2557,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,Z903,Z1763,(R u56 Z2815 56)⟩,⟨⟨(R u71 Z363 71),(R Z4129 u62 62),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1049 u5 5),(R Z2058 u120 120),Z3322⟩,⟨Z515,(R u57 Z1248 57),(R u37 Z2291 37),Z3530⟩,⟨(R u7 Z720 7),Z1535,Z2594,Z3758⟩⟩,⟨⟨⟨Z156,Z3987,Z156,Z156⟩,Z922,Z1839,(R u57 Z2926 57)⟩,⟨⟨Z443,(R (R Z4165 u60 60) u62 62),Z443,Z443⟩,Z1099,(R Z2142 u58 58),Z3380⟩,⟨Z571,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2372,Z3589⟩,⟨Z762,Z1569,Z2657,Z3786⟩⟩,⟨⟨⟨Z188,(R Z4048 u62 62),Z188,Z188⟩,Z966,(R u101 Z1899 101),(R u57 Z3117 57)⟩,⟨Z469,(R u7 Z1143 7),Z2223,Z3439⟩,⟨Z628,(R (R Z1388 u89 89) u92 92),Z2436,Z3651⟩,⟨Z809,Z1604,(R Z2695 u120 120),Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z880,Z1732,Z2788⟩,⟨⟨(R u71 Z331 71),Z4091,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1018 u92 92),(R u37 (R u7 Z1974 7) 37),(R u128 Z3296 128)⟩,⟨Z492,Z1209,Z2263,Z3501⟩,⟨Z685,Z1508,(R Z2565 u58 58),Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,Z1788,(R u56 Z2863 56)⟩,⟨⟨(R u71 Z370 71),(R Z4138 u62 62),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1058,(R u57 Z2074 57),Z3327⟩,⟨Z523,(R u57 Z1254 57),Z2329,Z3563⟩,⟨Z728,Z1539,(R Z2615 u59 59),Z3762⟩⟩,⟨⟨⟨Z160,(R Z3997 u62 62),Z160,Z160⟩,Z935,Z1860,(R u123 (R u121 Z3026 121) 123)⟩,⟨Z450,Z1112,(R (R Z2164 u105 105) u122 122),Z3386⟩,⟨(R Z595 u92 92),Z1341,Z2377,Z3599⟩,⟨Z773,Z1580,(R u56 Z2666 56),Z3792⟩⟩,⟨⟨⟨Z264,(R Z4063 u62 62),Z264,Z264⟩,Z973,(R u37 Z1909 37),(R u128 Z3198 128)⟩,⟨Z476,(R u7 Z1149 7),Z2228,Z3449⟩,⟨Z635,Z1408,(R Z2456 u64 64),Z3656⟩,⟨Z833,(R u128 Z1652 128),(R u37 Z2710 37),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,(R u37 (R u1 Z1678 1) 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z284,(R Z4069 u32 32),Z284,Z284⟩,Z986,(R u101 Z1933 101),Z3211⟩,⟨Z481,(R u71 Z1171 71),Z2238,Z3458⟩,⟨(R Z647 u69 69),Z1473,(R u57 Z2493 57),Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,Z892,Z1752,(R Z2802 u120 120)⟩,⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,Z2011,(R u128 Z3309 128)⟩,⟨Z499,Z1222,Z2269,Z3510⟩,⟨Z704,Z1528,Z2583,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z912,Z1817,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z410,(R Z4150 u60 60),Z410,Z410⟩,(R Z1073 u69 69),Z2122,Z3339⟩,⟨Z541,Z1309,Z2342,Z3570⟩,⟨(R u71 Z745 71),Z1544,(R Z2643 u113 113),Z3775⟩⟩,⟨⟨⟨Z181,(R Z4019 u32 32),Z181,Z181⟩,Z947,Z1867,(R u123 (R u121 Z3038 121) 123)⟩,⟨Z455,Z1126,Z2170,Z3425⟩,⟨Z602,(R Z1363 u59 59),Z2389,Z3613⟩,⟨Z790,Z1585,Z2682,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z869,Z1723,Z2760⟩,⟨⟨(R Z295 u69 69),(R Z4073 u32 32),(R Z295 u69 69),(R Z295 u69 69)⟩,Z995,(R u101 Z1938 101),(R (R Z3232 u59 59) u64 64)⟩,⟨Z485,(R u56 Z1186 56),Z2252,Z3469⟩,⟨Z657,(R (R Z1496 u89 89) u125 125),Z2511,Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3935 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,Z1758,(R u56 Z2808 56)⟩,⟨⟨(R u7 Z344 7),(R Z4126 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1044 u5 5),Z2029,Z3318⟩,⟨Z509,(R u57 Z1242 57),Z2275,Z3519⟩,⟨(R u7 Z714 7),Z1532,(R (R Z2591 u113 113) u122 122),Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3977 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z917,Z1824,(R u57 Z2923 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4156 u62 62),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1082,(R Z2138 u58 58),Z3359⟩,⟨Z558,(R Z1313 u58 58),Z2362,Z3577⟩,⟨Z754,Z1553,Z2651,Z3782⟩⟩,⟨⟨⟨Z185,(R Z4035 u32 32),Z185,Z185⟩,Z958,(R u101 Z1891 101),(R u123 Z3050 123)⟩,⟨Z459,(R u7 Z1135 7),(R Z2194 u59 59),Z3434⟩,⟨Z615,(R Z1367 u59 59),Z2421,Z3644⟩,⟨Z801,Z1592,Z2689,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,Z877,Z1728,Z2772⟩,⟨⟨(R u71 Z321 71),(R Z4078 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1000,(R u37 (R u7 Z1962 7) 37),(R Z3237 u59 59)⟩,⟨Z489,(R u56 Z1198 56),Z2259,Z3485⟩,⟨Z675,Z1500,Z2560,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,Z904,Z1765,Z2817⟩,⟨⟨(R u71 Z366 71),Z4132,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1051,(R Z2061 u120 120),Z3323⟩,⟨Z519,(R u57 Z1250 57),Z2299,Z3531⟩,⟨(R u7 Z722 7),Z1536,Z2597,Z3759⟩⟩,⟨⟨⟨Z157,Z3993,Z157,Z157⟩,Z924,Z1843,(R u57 Z2927 57)⟩,⟨⟨Z444,(R Z4166 u60 60),Z444,Z444⟩,Z1101,(R Z2143 u58 58),Z3382⟩,⟨Z572,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2373,Z3591⟩,⟨Z765,Z1571,(R u56 Z2659 56),Z3787⟩⟩,⟨⟨⟨Z189,Z4049,Z189,Z189⟩,Z969,(R u101 Z1901 101),(R u57 Z3118 57)⟩,⟨Z470,(R u7 Z1145 7),Z2224,Z3443⟩,⟨Z629,Z1396,Z2439,Z3652⟩,⟨Z811,Z1605,(R Z2698 u120 120),Z3832⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3909 u32 32),Z35,Z35⟩,Z881,Z1734,Z2796⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4097 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1019,(R u101 (R u71 Z1988 71) 101),(R u128 Z3297 128)⟩,⟨Z493,Z1210,Z2264,Z3505⟩,⟨Z699,Z1517,(R Z2566 u58 58),Z3718⟩⟩,⟨⟨⟨Z87,Z3953,Z87,Z87⟩,Z908,Z1791,(R u56 Z2865 56)⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,Z1060,(R u57 Z2076 57),Z3328⟩,⟨Z525,Z1288,Z2330,Z3564⟩,⟨(R u71 Z733 71),Z1540,(R Z2616 u59 59),Z3763⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,Z940,Z1861,(R u123 (R u121 Z3027 121) 123)⟩,⟨Z451,Z1115,(R (R Z2166 u105 105) u122 122),Z3388⟩,⟨(R Z596 u92 92),Z1346,Z2382,Z3601⟩,⟨Z776,Z1581,Z2675,Z3801⟩⟩,⟨⟨⟨Z267,(R Z4065 u32 32),Z267,Z267⟩,Z974,(R u37 Z1910 37),(R u128 Z3199 128)⟩,⟨Z477,(R u71 Z1158 71),Z2230,Z3451⟩,⟨Z637,Z1447,(R Z2458 u64 64),Z3658⟩,⟨(R u65 Z840 65),(R Z1653 u92 92),(R u37 Z2712 37),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z865,(R u101 (R u65 Z1692 65) 101),Z2753⟩,⟨⟨Z287,(R Z4070 u32 32),Z287,Z287⟩,Z992,(R u101 Z1934 101),Z3225⟩,⟨Z482,(R u71 Z1172 71),Z2241,Z3460⟩,⟨(R Z651 u69 69),Z1487,(R u57 Z2497 57),Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3924,(R u1 Z42 1),(R u1 Z42 1)⟩,Z894,Z1753,(R Z2803 u120 120)⟩,⟨⟨(R u7 Z340 7),Z4108,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1025,Z2022,(R u128 (R Z3311 u120 120) 128)⟩,⟨Z500,Z1225,Z2270,Z3512⟩,⟨Z705,Z1529,Z2586,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3965 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z914,Z1818,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4151 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1075 u69 69),Z2126,Z3351⟩,⟨Z545,(R Z1310 u58 58),Z2344,Z3572⟩,⟨(R u71 Z748 71),Z1545,Z2647,Z3776⟩⟩,⟨⟨⟨Z182,(R Z4031 u60 60),Z182,Z182⟩,Z948,Z1868,(R u123 (R u121 Z3039 121) 123)⟩,⟨Z456,Z1127,Z2185,Z3430⟩,⟨Z605,(R Z1364 u59 59),Z2392,Z3620⟩,⟨Z795,Z1586,Z2683,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z873,Z1724,(R u56 Z2765 56)⟩,⟨⟨(R Z296 u69 69),(R Z4074 u32 32),(R Z296 u69 69),(R Z296 u69 69)⟩,Z996,(R u101 Z1939 101),(R (R Z3233 u59 59) u64 64)⟩,⟨Z486,(R u56 Z1189 56),Z2253,Z3472⟩,⟨Z664,(R Z1497 u125 125),Z2541,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3936 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,Z901,Z1760,(R u56 Z2811 56)⟩,⟨⟨(R u71 Z361 71),(R Z4127 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1046 u5 5),(R u56 Z2031 56),Z3319⟩,⟨Z512,(R u57 Z1244 57),Z2276,Z3521⟩,⟨(R u7 Z716 7),Z1533,(R (R Z2592 u113 113) u122 122),Z3741⟩⟩,⟨⟨⟨Z141,(R Z3978 u62 62),Z141,Z141⟩,Z919,Z1825,(R u57 Z2924 57)⟩,⟨⟨Z440,(R Z4159 u60 60),Z440,Z440⟩,Z1091,(R Z2140 u58 58),Z3372⟩,⟨Z569,(R Z1314 u58 58),Z2365,Z3578⟩,⟨Z758,Z1566,(R u56 Z2653 56),Z3783⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,Z961,(R u101 Z1892 101),(R u128 (R u123 Z3083 123) 128)⟩,⟨Z460,(R u7 Z1137 7),(R Z2195 u59 59),Z3436⟩,⟨(R Z621 u5 5),(R u123 Z1385 123),Z2433,Z3645⟩,⟨Z803,Z1594,Z2693,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z878,Z1729,Z2784⟩,⟨⟨(R u71 Z327 71),Z4080,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1003,(R u37 (R u7 Z1971 7) 37),(R u128 Z3291 128)⟩,⟨Z490,(R u56 Z1201 56),Z2260,Z3498⟩,⟨Z677,Z1505,(R Z2562 u58 58),Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3945 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,Z905,Z1773,(R Z2856 u120 120)⟩,⟨⟨(R u71 Z367 71),Z4133,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1054,(R u57 Z2067 57),Z3324⟩,⟨Z520,(R u57 Z1251 57),(R u101 Z2311 101),Z3534⟩,⟨(R u7 Z723 7),Z1537,Z2606,Z3760⟩⟩,⟨⟨⟨Z158,Z3994,Z158,Z158⟩,Z926,Z1844,(R u57 Z2928 57)⟩,⟨⟨Z446,(R Z4167 u62 62),Z446,Z446⟩,Z1102,Z2154,Z3384⟩,⟨Z579,(R (R Z1339 u89 89) u122 122),Z2374,Z3593⟩,⟨Z769,Z1572,(R u56 Z2660 56),Z3789⟩⟩,⟨⟨⟨Z247,(R Z4050 u32 32),Z247,Z247⟩,Z970,(R u101 (R Z1904 u69 69) 101),(R u57 Z3123 57)⟩,⟨Z472,(R u7 Z1146 7),Z2225,Z3445⟩,⟨Z631,Z1397,Z2450,Z3653⟩,⟨(R u1 Z814 1),(R u128 Z1641 128),Z2700,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3910 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,Z882,Z1735,Z2797⟩,⟨⟨Z334,(R Z4098 u60 60),Z334,Z334⟩,(R Z1020 u92 92),(R u101 (R u71 Z1997 71) 101),(R u128 Z3302 128)⟩,⟨Z494,Z1213,Z2265,Z3506⟩,⟨Z701,(R (R Z1522 u32 32) u62 62),(R Z2567 u58 58),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z909,Z1799,(R u56 Z2869 56)⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,Z1064,(R u57 Z2080 57),Z3333⟩,⟨Z526,Z1293,Z2333,Z3566⟩,⟨(R u71 Z736 71),Z1541,(R Z2618 u59 59),Z3764⟩⟩,⟨⟨⟨Z163,(R Z4002 u32 32),Z163,Z163⟩,Z943,Z1864,(R u123 (R u121 Z3028 121) 123)⟩,⟨Z452,Z1121,(R (R Z2167 u105 105) u122 122),Z3390⟩,⟨(R Z597 u92 92),Z1347,Z2383,Z3602⟩,⟨(R Z779 u32 32),Z1582,Z2676,Z3803⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z4066 u32 32),(R Z268 u5 5),(R Z268 u5 5)⟩,Z976,(R u37 Z1912 37),(R u128 Z3200 128)⟩,⟨Z478,(R u71 Z1163 71),Z2232,Z3452⟩,⟨Z638,Z1469,(R Z2460 u64 64),Z3661⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1666 1) 37),Z2722,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,Z866,(R u101 (R u65 Z1698 65) 101),(R u56 Z2754 56)⟩,⟨⟨Z290,(R Z4071 u32 32),Z290,Z290⟩,Z993,(R u101 Z1936 101),Z3226⟩,⟨Z483,(R u71 Z1175 71),(R Z2248 u60 60),Z3463⟩,⟨Z652,(R Z1494 u89 89),(R u57 Z2499 57),Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3933 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1754,Z2806⟩,⟨⟨(R u7 Z341 7),(R Z4111 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1028,(R u56 Z2025 56),(R u128 (R Z3314 u120 120) 128)⟩,⟨Z503,(R Z1232 u120 120),Z2272,Z3514⟩,⟨(R u7 Z710 7),Z1530,(R (R Z2588 u113 113) u122 122),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z915,Z1819,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4153,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1076,Z2132,Z3352⟩,⟨Z546,(R Z1311 u58 58),Z2356,Z3574⟩,⟨(R u71 Z749 71),Z1546,(R u56 Z2648 56),Z3778⟩⟩,⟨⟨⟨Z183,(R Z4032 u62 62),Z183,Z183⟩,Z950,Z1869,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z457,Z1128,(R Z2191 u59 59),Z3432⟩,⟨Z609,(R Z1365 u59 59),Z2394,Z3632⟩,⟨Z796,Z1590,Z2687,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z875,Z1726,(R u56 Z2766 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4076 u32 32) u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z997,(R u101 Z1940 101),(R (R Z3234 u59 59) u64 64)⟩,⟨Z487,Z1194,Z2255,Z3475⟩,⟨Z671,(R (R Z1498 u89 89) u125 125),Z2551,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3940,(R u65 Z66 65),(R u65 Z66 65)⟩,Z902,Z1761,(R u56 Z2813 56)⟩,⟨⟨(R u71 Z362 71),(R Z4128 u62 62),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1047 u5 5),Z2050,Z3321⟩,⟨Z514,(R u57 Z1245 57),(R u37 Z2278 37),Z3524⟩,⟨(R u7 Z719 7),Z1534,(R Z2593 u122 122),Z3756⟩⟩,⟨⟨⟨Z155,(R Z3984 u32 32),Z155,Z155⟩,Z921,Z1833,(R u57 Z2925 57)⟩,⟨⟨Z441,(R Z4160 u62 62),Z441,Z441⟩,Z1098,(R Z2141 u58 58),Z3376⟩,⟨Z570,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2367,Z3579⟩,⟨Z759,Z1568,(R u56 Z2654 56),Z3784⟩⟩,⟨⟨⟨Z187,(R Z4047 u60 60),Z187,Z187⟩,Z964,(R u101 Z1898 101),(R u57 Z3116 57)⟩,⟨Z467,(R u7 Z1139 7),(R Z2218 u105 105),Z3437⟩,⟨(R Z625 u5 5),(R u123 Z1386 123),Z2435,Z3649⟩,⟨Z806,Z1595,(R Z2694 u120 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3898,(R u65 Z33 65),(R u65 Z33 65)⟩,Z879,Z1731,Z2786⟩,⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1017 u92 92),(R u37 (R u7 Z1973 7) 37),(R u128 Z3294 128)⟩,⟨Z491,(R Z1203 u32 32),Z2261,Z3500⟩,⟨Z678,Z1506,(R Z2563 u58 58),Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,Z906,Z1787,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z369 71),(R Z4137 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1056,(R u57 Z2070 57),Z3325⟩,⟨Z522,(R u57 Z1253 57),(R (R Z2325 u105 105) u125 125),Z3545⟩,⟨(R u7 Z725 7),Z1538,Z2610,Z3761⟩⟩,⟨⟨⟨Z159,(R Z3996 u60 60),Z159,Z159⟩,Z932,Z1858,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z447,Z1109,Z2161,Z3385⟩,⟨(R Z593 u92 92),(R (R Z1340 u92 92) u122 122),Z2375,Z3596⟩,⟨Z771,(R Z1574 u32 32),Z2663,Z3791⟩⟩,⟨⟨⟨Z261,(R Z4062 u60 60),Z261,Z261⟩,Z971,(R u37 Z1907 37),(R u57 Z3124 57)⟩,⟨Z473,(R u7 Z1148 7),Z2227,Z3446⟩,⟨Z632,Z1402,Z2453,Z3654⟩,⟨(R u1 Z817 1),(R u128 Z1642 128),(R u37 Z2703 37),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3914,(R u1 Z37 1),(R u1 Z37 1)⟩,Z884,Z1749,Z2798⟩,⟨⟨(R u7 Z335 7),(R Z4099 u62 62),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1021 u92 92),(R u101 (R u71 Z1999 71) 101),(R u128 Z3303 128)⟩,⟨Z496,Z1219,Z2267,Z3508⟩,⟨Z702,(R (R Z1524 u32 32) u62 62),Z2579,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3958 u62 62),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z910,Z1813,(R u56 Z2875 56)⟩,⟨⟨(R u1 Z389 1),(R Z4144 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1067,Z2086,Z3335⟩,⟨Z529,Z1299,Z2336,Z3568⟩,⟨(R u71 Z739 71),Z1542,(R Z2619 u59 59),Z3769⟩⟩,⟨⟨⟨Z164,(R Z4014 u60 60),Z164,Z164⟩,Z944,Z1865,(R u123 (R u121 Z3029 121) 123)⟩,⟨Z453,Z1123,(R (R Z2168 u105 105) u122 122),Z3408⟩,⟨(R Z598 u92 92),Z1352,Z2385,Z3604⟩,⟨(R Z782 u32 32),Z1583,Z2677,Z3806⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4067 u32 32),(R Z269 u5 5),(R Z269 u5 5)⟩,Z979,Z1931,Z3204⟩,⟨Z479,(R u71 Z1167 71),Z2234,Z3454⟩,⟨Z641,Z1470,(R Z2461 u64 64),Z3663⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
