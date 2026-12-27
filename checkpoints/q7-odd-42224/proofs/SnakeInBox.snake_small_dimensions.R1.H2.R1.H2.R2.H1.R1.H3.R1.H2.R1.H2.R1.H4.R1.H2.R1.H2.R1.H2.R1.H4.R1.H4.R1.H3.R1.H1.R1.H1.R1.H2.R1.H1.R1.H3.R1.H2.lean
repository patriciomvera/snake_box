import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2446505 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3293515) (lf 286725) (lf 286725)) (lf 55528088969251) (lf 125908377215173) (lf 57731273498697)) (node (node (lf 3288473609) (lf 3252619) (lf 3288473609) (lf 3288473609)) (lf 57728185999397) (lf 12396644407632368042000) (lf 132507192090799)) (node (lf 47830433718291) (lf 16040452267) (lf 48933972287513) (lf 8389501021)) (node (lf 10478164980977407000588) (lf 100617327796375) (lf 122610245099679) (lf 3359007))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (lf 99517145063587) (lf 15436677319) (lf 15906726115)) (node (node (lf 1812127763) (lf 1245208) (lf 1812127763) (lf 1812127763)) (lf 92919873962120) (lf 5704933395) (lf 132506990543024)) (node (lf 100615985488019) (lf 97318390276241) (lf 14967070875) (lf 3162371)) (node (lf 6375858207) (lf 11585104751532957909018) (lf 123709823778976) (lf 3424553))) (node (node (node (lf 92918464454789) (lf 3260771) (lf 92918464454789) (lf 92918464454789)) (lf 8412526040113556504708) (lf 936859236700815496) (lf 62129722662957)) (node (node (lf 46732801122323) (lf 1523770) (lf 46732801122323) (lf 46732801122323)) (lf 129205167055019) (lf 12544182333624451366932) (lf 2056419)) (node (lf 84122774184073) (lf 3691405331) (lf 68725718556701) (lf 3547567)) (node (lf 18143888220177) (lf 34638576148527) (lf 59930162520101) (lf 3424565))) (node (node (node (lf 42334217805837) (lf 3228009) (lf 42334217805837) (lf 42334217805837)) (lf 100617059377319) (lf 7315496973) (lf 139104396091597)) (node (lf 86321931657349) (lf 15906218149) (lf 103367511432038939215052822) (lf 16577650871)) (node (lf 10404368998033204142098) (lf 1387139475112755220) (lf 139103053717709) (lf 3227927)) (node (lf 15100813465) (lf 1450145) (lf 108203214782563847118798918) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 125907840311429) (lf 57731273269289)) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (lf 89462576903014139050622984) (lf 132506252353741) (lf 131407344877742)) (node (lf 30238650327059) (lf 8781505959783715651750) (lf 6376104027) (lf 16980484317)) (node (lf 121506572181645) (lf 855784546461073558) (lf 122610177982622) (lf 3277089))) (node (node (node (lf 22541129293829) (lf 3342681) (lf 22541129293829) (lf 22541129293829)) (lf 99517413531813) (lf 57730333745221) (lf 16846282987)) (node (node (lf 10403094675) (lf 1277980) (lf 10403094675) (lf 10403094675)) (lf 25841543503907) (lf 14430150867) (lf 974899)) (node (lf 963857191877664914) (lf 11879653521) (lf 1810525) (lf 3252619)) (node (lf 12819112095) (lf 1532077) (lf 6778806307) (lf 3244331))) (node (node (node (lf 92919001391241) (lf 3424613) (lf 92919001391241) (lf 92919001391241)) (lf 30239321546787) (lf 114362699776136) (lf 68726792429613)) (node (node (lf 29138736029701) (lf 131955757547606) (lf 29138736029701) (lf 29138736029701)) (lf 1053944578930204834) (lf 121510330785941) (lf 1859763)) (node (lf 720660063086346376) (lf 12148170915) (lf 123709890978005) (lf 3162383)) (node (lf 10625756950164884652048) (lf 4228341791) (lf 13134550210374361710628) (lf 3359031))) (node (node (node (lf 918828891648401540) (lf 3211631) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005338427555) (lf 14832738501) (lf 9298240007368016167084)) (node (lf 117108257235077) (lf 4228259887) (lf 1108007568553951382) (lf 8389615723)) (node (lf 120409073901723) (lf 99517749035156) (lf 9298167940976811278492) (lf 3408153)) (node (lf 2617548835) (lf 55530505183301) (lf 108203214782563297027211302) (lf 3162439)))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (lf 55528894308389) (lf 1026937276964839556) (lf 62129453998121)) (node (node (lf 11879456905) (lf 3473789) (lf 11879456905) (lf 11879456905)) (lf 89464347826477860678582280) (lf 132505178546321) (lf 132507192107217)) (node (lf 10256777031044749778962) (lf 62125695672361) (lf 6107586587) (lf 909375)) (node (lf 2214846491) (lf 1107989974220062870) (lf 106389051217826615441096736) (lf 3522851))) (node (node (node (lf 40134925950981) (lf 3211615) (lf 40134925950981) (lf 40134925950981)) (lf 125906229469349) (lf 99135164195684672269221896) (lf 1941613)) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (lf 58826892337187) (lf 14430134419) (lf 811091)) (node (lf 48929945346057) (lf 8855234388183685070992) (lf 51133398294557) (lf 3326211)) (node (lf 14966579355) (lf 1482925) (lf 15504023779) (lf 3440941))) (node (node (node (lf 756688309946753156) (lf 3359079) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628540153895) (lf 1925325) (lf 132507057873125)) (node (node (lf 46731190509573) (lf 1884262) (lf 46731190509573) (lf 46731190509573)) (lf 59926672416811) (lf 117112082825364) (lf 974951)) (node (lf 87971199090824) (lf 12282388627) (lf 121510733455517) (lf 3293455)) (node (lf 123705863954585) (lf 12819325103) (lf 130307497435301) (lf 3506487))) (node (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (lf 1035923583082487970) (lf 14832738445) (lf 9298240007367613317292)) (node (lf 6641530511650192507012) (lf 4228243495) (lf 53332287348821) (lf 8255266875)) (node (lf 18143888236565) (lf 93694038668630720082395158) (lf 6510338135) (lf 3162395)) (node (lf 11476967587) (lf 55531042086981) (lf 135805189808295) (lf 3375433)))) (node (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (lf 55528357404677) (lf 179227241021511) (lf 7315742763)) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318121824393) (lf 1080987069898653840) (lf 132507124990128)) (node (lf 118207768879251) (lf 11879702697) (lf 16846135515) (lf 1024113)) (node (lf 4228112411) (lf 31339772715033) (lf 123709958095056) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (lf 125906229436549) (lf 110514274869385) (lf 59930565189677)) (node (node (lf 29138736029715) (lf 102266795671606) (lf 29138736029715) (lf 29138736029715)) (lf 10994736874783114616866) (lf 48933972369477) (lf 2056439)) (node (lf 84628054252196339615170568) (lf 3557187619) (lf 53332555702301) (lf 3482023)) (node (lf 8191210140627843104918) (lf 2072749) (lf 15504007331) (lf 3457327))) (node (node (node (lf 24740152582149) (lf 3506535) (lf 24740152582149) (lf 24740152582149)) (lf 10847144907794660253730) (lf 5436448837) (lf 130307900350637)) (node (lf 99516071190675) (lf 11068532857727317475340) (lf 52232641470487) (lf 7986798647)) (node (lf 32437539397651) (lf 1387139475112869924) (lf 123709890928797) (lf 3358995)) (node (lf 123705863938193) (lf 105015911309487) (lf 1062975421309026468) (lf 3440955))) (node (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (lf 57727112241189) (lf 53331750395977) (lf 7449960551)) (node (lf 7822230220957885309060) (lf 11879702695) (lf 53332287348761) (lf 16980598971)) (node (lf 51129505521685) (lf 93696104730989123407757334) (lf 12913153249393756520478) (lf 3293467)) (node (lf 8338730055520019054755) (lf 11953940561512800755716) (lf 1108012517094375590) (lf 3162443))))) (node (node (node (node (node (lf 141839281831940) (lf 3342667) (lf 141839281831940) (lf 141839281831940)) (lf 29140078338083) (lf 117111478853765) (lf 57731273498665)) (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (lf 57727112224777) (lf 12396716473473078755344) (lf 132507192058031)) (node (lf 30238650343447) (lf 12819226791) (lf 53332287234073) (lf 1711436586065690716)) (node (lf 10478164982626875768844) (lf 105015642742935) (lf 123160269373654) (lf 3440927))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (lf 125905424130211) (lf 15436792007) (lf 16846266603)) (node (node (lf 5570224147) (lf 100066027552796) (lf 5570224147) (lf 5570224147)) (lf 96768366002312) (lf 6107619411) (lf 1007735)) (node (lf 118209782145171) (lf 132503030833321) (lf 14698569883) (lf 3187075)) (node (lf 86441664369572614550798358) (lf 11585104749883086422042) (lf 1859683) (lf 3457321))) (node (node (node (lf 92919001325701) (lf 3342691) (lf 92919001325701) (lf 92919001325701)) (lf 8412526040113757855876) (lf 936859236700815496) (lf 68727060930605)) (node (node (lf 15944596496389) (lf 1638472) (lf 15944596496389) (lf 15944596496389)) (lf 837765199746654370) (lf 12544200348022960848916) (lf 2056403)) (node (lf 88520954929289) (lf 3959840803) (lf 68725718491165) (lf 3178761)) (node (lf 53328528777241) (lf 34638576148511) (lf 59930162274341) (lf 3473717))) (node (node (node (lf 9887797112474236461060) (lf 3441003) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005338443943) (lf 100344827939109294114897932) (lf 132507057627309)) (node (lf 99516339658901) (lf 15906218125) (lf 122609976533143) (lf 135805122822326)) (node (lf 120407194837147) (lf 12148170917) (lf 139103053717661) (lf 3277079)) (node (lf 15100813457) (lf 12752126112) (lf 108203214782563847118798886) (lf 3178821)))) (node (node (node (node (lf 10872832132) (lf 3342673) (lf 10872832132) (lf 10872832132)) (lf 24741763391493) (lf 125908377182341) (lf 62129454227529)) (node (node (lf 11879456909) (lf 3391869) (lf 11879456909) (lf 11879456909)) (lf 89464347826477860678582308) (lf 123709085556881) (lf 1974385)) (node (lf 47832446984211) (lf 1450033) (lf 6241869907) (lf 139105000063196)) (node (lf 14832345237) (lf 1107989974220161190) (lf 1843297) (lf 3359011))) (node (node (node (lf 40133315338245) (lf 3359067) (lf 40133315338245) (lf 40133315338245)) (lf 95119098552453) (lf 57729259970569) (lf 16040943787)) (node (node (lf 12013707411) (lf 125355600674856) (lf 12013707411) (lf 12013707411)) (lf 32438747504683) (lf 14698586323) (lf 1007715)) (node (lf 963870386419859607) (lf 16174686377) (lf 53332555817045) (lf 3260675)) (node (lf 14966595743) (lf 1532061) (lf 7181492323) (lf 3309867))) (node (node (node (lf 110511187435657) (lf 3457381) (lf 110511187435657) (lf 110511187435657)) (lf 56627600613411) (lf 876621) (lf 59930162339885)) (node (node (lf 46730922074117) (lf 1753174) (lf 46730922074117) (lf 46730922074117)) (lf 1417261) (lf 121510330671253) (lf 1728691)) (node (lf 87971199107220) (lf 12148170899) (lf 139103322218715) (lf 3211535)) (node (lf 10625756950164884619280) (lf 4228309039) (lf 13134568224772871192612) (lf 3408183))) (node (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005875298467) (lf 15906480325) (lf 8855504637150434525356)) (node (lf 117110136316053) (lf 7449485359) (lf 1108003719927611542) (lf 8389615707)) (node (lf 981886983952629915) (lf 1499191) (lf 9298154428528259072156) (lf 3424537)) (node (lf 2886000675) (lf 55531042054213) (lf 131407143526567) (lf 3211591)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391829) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528088969221) (lf 1630279) (lf 13282160193960349040712)) (node (node (lf 14026940553) (lf 3539325) (lf 14026940553) (lf 14026940553)) (lf 89464347826477860678565896) (lf 132506252353681) (lf 132507192107185)) (node (lf 10256777044239291965458) (lf 62125695672337) (lf 104576584825608357357961242) (lf 778303)) (node (lf 2214846487) (lf 9076653868811560468630) (lf 123710025212113) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 3244383) (lf 22541666230281) (lf 22541666230281)) (lf 125905424130181) (lf 99135754527523827993837576) (lf 62129722712165)) (node (node (lf 7748434236364146507923) (lf 116560312827956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 58827831877675) (lf 14698569875) (lf 811059)) (node (lf 84626873552489231146975240) (lf 1466419) (lf 68725718605853) (lf 3350935)) (node (lf 12819095703) (lf 1482909) (lf 15772459235) (lf 3457325))) (node (node (node (lf 900803498022609028) (lf 3408231) (lf 900803498022609028) (lf 900803498022609028)) (lf 56628540137507) (lf 1925339) (lf 139104396091627)) (node (node (lf 46732801187861) (lf 1966192) (lf 46732801187861) (lf 46732801187861)) (lf 59926403964941) (lf 990909030104334484) (lf 974935)) (node (lf 1269787) (lf 12550824099) (lf 139103053766813) (lf 3326223)) (node (lf 15100813471) (lf 12819325087) (lf 129757741859012) (lf 3522871))) (node (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (lf 1035927981531652258) (lf 15906480269) (lf 1957999)) (node (lf 7822122132367603810436) (lf 7449468967) (lf 48934106603593) (lf 8255135803)) (node (lf 15944730714125) (lf 93696104730989123407855654) (lf 6510338079) (lf 3195163)) (node (lf 12013838499) (lf 55530505150469) (lf 1108016365720846534) (lf 3408201)))) (node (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (lf 55528894275589) (lf 179227241136199) (lf 7449960491)) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (lf 792726454291169416) (lf 1728595) (lf 1085498367919390896)) (node (lf 100615985504407) (lf 132503030849705) (lf 14832853147) (lf 1024097)) (node (lf 6375596059) (lf 31339638497305) (lf 123709958095008) (lf 3326247))) (node (node (node (lf 9740205143287027277828) (lf 3375457) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 6641602578041397330052) (lf 114912455614601) (lf 68726792478765)) (node (node (lf 46730922074131) (lf 131953610063926) (lf 46730922074131) (lf 46730922074131)) (lf 10994736881380318601250) (lf 51132995624981) (lf 2023651)) (node (lf 84628054252200188107210760) (lf 3557187603) (lf 68725987057693) (lf 3490053)) (node (lf 1318945) (lf 2072733) (lf 15772442787) (lf 3309873))) (node (node (node (lf 24740957921293) (lf 3539303) (lf 24740957921293) (lf 24740957921293)) (lf 10847144912193109418018) (lf 6241755205) (lf 139104396091621)) (node (lf 117108257235091) (lf 11068532859376786243596) (lf 103367511432038939215151174) (lf 7986667575)) (node (lf 50031738724379) (lf 1387139475112869908) (lf 139103322218701) (lf 3490067)) (node (lf 15100813469) (lf 860289795624386718) (lf 129757741613220) (lf 3473723))) (node (node (node (lf 2214731789) (lf 3473779) (lf 2214731789) (lf 2214731789)) (lf 57727649128487) (lf 62127843418185) (lf 7449927727)) (node (lf 1237015) (lf 16040468655) (lf 48934106505241) (lf 16846250171)) (node (lf 51129505521677) (lf 93696104730988573316399126) (lf 123710025195735) (lf 3326235)) (node (lf 1351717) (lf 117111747322053) (lf 1108016365720617126) (lf 3195211))))) (node (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 125907571875973) (lf 62129454243913)) (node (node (lf 5436088337) (lf 3187075) (lf 5436088337) (lf 5436088337)) (lf 57728186064937) (lf 123709085556937) (lf 131957436268774)) (node (lf 47830836387863) (lf 16040452263) (lf 12691792317210438467608) (lf 16980599021)) (node (lf 10805813397) (lf 135802505322663) (lf 123160269373598) (lf 3178785))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (lf 125905692565667) (lf 1646665) (lf 15906726059)) (node (node (lf 82814444134824463330082835) (lf 102265050841116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 96768365985928) (lf 5839151123) (lf 974947)) (node (lf 118209782210711) (lf 16174686381) (lf 16846119067) (lf 3195139)) (node (lf 10805829787) (lf 9224227823600260169882) (lf 6913040483) (lf 3506473))) (node (node (node (lf 110511187370117) (lf 3375461) (lf 110511187370117) (lf 110511187370117)) (lf 1368103) (lf 110514207752328) (lf 62129722466349)) (node (node (lf 29139004497941) (lf 131955623329876) (lf 29139004497941) (lf 29139004497941)) (lf 1053937981860438178) (lf 12544200349672429617172) (lf 2056371)) (node (lf 88520954912905) (lf 3959840787) (lf 105180088500219139439820828) (lf 3227913)) (node (lf 53328528777233) (lf 4228341815) (lf 13134568226422340206660) (lf 3506485))) (node (node (node (lf 774704907479523460) (lf 3539307) (lf 774704907479523460) (lf 774704907479523460)) (lf 127005875314855) (lf 14027432133) (lf 139104127590605)) (node (lf 117108525703317) (lf 8707655931444491223180) (lf 1108007568553951430) (lf 2056315)) (node (lf 120407060603027) (lf 99517816152213) (lf 139103053652125) (lf 3326231)) (node (lf 8264866511433774596240) (lf 1613893) (lf 108203214755541699262988326) (lf 3195205)))) (node (node (node (node (lf 1089541) (lf 3227987) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 954875284611965060) (lf 62129454227497)) (node (node (lf 14026940557) (lf 3416479) (lf 14026940557) (lf 14026940557)) (lf 89464347790445215167578120) (lf 132506252353737) (lf 7584210993)) (node (lf 47832447049751) (lf 26941189365801) (lf 6241869851) (lf 974911)) (node (lf 8117288054694580748428) (lf 1107989974220161174) (lf 53332690051105) (lf 3391779))) (node (node (node (lf 22541666164741) (lf 3539291) (lf 22541666164741) (lf 22541666164741)) (lf 125905692598437) (lf 57730333745161) (lf 16846250155)) (node (node (lf 10403111059) (lf 1376296) (lf 10403111059) (lf 10403111059)) (lf 58827026571307) (lf 14295916691) (lf 1007699)) (node (lf 963870386419851410) (lf 132503030800529) (lf 53332555816989) (lf 3285391)) (node (lf 10671579287) (lf 2072763) (lf 6913024035) (lf 3326251))) (node (node (node (lf 110512261177481) (lf 3506533) (lf 110512261177481) (lf 110512261177481)) (lf 30239724216359) (lf 181426532859980) (lf 68726792233005)) (node (node (lf 46732801155093) (lf 1835104) (lf 46732801155093) (lf 46732801155093)) (lf 26941055131685) (lf 120960574963908) (lf 1126035161941164210)) (node (lf 84122707067016) (lf 12550856883) (lf 123709890977949) (lf 3244303)) (node (lf 123705863954589) (lf 4228309023) (lf 13134568226422339960868) (lf 3424567))) (node (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (lf 127005875364007) (lf 13758931085) (lf 9298240007368015970476)) (node (lf 117108525670533) (lf 3154468903) (lf 1108007568553853078) (lf 8389615675)) (node (lf 981886983818403986) (lf 34638307581975) (lf 1826911) (lf 3490073)) (node (lf 87650737709102135901454371) (lf 46734143692805) (lf 135805726941351) (lf 3227975)))) (node (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (lf 29140078338053) (lf 56630687899719) (lf 1925227)) (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (lf 97318121824421) (lf 1008921229187940496) (lf 132507057660081)) (node (lf 87421443301523) (lf 11216124826914795126800) (lf 14967087323) (lf 7449862207)) (node (lf 4228128799) (lf 31339772813353) (lf 123710025113761) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3277151) (lf 40133852274697) (lf 40133852274697)) (lf 125906229502117) (lf 99135754527527676485877768) (lf 62129722712109)) (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (lf 32438747488291) (lf 981902380739747986) (lf 679987)) (node (lf 84628054144109948558278664) (lf 3691421747) (lf 68725987057749) (lf 3449251)) (node (lf 14966579351) (lf 2072757) (lf 15369789603) (lf 3522861))) (node (node (node (lf 900812294115631236) (lf 3424615) (lf 900812294115631236) (lf 900812294115631236)) (lf 56628540203047) (lf 15705260236) (lf 132507057873069)) (node (node (lf 46732801122309) (lf 2064508) (lf 46732801122309) (lf 46732801122309)) (lf 11068262641749675245580) (lf 120960574849172) (lf 974903)) (node (lf 17044376608787) (lf 12550824083) (lf 123709890928845) (lf 3457297)) (node (lf 10805813401) (lf 12819292335) (lf 129757741858980) (lf 3359035))) (node (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 1384489) (lf 8707854109071898083468) (lf 62129856929895)) (node (lf 7822230220957885309074) (lf 7449600047) (lf 48934106603545) (lf 16980599019)) (node (lf 51129237069845) (lf 93696104730989123407855638) (lf 6376087639) (lf 3244315)) (node (lf 11476983971) (lf 55531042021381) (lf 1108016365720846502) (lf 3457353)))) (node (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (lf 88255274378863047984037892) (lf 127008023060679) (lf 109412288176133265261609002)) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (lf 96768366002340) (lf 5839167571) (lf 1085498367919390896)) (node (lf 118208171548823) (lf 16174686383) (lf 14967070931) (lf 925793)) (node (lf 4228112407) (lf 34638576050203) (lf 1013431976714698912) (lf 3375401))) (node (node (node (lf 9740205152083120300036) (lf 3514795) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8412526040113757855906) (lf 114912455598217) (lf 68727060930661)) (node (node (lf 29139004465171) (lf 1490998) (lf 29139004465171) (lf 29139004465171)) (lf 129204361732267) (lf 12544200349672429731908) (lf 2023635)) (node (lf 84628054252200188107194376) (lf 3959873587) (lf 68725718556749) (lf 3514795)) (node (lf 18144022470681) (lf 1135009372759752860) (lf 1876069) (lf 3375413))) (node (node (node (lf 24740957888517) (lf 3178857) (lf 24740957888517) (lf 24740957888517)) (lf 100616656707747) (lf 7315497029) (lf 132507057823949)) (node (lf 117108525670547) (lf 11611234469) (lf 103367511432038939215151126) (lf 16577781975)) (node (lf 50029859659795) (lf 11363446580124630417428) (lf 123709890863261) (lf 3522835)) (node (lf 10805780625) (lf 1564849) (lf 1892455) (lf 3522875))) (node (node (node (lf 3288473613) (lf 3506547) (lf 3288473613) (lf 3288473613)) (lf 57728185999399) (lf 53331750363153) (lf 13503521126143666995246)) (node (lf 17044108140563) (lf 11745452199) (lf 53332287332425) (lf 16846119099)) (node (lf 10477894764999764770828) (lf 105015642841255) (lf 123710025195679) (lf 3490077)) (node (lf 24741763391523) (lf 125907840344261) (lf 9076870067985174806694) (lf 3244363))))) (node (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 125908377247941) (lf 62129454243881)) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 57728185999369) (lf 132505178579145) (lf 131957436268718)) (node (lf 47832447000599) (lf 16040583343) (lf 1794139) (lf 16980599005)) (node (lf 14832378013) (lf 135802505322647) (lf 123160269340830) (lf 3244321))) (node (node (node (lf 1122313) (lf 3227993) (lf 1122313) (lf 1122313)) (lf 125906229436579) (lf 40136939708425) (lf 16040943843)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (lf 1400875) (lf 12470404365078758055954) (lf 974931)) (node (lf 819742003801809042) (lf 132503030833297) (lf 9224371956933029675162) (lf 3227907)) (node (lf 10805829783) (lf 1532085) (lf 7181475939) (lf 3195179))) (node (node (node (lf 110512261111941) (lf 3391845) (lf 110512261111941) (lf 110512261111941)) (lf 25841275035683) (lf 114362699792520) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 1736788) (lf 46731190542357) (lf 46731190542357)) (lf 1053944579064430763) (lf 121510330785989) (lf 1859795)) (node (lf 720660063086346376) (lf 12282405043) (lf 105181121531399715726917660) (lf 3178765)) (node (lf 53328528744465) (lf 4228341807) (lf 13134568226422340206628) (lf 3522869))) (node (node (node (lf 918820095555379332) (lf 3309933) (lf 918820095555379332) (lf 918820095555379332)) (lf 100617059360931) (lf 14832771277) (lf 130307497500845)) (node (lf 99516071190661) (lf 3288719399) (lf 999917328870719638) (lf 1024123)) (node (lf 120407194820755) (lf 12148056213) (lf 8265136760400524181660) (lf 3375385)) (node (lf 1335331) (lf 46734412161093) (lf 108203214782563847118569510) (lf 3227973)))) (node (node (node (node (lf 2483101701) (lf 3342675) (lf 2483101701) (lf 2483101701)) (lf 29139809902597) (lf 1026932878649892996) (lf 57731139051561)) (node (node (lf 10805715081) (lf 3441021) (lf 10805715081) (lf 10805715081)) (lf 89464347826474012186542088) (lf 123709085524113) (lf 111225344864161882050265136)) (node (lf 10256632915856673923090) (lf 26941055115281) (lf 6376087579) (lf 909407)) (node (lf 1302559) (lf 1107986125593821334) (lf 6510338081) (lf 3457315))) (node (node (node (lf 40133852209157) (lf 3277149) (lf 40133852209157) (lf 40133852209157)) (lf 99517145063557) (lf 99135754527527676485877828) (lf 9224444023324234498218)) (node (node (lf 12013723795) (lf 1409068) (lf 12013723795) (lf 12013723795)) (lf 32438613270563) (lf 14698602707) (lf 1007667)) (node (lf 1253401) (lf 16174686353) (lf 68725718605909) (lf 3293443)) (node (lf 12819095707) (lf 16980074669) (lf 13060772241828668530722) (lf 3375405))) (node (node (node (lf 110512261243017) (lf 3539301) (lf 110512261243017) (lf 110512261243017)) (lf 56628003282983) (lf 1794253) (lf 110016382146554406048989228)) (node (node (lf 29139004465157) (lf 1867876) (lf 29139004465157) (lf 29139004465157)) (lf 26941055131661) (lf 120960574963860) (lf 2023543)) (node (lf 87971199107208) (lf 12282388643) (lf 139103053766869) (lf 3260687)) (node (lf 10805829785) (lf 12819325111) (lf 130307497681061) (lf 3473719))) (node (node (node (lf 148437157003280) (lf 3441009) (lf 148437157003280) (lf 148437157003280)) (lf 819750800968704162) (lf 15906611405) (lf 9298226494919463764140)) (node (lf 117110136283269) (lf 7449468971) (lf 9076798001593970114710) (lf 1007675)) (node (lf 1286173) (lf 65424633159703) (lf 6510338139) (lf 3522841)) (node (lf 11208532131) (lf 55530236715013) (lf 131407143297191) (lf 3342663)))) (node (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (lf 55528894341157) (lf 179226167279687) (lf 7449976939)) (node (node (lf 14027202705) (lf 3383707) (lf 14027202705) (lf 14027202705)) (lf 92919941079177) (lf 1080978823225868432) (lf 132507124990160)) (node (lf 100615582834835) (lf 132503030849709) (lf 14832853203) (lf 14093861976347205419070)) (node (lf 2080595991) (lf 31339772813337) (lf 123709890896033) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (lf 125905692565637) (lf 114912455614661) (lf 68726792478821)) (node (node (lf 15944596496403) (lf 1474612) (lf 15944596496403) (lf 15944596496403)) (lf 58827831894059) (lf 1744981) (lf 13651140118577370775602)) (node (lf 84628054252200188107210772) (lf 3959857203) (lf 53332555767837) (lf 3457285)) (node (lf 14966841503) (lf 1417373) (lf 15772475619) (lf 3359023))) (node (node (node (lf 900812294652502148) (lf 3457383) (lf 900812294652502148) (lf 900812294652502148)) (lf 10846928735012546469922) (lf 1679437) (lf 139104127639781)) (node (lf 86321931657363) (lf 11068532859376786292772) (lf 1761367) (lf 7986798679)) (node (lf 32437673631771) (lf 1482805) (lf 139103322218709) (lf 3490065)) (node (lf 123705863938201) (lf 12819292319) (lf 125909249589412) (lf 3391803))) (node (node (node (lf 11678236816) (lf 3391859) (lf 11678236816) (lf 11678236816)) (lf 22542605918217) (lf 1712209) (lf 7584211047)) (node (lf 7822230220957683957892) (lf 91277957943850287122169894) (lf 53332287348809) (lf 16980599003)) (node (lf 51129237069837) (lf 93696104703966975552176150) (lf 6376054815) (lf 3277083)) (node (lf 12013854883) (lf 11953868503918762827780) (lf 1071983720075411622) (lf 3490121)))) (node (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (lf 95119098552483) (lf 14362935495) (lf 16040960235)) (node (node (lf 1812111379) (lf 3211649) (lf 1812111379) (lf 1812111379)) (lf 792726454291169416) (lf 6107603027) (lf 132507124760752)) (node (lf 118209782161559) (lf 11879686313) (lf 16846151899) (lf 211114554949728)) (node (lf 6375596055) (lf 11585104751532957909034) (lf 123709957996704) (lf 3408169))) (node (node (node (lf 84122371432581) (lf 3228003) (lf 84122371432581) (lf 84122371432581)) (lf 8412490009117514285188) (lf 114362699792580) (lf 62129722662989)) (node (node (lf 46731190509587) (lf 116560715481146) (lf 46731190509587) (lf 46731190509587)) (lf 129205167038635) (lf 12544200349672429731860) (lf 2023603)) (node (lf 88520954929301) (lf 3691405347) (lf 51132995575837) (lf 3522821)) (node (lf 53328528793629) (lf 1564735) (lf 57731139264581) (lf 3391797))) (node (node (node (lf 42333143932933) (lf 3211625) (lf 42333143932933) (lf 42333143932933)) (lf 127004935774371) (lf 6241755149) (lf 132507057823917)) (node (lf 117110136283283) (lf 15906250925) (lf 103367511405016791359471638) (lf 16577781943)) (node (lf 50031738740763) (lf 1387137825643986964) (lf 139103322218653) (lf 3211543)) (node (lf 123705863905425) (lf 1564833) (lf 57731273482311) (lf 3350935))) (node (node (node (lf 2214731785) (lf 3539315) (lf 2214731785) (lf 2214731785)) (lf 57727112241161) (lf 62127843385361) (lf 132507192090855)) (node (lf 30238247673875) (lf 12819226795) (lf 53332287332377) (lf 2072701)) (node (lf 10478164982626875818004) (lf 105015642841239) (lf 123710025162911) (lf 3522845)) (node (lf 29139809902627) (lf 112713432342661) (lf 62129454243941) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p2446505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a3636e89289517197c11685da89db01cc03883da89cf139c35e84ec8e9f21ac3a74a89866a277a543c16f0ad52a1608a814a95070d74540c7a3051529fe24e84be94fb006c2eb498f871a0e2c08d898e94f7045c0a34a7984c20e2a53bc69f0d4211bc30f845494eb008407b4a738a2e14542724a7188d2119c21f4a6f87ae0f5403b48a38756228a536ca350e6a0d62455c217041222aa535c33512192576194895c94d3047c0a74a6780920262470c45111c1299624e84de93ab011c4ea4a638d521a9c5244a618b6216cc3444a5f8dc21b3252ec62b0589296e1968a59809a0a8a52bc33706bd1c86442872100051f9e44087e694ab041c09c4a53809e0a8a528c0fb09bd293e07f81388e8b22043a24a4d8d72292e330870a828b023c00b814500a129261ad8915097d200e401844c948f0d6c48c8132922f084430682928f7f13fc0668535027a245c3df4a45827a290e48c835a94830cd41bb4a3f8d7a133251ec54f0a4d28ee23e843492d30e3c1c6830312d128e61b48a378d96134251ac6af0d661c0c42585c6946716ac2d688e2946314d425f4a2f8d5a12fa516c33506b128ae08180ff11dd28a6108833506b92836122838e90270fac50647bf8f7e204c1ae895f8d6a12fa3d1c95f0f45269e38189a7097d289e12e893493f3041c36d8374912310542f2484b9122212a3b7c50313f11dae441876a8e831d043b7474b8e9601ba512c9190279288e23286a0942707e41df8a1294430efc1f14a1f8d86168423284cc8e731ce43d14a1d823202ca50dc26507151e8644187a0943311b42ec4a17818e27e250ac123071d1ff63fe844c94270a9c1cf4a11922e204a507c8470f3d28362d285c49417047c275458d8b1a04da504c3eb0c161732503c0d3140314dc5004a058b921ac42604a0189fa2802501c3eb12a528061f584c493ff047c1c649f9838627e24fec3e5098927ee28089f9807204f24fbc6c10ba927d606684c093e70cac350414382860a6a4f8c3ff003a11d24f7c25d071527b610582928fff20bc396c44d0e5a1ffa4f5c24d07820dca3b6c83d0ed91f0620285d68e6b1f043e187350e72223c42589e98e061aac2e349e7866e24324e0c5b1138127964e68233054217542eb846b003610324f1c11f071d27862d886dd129d277e36c825106e527761ed83e293b7180c128828a93b30944304828e93a3153c4e8481d819a0d82121c897103908f611e80070485275e0ee832907c5275611982a093a7101c26649d18956134a4e7c5b112ed2736119840b0bad272e3298696939319fc2db85f2938f15ec25784e4938b046c03b49c3895613324e0c2230ba9225644a88970f7926fe47b8888937b0c6c03b49bb8ca216cc2e949b981d21342222c045080611123fcc32f063a01da391c7230ff211324dbc11f083a13aa4dac33706b126ce4438724936310744c086c70bf126be24e84dc935b1bbc1cf49ab91d60d624d4c8b70422233a4d3c88f102b220c40a49a58daa0f141ba49a386560a924d0c3030545267e20085d2933b1074277499b8b6a17523bec7fb08991cf639e877c9333087c0fc43d38952133a1e8c3d107a5265e16a82db0c320aea4cac4850b41264e15181ef054926461e7838c931f098403b498d922a13024c5c31b0545262648a835e930f16c42e949858cb617524c1c46b08d21c2a4c0c41d0dba13aa4bfc00b12fb036c4bdc4ad09a125e635d85d4912321cc44849778802175a4bac5c912c32584425497386ba23ac2e443d387a601da4b8c84b10e6205a4b7c26112cf259c1ea896d8d7e0e424b5c25d069e0e224b4c1a900ed259e1ea838892cb073c03b496386320984151496186be257e39c87c28eff1d043bf47b390e61eca4aec31900ed211e446884692b7088c0054959854a0a8c0f7824092af0ed446a49558956133a4a3c6c70b6a251c2684953893a13024a8c5410e05253e20e85f8929b1d7c3b9c8870ee525264a487c09297037c4a2494991061ec23d3c8870f4d251e06d800a928b12b4059494388021112424c883109125061958698927f0cac34f493d8d92175a49dc8f70f3924e609b87c98f92225c3b3493780de11343a588870ff524d61c5838f036604a2499c559099d24c62ab84ce925f12a42754855910621523e9c7410fa524b644b889492570d1c1c649298b6217d2493c34b0692002a492c1ad015a049a491c89b0f9b220c3e648219136220c4104921835e149a48fc63108ee1a3a3e3c7410f8d247625484e4923704e448cc7bf122f22343b4491590321f12489c0db095a133a488c00b0b6a243e2eb85d508d6103243ac8750d6d1d0e19581cf07c500f6037803d0e9222143a147538fde1cce03787330ea5243610483589217085c1ac490983ea09ca483c1d303c601da482c6310e0508d632f82350ba9240e108835892030cdc381835b11ff237c44748198e7a206247ec33706b5222e446888a91f712cc36648f98db2169410682510b8e178c4228851912e214247bc8970f9123d619682a501261a82479c005001208fa478c18302fe01740ac815711df000c0378725110e1d2a394c0030e4f1ca439348ed8b8e23ae3e188e990e6212a473c33506b52396446881291c7000c226872711021ff2470c4530ad5237e39a87c091bb22343df48db844208bc00548d984ca0a8a46bc4010999) (q (ReplayFast.packedGroup 6 0x2cf6082810111dd2cee19f83410e492ce620085d70d8e134259bc90d04121f0c39c89d895bf13f42628adf07ce24da59ac30f14552cce3248acc96630c141374a11942204e2597c5c50d6212f2596c3a101422cae1cf83a10c322ca60b0877b10052c9e40687d0964b048c258898092a713d44a94b23868e0da2590c4f514fd2c7e0ab81bd02fd2c7620e85f30bf22b0c1828b1b88a61a1a58cc4ff14610f0e1e183c10e752c5e259834b0d9914ae0ad852a962b223c40a84c49627223c40a84bc962316c411a4b0f89421302586c5a715992c2e340869c90d321a433e42f385e60bac1454b09832604e2583c5a70b8927ae19e89ea95f30cf40818af890cf1ac42f247ff8ffa16a439447bb8dbe16e413585f4862b1eec18a464f8c9e113443347738ee605820ccc3a3073e06640b045458ffe1512582c197074108062d48200960716c42ea4b01806a04f24cec6dd13392bfe33a85e095fb090c26f49ed805a27b257dc1fd04920a2a43dc37310f60dd257cc3c306e92bde32d870a95eb0c3c1494a0d851e03ec5064af38066070409e482f866e2872415c3cd07961d2a100c2010b8d1c8e40187230e621f8c1a1882b07f1116e25f845b0981151e396882f0a8d2bc6392879495df127c0ad85310ade144a55cc6dd157115be24f8509097d14ae24f852b0ade144a576c49d09422bae3af811295d31cfc3a587e30e4a128425f84c108b60fe2547ca8f0391227644e88010bc12b9e377832695af0fac56b835e95cb1b444684ae38c662b862d385c695bf127c29584be95bb0ff42e94adb8da6232a3a6c5c9109e21343e3881906ba1ad44fa474784120e6c40e87c30f661f1451e82db05ae018402e874c80c70b6c16b806305661c8c3a3474d819a0cdc15782ab05661ff440187290e6612840ac80fd0e992b6640e891913f52b5e3e2881913e92b0e56184ea8fd31b443f48339082e0d742f088010f852b562d286030b8d2b4e42387f295a3213c2e44acf8cca195c22a4acd841a171a565c34705260a440fd824506d20e3c05a8ac981f604e2563c38b071e06cc562c0a702512b0e092858509c92b0627f80c70a6e12fa55fc4050ba52af62f985f915770c143434ab9883a16c44f085f3060a1a1c137861f03de1752410c82109b52ade23e84790ae52ad636c82510c062ad22c6c107093a13fc3de87c504861db440c858c956b16942f2458d9046163425f4ab3835e06dc2934ab190820d722b9c56f0ae624da0e3c033038e04f2557c0390c220a4a556c2af0b5a1d6a555c4a101fe1d4251ec30f00b60b6a287c50f02c12876066835a93671904504489789d212bc22a488d8c36000e00188878f560ae2442c2b311c5220e1e286d5067a0e644d2837310f7093443d4881820e21da43fc03910ed21f615588ee90f70924515487987da131243bc1390ece23dc4d24873849207f414747538ea6106a438c61f0d0d21ae15789ac8e93016c23e874890cb0834149486381f62692430c6d506e5215e19a879306b6210646e87ca907f139c27486dd084120f62d986cc86a70d541a9800a906f012c2488098905b036c50e433986720cec394482b8b520c9a413c6cb09a51e4e19a83748bf70cd41b945f78bee1aec2fd421d8e421ca43c987fd0c8e0872411c6db13651f7e37b8a3c8e631f7c39847ad8fbe1eb23cdc7df0f351dee3ef877a8ecb1f7c3b2444d906e1132037c83700dd000e41b80028ef320dc3bc478b90d61e2a395c86b0e5516be44085ae894f2204253480f910221823f6c881104d1e5e44087968ec322043b047e991021fb23bec8870ef91c9644387248fcb221c3f2473f910a1cfa3b8c8850ee11f8644287e883db1f840f640a58fc20292009c7e100251ed63f087b48f23220c3c8478f911a1e3a3abc88d0ead1f5e44687d68e9b20f43a64749907a1d22397c83d0e5d203641e88228fef20f43fb475d90e61d723acc8730eb1021e43980868e6f21cc39b480590e621c2400c87310ad1fd643987f48a27225c28942f7912e0bda3adc8970eb51d5644b87548ea3225c3a846b790f61ada3dcc87d0d6d1ede43f86b68f2321e435b478f90ee1ada30ec8630c391e36432861c8b5f20fc2d7478b908216ba289c82b0a251e0e4168512894f20342534781901e129a231c80508c51136400844c85ef1edc17b475d8f720bda0f6c79103d91d6e3c581ec8eb31e3c0f647578f1a07b20d1c78303451d563c081a2814b1d7405247518eb202923a6c75b0149021e3aa80868e931d5c043406f8ea201ba39fc74900dd1cee3a6806e80271cfc00947378e6e004a397c73b0025000e39780028e571cac00147318e62000a50bc4fd142d23e630188f8936713d44d94a1f8aaa287a4d8c6dd136128f62558a3c934b0cf44d2490985fa242252ec30114b92aa636e841d0be526ce24e810709b91d3e3a7806e8ebf000c4d9875e8e4b1c940014aa780820a6a552c251051d1f763f087dc95470e843de87d5912e1f52550c5b503f12a7e35985c690eb048c1c64327912e21d218bc327062e01da421c0030b5e1cc43ef8842953b045454dc4b301651c9e0b080030e4e1dd23fdc44d0cfa1fec443886888e30124533815108e200740354a998dc204941c6495f92be0d6a54bc04f02a12a5619784930d392a4e0fb86cc952315dc2ba8936951f01bc3a488850f09) (ReplayFast.packedGroup 6 0x31463a787630225309e10781ff0e5121963078864857f0afc32a867f0c5d306e29b80d3093a13c452446258df618941d24b6f8a9e1c2a59bc395166d2aae1cb8b6e936f1b844db40f9872a03e2498c0bb155519c625489308cd319a42288670976b0e645da4b1d8dc22c7243dc39910f52cde19a8b3696ab1b5c628494f8dbe253a49cc39712712d4636c8b5095df03545aa46f38de62bba558c39715612e2e36b8b8a95b31b1c60d4ac387362b624f2c6e115851d260e2874893ab27544f2491b872e246a514c395145114ae379852a955b0d0c5564aab86822aaa190c321184d0b7e34982de902718044094bf18daa2fc2505c6e1141531862d88adc98bf197456e482d896220b250ac6e1142930463708c10984b30944564c5d8cb6261a62dc6b90d760bfc183862e98b31ae435d8af70cb614a44fec9fd0ba52bfe24f84a10e622bfa62bc1f504e12bfe3f78803082e2bfa558c335019a2ac41bb4c558a2a1622629c7a306b131462798415093a169430083eb0b92211442682430fee206426f8433098203ec01380b50299313e35d890e989b0c9c4224c4b811e0152624c1b30255311e08384f916cd31164258702988700dc01888ee988301c4024812d029d30fe1f7821b0b91290e27d8a43026d30f623284969877231c25488ca9873169430085c6986f140c27b84fd1142232c5a188c6986b181420a8b8b848621445c584de967f275459f838a9867099436f8b6098631b846178bef1842002c36487c0985f0ca45f54aa786522a9a616c0ed001530ae1f584c098530f3c1a6838a984f08ac55340ad8dc202b2611c6df04ca10744a785f906520c646114bfd98020a7410f800a929f09944a786c90d7609945fe4c25873622da611c6c9184329bc54c8076983f2f6402982a0983b0d3413083d90715306e26684cf0046029c0054c198d9613922ffc2170c8217fa020c32900820a9260bc8b7072e22f216fc2df0c3e19b260ac5b904be17d2513c009144d304e12184da982312c409184ee912318042d28890927b005c00d893d06d1303e1f483ef11c52fce1c781b307151ee63508bf30d3d1d5e3ab88528ceb20343dc461d8cea0acc30e4c0d893a150406389a69817006c14d44b5896a1b32400c6d910020dea604c641042e25842ff4b2f8e06223c40a8849165d301e10b835e980b12b446d86cb06d1300e26884cf08d2103a600c29d00320a8a513c34f144d2ffe11582a493df0d3c4f74be7895a029c269486790ce137a056c0ad17cd2ff61c582a3009a29ba5fdc04717f308cc1524a3188d61a824d7c4ff0ae228c45b989ae97ef133c06f800a97eb19244d345ff8b4a17fc2e34bef86a229bc5f7807697e7187c3444bf1867a0f141bd4bef82420e325f6c04f05492fae02682a497d31b842b888ca97cf06b40944be5819200bc09e42b78ffa0adc39d45fd8b6e19fc2fe4be3869e09ac1c74be180aa053a5efc14b002e053a54fca9f06bd2f7600d841097b71504590474d8a02183c3a64bd9853a02441504a1586a228524b6c23312b50e264b6838897af12a42ab8b4e95470cdc3768aa306b12f56330865308a928662398a1897a712cc0548526976b2ed41bb4b4789821ac42e247ff8b4e1ffa1c8c329063229bc03b811b07211f8e36f8b468e431c843f183f697a3046c0a74bcf8f2e1cea175c2eb05ce178a5e6c0bd06b52f2e1038728979308442e64bc78cfe16dc5544bc586560a725e1c67f0b6e17d208ac115028d2f062d889e116622aa25dfc41d16852ef635587028d5b222c47284bd0d5a1c0a5ddc3230d312ee60dd83e2923713d40838335019a246c50e4bb7849a09244774bb584ee04e25d9c1b5024d24ce2ac893303b613342d080ed08ca103a5d8c3250cbe174c2ea86a1046e11942064baf87ca1332400c8010bc92dee1cc8b7a975b145453b4bab86ee1ad426f4b3b8176032c3924ad396760dda217c5c515a610ba5d4c6bd09a12e9e54f83588e9b0fac3a64ba58c1a08441454ba3931a0d82518c49d019a28c25d0c01700420a825cfc01b004a0a825cec2450bcd027604e810e97371b1c35d8a0a8f6f0d3c36f826b0725170e3db83270f8e2044444835f0986170c381493992721e4a5ccc4eb09ca06d40538126972f11a42084b95882a179a5bccb790ba52e4e0a880a702592e4624e84da971f12a42664b8d89b62e2e35885e0971316dc3664b8781d213445c2c01b02992e0e20189b897031ac42e54ad9819a2b625bfc6a10d2e0bec3444b7d8d421a5c17d8a6095ab084456a4b7b8d6a1a9c43d4b79804a1032481c4150bc103e619a890281eb03d400280f88f930ddc3e4813896ef14dc5bac49d097e136c5b9c8e5103d2dc61888aae96df033442b4b6d92e212f25b5c7a3155d1d36066874c96d30c9c3de4b67838604da42cc80d10b12d96255854f099d2d8e112823700152d761b48a3906960d245ae4b618b6217e25afc6f50d992d76205800a96b71e444474b59890e11d25abc21b06b92d56007801116a92c9e4fc8b27104526f619689bc93230d344c8474d873608443a686b30d622d564c6835c8e9b08443a64b53834e049a5a8c25113be179c400c8010f9d2d3e2668b4d899e2d2e011840e969307dc1374b4794de0e2c1c6826d13892c3631c8b0c968b128c25288e296871b8408f892e96830d3c59fc3510015))) (q (q (ReplayFast.packedGroup 6 0x230c50a870d119e061406685011966206c3e38c07115e0c7c5fe41858d9e1b5445e86d111a20af44568265030a235409786d31196271c3388a150e1a0d5c4638c3b0e3224cc469832b180203c460149c7830a322c46a494f8036103a0c2c6d5117a1b4446882bd115a099436988cb025e1a9c35486cf030a03344a786711186140450a870d119e32cc40d87c706be085c4fa467184ca2c9420e89c70bf216dc2dc84550ce2002a4b9c3ff087d253e0c280cd0daa22f436888d1057a22b413286d3119604bc35386a9119a13fc50a89e511a60cac4a7829d11861c340fd8ad7119d061637f86d5117a1b4446882bd115a099436988cb025e0d5c36788c7187625cc21289d50aae133448c8a1500160d3c2dc86cd0dea1bdc22a84070309275646686cf0da21b5436986ff118e25cc2128c3b117a234415e88ad04ca232c0978357142a1c74469832b0e1a300460183bb01e124662668023099d241e2a7856108a91dbe26684cf13062d2a386c5b112da275460f46a38126025c15142bd920e14a43b7891911a61a8c467835713521b4c38684b718761b5445e88cb0da223441cd86a90d9e2c7450f88c300722d7c46685550a92115433f835918a61cd43e1830b0c62192439c869d152a22bc1478593048a13a40928a6f00ee0af41844b5f8e361dba58ec60f1186287e5e3841d123a29c428a8454920f1a8c46786cf0e1a1b4446886d311961b5445e84b7187624644698a1f1186183c1ab89a9120d287e5e38b25083a247426784cd00460fec5a0800b08aa16e428fc51f0d991dbe35188cf06ae26a4369870d096e30ec1cd86d50da21aa436788d512e6287c65b8557018a1dbc4664a1f8c1e241e1cd890692331c6450f476f92321dba50fc6d30e1a235435188cf0c1a0d5c4d484b718760e6c4838a0d8aae279638e88cc920f1a9435484cd120e133a4b9c8d5096e30ec45e88cb11a2230c4f2855716be133215fc5b70df60afa483c0b507ca25ca351c70d07361b4435186cf11a216c450688c1163a241c2948cc311a6287c3e188df0e72223c381871b0c6223344cf8b030aaa152446181fb08aa00e45e1867f048a2f5c34c4a1f8d52279c1ac88af03f632ea483c6d30e1a12dc61d86d5117a232c36888d1073604bc1ab86a90d9e235c4618039197e23345c784cf081602d466188d3143e06ec0ed81e3148e03c407d8351120e29bc136839299871c6458e4cbf8e362c76369870d096e0e6c36a86d10d521b3c46a8b1d0aae32dc46680c506b61f143b6876f13c92c7636a88bd0da61b44468870d0b7a0e6c3678cc711a62c744668cbf007218446638cc311a5331e62e8af7080e331637a86f708a92c762c5868b0da21c3425b839b0da61b543678b1d00721844661c3b9115e08241888c52941b1b4446885b10da61c3425b8c3b0daa22f4367834d0d9a1bec37e8455080e274c23785d2932b283409c470d87361a9c35488c7019a1c3446a8995119a330c457820906ba1f1440c8ac114c5330e463870d19830ee446a4aaf8c1a171a4cac70d11aa26544fac3b9115d265638688d5019a1b5445e86d311961b44468839b0d4e1aa4367820906ba1f143e18aaf103223a4188899511a6233c65f8c5d0a020f944fa4aaf84121c3446a86d5117a1b4c46586d111a20e6c35386cf0f8a1f0c40c873911d226544678cbf0a022abc4fa88d307ca317265fc8cf119623444618cb9083a09ac4e38b2500162b3c2028986932b09d409786a50d9e1d34461899511a619043068acc96331c744694a63877622a2386c0cd0daa1b4c46586d111a20e6c13a812f0d4e1a8c35486cf143a1ef43e287d50eda206458c88cd0e321c344698995118600e428089fb0272298c0c9852f0a8222a44a683a1197b0eac460494d814205844a6811297af0c2c1444a1f8b3616842bf857b09121154328867f0ff21a624cac41d178e12344e38cbd08aa111c1ff8469132a023c028467187fe121421f41858ce22f5c0118983143e06140784b5f8ce2008c592841d07f6002c4e38455069e16e45af4cbd891a10fa65ac5011185314e3548c530525279646888cb117a30ec46388c3083a32d448e89e50a3e145436684cd099e008c5a04cbb8cbe2c0a3bbc77702c132e646888cb118627844674b1d91a2232c45e8c3b118e230c65a8b1c923324641ae4cb7918e22a42b188d4996b16e4363841d130224744f2851515b132ce1f589f48fdf1cc43f74cb1817203243984caf820e2aaa656c41509b502b61c580ad071131e663c836099572f3c12d4ca9844e08e4653c4ad001532962d4875a994704e448c8a28994307d41374c9f84120d8264ec6e1071527fe37089fe993700ec3a2873a993309441b84861867a218264bc211072a0a3a544c39515113256370891c992708c45e24a6b872a29aa648c7d70f95323e10889ab15a932360ce813686f30944541437186f21aa41b844b5883a12d2645c71b1199322636f8c8784d60e2a642c3951179320e48c813685f70bec343475f819a228204ec0d501821d7c04e4c818e32234a63fc8d318fb1c6446a4c7b866a27e251dc037147521861e2886098f3033c19c4c7780aa052263ac91906c131ce06684be98e31c943ca825a98df102c4134c6d842e2a8a635c337180d2cbe1f58b2e98d31924633c6e70e05319632885d498c71bb452b88ff0e05) (ReplayFast.packedGroup 6 0x35de326863b100535d637d883c900f08bc07783688e7f1cfc40384829ae719742e94d718dfa1b326b7c0c510ad35b66b684ce97ef24645fb4d6d9232037400545098a12128c26d4c658b66319267ec0db19f934a620089771a522ce26b5cd671226002a6b4c26707112c760748b1c9acf102c07484d49acb16c458185d3199a2616012800a8e5707ec4c2410f8e56043a6b1c4550dea1c2a6b0c6c30df61bf46afcbfd0999357605a8b649a4f00c46934baf975e172a6adc0f910822a22664c0e91991356623584cc9aaf013c0218c029a9b039c11c836899bb02cc35e89689723191c2e24b77832e028462846cf8d9e243a57fc33d0dde35344304219893a2bfa061c0c304312db63008b6c94ff00fc5bb461d8c6a1872278c4f114fd2d2e2788b908dbf1b7c5a54cb38dc2337257fc6a715fd170e01f85c284330fbc10c470d8dbe1c3250fc6dd143d216636b885896ef13c45bb48758dc221d2643c6df190d32be36f8cb2937312a44dc4c358dae30d230ec6f10c3926be36989ae927300fc49c4857807e215a5c8c6d31721061636f818496970d3c5a546db8db632ba558c03f15612aae01f8aaa9aab16c42eb4d378dae34da448c6d7112132261a78c888f2700fc3c945fb807e17ea699c6e11a650f661a683d8999b1b7c6664ca185fa32826a9c6b10985354636f88d0940714fc030818093c71b844f1478589e6239c48a8a028ee305843b887849a9f0cd450e4afd89e6280a565c7bd093a13d457e47a1952213723b5c76b0f422b2a6a6c39f1a9707ac12c4d49848a0a226a3c3e509850a4601c82909a8b1ac42f14ad18d3e1a8432986888433017410c802f00262b426a1c01705352fae4de8beb04c20a725f5c9bd17d601da6a0c6e113de21d269fc11d029d34f64478849102534ee024815099ab33544544d398c1222b269bc49d09e632b2054c0a907492166279841514ca21642f348db91b622b2566c5a50c062b3250dc6df1435266e113899a9a2f032c68b4d358cbe1a82699c4b1024613a2698c3010d1134be17885e286730ce425383269a5b0914013829e9a2f00b409e4cf395ee33cc62e433b8676345a695c401139e32a665484d09a5303a44a34d27806e2eda692c34b01b20da2663c5b3198d348e39887809a4309145f84ceb86d208c46754b4d969a2e3a5abc14d01f62fc20f4c1e904b1263606a83f5131a2d5a68fc0d507ea2d5c48a84c49a2f030468b4b5781aa2d5a587c0c1161d34762a78bfc9a3710142ed4d19893a128408848fb86aa23ea68bc4a11491343e12888608427084c6874d15883a1b742d88ab91662261260cc6bf1831344e06988e68fdf1fbc20c4d118c12230a598c5f90be607bc5984d0f87ea1722686c24d0ff5342e11c822700153426601802509a1341e10b83609a0b13c44634d038c02230a680c415118533fe027894299fb03a400546b78eb21ada476c6af0d5623b267dc5b30c5d2d3e2558b4e99f312442234c27868e047c67a8be319d92f36613833b179933de2d28603166533d6370811f029a052c047896898f31e443ec4b7781a62dda12bc7250f2a095a62bc71b11a92db62d283eb16da17224afc8dd11ca257a3b1c2fd18ad043e3b1810e94ff14dc0698a7e984f309c63c4b918ae22e4263ccc7906b133ce2348cf097c71b7c5f14cf198ba196c2068025160533be00c805499db0364073800a974708441f58ba287b31b7c13683d907252cb648a8360960b2c145964ceb86d208bc6014b898dea2e22666c5b91999339600c802508852d2e0048b4a970f037c077800a95cb009c0a349b9823e2e1c0054967823e2f7c5a046cf8046175a354c96504da259a1c8c40b137100fe01f8ae4830b09941c8403f807e2354367818511421b5445e86d31196047c6758ce5029e2f7c537809101262d041c7826b001612c450585ef0d3e3202352c64500c20b6a01fc18511421b3c36a86d3117a232c08f8ceb077200fc45788cf042e1b3c0c288a10daa22f436988cb19ba230408f8ceb0d4a1aa4672814f17be052c1df8a6f004e01245a080b5009622b41c7835f118609143de87c30c1e1f5439c88e90b8e26b4168828c99d707745378ce4807f1b3c0c288a10da61b5445e803f119533a619786a0807f16c408f8ce5029e2f7c1eb8a6f1682024c1c7826b007e1b3427486f70e0e16842c24c879682321c0054ce7881608dc2ec403f895e12c40058acf007e051c01180210bb133961c68389168209b4671cbdf12cb07744b24ce189a2337e00d8c0299bb047c4c84663915e198c32a845499b7197432884548ccf199c32c845499b3052c0a8811d009201da66bc0e119ab035c0054cd3937a2362668c697199f025c34c4ccd84d617e2665c83d17f9332601f8150967f012c03b4875968221d4005470d84ca0e2c1a889ef167e1c32616c0dd185925360cb894c8acb154c2b28454998f195c2ec4cc391961b5c4684cbf84ca32ee6008b40996716c44e68b410d99322e47585ca98a7175c5fec40708a92f5e2da86cc9767317c22a4b5f865e124453b4b4b84d624d258ec40309a92b5e33084870d2d2a560ce813a93cb07bc13749d58a0232ca4e3c0fb125d26665d984e4926718b40fc48ed91da0d62338c3211332002a15ec96d0539061636a88bd0da2234415e88ad04ca1b4c465812f0d4e1aa436789c70ce2)) (q (ReplayFast.packedGroup 6 0x34aa4d9c20d1365385620e8c449c27196c5814d4d868e35326c0c9071b0138462008c5c9c1f1bd42db867f0c5d38364c28c0a9c170cac32981e89c1321ac43e4af18b72382212cc861134a096407f8af09c1335441a786cc9c0f107c2fc4ac984ca354465f88d9071e009c5644e059bba01245374e0394de0f8a145c3110515326e08d8388961f0eb446049db961e03543ff4867804203c2410c6ef078e19ec41042e984862144433408184a20e5419a803f06ee2a240ce89db192e0ba40408c9a94cf0ca45334d5988de35621c9cd510725380625486dd0d9937fe17c826e9bfb047c5ef4dfb84be17da5b3c0c516cd37e601381329b3712446cd4999933213aa6fbc56d0e2d37be2a080d30d5e0d7c3e288df1032223c6e5ca2f0e051abe35786b5134d17762ee8dee8f7317743dc4d318bba34c2468c5dd1b9507a60f488d09ba337444684ddd9bba234225ac4b511a136de6db88d09487290c468498393062342546ca8d11a127264e488d095a317745684d659aca234260acc1511a1286e50d88d0986730cc4684d2b9a5623426aacd5511a133ce67988d096632cc44684d159a2a2342678ccf111a12efe5df88d087b30f644684be397c62342613cc2711a12e265c488d0830b061446846df8dbe2342494c92911a11c3638688d0997f32fc4684cd399a62342661c5dd19851aa635488d0990f321c4684caf995e2342666cccd11a1322664488d08ec717743b14c239846234215fc2bf11a126764ce88d0936f26dc4684b6196c223422fec5fd11a12c4658888d096ff17745bf4aa99552234255ecabd11a1261e4c388d08f6f1edc4684bc1978223425e3cbc711a12f0e5e188d098bb317446847e38fc62342592cb2511a1318663088d096072c0c46847bb8f76234255ccab911a127064e088d0939f273c46849b1936223424f0c9e111a126064c088d084d309a4468426d84da2342131c26311a117be2f788d084bf097c468426b84d6234220ec41d11a11a0e34188d08cff19fc46845b98b722342132c26511a117c62f888d08dbb1b7446849098bba2422138c5dd04e109ce2ee82728bef17dc46845f58bea23422fcc5f911a117ce2f988d08d0b177434245ed8bda23422f5c5eb11a116de2db88d08b6316c446844238bba108a344c5dd0d1110862ee842091b3236446846e38bba1b8a651c399194537d648588eb0bfd37ce32886969b2f14bc6cb417982f204ea552c039154937c640c84c29bdf0c1c3444ded8a82257a482c541120937ae027811f14d225bc4b24de9899605426f3c07f0869379648a8a5697f3010c5fc4da784ba369a6f1c33707450ce601f83389af7140c01c8d7a92970d2c4a549ed862227b26f0c8f713d61cec394893182b224c26efc103037a04da5dac02b0e6d25c64b889b294f71f2c4fc49e98382060a3f7c0d914f51e6631883e50b9911b626e84db02021fba208c1c31af50bc6423888b13d107a633f8698803f007c2368410801f041c0668335007e204440d88f704861f1c3a08c7b06ee29941ae8139026e32341788bb5001e01fc01e806f082a1e640f44ae7807e0cdc5734041846601026eeccbf14352526104831106be252416d4c4589620464275489d988a33da410c89d0e2e1ac4410487d8dde0e844d6815702b221f26edc1b317c32f7c5f04dd9966631163248c449baf211c3c78c3f172312942518b45181e2e426eac63116f1227644e87169827085c4ba835f07d20fbc3de8b451825374e1bb8373033a04425a9c34b01be33aa09fc13f014e2d4a4adcd29139a256a6b7cc17020e35ba6e8c1ef0be909de36385bb1b0107a613b81e894a31b2c24d8a51071d373e12785e6851708241454dcd8dda0c9a623c0c5188d21e60658878852318241484c43882a18241288335007e0d643de87c311ee214439c89df06ee17944ec83cd0796042c2d68c429b9702443dcc07309221ee26e4c3c510ad36fe1048dbe96b72d6c38148098fce20226e3c4910d3d371637d86cc9b8715c42704a8184120cd41ca825115020d626e0c337121536fe01c8a24896b00242dc84b4955f0d7c42486b3155d36f66ac866a9b77113c229866e92e325c457e4db98d861332599c60f166536de68589ce9b6b069c0944db3909617326d8c231054936be0f781f30715067e0cf87929b5b0d1c1c54a9584220a4a0cac195152936ae32e86a0971b209442d8b8c9487099450d86c90bf10d560838a4281530d540544c839906239a6d4c0c511cd35ce5fe8d729b4f088c14e4da58c92368e10b8c389b4316941f285ca9b1b36344734bcb84362f2a49cc1071271367e125875a97b7031c5ed4d9d830611843814a09842e282245cc335066e22e217bc2ab05ed366e026844296d31bb45b44d99866e29224c1c9830cca261a6cbc49f097d07f60fe8d9584962ab26c9c53702fd32360ca8c8c9b23115422b89369b1f03346a784f51b1b041c64148238f7a090c41146678cce22ba6c5c56d104536263ff85c890d70d0c4354b7996f217525b4c33716d223f26bcc3fd1af115ae237856a94570dcc1ba825504a628aa6c3c6b30b9511062098440943f287c4684d859336342c68d800a9b071bdc6c0c4cd07f70fec22a4d7f80fa060a59cc019002e2ce21d7c3af115d357e36186f50dee357a6bec211136935ee0628a25944a0d826bcc65d0bb5) (ReplayFast.packedGroup 6 0x3534150831b04e53a762ab870a9d3700a41494e99878a0cf400189ac9363091407d89b09d2f174c23286969d270f5c7494e95863a0cbc3fc8e7314de3a4e09083889d23175434c830514c1045602a81149d1f074c2bf859e865b0cb43dc4e8d865629da745c55b0e153a264ae83e29d0f1f547044e8582b2056c4714e83883e17ca740c1b50b3539fe36e841d14e50c5e18b869c9cfb074c73dc1e300ed39e62bd859895ef115c57b4b3584a200e4552829110e6082c1868b349bef03ec1b68df709d123ae4758da49277094419e8399154a24ec1b949018dda240273bc1db0a9a1672679c45719e50afe2d8867f18ca26ec32886fb0c5e0afc5ca81f1130939d608d814a87fb0ff4729c11f13c21074273826d1ca539a62d8840118c2317c4dd84549c3701c470d4e61823e07840a7896713ff012c53789fe9ca303ac0a54cdf81d634240a88cdf14710ff62468bc70dba107472d89e11782111c1fe826908aa2cfc53981d10a49390e2468d5e9be7123420e8d5f1cb616842238a7117b9357e0f181d31c85314e6328c5298c312ac2a488d6976b12a436e841d1ca21392596c0c51cc12b7628b851b0bae089c005834b0165288e1a38d510d991f9e33f8df287ef0fdc3f387fc8b1b00fc19b835b0f7a23dc57c858d13f2353c48d83c1142f01fc54749fd893a13cc25f49f78ba617541f281fb165a13124cac1ab07c51d7e3af88c68df30e3c1c683d51ce5115e5118d5f076a39a44fb81fb0dee1bd437c86e507760ee422a84571182231c45788b711520cdc069835f0f7a1f0c47b87d5132a321445e8d0f078a31841d088c302b22ed24cacd5f076a22dc37c88c1066e27dc0fd83bb1152231c069835f0f8a20643b683b9115e1bd437b8a2308aa1c1c73486c50d82265463088c313fa22841cd8e6113f6285c46981bb1cdd27f663088c301a61f8c0ee848b09fa14dc4fe448b891616824cacd5f076a22dc37c88c1066e27dc0fd83bb1152231c069835f0f8a206437a86f708aa39a436186c1132a2b7446184211416232c24e84f309820f942e94add8d822b724cacd5f076a22dc37c88c1066e27dc0fd83bb1152231c069835f0f861ce43e2876d0dea1bdc51184551cd21ae436286c111420e6c0698add118634442808039132939ce0f782709ce315fc2ce4e6f89121682452c35906c20cdc4524a23944622b25cac005001208ea511c3b5198a0ee41dd84571abe39a44fb81fb0dee1bd437c86e50d721b1436082330446002c04d8a2315ba230446388af116e22a446988c3066e00fc069835f0f7a1f0c3ea8851176a0efc1e288bd071621d473682451196181433b8b94976b0e841cf886b02ae056c15582b31b22238c02d83ed1769288e73486c10656288c2e94e6d9866099450a841e9cd729bc1c64a91893a116c5484e698dee2b3a733c38d022e321a4fbc6f7159e27da45fc3b5116d043e0cb810e914b22fc06988a49ccb05bc0784e63959e1762730c39b16d70c441048b6b193d357e3838d5e8a4b15f42ce451f8a3a147a291c5230a4a1b3272fc1d300ed397624781e30b3d396e20e843e9cb3123421f4e57868e08c450d826507ba0a7272ac2311a49394e2bf8077167e123c2234e51891a15ec20e8bc707f610fa727c1e10295393624680eb03c2052c2d081b50a92392e3fc8a76969b12a45a64e498b62267a71ec59b012a16626c0cd811c7a194c3854e47891a1a82722c5990b4206ac0f18e4380ee1fe4341869e9b8707842d04c43872a310a515c6d914552bfe1e28afe801f0e5c0074d6f86ae35ba410c6d7104135ee1cd8d7a9b1b0e5c6c64c83872e320a552c609154935ce2278d72971b1b5c5c64b69807e2da2656c6d71959311e1cb8c469b1f1b4c6e14a098c8228226a7c3971b1d299e0ee8a6698f70e5c63d48cd872e353a2c5c07312c907962c581e48ad3162c2b445678b16159a24ac58b092912662c584988b0b162c2c245878b16161a2c1c58b0b05167e2cf88cc8b3b1674466459b8b3623322ccc599119916862d088cc83bf077c46641e383c623320e6c1cd119907460e888cc83a7074c466457b8af623322a6c54d1199152e2a588cc8a93152446641e183c223322cbc5971199122e24588cc8927124c46645958b2a2332247c48f1199123624688cc8b27164c466457f8afe23322bec57d1199122624488cc8aab1554466455d8aba23322adc55b1199121624288cc8ab3156446641d783ae23320ecc1d91199157e2af88cc8aaf155c46641db83b623324e5c67f1395390632b899e9c7f19946304e3d8d861bd437b8d809c771b7420e85f89c730ea446047a38f460a2a529c32b14a538de4a3899e9c6b0ccc19b86cd0dfa2302719c5f3157a187c4c34e31886e13424a3c401128d38be004800701e138663de88f710c1381651a8e1882872594130814312dd236670288d897331b7420e8b989c5b0c141394e2b81d60da2714cd511851389e50a83d504e1389644588e50a82372a5e2c22104be2f12404c34904420da2240c45907ee20242404dcd867a373269dc1dd1a75388e17c89e4989b16946268c389a5309941958a5b14de3772160c2c100ed33fe2008d2919fe088c1198423001612a406d84d09c43034c2a08a489c3f16d40054e1d8b621b3270dc11b17c1386639a835e9c2f056c0bf4db78732343a695cdb701be)))) (q (q (ReplayFast.packedGroup 6 0x15fa2b7c415007e234c30284250e3a19dc0e985e710a6211c2ff88cf0baa175c3848c3d0b41149601f88d30c0a0f5c2128a991196105463f871d0cee074c2f38853108e17fc4678525187a125c33285da8a4b2a64465856f071a25e43848525159d15be07d81b510b216742ab88c688d722b4195838f9072234a132cb871645011e0c8868b115a2d542b78047118621b431688cf0cd215cc386838f095209944838dbc84cb1a2c3868d5104ca2e245a08a0d104e0094605438f9aa209941c7861f0c4217d21c7c669120e19ac2358827071e2f9c49a48279682209c0108d428e1b3544132895d06322fcc36488710be9011e2b788af1aa2099461188cb13de36b450d8389148622dc19986cb168203ec0238ba1173e289c38688ce944f00fc20988a1042e289c3af88c715960d7a513ce31089127be1eb8a6f12ba2962316c8ad16aa06442b78e291aa20994212886d119e15cc4f78a27068e286c59183d501de037c563800b095216e40fc8af10c5a0b1a513c56f115e109443688a118fa233c45b8217144e286c3628a0d0e1527be4568b55084a21b44678573032235445488a1b13de1b2c1a88b41130a00842698a0d941a31f2548c1fb115a2d54212886d032215bc45788a11072289e71488c10dde0efc467860b0c8222dc19b8c7d137a1ef43e187d511d221ac1d08ae30b9a0eec1f483ef1d0a22a24dec8b7066e0d7c4b0c0c514c521b6132870d1cda29bc4b68bd88ae72d5445681910ade22bc71488c10ae622dc41cc3b518f919f63e287c3103223a45a34573918e0cdc10b875f12c228222b7c3b918f90646456826516aa234c0c883231a520a8c14e8c0100a61a8c281c32305c21a820c8c8ad11a635441328191068e2fcc4de829d11b628541328d51068e2fcc4de829d0462286c6698e9f14de023c35183b511aa1a8438d866f08de3b020c8c8af115a234c1328b55114222dc01f81911c5234a419588c111860a8c14e8c011bba0cdc0138053077e01e433e81fb095228542b7896d0016140c4678ccd0f76104c339857306be02d468445738dde1ef43e287d5125a1fdc4d6871705560acc2b98ab707d210c233ecd51144e107c61982408adf3544132832b142a32fc6008ddd07be002c1c78a79199a1a8c271859e832322dc01f88d31aa2099445088c70ebe38a4694832b1182230c65f82a3053a30046ee83370a020e3c01381fb00a60efc07d835f00f21ef43e286ef0faa24b43b6881907420e7c09a819105560acc399883910da19f438b8a910ade163c2bc4bd189e2034c4c441ed855e07b25b9c6c91d522d025aac141115929d61c4838d1ce6354210fc071034a33720c4c1df009202640a8821f031216823cdc79b1005275e0ad8157126d1aae35986ab0741263e2498098928b036c4a2496f80862ffa4b5c4930b41258e1eb8c9a88e30cdc604442f83c22a5a10fc4710b4106161f4864b085d050e0f0815082830504461896f03aa050c0728a96828725bc13a814312c6236c45b896d119e06142d28141118637ac46588c7093a263c66b81ef043e294c45788d30bfe21144b583cf15ce23024b5c18504ea050c4b188db116e25b4467896f118e263c66b821f115e050446181ef14a6234c2ff8845048637ac465849d198625ac4eb89ef01f634145f484dc938b296c58c496f84ea050c4b188db116e25b446781850b4a05044618deb119607ec454896f11822714463849d01a6295c57387bc938b09d40a1896311b622dc19b896d119e05044618185096e263c05a8ecf03de087c52988af1812234a4c7c14111862a5c4e281e104c2294c58c496f92c6050c4c78985001625bc01089c5175230724b7c14312c60f3c454827511b60504461804f14ea2d544b78965028d2d560a088c31bd6232c463849d04ea050c4b188db116e061466180fb13ae34142b884f116e613724ebc04f03c22f424c7c1430282230c0f78a53075a31fa4b1c1411186045c4b789651d5d05060a0811f13ad05060a08d3b12c625920a0c9d7022e10940a181fb030a0064024814114de2d04465800b131e088c35e88cf18062d544634d3b93ae046c4ae8bd107060a8a4ebc96f12ca053c0a18297009229bc1c441438286275c0a78d3b0286012414c8e029d5f013c0a749d79a7609844eb4d3b9d9a25741ee8c9a93af046c1c189d700ed050e757814297a30f8c5e8895c938b259469d89c502953b3e67e88c691b32d043f14185830a23624b8c0d312e13b3614d81430092380a765c4d5187a024c0a84ec98c62261a0e8c1df03a201da3ccc7990e153b1e256840300153b162dc825f1c753b0e24685a09d83113c244859d036e162275fc07f00793af62468ebb9abe167275cc30f151d244e2ab89129d6f34ec1e84eb58b6217dc2f989e512f13ace24686969d630c74131829c9d5f0c644b24ead8b6227346fd800a9d57097c0054ea984661f02716c9931c593a9e15982ab126d285e0f083e2826f04dc50b8138941f0e641068cf7141e2a92714c2651c5111ce04c86a108e601aa752c48908193a8e0f18d5f03a6123403b868304c617dc546841e9d43074c1f147358e6a03e2520c03f1481075e24681d70b4129e63708a6f14f2308217cc2f904e525a624684488b1729a408f858b12d1262e131898a99a70d1c1328bf319a53a7e1328bc2854308c4003804317f2) (q (ReplayFast.packedGroup 6 0x3341d688c1077222bc1dd88a9096e09840568ad107c6025403b81a703560a64467865b1d2225b41a8821e85330cdc2d2821714ae2f443de88cb15ce1b8424d84e884af233c2d283eb03c902b61d688c1077622a41df8a6f00f20cb44618503119e2bdc32d8ad119a2119c5308b78811f2c3c130808f077e095a047c8d30cee22dc19b88a1019a00fc13082450cd2233c22b80ad118614043028257070a0df4537807907760ee445488af011e07ec10a820310fa1f6440a88550bc6179c2d186b1082a1b3426088cb095e0f947314257963206663358e5f07c502b60568a6f00ee2c6475040ad916e033433488cf17f61bbc19b8079009a30bc0fd822d115e2c641af81e3091e1ef41dd80990faa22a403583a1135a113c228815b02ae0aac1598d9080db04840238b55115a0a6445b8199118e1d7c18c80ad00da27bc461406d915a04845aa80470532066446388b70ebe0c640568a6f114211ac1df83cf11820ee4457807900da023e45b833706be1ef43e283bb0faa22a4704805d07da00bc397406d915a011c0908299116e06644638b550ebe0c6405688a108d6189c46986050a020efc1e788c10cee1bbc19b8a6f00f200fc1b581fb0536023c04983b9115e08541018b19077622a470487d90fae205444c87170ada167403685290d6231ca036c8550f22178c24e849f09421ca412b883300da15e2334c8d3116e11c44fa4627879e230419b8a6f0c4e296c46788c30b4a18041f581e513e911ae53783218cd22352056c8b7007e22841c4838b01f61b8446584f5015a0ea446086ef077223544d783b711522f6c60688110c621c6412188d314ca391c68040ad87161b84465849d114213d405688b7115e11ac1f18321037614a463983bb075a204440d88a911822b9c3e3877f0b5a16ac52b818302fe08542b1c0611d0911ae1c588d50dce0e2407d88b711421b8446589af0d7202b41f188af11aa228446584f51b6a076c00488a9077a30341d286310c86297434c88d286431b8435c86bd071222dc1f181a71b6a0eb4385832115ee11ac5ea85870a4d0c864608009115e234c23888cf159e195c29382c90d0a161c1848e7a863322b40908cba858b0edc45441e5842e25d20ccc299115a04840238b551142066446a82c507120c843388351069e2d0418c81251c1a209c1f1856303ca155a18cc35106320e22338c389071629e435e83e3034e2b143388557099d19c60d383bb03c90c8645082c5116e19ac4e288d500e201e41c484b71142230c33888cf0b4a18043868c29071623041998b4106422a9c01288af03f6209c29483e3120e32dc0dd8615018a0d7c4ba85030f8a0fa41e383c90e7a385c49b470d8d7a1b845628129000a300a338c66b0c4e2c62335c1e307c50b1646a88b7077e29bc1e7807911820b1458c8a5b0776230c45483b9115e140c46786278cb61a8c3504503818a0cdc2d282170c020d7c0618e870f790b1653781e3054608ae2ab80930b41066614c88ad0242011c5aa8199045629bc162871b03c61a8c2d042c5915e1c6c53783d70aaa15240f1845506422d0438c88d3092619542cf83170b1218ac3138a150ce108ae0cc88af058a0e2c3658b4104560a6c00b801b09a10b160cc88af07121af41db82c509a20a8c00d866b087a0a742818c808cd7014c04783e2863336d41f142c59c5e029c005822b1a8506661658199119e0c641e78c2919020d3405686b9074a0e2414e8c010546369c4b680a7058a014c2008ba8858b297403986a3058a189434d4319863229bc334c71b0e3218b6469856f89260ce634f86a10c3e177218cc2cb0dfe1c6c18c4199916e12dc01f88a10b4a19242b788cb0dc230a446083370dda18b4422884f10921f5419387c7111e31ac38180c5019202e428583390f021dd465882af033118b645b85bd0596368c461829d180227bc6d782408adf1c6c26b85bd05961bfc38c88d308d60f5c53783cf07be124c1de85590b3a1a846dd858888d70e241f18db503c6069c002800904820a6c5f5805286330f8c0ed83bc853322b4023829903f608a411888db044222bc46785a50632231c5c384ad074e0ed446088d50dde19242358703111e21242e5852587ca1342235c4ad0a52133a18cc8ad0532236c50a88cb0462233c11488af16aa228427a849d076622a40638318870313d43248c0c86330e9c1da88c111aa15043778bf48533048414e88ac852b16ec49986cc82430e04461804716aa2284456832b063e257418c832911a622bc235856f04ba0a6414a83b5116e14944678b730c5a002c5f781210d761af44bc8977159e059c05983bb01e918b61eb8c3116e6115c2028d1b1d52108c2218665159e1aec36384990afa0e342a58573835a149a2b7c8ad16aa011c1c088c308d625741eb831f115e0cac46988a11d260e240da81ad076a22dc29288cf16e6115c4b68bf30d7a25e456787090a4d14961ab85ff042e213c1d687c7137a2302235c8d5065632021c0c04716aa2284456842506560c7c4ae832911a622bc1eb846b116e0e04749838901f604940da81a7119613ec2b78bf30d7614922b7c8a1119613ec46984250d92149663f86770e3a30d442285ff119e25b42cf8c3d092e19942ec43818656234c18f88af0652257412282950a4a1b2435f86cb070231f44698425084215bc46584ef0e3a) (ReplayFast.packedGroup 6 0x1bf422785b1130e2c0c5bc802506a6380446583ab168a017445440e38aa61b9c2af850704a216c413f827b04f209f4124833d078a038c444889311ee1f543e387b5134a26d407d88b7046a22bc1d08153014226f416d86311aee261c581873107ca342c009834b096602d405940e3878a0cf4452868b0aa61b9c2af850704a216c42de86d504fe09ec13c827d049209343d788f70faa269407188af046a22dc4da89ad07421f0c050819709b21c0c30c864f05723a6422e84610f561cdc3bc80cf02c1136649686e7115e197c19286990ce61c5c2b686831cfa14a42cd40e391ee26943ea83c5067a1a2c37385070b7a1b5407189ad074222dc1598197136a1f0c3d984d90c9a0b6c22f870289b324b43fe87fb0e5a16bc38b883515ce13642bc47af878a0cf4452868b0aa61b9c2af8507089e09442d885bd04f609e413e87af0f7a26d445b8235115e038c4d287cb0fae26b415989bd05b618c4326899b16061ff4685880f0966184c2128b790a922fda4dec3c501ea24161d988a881c703ec07188cb0dba12bc2bd84e881c703ec08388a103c2052c07580e319da231c45489051335229638d85529073222444987d50f6a1ee607a82da8aa7157c229844f04a216c413c824511aa1ee41da8af70cb622dc483854b0aa60cd45bc89e1104d1ee62af827d11a618444618839118e234c46a845704a20dac3dc83ad07720ed431888c1115e22dc1dd833d078a279c45487bd01a61f5407a89489073234c30888c3163231822afc251048a20e442d88d30abe184446a88c3159e392242dc5b119b6267c4e2455f8e36157a41cc55f0e36157c12888d508ae20e44698af71306216a41cc71d0abf16f413c827d04a209144de88c713de184465c849d107222dc38c88d508ae2b3c4c3870b075a0f94294855f115222940698df10f8927be4698cdb13de11542448d5f130e11a42d049ef8b6211443f3848d16f126f61288245137a234c7348cdb138b261c5fe89c3978619fc36e841f0bed26f630888c3135f39244c9cacf18f9089611288ae8f731ee43854977846a22ba4a1cc47018a31d2499c337183508b611688ae8d47125435180730126248e4c982728c3b16ac30e48f5810a379a46dc1d10b3d232619e83c5135923162468e791b0122ee37783c51a1e248c38b48b58b6238ca453cabd0c3e17ca436c6d5079a20ac5db8ad290b70eec2b3485986160a4a42ac325115d211e2b08a4a89bb13ec26e43a9875222ba41ec3c51c71209e45b88a9118e2f4446547b988a616c43dc8ab9155238ec13186868f730ed42d885d503f60eb42a7854b0aa6230438e88a7117622d446288c9067a2f423c6c48d1cb51e0652e82c305fa17d23b7c0c51a0d1c3631c864b0ef91a16250849f11c50bd617a8d2e8323064445e46718dde0e844358e848cd31234752462d999e12520a6c14b18960532313c6c7095a342c2ea45cf8f8e211c54f45858d861bd437b83fb09a515be1ab8c251141158e1ab8511982e2282285c0411179140e10b85cc894f00f41e58a2a88e712b4254812c88d712a45cc8b6504b9112e3588b90870b155c196ce431d85097636e825c8643249441f431988ae3872169c965167e29a212ec4a904b90b160ed85591d850ade1a78bd685373b1c26a429784d616e471d42658ada15c42ab848d0b3109862da897684bb10744c0821f123908ae2db8dc4843f06d42c241ab8a9e1bdc255876e834b153c4e1417d86162882090c0a3020e129a07ac05d00b6025619e8e0880db01b41d0850d0a222d6a036c7d90faa1e44444850b0e05011e33c82b30f1a1f744d64041915a048403682610082025473e804704520a5c11789570e320f8c4698a6f0766124c2394047915a01b4130809500820974090804716aa22841a38e7d01ea232c53c83b511aa1c6431683e281eb0ed446a86e704ca231c27a83b31152303438c863107c6234c47a8a6e812b0104047c71b12ad013652b88c0808322b45aa8047024201b404788c704c2228407a817d009a01040cc809518ae2bdc5688561092902560cc8c5707c6025456840419142023c0be88c704ba0e141be8a6f0082002c256832108ae2bdc41e8906809b023c4638401034a29bc02684910891069612e8bfb0016023c463840104c235042118d9b17de1aec4bb8297128505f646388b704c20914467822b11aa0eec1dc83ad115222bc46080c5042e1bbc52b87bd0f8a2ab439e817d1186087c3dc8ad103320f8c03b8487038606ac0d28cc50fbe2f5422a870b0c2a14a40c1817f053301742b1417d818a085c52b87c311d21f1439e87bd0faa0cdc2d286011b46030c0f2863908ba3a141d183a105a60efc5dc817c8457231c130822b1186108438d82451cfa0f8c1df8385070629bc1e780790926230414c88a9018a0a6c49788ca85370cdc30086e70b4a00fc448885b10a61f1c3ee878f14ae0e844d684a3094a081c5e58157056e112c6eb42998ab21682115c21f0e36066210fc32d14dd03d64568b55008e04840368c8111aa0ee40478c8111aa234c46388b7114222bc58c82610aae066473e83bb075a0e141be8a6f1152230406284710456233c22b870b159e12ac36685cf0549023e0478c7f011e2354130871b1cfa0f8c2b78a6e815b0b14457408f896e22dc13088a1011e0eec07a83b9115e087c0568198843f))) (q (q (ReplayFast.packedGroup 6 0x196c6a88e130cfe383c15f87bb05960b72352c31104121a925cbc1db11512e566be88c09723128c49b49e186922f5a4bdc40101d625ec4f04b8599522c8a5b9c4a913012d8e073804302a12d6e1df8198832b0d1c3f140bb80720e6405d819496ab083432482f09047208c4664ac986562b225a3c67f128124a6341826312512cd62448daa962b15245a64b11878a356a45cc0c5020e00e465148a3866a228c45c4af59bc22bb248ac0cd0a82131448a88cc95df0f144604ae38e6635da56cc24f151d276e4ed8ae693ab19241f580cd042e2b4c4ea86b50d62322c6034ad3842e192440d88170f8e23a46c38c0695a30cdc01c8609073608244f38a450bf21f143e182450eda1ce41448139061e0c340c98a8e8b1b03341cb858c959718c46064ac786060f8a55bc209156d2ae66e088c0956f070c6bd4aa78c8e0fc429e8bbd0b952a963248dee953f001402a8a0c924701c46ed49038c12240a30bc5a50c06105444885e10496185c5a242a392460a8a548c0d3076d2a2e0628d8c86730ce41f14a798996008c5cb496f894202fc25f40cb87ea032c502429b8536133a440c399110122be4798d248f0325bc45742cb85961e020c4c2cb03110c5e18b88ae94c3339c4574a5d85962e5252dcb11115d29665dd88ae949f0b2c6dd48f3859623ca525cd35115d290e54588ae94732ec44574a2796c622ba4acc2cb12b101ae165806a8cdb0b2c33642e385c622ba32cc659115d19be165866e863f0c7c457423f859608fa11dc2cb04750196165806480d30b2c034433185960cc2161c2cb05850b1e16582c685cb0b94457423d859608f2120c2cb04810b2616582c8877b0b2c1de46558caa22ba170c2e1115d08de11b88ae85bb0b744574323864622ba114c229115d21ce1d388c085ef105412188511a6e1c3c2f342f380662bd2105c85105e60c3412782f505ed06561288039154a2cd4148887304163264187830d0e52065439d40bb8176293a510cc0519bd17061188b5c87832c54381403d893a031c19e836b1b1a35bc48d81c1037a0f04577803c876f1bb42a084c5103620543e3888f0b82295a05bc3b7115d02961a28159016e1294052882509bd287e062839710ad1a162cf859b08ce125a2e0c6850b822542342c815111e2044103821b007e1bb419b8951064e18dc3238684943701d40e78cd88343081c10d8002833f06840cf4a118dba385420e8ec5088a002a4e2cb8502991e8e24f8d190eca200a1dcc3b9138a1e8c4574a0d829e029c0a849478d8e2e0c4a349ef91361c5a4f0c0eb1a1628e24e2c3b9121a22ba18ac06f062923162ab84a9118926f620e8abc830b11e40c246758cea136a4cbc31305b5242e19e832691b715ec2cd47138e2619c2452c7cb11ba344a0f2c33703c9225632e8e96907b08e43e048398eca35da130c4a9095a329c20f896d04c1197e32f88ae901f1ae435f86bb1c02232a3fdc491009611223dfc48d11b51e263a7878903951ebe6a888c3119629a408f8e15008a2f8c00547ad83c212a466f472d891a357c2b5c779064b14542cf427998ba2bdc68e8cf284cb167c2d08e8f0af61fe41d5856b0d4108d61e2871682d3225438b40e384fe09e413e8251048a038c467860d0c1e234c4618169115e0c94396823511420ee446a871b091a07843bc8bad0b3d08d645b8cc1107a08d40dd826511960cd44fc87cb11ba26d471c42659c76099446387bf1be508d6192836b07c60ee41db83bf11aa22a438d82351ade231c5da88ca8e5b05a41d8c3b1115d15960db83da846b12dc6f98541018e08d4465416981c6233c30788c30c1a234c12881690aca22dc1da872d11a91de62468dc28e5b1c6c19646c18dce0cf41e289a519220e822b2c169116e1594482458f8cfe11522b2c52901c6233c13d82790aca23041e2858f11aa192441c8c688b1f05a445f456582d2157e1d388b6846b041c27a8a11164105a607188cf0c1e230c30688d304f609e413e8251048a0cd40b488d5046a232c71d841d178e1b042fb867304ca231c6f9855f0a521594454890b01a61ef43e287d5125a1cf458786d5078a1bbc07a87170b1e060a2afc70b07760eb431880f9115223043de87c3078a1f543d987b884cb16e43638981143e2b6211ac25104fa038c467860d11a6183c461816911aa0cd436a827b04f2093411a88c70776099445483ad121623043de87c3078a1bbc3ea892d0f660e7c38b83a101ea0acc0ad82db0c961fea11ac0e3119e1834469825104fa183c461816911aa0cd413f82350abe306c531455f891a07844e585a10aa7152c2ad8454846b12dc450875f020e13d46514169919e0cd4373864912161c6c46f848d111e357c38185290b41038e2a986ff18fe154c2af825104f609e413e8249049a091445280e311820ea446086e7046a05a433488c7074e22dc19a835911be223c4a8845c8cd316c46308549095619a420585d70042134a334c5490dfa0d4c700841f0bee193e341869109b339f42d041698dfa16c41d388b7066a0d643e188df0f66223c16b8703054e14a44c38b03004a0d4c230848d092619a41e88e01074a107c0b485f70d0601da230cd5f0d4216742be87f888bb0eac454423591821a2c37385070b7a1b543188d770c7619343d687fd101e16bc3098425074e22dc19a83590f7a1f0c19387b3132e) (ReplayFast.packedGroup 6 0x390c20e83fd088e16840288e7f16bd1ede24687e70b62317c39684548f270d346b845518aa222a23c3cb0d11c51e165678e9c8e47354438f896503ba09b43f186c90bf11c7e0748cc902a21f8c00d8a368a4f15fc03b43218af60c84293437f8aaa274a093c1b306fe02bc093467d8dba107445a43b7801204a43db42b9873e0e8415c815b13fd0e765de89b486b7085c4758a2c834f069c3de835b01a622a405b83ab15710d6e40887bd118600a446a88fd15fa2304465835b114227541d4435b895e15ec41f811f11ce22f20d3c8c307d600a446a88f7034e22841ad85290a9a145c28a88a901a60e741d488c1076e13cc465883f01f6047c4d288bc873b034c324821717762b4c3e184c311d22e021adc1a71142090c1ad88c103c2117434580d30b3615b42bd88cb093a34dc2798785174606421adc337073a37041ad80d301590e760d388a103c200a446a86ed0faa23dc1f583570b7a237c447867d1352010445688bd0d6e085c195839c8d6f14f432387028cfb237c44787c311d21f1440c802911aa0fac2838aa70b3615ec465849d15fa13cc4ed439d91be223c3e2881903c20cdc37683e3016e0efc45483a10f261504069895102ae130c31b87a2834f0fac01488d513aa1d342808041117a245405640298d161bfc01485070a962bdc4fa88cf034e19f4386889f0e3d069e1ce88a1034e231c014854b076a22dc15f83ad118220bc3de8af7119e12342d08e430b4a2b9c24e8e79119519f6014854b076a0e7445088b7057e069c3af89f515ee233c10b88c711860fac2808d070cfa1f143e1881911d22f2c2e543098d061a62164c2c90611156e06380c5116512e62be8920873b00a42a5877903c20ed40d389f515ee25f41dd88a9119e22dc46588c3118e085c0698afd10361f1c026c3ad0099069e014854b15ee069c3bc81aa834f069c01486f7075a0eec4548e9d0c62152c1da89f515ee228446788b71182232c10b80c514ae1f0c47482bf073a230c76181a51b42390a1cec0c5042e295c3e188e90e721f143b684fb1b460e7445680391b7e2bcc45c860f10ca0a3c0de8201061a32aa1cec0c50d1609d45648191078a35ba15fc39b1811069e014854b15ee113c4628b4c827f0abc442412b834e04fc1e9812a84af30546fd86dd083d07461a182af04961ada0bbc1d119b100a60148bd504ae0cac50286a11186122422a8cc51c163a743008177119d095e5ea8029115a095c15f88cf0c1e230c24683851c8630746f986a1118e115446587f90ab629343bc8bf50b3a3b041da88a10ada06d445b8823071a22f215fcaf708ae260c2ab8455183a33c212bc6031a22233c2468e47075a0ed457b8b7f16fa0eec3fc88c1116e14a42ab89bb0e5622a419b88c707ca034c1af87c51032130c24e81cb9d1e232a014c3bb005222a20c0c3c913ad032e73e8597161500a660d86530dea0ed445b8e9d118e034c0658029008222b445e8e0b140a0cd446189f504ae05de32984510b662de2014c177119e30a432986f5076a22dc74e88c701a605dc4fa8209075a230452b87c30f661ce43e288190e7a1ef43ea83370e1614a446785b30c2a130c358849d093e12844658029039638240c083c70792280c49b41cb84121bd43298079061e016c0c182d50376070403f82a711420a4c3178c850d02259c610418182ae1f5445b8337041209d470483c5078e0e7445e873b057e367c394402980ba1cdc0c08183006200b40148157039614143f6878682ef194c37a83b5116e3a7446380d3007e185410883ad11821bbc19b8a570f7a1f143e187d5103223a425c86b10b4a16a470782a7073e0e8c1e383c902b6056439184c30a7e05dc742893700521cda391c3eb07e20fd439144b995ce12e42e440cb81962c3a60ec48d13952ef63de87d5119128161958e468197306c32986f5076a22dc60e88a1066e3a7446380d30c2a1c2c4fa85291856233c10b835f177a1ef43e287c311862064474848d01961bcc502896f16420fc43ff88cb11c637cc157875b1d1a092c4564c2b866e034c2d9872b18560d7a60ecc1b0ca61bd474e88c7116e034c60e88cf0b6630bc3958a56985f1bd4329870b0a5230ae3e28819098a30a61f289ba984722f46428d0e983b306c32986f51d3a18544fa85bd116e0cdc46380d3042e0d7c5de87bd0f8a1f0c461881911d212343bc86f3140a14a474683f107ea25bc25f88ad0ffa1ca43ff849d055e1d6c465824b1be5306e5ea84550ab6302e2448e6f07c21a82604c041182d2ffe2d386390b8d275e1cf83a10556275a5fdc2b30ce12fd6362870a97330eec5cc88e697d700e44404be9819a13d424e86af149129f6364801914f9102636485d308122de2458c03f0daa22c2174c41505d12f9e341832f17dd2f6608b814c97af1fe450b4ae38dda1f64447839f07421c0c155815b02ae2b8a045cd0b06d10196045806497971ac42df84c0954b085c5524bbd87d60d7c4ba87c50d6220646154bbb81a6341a5dcc7c714ad27fe22687aa8b1727fc2c542fb85f60a725dbc049141a3102145c25105161e7c46e8a6a9763168462a859e81cb03944544bad9152329c6b6497d8a96236a008c011192d256e200897d12b52e7e2cb869e853f0c1414f4261986616c465789cd04c115662ac88a89733031445442dd8a82034c70242bf8b66)) (q (ReplayFast.packedGroup 6 0x177e04782ca86cb124467442cb8c0e234c03288c7116e0b2c35d836511aa00a439583ad07762304454833701a6209c1af86e10f7a23dc611436585961afc30388d304ea0d9438d848d03c21de42cf851519b629dc4bc87f9063a3a3c0db81b514ea1b8a165c8b700ca181c46982cb0dfe0d9438d86d1091a07843bc859f0ada145466d8a7716fe1a5c3fc88e10ce63a3c0db81b50756108c4608447008a177c45e8c851175177e5a0838c86cb22dc032860711a6231c3688275114215bc3af83651196127427a871b0cb2230419b882f16d2388452487bd0bbe22a4294824309b6076c2b6859a8cb313d432c8855041220743e288190ccf2f6c22e46599c8e18c432f82091bde11721b2c8b704ea15bc373836511821c6c2dbc48d1d1e0eac3fc88a90d4215041c2c6310cbe1c0c47f8c9e86cb09d42b788a10dce20bc46f888f0e36123474787f90d4218c466d87030af614a42cc42cb916e231c13a88d500522bdc32d89f50a520eb41dd8209118222a419b80d317a2209c1af87bd0f8a23dc3ea876d0e7a308c1b5827d0b1622842b780f109fe070c0e38b1f1a2e0cec70483c718a109f63648abf168103c6450856f09fe2d9a032c0f100ca180c30388cf11a610044dd827d059623544838af685971004224827511a22ce40288e370cb2336a13ec0650c06233c078860711a610044dd848708aa123462b854f15ed01960788065059609f4246848511a6115430685b7119e390463e42cb98c21524467860d058b0cb4469427d84fa22840788065116609d41658365176a390c16283851cd23b0c53b8bb10b3e22a446a88cf0a5221541eb81b50dce192438188930f8e24ac2c2c8b7184a1dba1b2c2cb04fa03c413a88d30c1a233c20089cf1c9234ac333844914ba006400580510f7601cc43842cb81e2019445982cb11a618344d788ce859722f413a8bb51c8639a47618a77119e155418e87b906ca115213ec0f100ca22cc13a81e104fa22f4165848d1cd21de439688cf176a2ec42aa84550f7201d41b2cb4917850b2e03280f111a618344678e4918c2264a13ec06503c203c45df871f16821f8c038848f176101960328c56815707cc61680aa80cb03c403288d30c1a233c2d88e491c822b3c48384ab11ad02ae055836510cd019645980f113ea0eb41da83bb118222dc03288471c22233c165824501c609f45e188bd1b8211544628b4108060692165c0f11c22233c4fa83bb00ca211c1da88b7075a2304459858511721b2436588bd15e22d041658403034a2f5470784548b0b03c44fa83bb00ca211c1da88b704120eb446088b3119e22e445e85850b6e11544628d5d14ad23164fa83bb00ca23122c2c99f0d99019637a86f70e0a1c1c66283fb0b0a121c5ac89f100ca1a82462c3b5116e0eb44fa8847118a1b1c4cfc4ab17aa115433f8e0f0f760b2a462c7c311d2233c1048b890d9a241c2d1870b0c622eba45cc395118922ce07886bf11721b746a888bd01c622cc467860d11a61ee438d88d5075a0ed446088b7190a231670c80f88f73390c24682c5070a3b0c5d8859f1152235429485490aaa06c40db86e714ee115418588550cfe192410686970e061894444889311821f543da83c50f7122ce6a88401139e39240fd8631118a34ac6308acf11662352462c4010e36235462e8b1891731aec07886030c0e233c469899f0cb6336c46a86598e363182078c0f10c21101e32c8a6081e3227c20382751a2203c445c871b130e102c58185b112fa1a644628855083e08ec36e8dd092fb261c341867f1cfa2ff42a48461092601dc490c57d0b3522e644f8d1101e2261c2058b0304ea089c6858ca7170e22e43348549099d231634c85f70be635447114669930e2c0c2d88bfd10b619fc34c86690be61fe4711841f0afe34ca45cc89f0e36101a334c6b91aa218be650862e86e716c420f88cb0be617dc6a8824506e503c644f8cdb095618c4688840701e21afc35c8d51101e22f4071866903f617444598227170e22e2459c8bd0dce22dc6428a2d11be223c3818529147d19a645e8cdb0cbe18c4373827511660dcc45b8209145a1ef446f88f7111e290443085fb0e06041c46083bf0e3614a4450866903c232842cd852107490dce45988bd1186221445084fb0072041c1d388c110c2220436087d10eda04ec1d981711151061e0f1898e81e3227c66d84ab0cbe34442d88407030e107c1b986cd0a3e146446285d7081603c438d88eb9d761a445fb859b0bea09a473e40f199b612ac38d83d3107e166c05381e103b603c2462c5d1171d0dce44f8d110b62101c13a86c506e6175c0f988c5162e342a462c4ab0476008445cc4d30e3615221b9c333113e102c5a0892706a622f445b88b11182038c1e28c8514d621041b941f785b60b5c0308ea6830f336c255865f0b621bfc13a85f30bf21a4c34881f70ba22cc43c988b916820d1c1be802107c6134c0c383bc917312ac45c41f78b6217cc34886830bf2336c25585d7081607dc5a088b883ef12ac13a826f03ee22e6366851f0a321c6c75d48b3917a32141cc88b71c56228244fc8c30c1e233a203c4070c23234c30888c2880f344446a802918ba196c13c84070cfe18b43f3488581d62d7234dc6dd137902ce09180b285fb0c7417e869b086e17da3f6c65d166a12244c387f91abe11a473843fd891a) (ReplayFast.packedGroup 6 0x261c52e80251aca002c20f811f17c5064e03280631a22184400988bd0dce02cc45b88c70dfe09d40c988a104ca22a405b871b04fa2c0c1438a5d083e359213ec1d51aa216c432e865119b60b2c46d841f0be617e434182df0d22066473b837d0a3d0996373854101a60e142d88b03130e2de40128b4108d21f8c38d81dd0915064e03280631a22184400988bd0dce02cc45b85b1118e230c28080cd1472082440e87c51032064c2a08def066613120c9c06500c634443088013117a1b9c05988b7118e230c28080cd0b6228e46df8039041220743e2876d0272064c40c8d9711be223c3e187390f7a1f540dd871b1aa222a41d588c1066e2b4420f84d7050e2534318865115460e8c38182cb0b420f1c159853d0d2224dc2fa830f1a9102ce2d883b31152099445080b306ce1b3a059c8c7118614041a38d510b622c8c68580b316f2261c2328d510b6222545f386a0816718c466d8c0d0a4612cc05988ca84cb0d1c6a885b11a9a1f8c48781dd065e0d9c68587ef022e024c3508cdb0a462a6a0cec089028d004e071836b002622dc642819d11520eac05b827d118106761b58013116e321403280e3118e018c3088d111186034c19c8d1311821ef43e287c311be0eb41d488f710321ce444788d5041229042fd871b0dce15040ce83cb12a227f4318863b0c9a232c132833f05120c2c1878699126e19fc2838454867f00e421687a3097d09962448d5f04c90a1e2d887ed16f1004e0318d110b620194463861111860ed452d83b3074e235445488c10dce150400988cb0222224c38d87030fda3752088c33d078a1b9c36a80e30fa61f743da886106f603d41d0839905020a140ad80a102ae0b6c41c811080270cf41e285410dce038c24e84f3067e1f4c3ee87b510c20a041c7828700250e3e37383a102b621ac06880bf10fa1cc46bb8a3c867f206c44984bd0e060cce1f28ec880270cf41e285410dce12fc4d38811103618c431d864d0faa2c0c4c3867101ea07ec1f2801283b7249c68583f880c7076c03188bd01c601944638333116e0cfc45483bb18fd0cfe64288bd18fe2c3c19cc8a510c10cce0ed838e859715342ae845484fb218442089e683b7018c45e80e303b616c421285bd00ca09d4345861310ba1f8420c827d0596232c65c841d15522f1c18289e51af211542578981023a2cfc67c80768597231c3db82cb0663023c45b42cb969620943e98571117a321453f8861050732f4454427d884a076c2de868b0c2621743f0841910be018c45e86d501c6019446388a1073209f446584f50506041c45b8a65076a209440f88d50e821f4c472871b06ee0dc45ed833f079a0f2c59d813684fb09d45e08d15000e235438d83fc8253123c224406383b635442d880650bbe0ce409488a70826018a094c2cb1aa22c0c4c3827d130a33343dd83b70d0e114c31484b480c70ce446985df03b60b2c6a880650b6204a43dd85f500160034202883d0bae22dc11b801900421a6c2d885d703f618c446988c71196127413a88a10ebe15bc27a871911aa2b3c283833100f22c3c18883371b32279c3a3894908be1f0c3d980628663234c13a871911aa38fc1368a6f0662066424c84488253076c2d88d510672229c31888d30bbe019446382cb1196127456d82750bde187c343807507aa0c046d688b70a3a175c0fd83b7001608dc00c802106221a6c450875f0ade04a427a839307b20ccc460835d1b321ef43e1871d1292117c12187b30a120b5c38c87470566151a34dc71d02850ede1ea807500e6001c46c83b68a3b10145a085d107f32a8400543398bbe076c1658d510b6210942de80650d16184c42f87e5067217cc6668d650d22002c67287c0867316c462f88cb0d360fe428b851d0d76196c19c46bb930e10dc2308af718ad1a6e66d84551606261c33f87bb13090fe66a885b10f26230434d80290e5a23541fc86c50e550fe646388a109ea12746a885b1084a16f413a86cd14462d0413e88b7184a003432f875f1b32082429e83f90dc51a6e6a885b10ede1b3413e865b18ad177e0ed8d510b620d4434d86bb0bbe16c462f8cdb08aa261c21b87e68edf115c62b472b8b62317c24687e708aa147c28c8eba8d770d440ed8d510b62234c35d84b30d9a115c63e46e3918e22843af8de512a51aee0ed827518fe2b3c35d8b028d370d440ed8d510b6209d42f9869b11a62af430f8b0318fa1aee1da8a5d13e91a6e2d88c5f139211542efc4b30a3e1b3422b85190673235438d8ebc859735442d8841d15523334165800b168212c460886cd0a3e18a45d9869a859716c4554841d080a22d44c385d70d223392141c33501c60e6c066810709ea2ac414187c883b7181c03288d305960ed446a83390e36241446381db091a0ed40b785df16fe23842d0465991ee36da2efc48d19b6177435d8bb08bbb15ec2cf41db891a0ed446a86e703c2074c73e81db11421fe44548e470d3e150431886510bba0c146d68703117a22241cc88f71a1e21ca19cc60711a60b2c1da88d50dce019446382750d7e1ae42ef848d067222f43718e8f0ff2391c34f86310ca2336c69885dd0af6167c2cc81e10a52146c45083a50732230438189bf1a1d0ce624683b511aa1b9c37083b3119622a432c83390ff21aec4bc8e951b091aee2468cdb0afa167a32cc1e107c2228472384f51595))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc13c883b108a11f43eb88990e2e19cc34c87050d362f5223ec3c50dde0e8404a817102ea11f42c84279878a1bbc3ea892d119221ac38b82b3055609e2015c3c50dde1ef43e287c30faa23a446483a110d62ffc155815902ae056c60785cd0c960b446c4865300561d2213cc72510d1018e014845704f2196c4c1867f00c51a6e2a7879913a11a1e19a835e8cfb085c0698989140119a60698a62809b0ed446188b7118e33cc46789f50052298c503881b0f8e034c10b804c8cbb14dc53146538e9624dc3868b068c5b03942ac84ce8c2f03941e94613842226ac5e4461184221cd22efc41509f610ca2dfc0e50ab213522c5c4fb14a915ae2948b548ad318a4343456791ee090c5d5455f895235645a6421f843e13aa2aec50100722c244fd454d808a03840a84137879604da0e6c59b1c7a073403b41d983b214242ce4547807e304a0b7c16f0acd14b60b78568877b05bc1de40f382de03ca07bc16f01ed01ae0b7806a80cf05bc033416b82de05aa0b6c16f02d906360c688a8839b073445441d983b222a228ec55d115114262a688a881c3038445440ed81da22a20c5c18b115107560ea88a881af035c45440dd81ba22a20b1c163115105960b288a88177140405d403d89ea00f2040c21101010866358821886df0dbc6fb44998d4e185a145c395051501b6375806c808f1bc402342f78da20bda0d0c2170341124635e8a50891f0dac6b74343800a0d0a174c6d705d1122e36888ba82030e5c4a140a58202029222fc6d9127511260a086f8885b13d4606400f89ea003a20ccc0519d5103e1cb8da884ff14dc13f4407976a37ca1fcc4570f090f665e3867c87771b5c48141a98352248a087c0a1021d0ede0698dec876712b45a943af8dfa23ea0c9c39b03250eae2d8883c871f16cc72043858a0221e21c0c32314950dce37a837286fb16cc20342bf86ae0afa1bdc6531c1d0de61768d4a86e7195c67d42818c0e22f446388b701a60a021aec94712b50d0e06d8bd885df0bbc446433f8a863672092c6e1024a15fc274420b819e02f44714181866e00fc0148275114215bc06281c303261ef43e287c30faa365439e873911d20a6457b88cf0c0616945868c8f0c960bcc105863111e21c2c29686e5030224da14cc529120e05fc0c1861505310cce45683e505ca0ccc003840b113e2fdc467802911aa14a42a484550cfe1a643188663041a17344258c6886670b94456802911aa249c20785b106662e1c265899b044e336c722869106e61b742bd88ea86670b94207892706d2342c2e88669066315244aa42e5891228c216fc2a506d2006c49342cb8b4a30e42e588c307ca396215ac33d078a223c3ec83b1076631a446488a90a862fea143c217145a0a1647f8c6885030cd4642820906220de213fc0c70386060a13ec48d03c215aa055c1f3096e3b3c055427b88a235ca0e7c04f17da25740e78d3e83bf242417241c798c210044dd84551ae61b1c1bf4193818a327a0c7c8b7117a305c4734115867a03d44f48e08816708342d482af068608043ad827b05ad01963fc832f0229018e3168696803f012c0ef81508027018c45081c7116e02cc4548013119e1834469860300ca231c44f81930a820e9c460801f083a1c6c721848d07621de4396859f041a19246348bb114ee224c0c781b506161dfc3da814b05ae28f405a82ab055e1e24478401f8026233c30688d300c622840e388b7074e2304301889f00ca09f445e83470fc612440ee804b065e20dc00f844284fb038c05988a900ca231c00988cf038e064c2a088b7078a0ec4106864918d2222444988f70faa1ed443080f5050a0b6a132c683060617da0e3c0b31152018c4508013119e1834469860300ca231c44f821101a6071c45e8c8501c628a419c88df1182223c132871b075a2352132c0290ef20ea446a81d78a5231a20e3c1d7119635441ab88a904ca123401487790e5a235453b81c710a9099638d8bd111aa0cdc58741d79aa2162c36589b6838f1bfc1de83cf1322046c38d8bd68167018c4508013119e18344698603113e10940ea83bb11aa02cc45e87af09ae1c6c24681d71762062c73a40b3876622dc1d588c10026233c07188b880c7018c2af8063066202ca0c9c957116d02de45483bb11a902ce46086ef00c622dc00988cf0c1a234c3018065118e227c0148df311aa232c1d983b1070222a2031c12f04ea004c467860d11a6180c03288c7113e15bc3af821100c600a46f988d51196127427a80b311822da42df86e281670ea4552845c80c709d4032812f0ebe1c6c46a80b3075e15bc1dd88a9193e1f1440c8065118e13c403140b384ea004c4678065118e04bc3af84ff042215bc01f88c10dde0cdc1ae87bd0f8a20645e58327093a018e4658065118e13fc00988cf042204bc3af82750ade00fc26b871b11aa018c1b583ad11821bbc19b835d0f7a1f143b6873d1032071c5e58327077622a429b8b670386347c09e817f163e2bd413f8b77056a3292031c2750026233c032875f0ade22f40718a290f7a23dc4308b0e804b29bc1ee84930d41004e03186111a2201940098cf311a9004e00988bd00c634442d88065118e184446182750dce02cc45b81930ade0a0405b8265004a28e2132c8a9116e1bfc318865f1bde0ef42798cb3119502de37f80b7004a1c6c13e40259606) (q (ReplayFast.packedGroup 6 0x2514005440388aa107c28b883e87ff0cac096437b8d3e0a942498052861304b413a804085fb07842cf8515036a394454342c983c200a453783d70926167c28a858912ce33d40c58a870992078453783d7079e124c664816b0b3e162473089671416278c416842104d6002a0dcc46f00522414543851b05922f5c08d81b88593078453784930b3d06e60f081b917ad08f62d88a22825b22b401488d5047a11bc29481e105920dac1ca88b7074e0ec446086ed120a06a428a8cdb150e394446788af036a227409684070f5906a61b581e108de00a417e8cdb150e03ac2cf8e5102a21a542468ce107c606a423942fd805223541d388c10dda0ec41b581e1115a18c4294827d149e1c0c44488f70b3e1a4434a849307c62f8454f81a901f601dc096830317e2094454642c983c222f41388a6f0926167c01488d504e21b9c1e783d703c214a428a866319b616244b388cf19ea22740c58c27077909c60f0802911aa14a450b8bd710aa0cbc34a811b0b3e145466d8bdf0dce233c44e88d8847b18c4014823d08a6146428b85490a12228461288ad118e0e6445e83470762053452786e113c21b342d8825d1b5a2a6413887f9060a2e7c1f1425d94de0f541ee84930d121a7a11ec46f0052115411e8a8711422414612423d8c42195430f86230ca215bc294802911aa233c45b88ad11420e6445e83a7068e2304376889d03eb35445118e010f76132465384c706d200644b4841f139107a6318814c835b232c27a88a082db1b7435f88ad074e0f8c18183db13ca06a41b480b5117a059e46188c11196228427d8bea829b235446588a10dce10b203ac69f00ea145428b814d091a165c24983e307a20c0c1ed826f036616e42748e82829b005462b40758d3e005403a826f06062414296859707c501d634f80150b720d242f98075091a107c7008101950e241203ac52d12090056026816d002a2b5c03a8bd51ac501d600a816d15ee0ed453189f5075a013422980750ff2371c34f80770202059c18485f7048a098c0a6416782ce098c2fb843b1315059e01485fd083a17dc122814c820309b43dd83d5059101d637b816d076a298c1d6802900ea06d40d681b302ce1f7c25781e90bfa046c27b407580e200540b68af7076a298c4fa83ad009a00a403a86c70d7a12ac25785f303ea0f741ef8a6f0d3e17f41a7843b12b2305c5ef88a080eb01d437b816d15ee298c4fa83ad009a2acc1bd81f50e1618c4080823d0826133c05a825d0052233c45f88c1119622b445082170ade0cdc27c8411005a0bf2184c437034909764b281a50872053a080c743020108f600a85f7048a1bdc0b68ab315ee0eb445f825d047907d600a83b514c60eb401481f503d20c221bdc58113390c262fe825d9aa217cc364838c83eb0ed403a8a63075a0134014841d03d217f46a881f51682338c27b41f580520eb41da8a63071a17f20f4c3b514c60eb402680291a521d0c288834e82cf06d42b94015809a05b433f8015090e1a440f440a788aa059c54e40158cfe05b41da8a63009a00a400a86610e0a1a4c0fa825d014d0bf60e188ab06c228943de87c3119e230446588ad00661f5412187b311d238246c780b3078e2cf2053c45516ca069425584031cca2f4c0538b730b0e2acc4ca425d83ea005434987050cc21a0c33f816d14c627d40268b1d12ca01ac22a8837095601dc55983e282030134694802908d609d40b68af714c627d401488bf0d16233c46581911142085c08041f5802a19840b68af7009a10fc014804d14c60ed4209841d118e22dc465857114fd005633f816d002a07a622a86f70e1500560268a6302da19fc1b289f303d21a841f0868300ee2fd41da83ad005229340fa825d002a111c0288c45023a03dc0a5401587fe11d400a844284bb17f45f78ccd12e6002a0fac41d0bde194a0f4c70b0d86360a0b6c70902da05be18e830882db01340b7870906ca27d41d6807702da0b0c1bd890682db0bf4014804d02de153c12e85830ac21c2453183ad001216e422a816d1c1619fc1bd81e90f7607d41ee83e10bea06e45d480fb016a22f41d688bf118222b41ca8dc885fb05bc2a7870913ea0eb402683fb0996131c33f837b13960bf471882c303ea17da0b7c04d076a298c1d680290d3638fc709816f03f6231c46088b7066e2f4473f88ca8d37298c02680290d361b7420e8a7314e205ba34dc8cb076a298c4fa83ad0052233c46388c1116e0cdc10b8bd08ca72fcc2fe44f789ee22822fec34f115a321445b45918672230221fc43f17ba111a27bcc25069d11f62dc8a92869f231c46588c1126622da11ec8cf115a230445c88bc829b233c45688c1117a22e445b404d809a22fa031c037061e1d22026c063009a053444f88ad1c16241c03181ab17aa11544f9870b08ca36e20a6c04d075a230419b86ef00c6233c4fa821714c6230c1ab84b700521a2c23e88bd032209d455b823d114213dc1af87bd0faa0534767834f0b7209ac5098c8889ef013403188cf118611f445e8a6313ea00a43458191156e228413a80b5029b13dc26b841f1aa2018c5b287230686300c0a68c870d860e0c42385fd08a913de25b88cb1876047c4e284d088fb0eb4460833713ea085c531803f005200ac1af8a6b016a02f406788ad0656382c483847d07a6232a23ec0b5078a1bbc014868b0ae2) (ReplayFast.packedGroup 6 0x336c0e385150a32146c13e88c70ebe22844808be91182232c2ee8e5d1d1e39f41e887f90d3e1b9c18085b7074a22b43648ea906a5049e01488d501be22dc09686310a52049c2a48a4f04fa1d7c480816d87522302093c8cf0052235406f88b7025a11bc31885290cc6115410b861f14da0ffc4568603080e232c09388a117d2231c2ac82850b09049e246846f08aa187c294812d0052235406f88b70cc61a7c3fc831d07fe22b43df81b7050e09c445e40df8086049c06f41678a92069c463412780da0454328846f0c6200a42468043118e1a7c18e8e7d086e2a1c28a85dd0f7e053206fc46f0052037c1d84043822a0ffc0218529005215240e388ad11aa198c373889d119d04061a38a5e8177123401481e1120a167c17e85151c9501b603680bb120a040428a8549037206a445e410180da02ec45680430a5200a408040bb876211bc014832b120a02ec54384030ca208ca05dc02908a608bc527406d80861b44096846f0c6214a401480bb118e1524080825d0dce336c45088cf1186115402086630b4a180430a88bd074e1c0c4608889111e0f1419e88f70faa21241ba886b00da171407f8c0e820323543738cdb119e230c33185a51bb102ee02186d1022a04b4318852900520144080865f024e059c46a8cdb1142230c45686e70a1200e40638221134e1c0c0a6842d0f96214c3b4879f0d62128444780bb0272157457988bd18a21b84175876a82cf0cac1188db1127a0dea093c1010ca2010c6888043022a11bc45680410481040602181011a06233a080c0510c6214a401488d5119e230c3738b2e80a332d4450404380a2010a03ac8a1115a230446180c710fd0146028811508de00a4246869f10aa037c08a8051118e11bc01486510b622aa43db845503d21422021c051022a11bc01480430d3e215403a80df949e040203ac0431abe0144237802900ea142466d4075864a2a1a021c04300a2231c23780290d2a164c2cb8493120a0ec41f18a87149e29bc28c85170b6201d42e88239044e0d8c1b3800b0d9a2b7454f86dd189101d62d88d55121e006c011815106d207a4093883e8087014408a846f00520cac1ff8905150e114c1d882290cde010c1528d5500360dea028c11500a20d2c06f807507fe106203ac27300a20d2c06f86550ca223cc1b4405180ea1afc0288bc5100e002a028c0750dba1afc0fa82730caa194408a80510bee107c2468e430d3e167c3fc8e4d036e06c431288ad117a00a446a88c1025a14a40b380e310c2233c3e5888b18d1059e19e83c5025a228446788cb0ad629ea028c1f5022a01446ff869f0b2e12340b640518be21b740fa82730ca2001c1348e7d00a21af46018cdf016a0e9c45e8167115901462a4848d16be167c028844680eb07d413986210c4619442a4811508de0b8c2fa8309091a390c1ff859f00ea2d7c003847d098e25a4028ce4d00a10c2620f84a908fa002c0778ce11a12268c03acdff00e90b8e4e4827283eb09cc3108623022a0d1c0fa427388de08ca12ec02911a908ce2a48454844323944458dca822b088445e846f0c3e11542a488c70a12146428a8029076219bc349812d0a52045445081a9045f08a40214115874e2304318802911aa1bb421680c70e06223c40a88930efe22243ea88f7067a187c33785bd04660f1443088ad13be045412283851971088601483b108de187c22a85090a92231c28b85190a2a19bc3188347047a06e4344814d04ba0c1464e4043854a2fb46928043110a2442096c221025a11bc30f822f08aa1464119c61f08aa1a4c0148229053a0c141528689178a17b42f583b10cde355458b801b001508be11086910d26187c184812d08de00a42888a1708aa14241178a6700920b8c152866f046601aa117c30703c21a4421f4221825a0ffc1178421061209cc288812d005211bc110832b0c6214a446a88bd08aa230c45b83350a92142446380d30dce2544449888f0f8e2054424835f13fa204c46588cf14e62fe40fd8c4e84e700a4237812d044208a4139831b17da0ec4337888517f23954488431b805211bc0968221045209cc1178323063619bc1508e551c3e175c442840d08aa14543df4229846219bc1144273844208bc184812d08de09061958b9f07fe0cac01483e3076219bc1188c9306f60c0c003827284430c24237802908a610ec2888905150e04b4184843b065614441ff82410766002c110837a887f167c0db8076887711bc09684530ca20ffc11786550876100e01481e1080510ee29480290873235446188cf116e31a44258da48807241454380eb14410ffe246893e85c3013c54b8a7912d10906003822f061204b4195869f1802165c5638272845f0b8432a845307fe04b4184846f005224fc34a85970926123412b83e307a208bc00584030a2209041de8eb101ae2a1403b4403920a0ecc543422f9802098c03b81b317be1444482822f150e0a940778c0519c10b8609683ff005211bc337832306120b8414e826304be0ea473e81990d3e0f6c1d88593091a06cc05685110806052c27388d51d9e230c46088cb116e233c1f584f315210ffe096846f0052197c32883ff04620cac75183e30d3e124c1e883bd086f142422a43ff88de04b432883ff053a097c13182a50b621a7c2c98597092612341f18077036606bc20185f30d7e355400d837b121e))) (q (q (ReplayFast.packedGroup 6 0xaac70483c90e75059e4678603066e1bbc2d282170f7a1f143e187d503fa2b9c39e88e909362b3458685c91706192c1f28b4109a2133405a8cfd120e1c1c14c85bb037e071436689d70dc20f1c5c888ca81fb2c44467402b916e235405c83ad11820cdc37788cf11a600542d288c7005202cc2858041078a00ac4508511018a2e640e188570f7a1f143ea8ae70e7a232407a83a10566060c0ad853902421ff2015c50b078a234c456832b116e0cdc37788cf002a169401480b3042e00fc07e88c30c0200ac34380b5019e059c32586390ce21f6442487910b92126c29241678dde233c2d280471872211442487d5074219c40ba83e908c503f6171804f0952256421184448173235445b80b311a600a400a80b9161e233c30185a501a6085c52b81e50f7a1f0c1f883f503fa2b9c29588e909421e1a05cc8cf11a600a445b80b3002a11bc461853701a6085c456850b00820cd43438bd10f7a1f1446588f70eda1cf405c88a1182e13fc6ef827f1a3e104402d84a681730cac1d6804f14a6073c4608959048a00845ab40b3816622dc05b88cf033609d446988c70e362e5c2ac8ec31186227c20188a10ade05f41b5828304f219240b38039042e184c48683ef07d21ef43e1873911d20bcc147886516662c34100830d0d6215146558c710a1a03f405c8750850719246478279866e0a0a0bec8a1007209d445b856f0c92085c01f88bd114629ac30987bd0f860fbc47b873905e621940be887a835b012c46c40b3916e02dc37388cf0c92066c13a88d304f222f438d8439016615bc22e88c1035a230c44f83eb1792211442788490f8e223c63586b70e06030406a84bb0a5e1ffc57341ad972e1de4203848d04fa062c0a5859f02361622059c71b172e1b9c467864906b61ef43e287c311be20643d988e9111e1c0c29482830486234c25b88cf007e0cdc05983f3084a1de420388a10ebe232c0d6859b12a612742b683f508d910e646988b7033602dc38d86e7119e192437f827519ee227442785290f8e0d6c2b7877908ba230c460833708710d6e6e0828284f3234c4678649072a29ac19a871b050e0fcc3de8c8f172e14a43bc84070486166c4508d8b1195066e45b88d30a16010453188d508fa2e5c0cd88c70ab23b0c461835b04f20a0a1adc5591d861444072843b09aa253c0a84279878a0cd4467821706b20a1c1ad839d18da1ef428682ab11ee1f5457f89a50f2a02840cb8772833711f45cb88d3116e298c46a86e7119e19242858335115a0cac02084870a220f8c22e83bf118212c454b88c30872066c422884f10921f543e3888f135a21ac60386b70e060acc06080d50a5e238a0cdc8cf172e2a5c46183eb0656117446083e3077e1b9c3248335042e00fc2e585a70b52131c06080d50e521dd40cd88890d6e1c0c29787fc83371f5413c83a10336143a263c21707d619246318ad30a522bf4465859b0296336427182648873233c1f588b7042e00fc2d284390c02313425d81e489632e5c28888b7016a062c0708c070ef21f143e188c3103223a46d28afd04be232c4e188db1cde1152243c8cf050e14bc29e8283119e085c19a83590f7a23dc1e289a5073a31b415980a1032e2ca223eca6318ad03b6076800a88f734b45204473842200fc1ca85fb13d6038c12486130b8e23b41f885a705710fde3f487fc87870cf41e18a2a80c322dc10b85a50a1623540208511114211d4324835b0a76070c06287c50f86237c39e881911d2223c0c184730b961c0c02e8061096e0fda23cc8b70a16230c46a80410a220d6a23ac8b70a1601042888a2c88e71d7c46384ff0a6a372a237c2170a6e19f435a846e88c7018423c846282e70b640b983a28547268415140e181c23352237c4fd16d911ae46088cb116e22f42c688c6801f232c45b88bd001e231a0e6c8ad11a622dc59688c282ef05dc0c581cc83c7078c5db446589262ec2221c25f170d0f0606385410a020fac1e04379873e0e84155837902ae2f3a1fbc6eb0dd20fda21fc48d176110f62c9869c88771554737443780720e643cf87a516aa1db40bcc1070b1613ec0bc441991a60b76108860d0c7a0b72201c559172e03942df85a10286119421e894e87e7233c461889f07d6184a1d9cb130e050dd60278b931d5d0c2624683091c8d0d8e41285cf103d0d4e10b89708697233c44f88c307d6354c2e44325860601da18dce1b079e2f5a170c2e10ef10c26096859886032f5c1de811b13210bf62468eb3025a391217cc6210c3e2aa2066c53f00c20f9c22d847b102a118a007c0cd001d0bae2a581e111b5003e0078b2085c72e0c0278958854b38b434c428581ea09fa139c6f716dd09c620f8b308123024467742418b3a04b434e422f83c2167a114c8d3119e182c461416b8a4605aa110c00717420be45fc41f589623aa400541e981f62dca0dcc14103c204b470d802517ad06c64b18bd6835304b434c41a7878a02541f989d68313285c1de83d1092606220c8c8df10922e9a0b3c21714d904b601488d502ce336c4678663025a18c4294868b01be230c03688b7042e0a1c21c8a6d0c1e06420b3c12d01be069c03688cf02ce22da0d3c0df0052235409686310a52197c66d85490a12231c0d3806d116d069e069812711be223c633412791ce327c28540df8052235409686310a52123406f88b7024e) (ReplayFast.packedGroup 6 0x7845088eaf1d020dd205bcdf508e2144405a842e816723541da88c70082142c45688d5008e000446788b7042e0cd4069835f0f7a1f0c47b88e90bfe0064059851103c2013c1d68a971d5e283446080f701f634845d040b3915a011c28584250186228405988cb016e2c3a061c1e1075a3abc43188c0816f0ce44d889a481670cd4467849d10461b6c48d8d4f09ea26342bb83cb1d7d011e0008719016d0116646813680872aa417c8abb1c7500ae02281ac80331c74000c8d301661b9c4678649000214a4381884b0055000602380b30032010c46181670002040446380c3115a227c0ba88cb030a22f409786df170e2c8c479898509a900ae4678043118600040158101118e011c06188ad01662ccc359889f161a00640b381751196061445e83471aa204bc36f8b87164623cc49a826d048a08fc00683a711821924373820d033600e43818b5511121e7c3ea828d0ce20c2c5ad4185919e1924373820d033613ec3698039073210dc083819510ca0bcc0c286b10b4e0c343d0419b8a860fa46d98702832b0e6401c8b331bb2213c3a08178830b209440f874102f20bc20bac043000200ac08088c7008e030c456889f119e0834059816711860064373864909521b740ba85290a9215542b58dd90e0628d422a87cb0b4e2224449888f0faa1ed44248a3d0b9a0f941f483ef09a22e1c1a4822b1182220c33888bd077e09ac6d641758abe302c5a640c386562f145c38c0509a2342416f40478166059c0008101118e010c461802b00321b9c46785a50da2180402388ad141e00e467b889d117a211442685290a660e9c42887f7118207f406188cb09f610542ef83bb014a19e460740c389522e3c5a681250ff20b92023c167119e02cc02188c30b4a006430080c30da2000408088c70dce192413a850b074e230419e83c5056a011c42487911872171410283e507d2112c33888cb0faa2e3c44481d68203010c461801901661b9c46786490782059a021c02b02ea231c0218e43065a0bf421d85490b1d010e059802b02ea231c0c08001008622b42468019025e1b9c46786490dfe227467b85290a66150c4228ec30b3221440e98e7d0ff204042c48a4f06621a745c38ac50ce60c1c47c8d69117904062468599084a135c2548b8f0af62fdc1fd82770c2a1a043be869d0fd6188c20b8101156a22f20c0cb970ab23b0a0bac02b091a006409780b30dce233c32486ff0002059c2a0814d0e06101c74788890da222743fc892d115a142c18483ff0ada0e9c33982351181059e4828000817704b42d040198056000445081e102ce05d446380eb1ca2054421d80bb0f5a337c36583690122006450b80550366119205dc0bb0ef105d60008167120a02cc4568013119e08341d388c10dce19242a08c69113a28d44448893111e1f543da8849147a2c342e683e507d6018446188bd0ff606520b3c001005607840ba88c701d6059c0a84175805605f44618001120a02cc0f086e7119e19241f5854118d2223c4248813178a060446584f302e90606676814b16c60464005417d8ef2037c5024175893a0eca021c02b0052000424683ff140a010c527861f1d8616641fd81d3171e162208ac3a70656123472183ff140a34a41f181150d0615942ce416781d630146ab415592d62f8207ec6ef121502ce4ab8000805700ac62b4061834e233a015c3b50003000437388cf0c9222dc059821711a600ac13a80610e3603f4450856f0b0a1ef43e188df11ee1ce43d988e9111e28f438185290a66150c19688c3113e00e41008b0d0a060a3c4328c0f0ffa0c343cb893704b606f41e6819f020605543aa40fd91a622dc059800100561c6c03086ff119e078409088bd190a0a1c294832d113e03f2090cd5106020f3c1de40fd8dce233c3248217007e0e54535861103221ef43e185290a66150c3d8889b11ee23a42cd8a3d161a15b43be882b0bf6343438b40b983c210ec13e858f05f9018613a88d30dce233c3248cf7113a05cc42785290a7623043e3819314d6228445e877903c20c6a015c8d300021b9c46786490dfe02cc45b8217115a142c02083350056231c03080b9114211d428887bd0f8a1f0c38d828704861db43d988e90a5214cc2a1832d1186048435880fd0b8d0486196803f1c8a04842448e7d04c605bc4e1866e82430cb421d859b0ada2d34465810709b903f60628335042e00fc19385cb085610a46ef8a25027207040bd81210e760b6415687fc817302cc00088d3017222b2030c8cf116e02cc00086e70a160cd401588c7008222b446986490dfe085c01f85a501720184450847508f2144406287bd0f8a1f0c1ff8a0510a224b4193876d11d219cc30f812d149e126c16583fb1d8628fc209842312d206ec2f4836f1bf102e619586ff0e360622015c64901a6254447f8c06800302e446a88b70166233c10b803f11a6231c0148015075a169446086ef066e00ac301818101fa22f40b388c308422d0c61b88cb0ae210540c28675094605cc31c817500020abc1258757093105d6105854682e7233c10b8ad502e62ee44274167919e180c37785a5118e085c01f816714ae02d406780bd02e6192c31c81750b9221140fe8ae709362d145c188cb168233d20bac42507ca1c84268849b03a105ce05e80cf066e1bbc467821715aa211442787d503fa1ed40b98729147a)) (q (ReplayFast.packedGroup 6 0x41d888b70a1627d446a80ad00c3233c0698d130a821ef448087d50c6e191c0304081800202b400083a9119e230405981370a82020445b80d305ba2e5448088a10f7a1f143e186310c6e191c3a6881911d22f6c46188cf0422000446988cb10aa101c24685a50c061a741098ae70ce6127c1fb40b3919e04dc2a08081116e034c47e89010f7a18dc32387d500c2142a040c001076101f6467863f0c66018619b86ef00020f1419c88c905da059a008c06f00fa078400080dd0e32234c42a843b016601f4030800101ba1c6446983b1135222dc09788cf117a03e43de87c311ee1ce44748101084a02e42d2860304a2020400885c88203233c030800100fa03741d888b703c222f407c87bd0faa23dc19a8c850dce00fc4d4889f118604040a2852914da18dc1d488c1078a0e7443089eb02cf07ac15c4145919e03e43de892d0faa23dc19a86e7007e00042cd856d075223041e2839d10c227ac38b81eb0c360ae2080c647033501f600080ad0202234c000807d076222dc03088a10736233c10880c506c21f0c47487bd10a2215424681450a9229da0a2c48d042200fc13a832d1d8616943018ad50b9218c41f2869d09aa19cc0a284410bc101f6000807d076222da09dc3c5067a0e6401c84fb020e22044fc87cb0fa21f5c3b683a102e204ea03ec07d00dd057624b85a080fb233c0308211113e04dc373800102022284461839b018a00e41b087bd0f8a1f0c3ea873d0e7223a454a828f05ce01f41b583a9118205742a1853302ce169461c824b187e18dc742844d110e378a0b3c5330a86233c10887010b8e08042d3879b04b5057658f8315038235fa03ec061119e227c09b81011142230c01c839b018a08441b087c30e722a5414782e711be223c47487c50e7a1ef43ea88f7007e1b9c00088bd066a092408e88c1078a2be418a81c100fa0cfc0c182b90e022b8209bc00101b9047600083a8822f0ddc1b8834110d9042606d81171c9d040600080ed93ea31f2030c00100c203764fa88d480c31c6403040c381ba03b2030c061115902ce50b8a6f059225aa037c0010159018600088d3064601bc05981e107c610ec061850b1186040403080b704660472080c8cf000202b41d883a911820cf406188b7064607841f183bf028222c421d86e70b4a18042108101119610540848845111230fc08e85290e0618dc32381371122200442980fb0f1e052c22581e719f904de19e825504a60ae45a28c78823b166c0db8b4f0b11042620a88cf0c02169419e86e700021f544288327135a22442f084a50946186c12a825305de068460780cf12e9040606181e10876000419183e3075205042548b150cc611540808109123a20fc62d811d07b5042600081b70b260f6c1838316820310ec5a640c383c20b8205bc655018502ce4698001064601bc285804111420ec445b8c17066a02cc2468181140a0c24062812d0cc60cb4761857b0376232c2118107088e009c52340b3916e228460b88c3016e02ca030c00100c22c543318455018719fc52c40b380020ea401d80b311821ef446583c511ee17ec0308245162a270c22a40b7916e228460b84b70166233c30085a5066a1b9c00080ad075200ec06288c10f7a1f0c5b483c511ee1f544748a1f0bf60e8461f80ff04a6056c69140b3800202b41d48aef091d01be12e88d280c315542448e44807736a4056401f94e6087c2724019855a0ac4477400180021c6446a83b50076235400c8a630aae018413a801f119e0004320868b116e073445081e11226166c0d583ad0ada23040b9806f117a386c38f85891682002c13589e280df233c10680010c82011c07c40618076235400f88c300021a2c11488cf0c82142c02086d5076a22dc00c8217066a155c531806111421444062835906c61f143e1876d11d217342e383e50d622e3c46584fb020e162c21384de80c3155c19a868b03c20eb42d0859b118215b4023835f016a3b2a023c3c50dde1b543de87c30faa24b43d980f50e2e1a3416d403b80021c6446a88bf003e230c00088cf118e00ec4d9884f0f8e083446a874d1142298c0698bbb06a6295c64288cb1966230201dc8d5076a142c463801f1186000446788b7042e282419a884f0f8e19a41af401f80021c6446a83b5016623540238425119e000432088b700c212dc01d88bd00320eb42ab88c102e601bc05a80c505362284003801f11b101be19b88cf00021834188820d0c8202dc52b89490fb221bc3e1805d00b638244748bc90e221204347403b919e00043068311041a19041ca8a6b066a00ec0c886130f86033c05e87b10e721a9457d872080c3011c45b80b311aa231c00c80c3161e109402380d30076233c0008641041a0c4405b87b105b6017416b8a3d0d4a1f64377833714ae0aac15982af1c121ef43e287c30f8e3a141e488190e7232ac49b8733174a127c29886f30f0620a41cd85750a0900ee46780010c82083418880b70f620b6c02e82d7147a1a943ec860d072a29ac19a8a8311da184c3de87c3049a092447b873911d2245c586806105761ea43d587a70e8a1ca4037844d105600ec084815d037a067c0d140c38002233c32088b702e62c3a05bc8df155d02ce46a83b50166010428588ad11aa011c00088cf116e0cd400c83ad0aae23041e280b7018603141cb848f10ae07a446540c39142) (ReplayFast.packedGroup 6 0x236a05cc32b0592285c06d8eb70779026e12d80b90c5a156430b86bd04e102360e3825b04560a54096820d0b42166c46d84930d2215f420f807704d217da00cc01911a901fe1048b70808b39142cd84930a4d006611080550ac60d5c373808d03f622f44508a2d0f8a1f0c46f876d0f66223c38c88d303b20114461871b018618c40b98229025a1c0c5c785070956150c46584d3091e13ec0bc8a8b004239941e583cd00fe00bc0bd809b126e006416c40c3918607ec51687c30e7208e40b78e7d04b605ac4a089f30cfe124c0f280770a922482022c1fb117a28b43e187390f8a1db43de88f7066a0764461871b0ab2030c0b98229171e12ac46584d3020e13ec4fc80b50089030e46181fb018608e64568319002600e442c86988187096c0b58171172e156413d8239128227cc16480c30cfe124c0f2806902ca06320ecc71b038d023611080550dce158c45e88a1011a1c6c640840f11be223c3e187390f8a1db43de88f7018a08d4461825b045604b4318870303b222b4009820900720a3c2c58245101e095e32785f483b308ac096825b052a08d4461832b0562076446d88ca83b3041c23d8178811b01541108c810ac622f419a82351186228401f825b032a0f9404688ad002629ac10480390f7a1f143e188f70e720bcc149830b0e362e5c1f1845d077e230443d839d01920b3c397408d84b60a542a8822b114208d4195808d04ae1a4438d8e44811b096c0ca8171052a154413d83350dce00fc00580c302ca117446083c50e362e5c1e9818d119601a404689f903b21a7c3e6856d0ce627ba110c8d51902235438d80b680ab015446a40919aa2096c50a8e0680ab015445b80911901000611080008693387c00041f583ea000211ec23d00010d0e57b800086832214000427b84f60002199c37f00010cb61fc800086470df400041c7838e000218fca7d00010c664be8000862f0ff4000431588120002184c37300010c06637800083b7076c00042fd87b2000217cc7b700010bc663280008117022c000426184c20002173c92900010046008884285cb2cd400042e3970a000211bc23700010b862e08000845b08b400042df928e000216eca2700010896112800085a7216c00042cb87560002164c96d00010ade15b8000858f0c6400042bd9c92000215dc62700010ad622b800085430a8400042b19d460002156cc6100010a6e729800085333ab400042979d6a000214acc5300010a1e3f3800085073954000427f93ee000213cc38f000109de754800084df2fe4000426b99fe0002131cd4d0001097671f800084b716c4000423f930e000211cc9c1000108d64e7800084672f0400042319aaa0002115cb03000108a666d8000844f359400042239b62000210fc3810001087666580008437290c00042179aea0002109cb79000108466c28000841b35ac000420b9ace0002103cd610001081668580008403266c00041eb921e00020f4ccc70001079e1c8800083cb2ff400041d7802232e20eac2bd000107466498000839f175400041c598b200020dfca19000106b65678000835728e400041a798be00020d1c01115d10686008878a833f00442d7419b8cae00020cac5d7000106461118000830b08e40004183844e00020c0c405000105d6332800082e717440004171881600020b5c5d30001059e2ec8000828b176c00041378b6a000208ec5b3000104664bb80008203197c00040f98cb6000206ec231000102ce2008000812300042d8827b0d160d1c72b8d510122135c38d8d2b01ba107c59189c90be6342c22a86830a92147c5f784931d7502460008347076235442d884b71876232c048822704d61eec0fc8295074e1a0c1634091800224141a38b8716460e9c11c8d0b10ea048c4a583d702d5015646a8001116e02cc450897b01d603e438d888503c2050c11c805501220e9c039807113b903e600080eb0b62273472a8809001502e6000835d0b62273431680b90d7a329c20f825f16c102e600080e503aa286c0a58cd912ba046413182bc8167235405988b704ea1c6c07c83310e3200042d888d30172089c62940f98e3203760008b87044e34ac2d888d318a62c0c2eb854909560ccc34a8e448173234c000885b19b605bc13740b78002197c42a897d0d3102ce000812f0b6222dc45689cd0462249c4e783690886307a008c5bd000300044fa8010810305045df811f06862f8c4dc407d806210ca008c8d50e360042037c6e1068e29bc61082671b59018614b86de8023018400888c680c301bc030800100fa01041d8851080fb01bc4508061000209d41d88c2480df000406e8001076222dc46786e700fa142c4568041066a01bc0698541023a230438c88d302fa230c1f58a9109e6232c04085a50c02170c4ba849f0942081c10d80b30c6e0872059cd3d12a1020600081e101660c7c1f180b7010102ce09688db0cc5020636e89f302de12241ed81b3036e225a03ec001076222dc0f08061119e26a464283a9118202b406984190a82295c42a8a170f8a1f0c53783d7103223a4249834b1cc22ec2030c00107520004056800101020ec446080b3135222dc0f088cf01a62e543de87c50f8623dc3ea881911d2018445e89f511aa10642a08855142e0d2c1ea83d705a610fa030c0b300020ec445b8337119e0f14030847311aa01f401488d28167)))) (q (q (q (ReplayFast.packedGroup 6 0x96c46982130c6204b438188db1112223c46587d5102a1274279886b119225bc4fe8dcd056603440084085800e2354058807585f23202003c8d5000e025463e844f0032231c45080071186140404288c100be22b445e83990006235437380b104b6234c08c82130c6202242a080c7029a04ec71280750e061b742bd84af0f961da43f980fb112613bc4fd8111082602e2044c9050005001e04488bd010a23041e2833d00be22b4450839911aa006446380b118fa234c003848d11962c9c4fc856d0f963aec4728bdb0a11025638c80b10032096c4698229042605ac0b7848908d21362044c8d50e3202c412d809511a502161d3800280bf000c46a80b1022a3202001c8d5116e022404280a711821c6445680d7117a0f141ca83350dce006446380b111a603a42a080d31a260ce448087bd0f86237c126824901c61f5439c88c9074218640ac815b0206030c15c800311860f9c02f8031041e1cda081c20915c619341688e9b027d03a646982290162006412d80e90206147410941038162234c114816f115a1b9c45e86d5008a107c14b86730cfe115424482e51d7621542b6816914d503a605888d3091a1de4143851d08a9035e45e83c5072a0cd437386d50032231c450875f105e2aac36d87bd0f8a040c07f88f70faa1db43fb881913d621841d0824501c6075c28089fb1b2e02e420d87530fd62bcc3b940b98a0201f447a8882814f1c6404288ad116e006446388bd0162234c11480a711860ea453587c5103202e422a848905ca1fe422e854101a627f40e540b984b619fc4e186fb0c5d011673e8044814f02c412d8095891a0a1c0d38454810b22dc04a8719117a230422788ad072a006446380b104b6234c042872d0172150406980a7120102e6058872d03c222f446083c50a0e0e5400c88c70daa142446d88cb093a03a453582090f7a0e7455188f71b9a0abc15989a5034204340858776810b22f41e288ad072a006446380b111421d7c41786db15561ef43e288cb01f6040c07f88f70eda1fdc36e80070af612bc2778861118601442098d2701c627ec03e8435010a220a04ac7190a0e113c45b88bd115a0e543738019118e02c412d88d3012a1cb422e8d1311be223c4a880a78c62084a04ac8d3116e02c445e88ad072a0cd43738019118e22843af88cd075211743de87c511be150447b876d1032223c0078951000e18ec32688c300a21df41c28e2115e620ac5bd408991aa1c6445b80b111a60cac158817701d202540bc80890a220f8c06d80b90a12107c132892107b5025605888d306560b9422a8229168d022645b80b111a605dc19582e50032096c044812d0425022645e817911820f1445b80b111a605dc1958019118e022435e86b90dba232c20f86db1142285c13284b907b502260bc88c108a622dc05888d302ee03a419582e5056209d4173817b01b6285c137809507b6035c04480a682f722f41e288c30032231c05888a100a2168446686db155611dc3de87c5119603ec47b87d50fee15ec25784ef119221ac20982ab04b20fb4017843082f322dc46a80b111a605dc07488bd0032231c0bd88a1119a1f1440c81790dba199c465417991aa05e445b417b81b611720bcc17711a622f400c88c704b60ebc1648095032a228402883e5122a11720bbc8d3065602c445e8019118e1234723817d025a08a44508ebb1cf215b441188ca82eb0ad40ba8e8a82e7006412d8277009e2a5c0a3ca0d01ed045606e825b032a006408a832b03d6006c11140e98032096c0d540db8656062203ec3ed00f9001e1198007062d030e246885502021a8205cc6dd05ce0f6c0db8176816302e462b40ab919221ac15980aa815f103411d81e8809b020402640ab833e1ff204ac32b04de3aac0ea408184b6010a02ac4eb015e2662026c6dd04b61074598822a803300640268d51012a020405580c3056a03a420f80b1035a0232026c055003205e40a385570416036c45b804d11a6244c06188bd056a3a740f08a63065a0bac1d686310b360cc420f88c10ada02d40b988ad04120e540238c9e82f30ed400c414781b600640268b188157006405881ad015503a602a825b095238040f38b408163354415a80550956153c57882c706a203a40054089816202bc0c68147011201a2074c0e9060105ce229800b0532097c0c882fa81b70064059825d04f2069422a40c393ea006205bcb411ccd02060a080548033006402a808111aa1c6c0f0871f11b23204038c07108c902361158a5d044d01560468d5106d6015415a88a104c2142c04a83b5002a230c45b8c2511a627d44b08b6a81570ad415d823c80ab02346a8836b00aa235428588a104421c6c05587190412004c1cd825b11a604b40e38229118612ac01c8e3506b21f0c39c828f048a095a055c36b0a1609d41ab8c8104b60c64115816b0f7629744c2409581660af411a81ad0956274405582c6811b006415a89f5117a22840618557016e3a7453183b5118606b41d68511116e258404688c111960f1408384fb18f624e443b87cb038200bc3eb80948187006405cc015163102de15e82ad04ba026e0cd8454811b12ac190401991aa320400c805506ae1c6c12d81e1038e023405b809b0172030c20f8b310d7a079c11d81ef05a617dc2a483190d221682061c08d04b612a40f3823b03e607bc70082d30a32) (ReplayFast.packedGroup 6 0x10e531801480671444012801513ea0eb453188a1116e22f446388c117320f143de87c50faa1cf41424025963200860598015056a03e4423816b04e6001a00ac8d518ae009401087190006315c46980150066108a000c04f152e00040a3401598ae00543bc848d14e208bc28a8a86804b1c640018025118e315c00a88d3091a00cc0a686311c8e1a5c18e8e7d0d1211442298a871d8500ce2468e8f0ff21a8406f8e79045100ae1828688804b315c010c1c7190100664508041031d005662b801511aa2e5c38c88d30ef209f4246822f14ee1fe40da818b029500564828c5711aa320402a88b711420054104839b172e071c24688c70ebe20743e288190b4214a40968b211c8e232c74787f8802b320402088ad172e071c2468a0501be08a42ce857b08ba11aa008c6e1023e29a402589671cd5001e08e84548007001c1da88d518ae004464080031aa2001c13180b7068e236412d8493004a04b403f822880232354640800700060ec4482801118ae010413a8d51002a06141028057012209b473e8bef09260cbc04c82e500d5005600380030032096c59181eb00460652008cc5711aa01d446a86e7000e000c1d889050032231c45080110d16190c21688cb01022c941084011800e0b2c001890518ae010413a8019118e354412d88d3091a069c143831700c211540a6800b162e14643188460800f004400380150052000c020801911a6298c46388b701a60c4410482b5075a230419b8a570f7a1f0c3ea87b300421c2c31881ad129228f4283805d1c120f240fb4021916e000c0208011041200640038015005200844618a63118e034c13a81cd11420eb44608a570f8a20640ba81e10a52154c4fe80471195008601580110006010400380150052234c18888b70032231c1d688c1006618c40d685070e8e008445040338006010413a8011000e010c00a82b51aa2006412d822b0e1605ac2a58181130a2d0425a8ccc802b22dc0018041002208240038019118e0054469831100660eb446083370056034c29b8bd114ae01143de87c50f8613f43ea88190f661bcc517896f097e131435286b107da04fc16b82d5074618d402d81571d0a2b7c1238758806700440018041000e00544698311116e082400c8275118e0dac12d88a10ebe15bc27f802b032614dc0e184110f8a1f0c13f8033005a1db439e88190f6618c40788d93158213c416b819715da0aa45bb402b94c6001a008c9f5000f315c46a88b7009a000c015807b000e04846404007916e2354015804d18ae01ec0088c81000629bc0f08d5104b60cbc24986a1025a08a40038ebb083e148466685f901c20e0c0ce818c8023315c45b88d50056013403d81e10006354405b8dfd083e32040088a1680f7000c0208209118609d400c88c706d622843af856f0a0200e4561881d0f7a1f143e187d50eda206439c87b30aba04e46cb80fb0dce0224042808705120efc1e7807b1182193419b8b04811320743e288190a8237bc5ed833b1aee1d9408940878006010400c8085051209141c9807b168218c418a407b85ae0b6c176807b151d02161868eb880bf1dc40e4404d8056006446a825b0e3206ac469402b809a235438d8021800600ac0f0814f0236283414d80210d8a1f8c039805f0302002c3dd80710ad10086001802b03c228340a1801904b6021407b818100420652042c0030056050c0f0829b1aa200642a680e1168223643dd8ccd096a01cc0388b1a808b000c46580450f5d017e59f812900ed013646a88b70006010413a8019118e22842b7804d0dca017c104881d0f8a237c40c888f010a2f6c4a888cb0c62107404640858d8a0212026c8d50e3622dc001804104ea15bc00c875f04b6021c02685290e320b12043c8d5116e017c4508019118e000c02082750ade082440e87c510321c6c3af8d5104b61b3424d80850a822f6c26188cb07ca1e340b582fd1cb6121433640858e361c640018d5104b6234c24681a7050e1154284807f8a3e3aea02fc71b00ab030c640404d96820d340c088c102d618c448040478282006408f8be317be02ba022c11f0d51010e6a8835114ba0b1c11584b3035900466a8825b0bf217cc182832f0d262fbc11340078282047c022807317c1000e058801904b6000c0ba8011000e06b410940078022230c058800313ea298c1da88b70032231c06988bd066a001c01488d3056a141c2a582eb075a1c2c46588c10c62127427980cd00861ef4408835f098207ec1f2823080870f1436a87d5015603f2008c0b100060ed400381e113ea298c45b8019118e034c45e83350052234c00888ad072a08244868043009a1f14294854b119620640d6849d1a8e08fa021ca6313ea0ad41d6870b0b362304318856d008d00460f08172800f228405880030052234c53189f5117a006446388b70a220cd446687bd0f861f5439c8007118601fc1d688c1078a1bbc19c80f506f2070401a847f0626021a003c8b7114202c40018029056a006412d80070a52003c36e804d1d8a10740fa80550d99001e058800300520ad445e8019118e096c1d6870b1182010c1e286db1195000e46a800300be001c04280110e3202c40f0801904b6234c114822b042608040c2820505ca33b4032401191aa1c642278019118e23540018007120a150404288c3117a0e9c46083c5076202c40f086e70daa)) (q (ReplayFast.packedGroup 6 0x10f2009c003114200044618041007222dc1cd8d11001e004c463875f00a202b41048a25103a1f143e1876d0e72157404282928027000c00088c3008200e41cd8d110026232c20a84fb015a082400a8a2506c21f143e1876d0fee1ce409c88f5051e041456c40158006082427d841500720e6c22e88c113ce1ef43e287c303fa1fdc39c8cb10bbe10d4179880b08b2120a009c0030ab22e5c4698001084212a464a85a1087604942bd849300ee1fe422a82290d021a62008c003114222dc000800f084222f4288801111aa00a44fa8a6312c2234c1d688c100060f143778677007e049c24788570f7a232c07d892d0e2e15b427340118006228400088c3002222b401c8511117a22dc59b83a90076230432c87bc8023000c45b88bd066a1444450803f0002230c0078421002606ec5cb840f018a1c643de87c50022234c47b88510eda232c00a802f006e231c02889151c4204f45f28c83004a1ac4215842714560db42f240378256139a017c57b0b2a08a44f94015825a165c4f940138e32000c37386ff116e22f419a85111142000446188d30026103c06287bd0f8a237c47b876d1032223c01788cb002a231c028891512a2365c6ef802507ca0fb41f3821b145618ec1e58936802b234c0078015006e0ef2017c0030486031401f8415020e13ec247858b0ace137c6ef8025079600bc12984a511dd00de007803707a2124c05d89f2806f000c007832b05ca00042108037025a15240d489f308aa164c37d862b1832139c49283a4806f12a41e985a1040e166c48c8e6509260c842bf80a90582115200ac8d30656000411681010436087c4a08493006d004e13a86e7116e22f419a8511114200fc00088c3001e02b400a88c70ebe014446687bd0f8a1f0c47b87d510321ecc6cb845d11820f144d2801315f20e8443580ff02c2017c393877b00b2020c10a8d7705b5005600188d3015a00fc00088c3002a232c20a810709f6117446083c50d82269442b809f0f961f4406487d7101a21ac26f84e1094615dc393404383c2000408f81b902a900f600188550202087c0568141045a1e041728493053a019c0ef4037800605c41788053053e1a2201ac2eb065900960e08b00803f00a406d40198ab2185a00ac4a90ab224642cd8bad0af604dc0c882948027000c45b850b066a010428888a10032320c52287bd01fe00d401788f7078628ac394836d04062ab2008c33506a9003e38e8003001e000446184fd116e315c36888d3068627d4531865d075a034c46083370dde00540088141008234e41048a570f7a1f143ea88510a5607f440c896f098a12fc1f383ed0d6204fc3948de300c60e7c0ab82f50e75004600183ad1182298c45e8011115a32140094015800622dc460833701a6234c46184fd096e108445082bf143a0d3c6cc87c5093620640e2801e801f231c0018c57002a0dac0008421001e05045a188b71186142c4658c371a721c7420a857111a60d0c53183ad13ea241c4608209066e20840128673171a1f1c3ee80330fe228ec01b8a57066e033c05e8e090e4a0f243a540378006092c2d681ec8067000c1218851195a1ac41dd402580060ad4423834301f2050400083090ec6258c3fc869d092a024c03981dd1bd20b0c0f881e8801f315c00a836b0002228445b88c3001e142a010c34d042d00560018c57116e005400088c3117a22b419a8c8514c60eb44fa88c104120f1468787cb0f9e23743eb8739193e276406780371c11005638e80118006000446980f906860cac35084670d45003e5318ab713e9000600a83b5001e0044012801514c627d445b88c7075a034c46080011cc201044658209093a295c3de87c515ce20642d180210a521c2426183e502d5008600188b7002a00445318025118e034c1d688c113ea0004020820914ae1f0c402802911a619dc3038311001e0ad46e1891f0e1500060018015002200a4469802514c627d4000828111590006001800f0022078401280150002298a009c2510671004600a83b51632004c02088b7001e00540108a63002227d41d688c711960824460833717a1004e45b871d000622f400988c7001e005401988ad14c60eb41288c850b21004e001800f002a02cc13582df004222b40d288d3002606b40b3828b046e08944bf4011802a03e41b28a6f0022047c4b283e107120c1434c403391a6000c00a80f9009e0cac1528a52801f00541da8003001e009400a8a6313ea228401482b5084a156c45b88d3118e0eb44608337006601041cd82090c0e0c4464f83b90f7a1f143e188df049e092c428873d10321ce43d9861d13da0bcc14986a504323a1401e8b1f0a5214c438586310e8d00f60d1874b02621d443924033800622dc00a800f075a230419b8a6313ea00fc01288c70052234c450855b084a144445e8281031e00f43de87c311be23dc3ea892d12621ecc30e886115f219dc37783c504aa094c38b80f50742056c2bc8833106220d4394877d0e9e08543228996804b00540ba82b5055a026c74e400f804a003a016c0031c4e21d2012c3b50029003e00a8025005a010c46588a1116e231c29b84f1001e206c02087c7032627d2016c02509ae00cc1b588a1116e0104463875f0086000c29b81c309fe0e6c13a801513ea0eb464f82091182257c19d8a250f7a1f143b4802d03fa1cf40788b1f15d5) (ReplayFast.packedGroup 6 0x99c5918e7d001a01b42658166801b00642cd40098006001c00283a71182006c1b5850b114200e43048011068e0ec43708015164602d400f88c70012003400b801d0046009454c838b071a1fe412280fb07c606ec09a876703fa0082012c019000a29bc1ee83df131d008600188510faa15040028007164602d41d886e70da200843578703134e223c35888150bc6131433c871107ce19c2010c00310a21f5437386d1000e0ec4318864d0c76059c74285a30bc61c4438786710d6a0d1428988e280130014003801516460dac285827501e60024016401f800a001c00a8b2306d6142c13a8019076200042548b8701de0494199806f00ae1fe40358186803700044614019811e001a00ac00506d6142c13a8007030606140168204802706fc0354005800a003e4ab8006800b1c6400282750e36001c000800f03c20e9c4698013030a0d9c1028065142e13b454f40138006001c007871b068200040028d110022230c45e88d304a2231c00980e71a4a0d240f54013800e0e9c46083690d92249c00988cb09e6000c24e800d0a821b9c368801507ca0f9c0b3863104521c0c4d38507111202fc51980fc802b000c24e84bd05ee2042009c003000e0da449386c903c200042108c1902a215ec00d822902cd00464828006801f00140038001118622f4450800f074e0042007c3b1000d00160028719001d001638c871b000e000446988ad01ba0bc40e8832b0446004c1bd8005002e0c7c04540138056000a008c003073209444608db7078a1f2c3e7845f0fae1ce446482cd0521003e0018007115a0a0c06e800111a60a841a481eb01d60b82003c0030002230c45b800f000e004c0208d1100221a2c33b80ed041231f453183ad11820cdc00c88c7002a034c52b88cb0f7a1f1446f8415093a13cc3ea87f710321874019807d08b61c4a00cc175056a07840008557065a08342d084ab056e125c0498073012e053c1c38198802b000c0f0800108421b8408f89671bfa2e6c22481ea8023001c0098141001e078445b800111a600a4008801506360ef200ac1410086078442a8a1700e229ba008c0030002230c0a088d30086232c20a802911aa1b9c0208d1106d604bc01f8011015a11744638209118213cc19b801514ae1ef43e287d5048621440fe87f71a6e299403e810f07420efc38a8b9d03610056001833709e612740568209082a1b9c1b581e1025e00fc05a80d5018200543ce8811111200641df83d514de0f7403c8493003e32b44108675104a207c2d687dd0e4a1cc41d0874b02be28cc6bb853d07ce1ab200fc00309e61274373856d0aee15d4387859d048214a434484bd0e0618541f38b2b126e04fc3ed830d049e1d7200cc1e1142e06c45eb830b048a046c572828c802b000c2798415007e090c0fe8d3714ca15dc04e40138006000446188b7117a005430280ed0516000c00780011186001c0f088bd116e004c00a871911aa05d433b868b007e22b41d688c10dde0f1400c88c701a6007c24b86850ada1c5c44c80210b422394465852913f900861d6817503c20bac22a8e8f1d120f6c18382ff0611007e19484ed0cd500660ba81e1000200d42ab81e302b90056001800f116e001c00988bd066a0784097803f0002230c469802911aa1b9c00a801f115a34e46428251150229ac1048b37061e0c343de87c511be310c013803111ee1cf44478117151203ec1e681490e761e2439980b50ec20cfc6e980a1014605fc19385330b56200a00ac0030026234c01488d5117a0004461803d115a34e4642816d00061b9c19a8d0f078a1f2c46e87d711ce2f344da88c90742033c05e883303fe0bbc0ab815b09162d4420a85788027298c46a8719000600440f0800111a602b400988ad0656285c13782e5054610340248069002a03840c581910b360a740db8324802b000c1958a1705460124172845d03c200541648019031a14240d484550d020f6c0d9814a803306bc0b2807704520c1c4a04015828a0a740968229060606340b183da8027000c45e8a6b0f7a23dc22e8c851a1e2302008ca6311aa006407285590662082c38c81e10002234c2cd85a10b12124c0db81b50e8631da003c001118622dc00788a10022010400388d5005227d45318b2d11a5001e38c8003114200044618011008200e445b839b1a220dac00788d30026031400388c700a20edc3b4855d02720054104812701121f1440c8d96802b000c01c839b018a0edc3b4802502721574429854106760dac01f83a9005e23046288d990cf6093c6a24007800622dc00988a1018a234c00088c3008200e41cd8421004206ec0038209024e28943e284fb0eda232c09986e1138d001e001800f03a61fe40dd88b71142031400088c3008200e41cd8421000e232c27d8a45066e05b2003c6e10952325449783330af6048c22a80070029008600188b70026228406288d3001e1bfc00088c3008200e41cd8d110042232c20a84fb005e08240938a250f8a1f0c0de81c10fee1ce42ef8435051e1164127873e805f000c27d8415018a00e41cd803f020221541d488c1066e23f452287bd0f8a06f40e088510fee177c21a847708b21a7439f86731b9d0086001800f0002108437084a9192a24bc21d81250af6048c3fc8455000e005401083bc802b15ec11484a90dc20c8c16e8b411cca059c10e83d30c52))) (q (q (ReplayFast.packedGroup 3 0x142c45080390c1209d400080570016091400987f10bbe0f9400a8005000e2c8c00684ad0409004e0018007000a0e9c46086d1068e1f541218491001a0d9c5c3813703f20a9c0098025071203ec5c584e109be1c5435a89ac8027001c00983b0801b006400380050762000459182051d261fe4267806d0aaa15240358455004a032c1f1400b800600141b5850b1196001c45080390c12002c3f885df07ca003400ac367170e04dc0ca400d800e0b8c002400b800610540038019000a0e9c460836b0a16182436880010faa090c42882e90bca179c07d85a30d661ac426d856d0e2a1aac4d68153054e252c0ed82050016) (ReplayFast.packedGroup 2 0xb8c0c189848007006c00888a11902000c28084fb118e007c46540038006006c002836b0a16182445080070762004436886ff074e230400488cb082a029400588c7029a031c2a08bdb16ea193431d8811102e15d43fe81fd0fea01f4394400b800a001c005818501de2c8a005c00311961054003800506d6)) (q (ReplayFast.packedGroup 1 0x98c02188c70a82230c465849d09e6002c05a80d906ce269c1a48631039d002e00380050282098c0008b2317b20812004c019000e001407583410212) (ReplayFast.packedGroup 0 0x78c810dce000c0048005000e006400081410022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446505 : (runProg 6 (evenMask 217) (s2446505,get4 s2446505 0) p2446505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h60 h63 h64 h92 h94 h96 h108 h116 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u124 := (R (R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122) u128 128)
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2446505 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R u1 Z6 1),(R u1 Z6 1)⟩,Z868,Z1752,Z2650⟩,⟨⟨(R u7 Z340 7),Z3854,(R u7 Z340 7),(R u7 Z340 7)⟩,Z985,(R Z2033 u39 39),Z2836⟩,⟨Z497,(R u71 Z1171 71),Z2238,(R u64 Z3172 64)⟩,⟨(R Z677 u30 30),Z1381,Z2421,Z3460⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,Z892,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z398 1),(R (R Z3957 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1020 u92 92) u116 116),(R u57 Z2074 57),(R (R Z2911 u116 116) u128 128)⟩,⟨Z531,Z1220,(R u101 Z2317 101),Z3317⟩,⟨(R u7 Z725 7),(R Z1470 u30 30),(R (R Z2487 u108 108) u128 128),Z3510⟩⟩,⟨⟨⟨Z179,Z3771,Z179,Z179⟩,Z915,(R Z1866 u108 108),Z2766⟩,⟨⟨Z450,(R (R Z4062 u60 60) u124 124),Z450,Z450⟩,Z1064,(R Z2141 u58 58),(R u121 Z2939 121)⟩,⟨Z574,(R u57 Z1251 57),Z2348,Z3339⟩,⟨Z769,Z1564,Z2548,Z3566⟩⟩,⟨⟨⟨Z267,Z3795,Z267,Z267⟩,Z948,(R u37 Z1915 37),Z2793⟩,⟨Z477,(R u94 Z1120 94),Z2195,(R u121 Z3041 121)⟩,⟨(R Z621 u5 5),(R (R Z1314 u30 30) u58 58),Z2372,Z3425⟩,⟨(R u96 Z803 96),(R u96 (R u94 Z1646 94) 96),Z2615,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,Z1757,Z2657⟩,⟨⟨(R u71 Z361 71),Z3873,(R u71 Z361 71),(R u71 Z361 71)⟩,Z991,Z2051,(R (R Z2858 u103 103) u127 127)⟩,⟨Z505,Z1177,(R u37 Z2278 37),(R u94 Z3204 94)⟩,⟨Z696,(R Z1388 u92 92),(R (R Z2434 u103 103) u127 127),Z3472⟩⟩,⟨⟨⟨Z153,Z3732,Z153,Z153⟩,Z901,Z1832,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z418 65),(R (R Z3977 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1024,(R u121 Z2093 121),(R u57 Z2922 57)⟩,⟨(R Z541 u67 67),(R u96 Z1225 96),Z2329,Z3322⟩,⟨(R u71 Z739 71),(R u96 (R u94 Z1528 94) 96),(R u57 Z2497 57),Z3521⟩⟩,⟨⟨⟨Z184,Z3778,Z184,Z184⟩,Z919,(R (R Z1870 u108 108) u116 116),Z2771⟩,⟨⟨Z454,Z4143,Z454,Z454⟩,(R Z1074 u69 69),Z2150,(R u121 Z2943 121)⟩,⟨(R Z594 u108 108),(R u121 Z1270 121),Z2356,Z3382⟩,⟨(R Z782 u32 32),(R u63 Z1569 63),(R Z2565 u58 58),Z3572⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3820,(R Z296 u69 69),(R Z296 u69 69)⟩,Z956,(R u101 Z1936 101),Z2801⟩,⟨Z481,(R u7 Z1137 7),(R Z2219 u108 108),(R u57 Z3110 57)⟩,⟨Z641,(R (R Z1338 u92 92) u122 122),Z2379,Z3433⟩,⟨(R u1 Z814 1),Z1724,Z2620,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,Z879,(R Z1763 u97 97),Z2666⟩,⟨⟨(R u71 Z366 71),Z3877,(R u71 Z366 71),(R u71 Z366 71)⟩,Z995,Z2056,Z2888⟩,⟨(R Z515 u3 3),Z1195,(R u37 Z2294 37),(R u64 (R u63 Z3220 63) 64)⟩,⟨(R u7 Z707 7),(R Z1392 u92 92),Z2457,Z3486⟩⟩,⟨⟨⟨Z157,Z3752,Z157,Z157⟩,Z905,Z1840,Z2753⟩,⟨⟨(R u65 Z430 65),Z4017,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1030,(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨Z555,Z1231,Z2336,Z3327⟩,⟨(R u71 Z746 71),(R u96 (R u94 Z1537 94) 96),(R u121 Z2516 121),Z3530⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3784,(R Z188 u67 67),(R Z188 u67 67)⟩,Z926,(R u101 Z1892 101),Z2780⟩,⟨⟨Z458,(R (R Z4159 u60 60) u124 124),Z458,Z458⟩,Z1080,(R (R Z2167 u108 108) u122 122),(R u63 (R u57 Z3010 57) 63)⟩,⟨(R (R Z598 u92 92) u108 108),(R u121 Z1277 121),Z2362,Z3388⟩,⟨Z791,(R u96 Z1581 96),Z2586,Z3578⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3829,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z966 u67 67),(R u101 Z1940 101),Z2805⟩,⟨Z487,(R u7 Z1146 7),Z2224,(R u57 Z3123 57)⟩,⟨Z653,Z1362,(R u63 Z2388 63),Z3441⟩,⟨(R u65 Z843 65),Z1729,Z2640,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,Z883,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2710 37)⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,Z1002,(R Z2061 u103 103),(R (R Z2907 u116 116) u128 128)⟩,⟨Z523,(R u96 Z1213 96),(R u101 Z2310 101),(R u64 (R u63 Z3266 63) 64)⟩,⟨(R u7 Z719 7),Z1402,(R (R Z2482 u108 108) u128 128),Z3505⟩⟩,⟨⟨⟨Z161,Z3757,Z161,Z161⟩,Z910,Z1848,Z2760⟩,⟨⟨Z443,Z4034,Z443,Z443⟩,(R Z1046 u5 5),Z2119,(R u121 Z2935 121)⟩,⟨Z570,(R u57 Z1244 57),Z2344,Z3335⟩,⟨Z754,(R u96 (R u94 Z1541 94) 96),(R u121 Z2529 121),Z3540⟩⟩,⟨⟨⟨Z259,Z3791,Z259,Z259⟩,(R Z940 u3 3),(R u37 Z1906 37),Z2786⟩,⟨Z469,(R Z1101 u30 30),Z2183,(R u57 Z3014 57)⟩,⟨Z605,(R (R Z1310 u30 30) u58 58),Z2368,Z3401⟩,⟨Z799,Z1590,(R Z2592 u122 122),Z3593⟩⟩,⟨⟨⟨Z334,Z3837,Z334,Z334⟩,Z974,Z2022,(R u63 Z2817 63)⟩,⟨Z492,(R u71 Z1161 71),Z2230,(R u121 Z3138 121)⟩,⟨Z665,Z1366,(R Z2404 u39 39),Z3447⟩,⟨Z859,(R Z1735 u33 33),(R Z2644 u116 116),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3670,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z869,Z1753,Z2651⟩,⟨⟨(R u7 Z342 7),Z3861,(R u7 Z342 7),(R u7 Z342 7)⟩,Z986,(R Z2035 u39 39),Z2839⟩,⟨Z499,(R u71 Z1172 71),Z2241,(R (R Z3183 u30 30) u58 58)⟩,⟨(R Z678 u30 30),Z1384,(R (R Z2429 u103 103) u127 127),Z3463⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z402 1),Z3963,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1021 u92 92) u116 116),(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨Z535,Z1221,(R u101 Z2320 101),Z3318⟩,⟨Z728,(R Z1472 u30 30),Z2488,Z3512⟩⟩,⟨⟨⟨Z181,Z3774,Z181,Z181⟩,Z916,(R Z1867 u116 116),Z2768⟩,⟨⟨Z451,(R (R Z4111 u60 60) u124 124),Z451,Z451⟩,(R Z1070 u69 69),(R Z2142 u58 58),(R u121 Z2940 121)⟩,⟨Z577,(R u57 Z1253 57),Z2349,Z3351⟩,⟨Z771,Z1565,Z2560,Z3568⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3805,(R Z269 u5 5),(R Z269 u5 5)⟩,Z950,Z1931,Z2795⟩,⟨Z478,(R u94 Z1122 94),Z2214,(R (R Z3050 u124 124) u127 127)⟩,⟨Z629,(R u94 Z1319 94),Z2374,Z3427⟩,⟨(R u96 Z804 96),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2616,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3696,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z876,Z1758,Z2659⟩,⟨⟨(R u71 Z363 71),Z3874,(R u71 Z363 71),(R u71 Z363 71)⟩,Z992,Z2052,Z2859⟩,⟨Z509,Z1182,(R u37 Z2281 37),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u94 Z697 94),(R Z1389 u92 92),Z2435,Z3477⟩⟩,⟨⟨⟨Z154,Z3733,Z154,Z154⟩,Z902,Z1834,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z421 65),Z3993,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1025,(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨(R Z544 u67 67),(R u96 Z1226 96),Z2330,Z3323⟩,⟨(R u71 Z740 71),(R u96 (R u94 Z1529 94) 96),(R u57 Z2499 57),Z3524⟩⟩,⟨⟨⟨Z185,Z3780,Z185,Z185⟩,Z921,(R u37 Z1876 37),Z2772⟩,⟨⟨Z455,(R (R Z4144 u60 60) u124 124),Z455,Z455⟩,Z1076,Z2161,(R u121 Z2944 121)⟩,⟨(R (R Z595 u92 92) u108 108),(R u121 Z1271 121),Z2358,Z3384⟩,⟨(R Z783 u32 32),(R u63 Z1571 63),(R Z2566 u58 58),Z3574⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,Z958,(R u101 Z1937 101),Z2802⟩,⟨Z482,(R u7 Z1139 7),(R Z2220 u108 108),(R u57 Z3111 57)⟩,⟨(R Z649 u69 69),Z1341,Z2380,Z3434⟩,⟨(R u1 Z823 1),Z1726,Z2633,Z3644⟩⟩⟩,⟨⟨⟨⟨Z61,Z3708,Z61,Z61⟩,Z880,Z1765,(R Z2668 u60 60)⟩,⟨⟨(R u71 Z367 71),Z3879,(R u71 Z367 71),(R u71 Z367 71)⟩,Z996,Z2057,Z2889⟩,⟨(R Z519 u3 3),Z1198,Z2299,(R u64 (R u63 Z3221 63) 64)⟩,⟨(R u7 Z710 7),Z1393,Z2463,Z3488⟩⟩,⟨⟨⟨Z158,Z3753,Z158,Z158⟩,Z906,Z1842,Z2754⟩,⟨⟨Z436,Z4025,Z436,Z436⟩,Z1032,(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨Z567,Z1235,Z2339,Z3328⟩,⟨(R u71 Z748 71),(R u96 (R u94 Z1538 94) 96),(R u121 Z2519 121),Z3531⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3786,(R Z189 u67 67),(R Z189 u67 67)⟩,Z932,(R u101 Z1901 101),Z2781⟩,⟨⟨Z459,(R (R Z4162 u60 60) u124 124),Z459,Z459⟩,Z1086,(R Z2168 u122 122),(R u63 (R u57 Z3011 57) 63)⟩,⟨Z599,(R u121 Z1279 121),Z2365,Z3390⟩,⟨(R u96 Z794 96),(R u96 Z1582 96),(R (R Z2588 u116 116) u122 122),Z3579⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z969 u67 67),(R u101 Z1941 101),Z2806⟩,⟨Z488,(R u7 Z1148 7),Z2225,(R u57 Z3124 57)⟩,⟨Z657,Z1363,(R u63 Z2392 63),Z3443⟩,⟨(R u65 Z845 65),Z1731,(R Z2641 u116 116),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,Z884,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2716 37)⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,(R Z1017 u92 92),Z2064,(R Z2908 u116 116)⟩,⟨Z525,Z1215,(R u101 Z2311 101),(R u64 (R u63 Z3267 63) 64)⟩,⟨(R u7 Z720 7),Z1408,(R (R Z2484 u108 108) u128 128),Z3506⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3758,(R Z163 u3 3),(R Z163 u3 3)⟩,Z911,Z1851,Z2762⟩,⟨⟨Z444,Z4046,Z444,Z444⟩,(R Z1049 u5 5),Z2124,(R u121 Z2936 121)⟩,⟨Z571,(R u57 Z1245 57),Z2345,Z3336⟩,⟨Z758,(R u96 (R u94 Z1542 94) 96),(R u121 Z2532 121),Z3550⟩⟩,⟨⟨⟨Z261,Z3792,Z261,Z261⟩,(R Z943 u3 3),(R u37 Z1910 37),Z2790⟩,⟨Z470,(R Z1102 u30 30),Z2191,(R u57 Z3015 57)⟩,⟨Z609,(R (R Z1311 u30 30) u58 58),Z2369,Z3408⟩,⟨(R u96 Z800 96),(R Z1605 u127 127),(R (R Z2593 u116 116) u122 122),Z3594⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3839,(R u7 Z336 7),(R u7 Z336 7)⟩,Z977,Z2023,(R u63 Z2824 63)⟩,⟨Z493,(R u71 Z1165 71),Z2232,(R u121 Z3149 121)⟩,⟨Z667,Z1367,Z2409,Z3449⟩,⟨Z864,Z1749,(R Z2645 u116 116),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,Z1754,Z2653⟩,⟨⟨(R u7 Z343 7),Z3866,(R u7 Z343 7),(R u7 Z343 7)⟩,Z988,Z2048,(R (R Z2853 u103 103) u127 127)⟩,⟨Z500,(R u71 Z1174 71),(R Z2248 u60 60),(R u94 Z3193 94)⟩,⟨(R u94 Z690 94),Z1385,(R (R Z2432 u103 103) u127 127),Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,Z1818,(R u101 Z2736 101)⟩,⟨⟨Z410,Z3964,Z410,Z410⟩,(R (R Z1022 u92 92) u116 116),(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨Z538,(R u96 Z1223 96),(R u101 Z2322 101),Z3319⟩,⟨(R u71 Z733 71),Z1499,(R u57 Z2490 57),Z3514⟩⟩,⟨⟨⟨Z182,Z3775,Z182,Z182⟩,Z917,(R (R Z1868 u108 108) u116 116),Z2769⟩,⟨⟨Z452,Z4136,Z452,Z452⟩,(R Z1072 u69 69),(R Z2143 u58 58),(R u121 Z2941 121)⟩,⟨Z583,(R u57 Z1254 57),Z2351,Z3353⟩,⟨Z773,(R u63 Z1566 63),(R Z2562 u58 58),Z3569⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3809,(R Z294 u69 69),(R Z294 u69 69)⟩,Z952,(R u101 Z1932 101),Z2796⟩,⟨Z479,Z1125,(R Z2217 u108 108),Z3105⟩,⟨Z632,Z1322,Z2375,Z3430⟩,⟨Z806,Z1712,Z2618,Z3633⟩⟩⟩,⟨⟨⟨⟨Z35,Z3701,Z35,Z35⟩,Z877,(R Z1760 u97 97),Z2660⟩,⟨⟨(R u71 Z364 71),Z3875,(R u71 Z364 71),(R u71 Z364 71)⟩,Z993,Z2054,(R u64 Z2868 64)⟩,⟨Z512,Z1183,(R u37 Z2285 37),(R u64 (R u63 Z3218 63) 64)⟩,⟨Z700,(R Z1390 u92 92),Z2439,Z3479⟩⟩,⟨⟨⟨Z155,Z3741,Z155,Z155⟩,Z903,Z1838,(R u101 Z2746 101)⟩,⟨⟨(R u65 Z424 65),(R (R Z3996 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1027,(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨(R Z545 u67 67),Z1227,Z2333,Z3324⟩,⟨(R u71 Z742 71),(R u96 (R u94 Z1530 94) 96),(R u57 Z2503 57),Z3525⟩⟩,⟨⟨⟨Z186,Z3782,Z186,Z186⟩,Z922,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2773⟩,⟨⟨Z456,(R (R Z4150 u60 60) u124 124),Z456,Z456⟩,Z1077,(R (R Z2164 u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z596 u92 92) u108 108),(R u121 Z1274 121),Z2359,Z3385⟩,⟨Z788,(R u63 Z1572 63),(R Z2567 u58 58),Z3575⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3825,(R u7 Z314 7),(R u7 Z314 7)⟩,Z961,(R u101 Z1938 101),Z2803⟩,⟨Z484,(R u7 Z1141 7),(R Z2221 u108 108),(R u57 Z3112 57)⟩,⟨(R Z650 u69 69),Z1358,Z2382,Z3437⟩,⟨Z833,Z1727,Z2638,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,Z881,Z1773,Z2700⟩,⟨⟨(R u71 Z369 71),Z3880,(R u71 Z369 71),(R u71 Z369 71)⟩,Z997,(R Z2059 u103 103),Z2901⟩,⟨Z520,(R Z1206 u32 32),(R u101 Z2304 101),(R u63 Z3231 63)⟩,⟨(R u7 Z713 7),Z1396,Z2470,Z3500⟩⟩,⟨⟨⟨Z159,Z3754,Z159,Z159⟩,Z908,Z1843,Z2757⟩,⟨⟨Z440,Z4030,Z440,Z440⟩,Z1034,(R Z2112 u97 97),(R u57 Z2928 57)⟩,⟨Z568,(R u57 Z1239 57),Z2341,Z3333⟩,⟨(R u71 Z749 71),(R u96 (R u94 Z1539 94) 96),(R u121 Z2523 121),Z3534⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3787,(R Z190 u67 67),(R Z190 u67 67)⟩,Z935,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2783⟩,⟨⟨Z460,(R (R Z4165 u60 60) u124 124),Z460,Z460⟩,(R Z1097 u30 30),(R (R Z2169 u108 108) u122 122),(R u63 (R u57 Z3012 57) 63)⟩,⟨Z600,(R u121 Z1280 121),Z2366,Z3395⟩,⟨(R u96 Z796 96),(R u96 Z1584 96),(R (R Z2589 u116 116) u122 122),Z3589⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,Z970,Z1957,Z2807⟩,⟨Z489,(R u7 Z1149 7),Z2227,(R u121 Z3136 121)⟩,⟨Z659,Z1364,(R u63 Z2394 63),Z3445⟩,⟨(R u65 Z849 65),Z1732,(R Z2642 u116 116),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,Z887,Z1799,Z2722⟩,⟨⟨(R u1 Z389 1),Z3884,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1018 u92 92) u116 116),(R u57 Z2067 57),(R Z2909 u128 128)⟩,⟨Z526,(R u96 Z1217 96),(R u101 Z2313 101),(R u64 (R u63 Z3272 63) 64)⟩,⟨(R u7 Z722 7),Z1461,(R Z2485 u128 128),Z3508⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3763,(R Z164 u3 3),(R Z164 u3 3)⟩,Z912,Z1857,Z2764⟩,⟨⟨Z446,(R (R Z4047 u60 60) u124 124),Z446,Z446⟩,Z1053,(R Z2138 u58 58),(R u121 Z2937 121)⟩,⟨Z572,(R u57 Z1248 57),Z2346,Z3337⟩,⟨Z759,(R u94 Z1551 94),Z2541,Z3563⟩⟩,⟨⟨⟨Z264,Z3793,Z264,Z264⟩,Z945,(R u37 Z1911 37),Z2791⟩,⟨Z473,(R u94 Z1107 94),Z2193,(R u121 Z3039 121)⟩,⟨Z612,(R Z1312 u58 58),Z2370,Z3410⟩,⟨(R u96 Z801 96),(R u96 (R u94 Z1634 94) 96),Z2594,Z3596⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3840,(R u7 Z337 7),(R u7 Z337 7)⟩,Z979,Z2029,(R Z2829 u39 39)⟩,⟨Z494,(R u71 Z1167 71),Z2234,(R u121 Z3150 121)⟩,⟨(R Z673 u30 30),Z1378,Z2412,Z3456⟩,⟨Z865,Z1750,Z2646,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,Z1755,Z2654⟩,⟨⟨Z360,Z3868,Z360,Z360⟩,Z990,Z2049,(R (R Z2856 u103 103) u127 127)⟩,⟨Z503,(R u71 Z1175 71),Z2276,(R u94 Z3194 94)⟩,⟨(R u94 Z694 94),Z1386,(R (R Z2433 u103 103) u127 127),Z3471⟩⟩,⟨⟨⟨Z141,Z3727,Z141,Z141⟩,Z899,Z1822,(R u101 Z2738 101)⟩,⟨⟨(R u65 Z415 65),Z3976,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1023,(R Z2086 u33 33),(R u57 Z2921 57)⟩,⟨(R Z540 u67 67),Z1224,Z2325,Z3321⟩,⟨(R u71 Z736 71),(R u96 (R u94 Z1527 94) 96),(R u57 Z2493 57),Z3519⟩⟩,⟨⟨⟨Z183,Z3776,Z183,Z183⟩,Z918,(R (R Z1869 u108 108) u116 116),Z2770⟩,⟨⟨Z453,(R (R Z4137 u60 60) u124 124),Z453,Z453⟩,(R Z1073 u69 69),Z2148,(R u121 Z2942 121)⟩,⟨(R Z593 u92 92),(R u121 Z1265 121),Z2353,Z3372⟩,⟨Z776,(R u63 Z1568 63),(R Z2563 u58 58),Z3570⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3816,(R Z295 u69 69),(R Z295 u69 69)⟩,Z954,(R u101 Z1933 101),Z2798⟩,⟨Z480,(R u7 Z1135 7),(R Z2218 u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z638,(R u94 Z1331 94),Z2377,Z3432⟩,⟨Z811,Z1723,Z2619,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3706,(R u1 Z38 1),(R u1 Z38 1)⟩,Z878,(R Z1761 u97 97),Z2663⟩,⟨⟨(R u71 Z365 71),Z3876,(R u71 Z365 71),(R u71 Z365 71)⟩,Z994,Z2055,Z2882⟩,⟨(R Z514 u3 3),Z1194,(R u37 Z2291 37),(R u64 (R u63 Z3219 63) 64)⟩,⟨Z705,(R Z1391 u92 92),(R u64 Z2445 64),Z3483⟩⟩,⟨⟨⟨Z156,Z3746,Z156,Z156⟩,Z904,Z1839,Z2748⟩,⟨⟨(R u65 Z427 65),(R (R Z4014 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1028,(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨Z546,(R u96 Z1228 96),Z2335,Z3325⟩,⟨(R u71 Z745 71),(R u94 Z1535 94),(R Z2511 u33 33),Z3527⟩⟩,⟨⟨⟨Z187,Z3783,Z187,Z187⟩,Z924,(R u101 Z1891 101),Z2776⟩,⟨⟨Z457,(R (R Z4155 u60 60) u124 124),Z457,Z457⟩,Z1079,(R (R Z2166 u108 108) u122 122),Z2999⟩,⟨(R (R Z597 u92 92) u108 108),(R u121 Z1276 121),Z2361,Z3386⟩,⟨(R u96 Z790 96),(R u96 Z1580 96),Z2574,Z3577⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3828,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z964 u67 67),(R u101 Z1939 101),Z2804⟩,⟨Z486,(R u7 Z1145 7),Z2222,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z652,Z1361,(R u63 Z2385 63),Z3439⟩,⟨(R u65 Z840 65),Z1728,Z2639,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,Z882,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z370 71),Z3881,(R u71 Z370 71),(R u71 Z370 71)⟩,Z999,(R Z2060 u103 103),(R (R Z2906 u116 116) u128 128)⟩,⟨Z522,Z1212,(R u101 Z2307 101),(R u63 Z3237 63)⟩,⟨(R u7 Z716 7),Z1397,Z2476,Z3501⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,Z909,Z1845,Z2758⟩,⟨⟨Z441,(R (R Z4031 u60 60) u124 124),Z441,Z441⟩,Z1038,Z2117,(R (R u57 Z2929 57) u58 58)⟩,⟨Z569,(R u57 Z1242 57),Z2342,Z3334⟩,⟨(R u71 Z751 71),(R u96 (R u94 Z1540 94) 96),(R u121 Z2525 121),Z3536⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3789,(R Z191 u67 67),(R Z191 u67 67)⟩,(R Z938 u3 3),Z1905,Z2784⟩,⟨Z467,(R Z1098 u30 30),Z2170,(R u57 Z3013 57)⟩,⟨Z602,Z1288,Z2367,Z3397⟩,⟨Z797,(R u96 Z1585 96),(R (R Z2591 u116 116) u122 122),Z3591⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3835,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z973,Z2011,(R u63 Z2811 63)⟩,⟨Z491,Z1151,Z2228,(R u121 Z3137 121)⟩,⟨Z661,Z1365,(R u63 Z2401 63),Z3446⟩,⟨(R u65 Z851 65),(R Z1734 u33 33),(R Z2643 u116 116),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,Z891,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z392 1),Z3888,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1019 u116 116),(R u57 Z2070 57),(R (R Z2910 u116 116) u128 128)⟩,⟨Z529,(R u96 Z1219 96),(R u101 Z2316 101),(R u64 (R (R Z3290 u32 32) u60 60) 64)⟩,⟨(R u7 Z723 7),(R Z1469 u30 30),(R (R Z2486 u108 108) u128 128),Z3509⟩⟩,⟨⟨⟨Z178,Z3769,Z178,Z178⟩,Z913,(R (R Z1865 u108 108) u116 116),Z2765⟩,⟨⟨Z447,Z4056,Z447,Z447⟩,Z1058,(R Z2140 u58 58),(R u121 Z2938 121)⟩,⟨Z573,(R u57 Z1250 57),Z2347,Z3338⟩,⟨Z762,Z1553,Z2544,Z3564⟩⟩,⟨⟨⟨Z265,Z3794,Z265,Z265⟩,Z947,(R u37 Z1914 37),Z2792⟩,⟨Z476,(R u94 Z1117 94),Z2194,(R u121 Z3040 121)⟩,⟨Z615,(R (R Z1313 u30 30) u58 58),Z2371,Z3424⟩,⟨Z802,(R u96 (R u94 Z1635 94) 96),Z2597,Z3613⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3841,(R u7 Z339 7),(R u7 Z339 7)⟩,Z980,Z2030,Z2833⟩,⟨Z496,(R u71 Z1169 71),Z2236,Z3158⟩,⟨(R Z675 u30 30),Z1379,Z2415,Z3458⟩,⟨Z866,Z1751,Z2648,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446505 ok2446505)
