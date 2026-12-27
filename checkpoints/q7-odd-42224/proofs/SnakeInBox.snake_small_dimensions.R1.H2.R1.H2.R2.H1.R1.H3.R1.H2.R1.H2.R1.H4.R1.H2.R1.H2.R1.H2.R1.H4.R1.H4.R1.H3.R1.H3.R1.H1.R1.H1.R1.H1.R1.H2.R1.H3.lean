import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449233 : Store4 := (node (node (node (node (node (lf 155653) (lf 1053944579064422562) (lf 1108007568553853078) (lf 17249050817)) (node (lf 14027202705) (lf 12550824083) (lf 6913040483) (lf 3342667)) (node (lf 1286173) (lf 33539064504349) (lf 1639370194860933196) (lf 105565330604086)) (node (lf 11476967587) (lf 141300197744829) (lf 2023543) (lf 11476967587))) (node (node (lf 78582687194285503361908741) (lf 3288719399) (lf 14967070931) (lf 3490053)) (node (lf 29139004465157) (lf 30239992635415) (lf 8707908163813707907236) (lf 3457383)) (node (lf 1302559) (lf 139101174472885) (lf 16980484301) (lf 123158724870216)) (node (lf 11342749829) (lf 15436677319) (lf 2056315) (lf 11342749829))) (node (node (lf 110511187370117) (lf 1369121227842846736) (lf 1135030266232520860) (lf 3178785)) (node (lf 10256777044239291965458) (lf 9076653869361651826838) (lf 9076870068535266164902) (lf 3506557)) (node (lf 1318945) (lf 69823350956079) (lf 17248919785) (lf 1318945)) (node (lf 100617059377319) (lf 15705260236) (lf 1711436586065690716) (lf 100617059377319))) (node (node (lf 1433745) (lf 12953460881) (lf 1843297) (lf 3359035)) (node (lf 88520954929289) (lf 94905178124558541550665754) (lf 15638241481) (lf 102265050841116)) (node (lf 106113677893785) (lf 140200551866551) (lf 2007251) (lf 106113677893785)) (node (lf 101716705222821) (lf 14027432137) (lf 140204310388959) (lf 101716705222821)))) (node (node (node (lf 1335429) (lf 15906201741) (lf 794697) (lf 3187075)) (node (lf 1812127763) (lf 1387141674136125476) (lf 15772475619) (lf 3178845)) (node (lf 85837127663781805736230924) (lf 68723839311925) (lf 139104127639781) (lf 138550679928886)) (node (lf 1351717) (lf 9445602264933595480224) (lf 974903) (lf 1351717))) (node (node (lf 10000375941) (lf 7449600047) (lf 9224371956933029675162) (lf 3211535)) (node (lf 86321931657349) (lf 11437512784544503578662) (lf 1892455) (lf 3285391)) (node (lf 6375612447) (lf 12685058205) (lf 16040943847) (lf 1753174)) (node (lf 125905424130181) (lf 936859236700815496) (lf 8389615675) (lf 125905424130181))) (node (node (lf 110512261177481) (lf 106114751783081) (lf 69825498701855) (lf 3457321)) (node (lf 118208171548823) (lf 101717107974297) (lf 57731273498665) (lf 3408255)) (node (lf 35736342732817) (lf 69823216705567) (lf 1071986469257216176) (lf 35736342732817)) (node (lf 127005875298467) (lf 15906513101) (lf 9445872513900345131228) (lf 127005875298467))) (node (node (lf 3288473613) (lf 3557187619) (lf 12986944728738600452128) (lf 3350935)) (node (lf 828750302635278484) (lf 105015911211163) (lf 1049465172316979368) (lf 98967321215016)) (node (lf 123708011454621) (lf 140200551833759) (lf 2023635) (lf 123708011454621)) (node (lf 8560081976655523119240) (lf 123709085524113) (lf 9445881521099734106302) (lf 8560081976655523119240)))) (node (node (node (lf 872488965) (lf 846773498378748044) (lf 1794139) (lf 3252619)) (node (lf 10403111059) (lf 134702591025317) (lf 57731139264549) (lf 3318163)) (node (lf 121506572230805) (lf 12953559227) (lf 15906676941) (lf 138550948364346)) (node (lf 55528894275589) (lf 125907840344261) (lf 7986798647) (lf 55528894275589))) (node (node (lf 13221798021) (lf 12819226795) (lf 12839366271999406604316) (lf 3211543)) (node (lf 702645114753925252) (lf 105015777091735) (lf 131407143526567) (lf 3252619)) (node (lf 12819112095) (lf 1564735) (lf 16040911023) (lf 2064508)) (node (lf 8412526037914533249156) (lf 1044949476249731208) (lf 16980599003) (lf 8412526037914533249156))) (node (node (lf 13758505101) (lf 11879653521) (lf 140202833862875) (lf 3391797)) (node (lf 118209782210711) (lf 106115288703145) (lf 7047258153) (lf 92369177608216)) (node (lf 87046200935750735069642768) (lf 140200686117051) (lf 1007735) (lf 87046200935750735069642768)) (node (lf 1035927981531652258) (lf 15906611405) (lf 9335178535360133824700) (lf 1035927981531652258))) (node (node (lf 82209907429036952849055752) (lf 12282405043) (lf 123709890896033) (lf 3506497)) (node (lf 1269787) (lf 9224227824150620029082) (lf 7449960491) (lf 1376296)) (node (lf 123708011454609) (lf 9371806279240076607646) (lf 2056371) (lf 123708011454609)) (node (lf 1400875) (lf 14698602707) (lf 9408965512754617893054) (lf 1400875)))) (node (node (node (lf 2483134469) (lf 1062952877562298508) (lf 6376087579) (lf 3350935)) (node (lf 29138736029715) (lf 9002839869819446395028) (lf 13134568224772871192612) (lf 3375461)) (node (lf 8117414157133615939732) (lf 12685107357) (lf 1941709) (lf 126456722931776)) (node (lf 12148056227) (lf 125358017388676) (lf 16577781975) (lf 12148056227))) (node (node (lf 22541129293829) (lf 16040583343) (lf 139103322218701) (lf 3195163)) (node (lf 810733705035423876) (lf 7010591510958326464662) (lf 9076870068535266394310) (lf 3375485)) (node (lf 14966579355) (lf 69823350956091) (lf 1144045712696983726) (lf 139652339056726)) (node (lf 10847144907794660253730) (lf 181426532859980) (lf 17114816699) (lf 10847144907794660253730))) (node (node (lf 253969) (lf 1450129) (lf 140202833862815) (lf 3359031)) (node (lf 2214797335) (lf 833265998702641304) (lf 128108608659625) (lf 1245208)) (node (lf 106113677910169) (lf 140200686117039) (lf 13651140118577370775602) (lf 106113677910169)) (node (lf 92919941079177) (lf 1712209) (lf 14093884496544902529086) (lf 92919941079177))) (node (node (lf 10805715081) (lf 12550856883) (lf 1153045214564941984) (lf 3162443)) (node (lf 102814874558611) (lf 1548349) (lf 9224444023324234498218) (lf 105565196386356)) (node (lf 2617548835) (lf 1441187619047702560) (lf 9224480056518695862450) (lf 2617548835)) (node (lf 12550758563) (lf 1108007568553951430) (lf 17249067233) (lf 12550758563))))) (node (node (node (node (lf 286725) (lf 12685025451) (lf 794711) (lf 17248821441)) (node (lf 7674638256168252833928) (lf 1482805) (lf 15504023779) (lf 3178833)) (node (lf 51129505521691) (lf 68723570860085) (lf 15906726117) (lf 109963377180726)) (node (lf 11476983971) (lf 141300197744817) (lf 1040503) (lf 11476983971))) (node (node (lf 10000343173) (lf 7449485359) (lf 14967070875) (lf 3547567)) (node (lf 86321931657363) (lf 34638307581975) (lf 9003056068993060733092) (lf 3178861)) (node (lf 2214846491) (lf 12953559197) (lf 1957999) (lf 126457259802696)) (node (lf 15369314469) (lf 15436792007) (lf 8523849851) (lf 15369314469))) (node (node (lf 110512261111941) (lf 11879702697) (lf 1135030266232406172) (lf 3211559)) (node (lf 100615582834835) (lf 9076653868811560468630) (lf 9076870067985174806694) (lf 3539325)) (node (lf 35736342749213) (lf 69823350956063) (lf 17248919729) (lf 35736342749213)) (node (lf 127005338443943) (lf 7315628109) (lf 1711436586065690684) (lf 127005338443943))) (node (node (lf 1433759) (lf 1466419) (lf 6510338141) (lf 3391803)) (node (lf 88520954912905) (lf 94905178124558541550600218) (lf 15638241449) (lf 109961632350236)) (node (lf 123705863938201) (lf 140200551866543) (lf 2007219) (lf 123705863938201)) (node (lf 97318121808009) (lf 15101206733) (lf 140204310257855) (lf 97318121808009)))) (node (node (node (lf 1335443) (lf 12685025445) (lf 6510157849) (lf 3195139)) (node (lf 10134659219) (lf 1387141674136125460) (lf 15504007331) (lf 3277149)) (node (lf 88521223397525) (lf 68723839311901) (lf 15906726117) (lf 109963645616186)) (node (lf 29139809902627) (lf 9445602264933327044768) (lf 8523800679) (lf 29139809902627))) (node (node (lf 13221601413) (lf 12819243183) (lf 1810525) (lf 3244303)) (node (lf 99516339658901) (lf 11437512784544503578646) (lf 61029942616103) (lf 3482023)) (node (lf 2080595991) (lf 16980091061) (lf 17114718443) (lf 1835104)) (node (lf 12148056197) (lf 8560226109437932765320) (lf 8523833403) (lf 12148056197))) (node (node (lf 110512261243017) (lf 11879702697) (lf 69825364451415) (lf 3309867)) (node (lf 118209782161559) (lf 106115288719529) (lf 7047274569) (lf 3441023)) (node (lf 53330676293661) (lf 106115691405495) (lf 1153052362329948336) (lf 53330676293661)) (node (lf 127005875364007) (lf 14832738501) (lf 9445872513900345131196) (lf 127005875364007))) (node (node (lf 2214731785) (lf 3557187603) (lf 123710025212113) (lf 3375425)) (node (lf 828746454143238280) (lf 138001528610971) (lf 1925227) (lf 100066832859176)) (node (lf 106113677861009) (lf 7084410014100092207262) (lf 2023603) (lf 106113677861009)) (node (lf 8560118005452542083208) (lf 14027399313) (lf 9445881521099733975230) (lf 8560118005452542083208)))) (node (node (node (lf 1409359877) (lf 1062952877965000868) (lf 6376104027) (lf 3285391)) (node (lf 14161240211) (lf 6936804533563976614036) (lf 59930430971941) (lf 3342687)) (node (lf 88521223348365) (lf 106115557187741) (lf 1941733) (lf 109964048269376)) (node (lf 11342749859) (lf 112713432342661) (lf 17114783975) (lf 11342749859))) (node (node (lf 7231862348606289805445) (lf 16040452267) (lf 139103322218715) (lf 3277079)) (node (lf 810733705035423890) (lf 105015642841255) (lf 127008828350631) (lf 3449251)) (node (lf 14966595743) (lf 35738356244535) (lf 17114718383) (lf 2080894)) (node (lf 1368103) (lf 745549) (lf 16980598971) (lf 1368103))) (node (node (lf 10537246853) (lf 1450153) (lf 123710025195679) (lf 3424565)) (node (lf 819742003801809042) (lf 106115288703129) (lf 7047028777) (lf 98966247473176)) (node (lf 88521357631641) (lf 106115691372719) (lf 974899) (lf 88521357631641)) (node (lf 1384489) (lf 14832738445) (lf 9445872510601273245884) (lf 1384489))) (node (node (lf 10805715085) (lf 12550840499) (lf 141302345375905) (lf 3522881)) (node (lf 10404224882845128286226) (lf 9224227824150619963546) (lf 16040960235) (lf 126455112319016)) (node (lf 8265006124671624773784) (lf 1581121) (lf 1859795) (lf 8265006124671624773784)) (node (lf 1342130966160039970) (lf 14430134419) (lf 17249067261) (lf 1342130966160039970)))) (node (node (node (lf 2483200005) (lf 1062952877964951692) (lf 14967087323) (lf 3416479)) (node (lf 29139004465171) (lf 9002857884217955877012) (lf 125909316706469) (lf 3424613)) (node (lf 8117414157133615939724) (lf 16980091067) (lf 139104127590605) (lf 138551351017536)) (node (lf 15369281699) (lf 1630279) (lf 16577781943) (lf 15369281699))) (node (node (lf 40133315338245) (lf 1450033) (lf 123709890863261) (lf 3326235)) (node (lf 1237015) (lf 9076653869361651925158) (lf 9076870068535266394278) (lf 3391869)) (node (lf 12819095703) (lf 35738356211759) (lf 16040960233) (lf 138553766936676)) (node (lf 96218610196643) (lf 1794253) (lf 16846250171) (lf 96218610196643))) (node (node (lf 385041) (lf 106114751733905) (lf 140202699612375) (lf 3408183)) (node (lf 2214797333) (lf 864792845495894168) (lf 15638257865) (lf 117657945423896)) (node (lf 123705863954585) (lf 140200686117023) (lf 2023669) (lf 123705863954585)) (node (lf 128104447402149) (lf 1513262256791060552) (lf 14093884496544902398014) (lf 128104447402149))) (node (node (lf 11879456905) (lf 12282388643) (lf 9445746397716005126304) (lf 3195211)) (node (lf 120409073885339) (lf 35738222026805) (lf 1941613) (lf 109963242962996)) (node (lf 2885984291) (lf 1441187619047604256) (lf 16980549861) (lf 2885984291)) (node (lf 15771984035) (lf 999917328870719638) (lf 17249067201) (lf 15771984035))))) (node (node (node (node (lf 141839281831940) (lf 15906201765) (lf 712777) (lf 1157564759124213952)) (node (lf 1543675923) (lf 29140480991253) (lf 15772459235) (lf 3211601)) (node (lf 51129237069837) (lf 68723570860061) (lf 16980484331) (lf 1490998)) (node (lf 12013854883) (lf 9445602264933595545776) (lf 974951) (lf 12013854883))) (node (node (lf 11074084997) (lf 3154468903) (lf 14698569883) (lf 3383707)) (node (lf 99516071190675) (lf 65424633159703) (lf 9003074083391570215076) (lf 3211631)) (node (lf 2214846487) (lf 16980123837) (lf 69826438291503) (lf 138551887888456)) (node (lf 99517145063557) (lf 110514274869385) (lf 8389615723) (lf 99517145063557))) (node (node (lf 92919001391241) (lf 12953460911) (lf 1826911) (lf 3227943)) (node (lf 118207768879251) (lf 106115288719541) (lf 1908841) (lf 3359103)) (node (lf 35736342749209) (lf 69823216705591) (lf 1153052362330144976) (lf 35736342749209)) (node (lf 127005875314855) (lf 14027432133) (lf 1711436586065559612) (lf 127005875314855))) (node (node (lf 11678236816) (lf 3691421747) (lf 6510338081) (lf 3440955)) (node (lf 6789122479188201341064) (lf 94905178115550791936065562) (lf 128108474212521) (lf 1277980)) (node (lf 106113677893777) (lf 140200551866527) (lf 2056439) (lf 106113677893777)) (node (lf 6789194545579406164104) (lf 14027432081) (lf 140203773386943) (lf 6789194545579406164104)))) (node (node (node (lf 10872832132) (lf 15906349233) (lf 794649) (lf 3219847)) (node (lf 10403094675) (lf 1387137825643986964) (lf 15772442787) (lf 3211615)) (node (lf 88521223397517) (lf 68723570810909) (lf 16980484331) (lf 1523770)) (node (lf 55528894275619) (lf 9445602263833815416992) (lf 8523800663) (lf 55528894275619))) (node (node (lf 11074183301) (lf 16040468655) (lf 68725718605853) (lf 3326223)) (node (lf 99516071190661) (lf 11437512780695877238806) (lf 108203214782563847118798918) (lf 3359091)) (node (lf 10805829787) (lf 139100905971869) (lf 16040943791) (lf 1867876)) (node (lf 15369412773) (lf 1044945627757707400) (lf 17114833147) (lf 15369412773))) (node (node (lf 756688309946753156) (lf 12953460911) (lf 12913153249393756520478) (lf 3178801)) (node (lf 118208171532435) (lf 106115288719513) (lf 7047274537) (lf 3506559)) (node (lf 35736342700049) (lf 106115691405487) (lf 1153052362061512880) (lf 35736342700049)) (node (lf 819750800968704162) (lf 15906480325) (lf 9445872513900345000124) (lf 819750800968704162))) (node (node (lf 3288473609) (lf 3959873587) (lf 123710025212065) (lf 3408193)) (node (lf 828750302635278472) (lf 7010609527555859234970) (lf 7449976939) (lf 105564391079976)) (node (lf 123705863905425) (lf 9371810785588751483038) (lf 2056419) (lf 123705863905425)) (node (lf 8560118009301034123400) (lf 15101206673) (lf 9445881521099197104318) (lf 8560118009301034123400)))) (node (node (node (lf 2483101701) (lf 1062946280492531852) (lf 6241869851) (lf 3293443)) (node (lf 7748434236364146507923) (lf 9002857885867424759972) (lf 13134568226422340206628) (lf 3490145)) (node (lf 121506840682645) (lf 12685107381) (lf 16980484301) (lf 1572928)) (node (lf 99517145063587) (lf 125907571875973) (lf 17114783959) (lf 99517145063587))) (node (node (lf 1122313) (lf 12819226791) (lf 123709890977949) (lf 3522841)) (node (lf 810731505810817156) (lf 100617327796375) (lf 131407143297191) (lf 3187075)) (node (lf 10671579287) (lf 35738356244527) (lf 140203773485287) (lf 123159664394326)) (node (lf 56628540153895) (lf 876621) (lf 17114816747) (lf 56628540153895))) (node (node (lf 13758603405) (lf 12953460881) (lf 140202833862871) (lf 3473717)) (node (lf 1253401) (lf 101716973658265) (lf 15638257893) (lf 105563317338136)) (node (lf 106113677910173) (lf 106115691372703) (lf 1007667) (lf 106113677910173)) (node (lf 57727649128487) (lf 15906480269) (lf 2089087) (lf 57727649128487))) (node (node (lf 11879456909) (lf 12148170915) (lf 1153045214564942032) (lf 3547567)) (node (lf 10404368998033204142098) (lf 9224218816401005428890) (lf 15906726059) (lf 138549740404776)) (node (lf 8265006124671624773776) (lf 11806208975238779502624) (lf 1859763) (lf 8265006124671624773776)) (node (lf 11745452195) (lf 14698569875) (lf 141304359002337) (lf 11745452195)))) (node (node (node (lf 4630683653) (lf 1433647) (lf 14832853203) (lf 3449251)) (node (lf 29139004497941) (lf 9002857885867424645268) (lf 9003074085041039229124) (lf 3457381)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 16980484325) (lf 1638472)) (node (lf 125906229436579) (lf 127008023060679) (lf 16577650871) (lf 125906229436579))) (node (node (lf 92918464454789) (lf 35737416622121) (lf 139103322218653) (lf 3391773)) (node (lf 10256632915856673923090) (lf 9076653869361651925142) (lf 8781695141208057757862) (lf 3416479)) (node (lf 14966579351) (lf 35738356211743) (lf 17248936173) (lf 139653412798566)) (node (lf 100616656707747) (lf 1925325) (lf 16846119099) (lf 100616656707747))) (node (node (lf 148437157003280) (lf 12953460905) (lf 1144037465621479582) (lf 3424567)) (node (lf 10330320810210796666888) (lf 1531963) (lf 15638257833) (lf 98966515908636)) (node (lf 123708011454623) (lf 105015911309487) (lf 2056437) (lf 123708011454623)) (node (lf 97318121824393) (lf 1513254010118275088) (lf 141304358887615) (lf 97318121824393))) (node (node (lf 11879587985) (lf 12282388627) (lf 1153045214564843680) (lf 3244363)) (node (lf 102815008776339) (lf 35738222026781) (lf 68726792478821) (lf 1474612)) (node (lf 2886000675) (lf 1441187618913386528) (lf 16980549813) (lf 2886000675)) (node (lf 15772115115) (lf 1108007568553951382) (lf 141304358772929) (lf 15772115115))))) (node (node (node (node (lf 1204357) (lf 12684976269) (lf 712729) (lf 3162371)) (node (lf 1812111379) (lf 11363464594523139899412) (lf 15369789603) (lf 3342675)) (node (lf 85835946946058649289785356) (lf 35738221977629) (lf 1941739) (lf 117659958689846)) (node (lf 8338730055520019054755) (lf 9445602264933595545760) (lf 974935) (lf 8338730055520019054755))) (node (node (lf 13221568645) (lf 7449468971) (lf 16846119067) (lf 3162383)) (node (lf 99516339626131) (lf 11437260579116744491030) (lf 9003074085041038983332) (lf 3244399)) (node (lf 4228128799) (lf 139101174472861) (lf 1648378493627318318) (lf 139651399532616)) (node (lf 125906229469349) (lf 1044949476249747652) (lf 8389615707) (lf 125906229469349))) (node (node (lf 110511187435657) (lf 1450159) (lf 69825498701911) (lf 3260711)) (node (lf 100615985504407) (lf 101717107974313) (lf 7047274597) (lf 3383707)) (node (lf 35736342732825) (lf 69823216705583) (lf 1153052362330144944) (lf 35736342732825)) (node (lf 127005338427555) (lf 14832771277) (lf 1711436585126035516) (lf 127005338427555))) (node (node (lf 1187857) (lf 3959857203) (lf 6510321697) (lf 3522875)) (node (lf 720660063086346376) (lf 105016045559979) (lf 15638012073) (lf 138548935098396)) (node (lf 123705863938193) (lf 140200551833775) (lf 2023651) (lf 123705863938193)) (node (lf 8560118009301034123428) (lf 15101206729) (lf 9445881521099734106334) (lf 8560118009301034123428)))) (node (node (node (lf 1089541) (lf 15906152589) (lf 598041) (lf 3227907)) (node (lf 14161191059) (lf 1387141674136010772) (lf 1876069) (lf 3244383)) (node (lf 86322065875085) (lf 106115557187765) (lf 16980484325) (lf 117660227125306)) (node (lf 29139809902597) (lf 1459208065542299652) (lf 8523800631) (lf 29139809902597))) (node (node (lf 13221666949) (lf 11745452199) (lf 68725987057693) (lf 3490065)) (node (lf 99516339626117) (lf 11437512784544503480342) (lf 108203214755541699262988326) (lf 3424627)) (node (lf 10805829783) (lf 16980091037) (lf 17114718439) (lf 1884262)) (node (lf 125906229436549) (lf 1044949476249747592) (lf 16980599019) (lf 125906229436549))) (node (node (lf 10537279629) (lf 12953460905) (lf 123710025195735) (lf 3375413)) (node (lf 118209782145171) (lf 101717107875993) (lf 7047258185) (lf 3539327)) (node (lf 53330676293657) (lf 106115691405471) (lf 1153051262549885104) (lf 53330676293657)) (node (lf 1035923583082487970) (lf 13758931085) (lf 9445872513899808129212) (lf 1035923583082487970))) (node (node (lf 3288604689) (lf 3959840787) (lf 123710025113761) (lf 3440961)) (node (lf 828750302635262088) (lf 9224227824150620029098) (lf 7315742763) (lf 109962437656616)) (node (lf 123708011454617) (lf 9371810785588483047582) (lf 2056403) (lf 123708011454617)) (node (lf 8560118009301034107016) (lf 1522266157846519826) (lf 9445881518900173848766) (lf 8560118009301034107016)))) (node (node (node (lf 4630585349) (lf 1062952877965000844) (lf 6376087635) (lf 3326211)) (node (lf 1220629) (lf 9002857885867424759956) (lf 13134550210374361710628) (lf 3514795)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 2072813) (lf 125357211287616)) (node (lf 125905424130211) (lf 112163609419908) (lf 17114783927) (lf 125905424130211))) (node (node (lf 13745036271621) (lf 16040452263) (lf 139103053766813) (lf 3162395)) (node (lf 810733704834072708) (lf 105015642742935) (lf 135805189808295) (lf 3219847)) (node (lf 12819095707) (lf 35738356244511) (lf 140203773452463) (lf 125358687682646)) (node (lf 10846928735012546469922) (lf 876635) (lf 17114816731) (lf 10846928735012546469922))) (node (node (lf 918820095555379332) (lf 1581233) (lf 123710025162911) (lf 3522869)) (node (lf 1677910037) (lf 106115288604825) (lf 128108608659657) (lf 109961363914776)) (node (lf 123705863954589) (lf 140200686117047) (lf 811059) (lf 123705863954589)) (node (lf 10920940892388331929636) (lf 8707854109071898083468) (lf 14093884496544902529118) (lf 10920940892388331929636))) (node (node (lf 14026940557) (lf 12148170899) (lf 1013431976714698912) (lf 3178821)) (node (lf 102815008792731) (lf 9224227823600260169882) (lf 16040943787) (lf 100067638165556)) (node (lf 8265006124671490523280) (lf 1441187619047702576) (lf 1728691) (lf 8265006124671490523280)) (node (lf 12550791339) (lf 1761367) (lf 141304359002305) (lf 12550791339)))) (node (node (node (lf 4630814725) (lf 3288719403) (lf 14832853147) (lf 3482023)) (node (lf 29138736029701) (lf 1499191) (lf 9003074085041039229092) (lf 3359079)) (node (lf 8117414157133615890572) (lf 12953559221) (lf 15906676941) (lf 117661166649416)) (node (lf 12148088997) (lf 14362935495) (lf 966760) (lf 12148088997))) (node (node (lf 92919001325701) (lf 35737416572945) (lf 1135030266232520908) (lf 3440925)) (node (lf 10256777031044749778962) (lf 9076626847213796245654) (lf 9076843046387410583718) (lf 3441021)) (node (lf 14966841503) (lf 69823350956087) (lf 16040960209) (lf 139654889193596)) (node (lf 127004935774371) (lf 1925339) (lf 2072701) (lf 127004935774371))) (node (node (lf 1302673) (lf 11879653521) (lf 1144036915530088606) (lf 3522871)) (node (lf 84122774184073) (lf 94905178124558541550665770) (lf 128108608430249) (lf 100066027552796)) (node (lf 88521223381137) (lf 105015911309471) (lf 2007267) (lf 88521223381137)) (node (lf 101716168335497) (lf 123709085556937) (lf 141304358756543) (lf 101716168335497))) (node (node (lf 14027071633) (lf 12550824099) (lf 1153045214430625952) (lf 3260747)) (node (lf 981871590655615122) (lf 68723839311931) (lf 68726792429645) (lf 125356405981236)) (node (lf 11208532131) (lf 106115691421873) (lf 16443547829) (lf 11208532131)) (node (lf 102816082649251) (lf 1108003719927611542) (lf 17249050849) (lf 102816082649251))))))
set_option maxRecDepth 524288 in
private def p2449233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ec02c436386c60d9403244af87ce11da1bdc3190f96028c006819303f207fc17682f5066215b415481b3030d01660808058850f09ec3b8410d81f2043414341ff81ee043c25780648377005c007803500260054033806b00da02ec37e837506120be436f82cf0e7e0dec03281ff0f961c242d981f705ea03e400684e703750dee07b815301ce028c1bd87090b661f2c006871b83f20bd21bdc7b10ca2186c33687cb06f60cc419f871b05e10a1e143800c83ff1ec4328861b0cda1f2c1bd8331067e1c6c17782f103fe03e4006473f85f61c3238dc5b30b721cfa36fc37501da03ac0a980a302260be40068065032607d4257c2430421005e00780350022004c00a806700d601b405d8001095e005c3c786f88dbb099c18080388d3b0d343d5469981d61f2c3ac86990b661c6c0ac806503ee0d341764017801e00d4008801700260054033806b00da02ec00084af0d39111e22385da8d3b1a7438a44af8f0a0b3c25786dd0dbe1ec4328861b0cda0dd417c830905f61b9c37085b30f961f2403287b505de0bc40fc87648f9307dc17787b586620dea3c2c4af0dba0dd417c830905f61b9c37085b30eb31f2c07680eb0c7e1a66096808d00ca003412181930f6918fe17882f50c7304c43e444af806e1bf2083c24300c900de1838107006e0a3a143c193042100e60838287006f187431f4003895e041a000c0390de200dc36c8001017600d416a80030c1b02ac075400380061b92079c5af017b16c41e040018f7e00040018059817600d43c286e50fa603b2000c6fd0eb2194430d866d000603c4036806b006e016400a801300020dd41bd82f906120bec19880f30c72183431880bd017e0cfc1fb86e50e621c3439987430b660bc42fa843d0d311f5e1ac835b00c91f560f6817f03dd1f4e0b087148fa307040324759800600dc02c801500260004147828d05f609943ac80f28f9f07e410947cd84a6068c0f747cb850209fc00647c9846201923e3c19703d5000e01c80030de118f635e863c8f8b13ec2a447c38a1e127a3e0c2530a2e153a001c0030f7f00dc36c47bd833e1eee12981ee8f4715f4195829480071e8c001830700da01ac00a801306eb0a3c1ba86508f7316b42e447598f2a02f234cc5630b9912be3ac837c800700ec38e84e700050dd630d866d06f9000e01d80030e39083619983748007000c05d8015002e00d4007820d0df90a961ce859907fd083607882d5033e07bc152820d0e59125e2c48748854b03ac05281a503d6123c00682a5037e0e6c3978585098e120424b8699095d0a8e2d485c4841b04d42bf82a3052a083424f47a3806e1b643d187148377064c12181bb03d11ede0de827b057d1ed60dd81e48f4700ec3d1871c8f6716242cf47b184ca0a3224bc481098e125a1eac24f05ae1e440cf831f026a0f5414981830e891e8e05d8067002a004c00b80350f1e1a76273869c8f0f0d5c2cb85e88d3b0b5c12781ef03da1e1c3d1879f03861c1439782650902131c146869d092d1ebe2c487ad84ca0aa23c7c4e70f1d0f56108821307aa015a3c7c2d7049e1e3c0f747ab869e01923d2c1c10f4a0d4c2b5c56b05811ea611587a7826201923d2c35305711e8e07687a182b201923cfc249038207b230fc61f0ca91e7612480648f370b543a04797832a0a523c1c35105e1000e00182a08f03145c2e542a5875e0eb41e28398854715cc2ba8487001a029404a42a180721bc202dc51304ae0f9c301854e8007016402d80370072000c15082a3036601b4035803b002a004c01a82a50f061e5c36b86d309ce067c3c0479780260054035806d00b2016c01b803900060a8c1508783036600ec01a87970df60b540cf825303c91e5e273879705aa1bf23ccc59507f91e5e12981ec854b00dc36c8035006e00e40d9805900b6000c15287850f2e13142cf479783da093c38a47958c621adc31c479384ee029414b4791849e067c16881e48f1f067c37e478d8af614742e5478b834613940f44783860e1e0c14387898c9a19b23c3c1a30e591e1616b87148f070c1c1ba47598eb218f23c0c25303d11dfe1f383ae8efb0f9c23f469b8d661a6a354c2d305aa1bb2323c57d0e6118ce27282d5034e07aa0dbc25d0a99000e0018001017a06dc31986a90c8d1dee09c80fe8ef301741dc86290d6e19ea3b7c75706f91a5634b86948d8b1dbc362465f8c46197a3bbc6c70d891dd624184d9097504d613b82750019034e09a809101a51dce22285d68ee309f400646cb8d961976359865c8edf1b1c335476d8a26096410d80770a9d1c7e203871e8caf188c32b476b8d8e1ae23b4c4cd0e451ab635685588c5b013c10d461980ba18643164767809e020a3b2c0fd00191d8e0c181d08ec3144c0d6849e8ebf099c145475d8436085c0c082008eb71d5c1bc47598d7a19b23abc66d0d771af435d47558b0a167a34fc2d107091a6634c86c70d3d1d4e33587518d8e1962308c00500ba182c35b86288c1f0014308860e8d3b1954355869c8e9f099414546738c4619ca3a6c0050772183c358867c86430c842e5461d8c3a194a3a5c5a90b851d26263859e8c9b1af4328424180ba090431386b50c9906960ca81a500191d1e26e81c503d91d16052800c8e431c8439ac40308121c7a390c735080a1c823a1c72908061caa3a0c295052e029405681950019) (ReplayFast.packedGroup 6 0x1e9c19c86548d071e241bb46558f120de230ac6150ca90f761a0834300b906ee1ee81bb0d05111e2d58339088d12b62d584468417082c25644478b1a111a3c1c3250ecf145c00b471f864a0162325c6cb0bb107ce1fe83f107810016002864b03e51b6e07a8795017d1af61ce84b90d6f15cc1fc46b58946127c1e68396855b163c15441df83660ab405d80e703be03a2316c3190c591ace0fc876707811ac613284c10516193432d46af8d5e1c7c36b46af880a103c36d46ab87f60ff42cc83a0840b082410280328d4309a4135860e8d2f03dc1af82ec8d2316e43c142458622091412a869d00ca03dc176468784fe0bd2260c265055512f625e8567098119a60fe83c08cc700ac02b4645842e18ee28383c080070c6400146178cd2185a31bc6690c75001634880048c5f1ac432240118d6e0042305c6b70c1518ae35a86368ab31acc2ac46218d7a198a038c69700e1008634b80208c2b1aac35045598d5e15621f7c68707dd01c6317807080bb18ac02e40218c420082002c6150009185e30b80048fa30b3c3e8400384f2000a3f0c5850e91128626c84a08dbb143436e47cd89c61f323cfc2cb0f3d016e270805a8c67012c31947618afe1d823b1c4dd0fc1107e11787628223044420f47a98b320e7425c475f873a1d7a0b9c00502e618c2363c26b04d2063c307460b8c16001201ec03d03c919d626887b28ccf19d433346a389a2167a330c6c70cc119e603e87a88a0303dc40d44958aae12521dcc3b90cf21ad435185008d5b1b1c356481b84b2091c032481983f20bba3b3c5bb05dd1a9602387668cf70ee4293867b0d6e1a9240bc2e9042120562ce80d1057915c62b885ea90270f441e982169023032c1fd480f809603ba406c2790ca70c642dd81fd05dd01ae0358652901714ac2f44809878e0f442a546418a26129a313c5fb0a5e151a2b4c05d0c4e1ad432045358a26068c25344018a6a17a21fdc3fb0ad21002403c5a30b890bce2cc839d08010bb6179857105d901ae03582a28ecf0fac3b34805809e045a401c5190a95200626d852f0a99187e16b838c83af075c30f828c8fff03141fe44a18346120c25047d1857a0aec06387d08ffb070415d47eb8b461faa3fdc54d0a9e0f4427983c08ff30cc429185d88fef107420d83f88e23160c38847f5809603b23f9c3cb078e0e9a3b9c5230ee51da61aa835300c91bce3b484d309961bca3b4c7690ddd1e7612d879c8fe30d9c1b480648bdf032c07645ed8bde15942f647ef8ab6179a253c4a70abe1282221c4e10939110622183bb0881189602186248fdb120c3ee47eb8ca601ac2e247e98906121429c47e78af606a424f47e5832607e410847e383f2061a3f0c55b0abe070c29884ba8fbf168c2ed46078d6a181c00247dd8b2614bc25c47db8aca156c28a85c88f4b0b2c3d247d987fe10041f8845c8fa7093c1c247c98b521efe21785c48f6b0b4414946818d020ee23d8c75306f11eae139831505351e9e13382fb05150c0604e830105151e6e15f82bd046a1e9a151c30305451d2e17f874a8ebf012c1d6464986061d7a30fc61f0c911e3e18f82948c6b16b439946238c4618d2314c62900b912b61e2854e89031204256478587c2153a3b8c1c505751dae0d6829a8ecb135424f40cf819e0afa3acc2fd0e7919f633e83b88e7b051c1bc472581960ffa389c0cb05791c462c2873c8e1715b42ae84e5093d1c0e06582cf05791bee26c849e8dcf09742a740e181c20792345c4e70a9d19fe06582a48c271a2c1dc86130cfd1b8e02a821a8dc308bc0c182008dbf0e5425146dd863607f410c4699835207ac24f84a3079a009c1cb459181960afa14ec4830b320e7426b84be836b16440da82a885270a4c2b1829c8993166c39741d7899206d40eb465980b2172c1e580f2883f023420f80fe8ca305ac12d82d7071518960d481ea8c3704cc306c07d00c9182606483fc8ba714142a245cf8a52122425c44ab889e0fc41fc43d5818e01921bdc33f06ed0a863b58660849b12ac2ec424384c20934032422d87d60192106c5830b3d07fe03e822d00c906ee3048679077105de13382fb051105ce35b860a826b0e8c26f839e821b168c2e1406b8d661afa02cc0170b9a141428a80bc807705cc02f8176807316ac16f40378aa615542ed40358bfe1caa00bc5cf0aba174a00ac5550b89000600082a08007000c03280f706be0bc2001c1f70005004e243849e802319ec1dc400180021efa007c31505e1000e1ae82ee800302ec0338035001e005416a8001000602ac3e980e480070f5438a4001802a0b5405d80350c1a00d405d801500ce003c00082f905aa000c09a879b0aba15f437382ff0eb21b82001c2f905fa0c2c16a81350f3615742be87590e210006000806d00d6004c00880030dc9005600080bb00da01ac01d8067002a004c0088035001e005c37d80370e260b5c01c86e302c20394051800d049e064c3ea81e5098a06f43d9870280731b74385871305ae03b40ac80650f4a1c0c132803905f20c3434c4037806e1b8c02c82cf0e061ec4328861b0cda06ec385864f0c4a1964132858906ea0be418487250b660dec08680e683770bec106405980b21c2c1ba87cb05f20c2439285b3021a0394051800d03f2064c0ff82f4821b1f2c0a9863f00ca090c0fb810c80b30bec1ba4017802e)) (q (ReplayFast.packedGroup 6 0x242b981f9048a1f8e10786448f971ccc39dc6990e591c261e8811a8deb00242b9885f063200242b981f9041e066c10c821703261cec37a881b0d2e1c2239dc5b304fd1bde3d986f68e131cec33a87088d331344106420f801215cc18c8055041e1a62285c1bf0fc5123612f87e48337066c11a821884ff09fc0fc831905de0bd409b820f001215cc40d8644846b142c3e5420f83f200242b9831904fe015402783c10d3a0d8c24686870b7604dc001836f046a08e410784f8913b1484286c50d0781191610b85190c891f2e28f83c086eb02740a383748b9b172c1e885cc8e370d1415640158c9a1aec00a828a814302843504573863203ec2de87cb0e3512962b98561094a127c272839691370d3417648998a9a0f242a3489780a6086a44ac5db0452175a405c5b510151a1e2dd86869093140c24f47ff8b7a03ec178460f87e61ffa2b4c3091091063e09d82bb030e08c41b6418b831e062c30741518ad205423f1c27f0916064c3f1478f8b1e1e3a449c5330a8d217e28c863a90b307f4283852909f1211e12988588ae3165c2b847738b321dca359c323108d169e2dd85a68d3309fc35946258c4a1a623e4c3050f9115c61b4857090b7146442f430189ae216a128c267060100f6128803c8087139402148558b2a2152392c59d0e491d9624187648f8715ec3e1481f8906207a221c5110885033e2ce80ce90c7136c43148658a1e21923c1c6010f050b062dd82c08cc70f3c3314891846208e427c488f83ee0bba446c41b08bd1ec60fe82f48f5b1ec43d6488b8a1a005a444c5670ab6127a41dc1c50b3620ea01ec1a10079189627286249077136441d48878a12172a40ac769102a0192442c27903820d7415d47d3864a1f4a441c31901f2047209dc2bf02760aea440c5b906c217a243fc1e7004a07b243ec1a103dd17760e284bb05760afc09d85dc8ee70e743d4877307f114962c583410a4a1762021c0430f2f06a40f7427584ea1e5a256c345095921ee194829289e713cc29c4879809607ba43bc04903dd21d62448529098519de13d81c9057d008e074802301d9183601383988c0f09ec00641b1800e002c0d8407b83ce01ec0f545a7877e13dc17a809101fd15ae04e86d8819f09f4067400f84e6003a15cc56b057104b6096860c858316f41e04235846208d40c3425b85ae096c124876900ca031c160442d885a169a1c7c6070cee0e3a439c1b303d121c616780c701d921be1678746825f03bc09780ea8c5f18bc02e486d838a166c16782ba90d7133c2cf4491851212442cf48698bfe1f0204dc09b0515219e0c6860e90cb1354241857b093920ce26a883290bb059442e48638a5212243d448618a52122425d485f84a61b8a42ec15500c9216e241829d0c6e1ea242cc5130346128410d885780560f3c1cb46598af61962116c80110a608b20ffc3570b2e0e1c1c2857103fd1fb626a87ec90ab11542fc85e690a714bc2c985e7027e17a2428c585109f13342cf484d84ca0a2219ec2530a8d0cee19d833d0481212e2ec86cb055d192e2c784bf097206cc291864b0f59169e2d385c490930a3c144809f0d4115c609781330ae1211e0b281550ed220fa363c28f0d8e0a2a422c023005a07aa100c21b042213d410045dd8bba08e41b648438ae6159c3924841821a0cfc3ad45718ae20af241fc243070920f61e583988fb30fec1ff87d90aee04fc40a40b9893a00c41cb40b38166001c05c46598a1e172c32c856d093920ee24184be8f87138c3e145598ab21afa146c1910519206613f881890070a0407c82f084bf097c083478f84ca0cfc15547398aaa1762393c2bb057a072c1ea471184e20b2415f43e584b20f94401468184ae0c8c1c4464184ae0c7c1c64637846e0732314c1ad0c8112be2438760817b0b7c17084ef01ea18dc340405b8e1a1e3c26684d309a2131405e883b0db21bf4396871d0e5e103439587270e22016c399840d0e5616a438a862906721b3c257472787ce17e429785130a891c462c085830b0e1c44393873909060f9c1ce84b909560e9c2948391078120ee3c78839899a134426288390e5912be0a784ae907320cc3974837866217b241ac5230bad20ce24187608a5b14b42a5478f8db21e3c206872b0b3e101c2c184790e5211543994337866e20cc1bc40a7815e029c006483382460b8240ec52b0b6a179a11ec23d06820dda3c7c8330db119262bf81ad0f1d18a618182670ce6195c19a868d103a192414486290132027c0c5860a9067167c206858310631cac2fc8732903b08fc0a6837c8efb103c38e46138c2610c22fac48309ae127a05ec6f1017a1cc22e8c2c50f29111e0a6805c817b1b6405e86d9081e103438e877d0e55053e22285da817b1c342fa84c509a2134c266872d0e3a1cbc01a857b0a1e120c40f86010be61c543998339029e160c2d580bd05f20de43358777088e176439485230f5102f62bd881d017a17422fac5f5105f083439945f58bea20b6206872a905715ec28785c89053162437b482785fa20960a583788d1b051419b8378866b08f419a837682e71a3422640c182e60302093c1270252176a1a4c5ab08920d22411c1ab0525195617d86548d8b1b141bc48218cda0dda1a4c3490bb5110e1c88442903f0e4426b849c903b16bc28485d08eb30ce43ac4795871a0e1c1aa82428cab) (ReplayFast.packedGroup 6 0x23c3a182cf01960d743db823c811f029406180ea80331cac38a80a1057e0062021c52302690066047874301420b3c2ce80cb06ba11240ca80970742012c07681410e5e1bf43728731016e10bc32a872d0e1a0064021408f8142023c15fc743038a166c16780cb057d023e047857b016e1cb224dc4030e510656167835d01460652047c08f06db16743a1412f89ce128a047c08f016f1d24397408f814204bc350808f07461cd402582cf09ca1f1c1d783ad072a003414380c301da01fc3cd408f859e0d7439682cf0096032c0768043011e0db2021c2cf0096032c07682bd057215dc14381c107fa186c021408f89ca0b3c02580cb01da09e42d987030f3619e403f804303de0ec405b849b011e15e2350c0a1059e18f61d084490e4104be05082cf0c7a012c350812f032a1cd62018736832b0b3c065835d0f6e0652097c2cf00961a8427287c7001a02a4097887e8d43030c05180ea8c7b028416783a108921cd2251c3eb075d112606587d881430284395423f859209c406581cf0cee029411ec0ad0019026e3398657013502863a1840906be032c397859f098a167438e88a3054a0e7443185610b1a128a04dc307047a0284135809a847b08f43a28379047e0df21aec59d01961f640e780eb06ba0e821afc8510de10d760208286839f167406580eb01d201e43cd410984f2073a00cc30702960cc41af835d06f20194335866d00ce1ddc31e864d02120a2c14780190aaa00dc350852508920172452c46506f122560c9825f03c90db609888ab06d921fe12f8042908702b414c47dd808a057c072415382a622d2161c6b90d86198433982c28f47206c10d43358b6622ca161c5ab04ce0bec38c8335066e054419c806f06ed073e16181ce8f33143c270849e85870b0c0c182ee839f0b0c177822f039d08fe11f83dc8e8b050c0a4805c8143062c05082888cef166c33b46838f4606ac0cc87450d051e1e44a867b0bad18960518195815200320c7c2c7038a09c42458195031d163624588ae8adf1ccc2c687288a5f14bc43f409581f202522a8c5630aea071431282868a5f16242a887dd0e0a1e1c452845501961e642b7852e8fbb1d0c2a885890e0a1cac45e8787073a210c3ee48bf865e1b9245ec4090e3915462a886d8908b01143b442bf89ba211415f48bb84b2000a303c2cf038a211445d42bf819e181c15f48bb850e0afa45cc2cf038a0ae212dc1c504b510062da840084c309842a748038b72200a3d0c16b0f410cf626e833c916f16dc22d85e6916b057c032476f82961dbc3c448b38636172a458c25f0e8d1a9629b813484b309640af86a4810315140408546915f072425f48ad8fe21f423e3c1bd0f8d22ae03081748e4f1fc439348a9808e0192422c03f059e071415c82bf105a211433c80e48c4b136431248a7807e008c0758679005a079243fc5850e5d04d626181350975215638a83090e611cfe39f8714905b071443f8286903f0d8413c82c28f7f0fcc2bc45518aa220b43c385890f7e16142fe88a508aa22142f647bf86ae1c122c0c57b0f7d128e1ce84d709060fc41f9800d07820e5440f83c9094600941d5452f8a5e21522a8c715081e1c743c3882d0b020c242c28551114a11542fc83e708ea11f421581410b8a1b0c339837d04762006400872e8b0317e439885850b0216b44528455112d22962c38728912f179c442c52f0e5d2096412872e90b314bc26d8544904b1ca41ce87ec8fbb136c3ee482184f215e23f5c51507c215123c3c5830e6507fe0ff87868fcb1cac21e86e48fc70cc42f547c38a5e12ea3c6c7310dca16b4197878c8f7f0c943c047898aa21efa28fc51f04351dae3f582888e3712242dd88588e330ce417d83788e2f0ccc1bb47038b3a09e43814713898a0832384c0af0e03014c08e46f986521be237fc57f0ed50286050828e8df302ac34146f7815a0a4a376c18303991bae0d387c28d6f13343d9469781860afa341c27105920a5a322c59d0e2515ce18388248aa715fc0d687aa8a031adc261448d889a175a175c1a1112d0ab60cf87b484ff09b438d42458ab6172a107c3090219075e132833f0559066e241864a82770b1c14a4117827622140324015802a19142858553063200242b981f9041e066c0eb81170dfe134437441d78c8a229418c81f9041e154c37b81178332075a00ac31903f2083c2a980150d2e0baa00ac553063207e41078015048a09fa00ac553063207e410785010d0619e400a8193091a086407b8708802b140418c820f03f21bd42a980150d0619e411d83310dda1bac40d851901ee086408b8199012e1ba418483770d0f1e243a7468383f209fa280c553063207e410782ed01ee0bae40d827e802b07e418c87e3002a1404176427f8a32085a00ac553063207e4107801503af146410c40158cf208ec19886f5063200242b981f9041e066c0c4819904fe0bac08d81170856025c00a86f90e2e1c64380826503ad005637e8309002a20822a9c319001215cc0fc820f07821a1c07b85531036085a2a9c0090ae618ea157c0ab05250a9e1578553054d19163f286f5041e07e40048573063209fc32285bb0476206c1e080f70a320bb410c83310cf2062408b80970e2a0c24341828e914b0c640fc869710361f8e0fc8319001215cc3f148a38de22286268872c913f1ecc38247e58632))) (q (q (ReplayFast.packedGroup 6 0xbc2343c1bd1129182e0e186a48947138425144b382da1e8400c40d781ae036406d860a81af12cc1bc80d70d0d041e288854e80f701ec08381e68d8f0ccc3e48757054d12de0cb81e689670de43a984c089270644433407d858e01f2224c75d009e019208ec11d00e60462210c42108bd0d261f5868a84df165c03287f10a6e17a2098c13106d503d613780f4865b1444270854485b71d6c2e1413b84e2067c09d429785360b6c14b418f88461dea057c0af031d06be0d7829a84eb0b1c224423f8b761ec207cc88300aa03e205cc0b9093d05462d186c30d9e043413a85d882870e44363404380861b943848143087a118401a823e82871cec37880430dca1b641b9814310aa02fc37e41438e621cec37880430dca1cb436c83490e1211842c180bf0dfa167c0a1870502a2193435d884d032b124c08641438b3e131c267872f0e3a012c0a140438db20d24384873b00861bc439685830b3e1314267886907ce1c720a1c2cf0db622c2021c6f10e5a160c39885a30616094c0ca86fd0b3e131426384cf0e5e1c74025832d073a21bc3828143109a062424981e9041e12dc25980430d7106563788583029221ac38e414985aa139c38141438c9e18743a887770cde160c1bb83790292050c0ca824086930cc419f87050db20ce4386872d0e12160c1a487010db11c262c185d506e6006436c43498b3e09e41a488a28e07012c3de47018b061c042cf4173802205cc3c3470184f2131c26884cf0e4621b437746ff84e20b2432242db833e0b6a37bc01501f2003237ac0970e9d1b1e28884a683170c240c54655828e027432a418b8ad2062c04c86c68ddb005405346dd890a212236dc15b10e11b2e2d183090a5e026c36186cf041e171421685d90d7b0f0c358c4ed0771142624184d50eca127428486a1806200320a8c3090a5e19b432d86c906f60de43d7806f044205421a4c2cf00961c0c18e8348853302b40d782988c7b030c07446378b061d222cdc2c7063905460a88125024e1554155412986f20ddc037812882eb166c0ba419b8b1e066a303c59b0c0d13662cb88ac8793137c3af43c7878e0f2400b40438a5e010a051c52f014505d626c81748c6714bc3d6419b868a066a318c30b0edd181e26c860686eb0c1c1ba405b83a6016a305c52f0d61096e2cd825a8bbb166c39344a587761292179c2c905e50a562bf8294825f01240974135862a04d207cc31901f1164618587888b1b0ca438444c18a5e130204ac57b0129004e2bf80128ae7165445b45398b2e207a200c593080114262cd858c855b0c7c156422f845e1bb2280c04503c909ae135828a81a3034403240bf85aa02fa26bc59d0b210cd628b8334825304a40a84447828a111a240c17d037103e607c85bb07811126273825f083207040f3441989ce097c43b806486db166435e435d808a03ba1a4c3a3065b139c3bf40bf833e02fa18ec59b0ee10bce13880c30f26156c15e4013833a004a157c2210446212a149c6ff0aea1d8213fc015014e154a13ac5230f8908ce40983d3101208cc3ae424d87a2086a0ebc2330a7105d624185510bb9048600c8117881a1b6205fc0ab10f502de249859e803300643994043867e1d443bb81d70bb206cc02140a3867e1d443bb824d03ad00ce16a857d0065006600c872a811f09dc0528298806f121428487e680670c5c13987408033028c00c80330e0a1c5419f873101d61b9404782f9061200dc37e408f8b460cfc04785c508c6119c36287de811f1ae436187770ce622943ef407d833e0a4a01bc2d5033e0aba019c0b70b7e028c38a833f08121d0c38e80330c8e069419683170dca1c342d588270cd61d443bb827f0bb606cc2228633006e1cb43f0872e8067028c204871d0096100c38a80b7067e035437e807d0dca00cc17c831d011e1c3203ec33f01aa04040a583070ae61eb4335866d03661d44326878f109a1d3c3d980bb010a062400d8179012e1314073860b03d218c403e80bf024205d2019c6fd0146102438e804b08061c5405b833f01aa1b94019870d0e7e023e13a864f0cd61ecc0bb87190e2e13140c48465047621cc0cd403388121c743a180a3011e012c2df86f5001a18940d0805300661b741c983c101f610dc08b42bf898e120213ac2fb0b56099419f87510cc21ddc3c782e10692176c04484190db5069616a82750f2600340d286f6852b0b540d382948147028c395413785de04dc17a42a782960c2c1bc40eb829610bc0754281872a129a11fc32f0ecd04de09b80fe847b02b4411419b8b5609fc36585da81f30a0407c87b10781028e0518714832b08841118739055104d60cc87ce81471bc40518195106604d201bc7770ea200da0cac8510e5d00de1ce82f3017600da0c7c1ab0535028e3a186f1014602dc09a8851067e102437e87310e5e1c742d18599073a135c0cd40a38de20064204871d10a21cbc05181359146167a051c57b014500de2cc82a7055606cc2aa80370bb211142918500822f02a438040a3873a166426b848301421e62047c0a3011d03ae185875b100d02de00c8704811f0a04062808e814312fc25c817f0c6d025628e8334811f0fcc04a40198e66006413880a1059e023c01f8045016e166c0e28711022e030c0c7800c816f0db405082cf011e012c31e408f8032023c11f8742811f0db405082cf0032) (ReplayFast.packedGroup 6 0x12be27184ae8f270fa40b8847c8f1f0e741d3408f834e023a3c4c45700ca22a41f483ae8f0311e403f84748e570f9c2a741ff858a07fa1d6c3af075a0f141e0460580ca090c298854c8c0705bc23f42a18b520a82157c58f055d038616b80e0844f0b5c11342fd859a0bf2187c2d7061d042e166810a83730b2c0dc432d87c20cb2259c061096514d6271853482431804090446188c2181221fc461087d00ee230803a88bb118422e444188c2110223ec47d0e5511de23b872a88f711ec395447988f21caa23ac4750e5511fe23f872a82db05b4395417182e21caa0abc1570e55056e0ad872a82bb0574395444f889e1caa21ac4350e5510ce219872a82df05bc395447188e21caa1f6c3ed0e5511be237872a88e711cc39543e987d21caa1f3c3e70e5511b6236872a88d711ac395445788ae1caa22cc4590e55114e229872a88a31144395445588aa1caa1f1c3e30e5510ee21d872a887310e439543df87be1caa2fcc5f90e55058e0b1872a82cf059c395443d887a1caa2ffc6030e5517f62fe872a82d305a439545d38a52174a090c5f30bfe04823bfc569073a12fa090c72b0a5e04823a3c3110e8d1a7e1f0873a8a03134c106434d862209540aa885d04860d341c240e18f42070407087a4844f089c280420180e6080208ec24f063e1a7a08cc11d0c7e04623bdc3190c5a0d8c4014775846e074236fc4e710f11b6e37082148d2f09f434b45918b22167a058c48b037e1b6a005c009001602c43da44ab837e12aa1aec4e50dbd0c3e0b5835c82f70c3c0bd415382a603923b9c04503dd1d7e2c988850bd10bf6397875e844b06ac11240c5873a03120d7c2fd0e2d02b605681ae8ee3143c3654299859209c414c476f890e1baa3b3c5af091214a427c47658b2e22021b5c4c70b7502062f485e70a8e020409f836304561fc41b547638d3a0bc23afc75b070a0d4c3d04227908a089a3aec76907151d6e16687948eaf15ec443438385ae0e0c3ce8753818e0ae23a6c2ef03ee019215dc7f905751d1e12a817b0e5f056412144a9861a1d3a1edc4a907b5075e25481d684d709ac397460b8c161cba22dc45b0e5d12ae255872e844f089c39746db8db61cba352c6a50e5d09be137872e8b9f173c397436d86da1cba284c5090e5d166e2cd872e863b0c74397474590761cba0bac1750e5d042625481088143028439746778cee1cba12dc25b0e5d17762ee872e8e871dd439745518aa21cba19ec33d0e5d1d0645c872e88031004397473b90b21cba1e4c3c90e5d181e303872e8e371c6c397450b8a161cba39cc7730e5d19fe33f872e8e6f21d4397473590661cba393c8470e5d192e325872e845b08b439746fb8f521cba180c3010e5d1bde431872e8de7218439746cb8eca1cba348c8650e5d1a16429872e8c871fb439745f58bea1cba313c6270e5d18be3b1872e8b3312a437944a189421cba14ec29d0e5d0a96152872e838f071c39741cb83961cba0e1c1c30e5d12d625a872e837f06fc39741c983921cba1cec39d0e5d14c6298872e8a6f14dc39745298a521cba245c48b0e5d07160e2872e8b27164c39745698b321cba26ec4dd0e5d13a625484e889b7136c397441f8952107a0e8c4a903a1130e261872e897b12f439744bb89761cba25fc4bf0e5d12e625c872e896312c4397448989121cba241c4830e5d0e8e25483a2874312a41d045018e8e1cba26ac4d50e5d13ce139830f0d210c862be832089e3140c2a2428d813e0a3225bc5650ab60d1e3008780848f1a64365410f823e046402a80530ad102de1238892813b027429780b7051d00163d3817706720012059c11f016613c2085c04b019617bc3d287a0800b16ac00240b580960b5c0f740b38166042c04680f7021e02d4121802d102e0e22085c10b068d09561c6838704aa1a72181c26706060a220cac52f032a167a1edc3eb00c2139c2a684f306910b9601f8796855306f425b418b84ce0b9202ec24103160172112c0ad053507562f987b883730e341c383550f3905f60a5830706f90416167827b037a140426c4103859e030c13e87dd09b101c62d482ff066609b42c4859f09021b0c2e285c30786000432d87510c4219ac17082df06f2004620a84ef08ce040c30940018b520bfc2c4859f09021b0c2e185c507860ccc13682ab0552164433586710cc20b8416f812b01121054112817d09de02f43a680110ef21b1c08181050c861a1400081b909a607541ed80708b230ccc136858905520aac17f871706f208840ea806f024a0902240c33304da1624339865f0cce1c5c1bc82a905be0cdc110806f03aa18bc24042a185c20a842e1456981f61bda278c319068e046a26fc5910b3d124e249856885271384149426b89b614a42a34099813209aa255c04b09be07aa22dc4830df50f3e29780b6803314bc1f883f90956116c00c428189ca0a02015c02b079e0e62113c4dd105a0c72062c3f3018a0ffa0bdc38d070a05ac34e408782d60e32002c227003600e417085d909e205ec04380048e4706cc3d742318bd208c427c472183121eea388c4e10cb1080e178820305ed16962d284fd0b811c261f5854c832b193c35c819505111c0e2ae8563069a223a1a3c31910ba07dc44d4227868e0b7c11385d88e0314bc35146db89ba1a962c987c28b7714bc2cf41378b7604da103c2f7040e)) (q (ReplayFast.packedGroup 6 0x14c07f4109831e067c3d44093827209cc18a85b90126024403083630e9902462f2809081270c540cc81ab001a067c0c785df114617e420686d905e6227a048c3150b7209cc178818f1032178402881ab001a024c048810880a30c542dc827305e2108c09c82ef03fa0f040fb806500a2217c3d14109862a067c451889f0b7209cc08482bd0a720a44258857880c3063c2dc872d0eca1c1403085e9092e164a030c7650e0a0184139818f0bc604b639685b90f66228c26384cf025a08b438e43178e62191c2e585cd0a19063e13f8553011a063a093c7310a2e049a171c4070efa103439483e7089e11d2093c1270e62053c02180170b92191c37e832f0dca195418d870c824f1cc42d8889d002e22fc39885b30e1a16c42d0814f0086049c32a86fc829f03cc41541278b061cc444e8017062e191c38685c9067203cc2d78043078203543ac81170cd60f8c3bb814f08e9048e19f80d681eb168c2c1871505ee04342e283c301ea19ac3bb87df0bb213b4231861281eb0f0c2d1858306f20ddc03780f50bb2049c27682230ef103d61e186cf0cce119c21886130d1213bc31582e305be048c07a42f78b46160c38a86b90d861ddc33985d906f20ddc2cf812700de088c002824084b30f9c1d7424787da11f2102c5ed0b2e1fc42f3881d07ca16dc1e0420389ce1caa0e5c597020a0b3c0f7803f008a00343f8827d0fa104b612f83650be204e410140f9861a10bc3b540af862209541c281710d39026e264871280a7005418c8273014e026c08780f9001a06ac057858d00a6157407b81cb025a086c10883cd03ee081403c8064825b19e4447812c83970c641e086690ca619e410841c78a5e167c0e380430e5a148c26284cf098e228c38e8253081a101c1f387290a920db437b8519089e0f020e3c3730a4616fc29785d50a26167c26280050de214d412981a30a92151c1e2846107ce11cc1f6871d072e1df42658405005e009c36c86cb0e52039c317818b819201920c0c77d0db104662c180050b3d026e2de80fb023101562198439078100162ea8163099a074c451848309a61c7402a8443048e0f0438a84c5038e0f9c0e5873103161754002810d09f6127c24e809b06620cfc19c87050e1a132413c85bd084a15e417b83f50301026e26284cd03a6228c24184d30e3a015422181c707ce072c3988715031617540028807085604341e184fb048e0f0420885a309a2160c1eb854902a214c4339837902821acc3b080650dfa096404d86e487af08ec1bb866b0eee1ac42ec42478e2a13340e988a3098a120c269871d00aa110c0e383e703961cc40c585a30b06175427586f70a52140c39485490476091c21582c30db2001408683c307ae0ddc33587770bb2176c222844b08ee19ec0ad816d043a01921ebc3390e361c32161c5d50f59091e38a84cd03a6228c262848309a61c7402a8443038e0f9c0e58731031617544038005040f101c36c41cb81e600d441585d308660f020e3c1cb038d062e184818a839713340e988a3031613340e988a30906134c38e80550886100c39486f7073a15a400c83c080ab134c38e81d3114613342ea855b0ac215fc37e8055038e100c394839d054a00641fc80c908b9071e2ea81638f5a1b6202ac71503a6228c2bf86fd0af61cc42ad84cd0906134c38e84c50baa1eb436c805502b6058c0b686e500ca091c298833f0976072c382400583a6131426688a3038e120c1f385a3088600140c5c7350df9001636186570d721ddc33084cd03a6228c24187150b060a0c04d80050dca058c38d83c1086a16f43598477084211142ed833f0e0a1324410418183021a8202ac1d3098a1334399858307ce0fec38a85bf10aa081c37281c709061eb42ae8055031610ac21a880707820b0c294850309f219a4386418b8e66160c26683e70e2a16fc42a8207098a168c3d68477088a0f5c0c5880687af157437285830d720b0c3bb870d0bb60cfc45d870483170f9c23b855d0ac61b942df88550b46043427d83c307ae1b3c333818b0c2613ac12c83c10d66019440d85310a91062e20884150782117c29484f9027e04e42a481f10316080c38643d7888a157438a85db067e0ce438288bb0e19081e2d1809b0d861b3c086842d100e0f0c2158477088a175c276878680ab15742b183e7077614441c880550dca026c12386c306620ce4403870d085611dc1eb845f0272081a02ac43b00aa0f5a1fdc3e702de17fc23f847d0836095c3fd41c7838e032c14e839d07f6072c3c441c789b60f9c37b8569073a1e3c14e8301075e0e440e383c111521fdc0ad86b28c1b0f9c26d839d0c0a1e3c23f83af0fe61832302c5ff02e2057430247ad881a101c3e587330efa1ca41068851098a15a41ce83e70dee1e3c1c883c107e2113c1fc47a98e661e66451820c8f2f10d437244f18a5213c232cc593112d18d63f785ca8b1717e411d881b06ee116441b420b880e1ca2079c20b01e614760d686fc841716bc2d883c10a3a03cc2c5812109aa1a4410586588b17162c31a475b8b3e1a06265871c8b17162c42786808e7f0f8c23f4713838a1d0a340c6f1034603ca2ccc5990b3d00162c186fd0e1a099c39f80048a37103c36c40f38af618d4079851b0ada1c4c24f42fd85fa1d6a059c0b30d02013c34e46b388a611da213c6b30f29109621284270af1) (ReplayFast.packedGroup 6 0x1c5417f85c30d8619cc35c875101e2074c42881190e6a0004399872d11461c1444280eb0b3e08141e0858708021ca4198807c81eb00ec07880290de2095c18f80b10e62003c38685a9022a0e342e8838902720b4c382833108561b6413685c10d721d440da80f50f5a13143134115825a00ec07880290de2095c18f80b10e62003c38685a90dca0c142e186b90d7e198434d8115070a03d44288735114504561988113035606b4451811500e6015a089c21b042601cc31c402984ae0c7c0cf82d1055a086c320802900e6044c02b4139871a0b4c02d412d82d2058408b41158436085c0c481ad03e21cb424a82de81eb0b1444f40f18076045407884c5017d03c6007870d01621cc401d80f10a9e03d42a5411587c222f41f140f58eaa1314442882e81e316a4129825710361bc438a82ff10a2170c2cf87b30d86160c2c387050ce61ccc3948369110a1bfc08b858a817f02fc396857f035a1b2c31484cb07221c7205fc48f099e228c38e82530f0902c601d832b0afa172c07985af0b620f041e380b1098a1f0445140b1865600ec2be85cb002e16bc2d883c10872024608b85bf0122227a01dc03b0a2e1cc2048c2710e620cac32382c90d0500ee289803a80fb09c422a81170592073c05582a70dc900ee01d870510be104439680910e6616dc0788715017e1b9419480eb0de201f405387e1016103ae26880ea81e30c7c0ff40bf801e1c34182885f082200ec38280910e6616a42e186c30ce602fc37888a301d721442cf88850b0e15cc39440bf90be067c1298597017e1b640e580d3898a1d5426e40bf8b6e103402884510fc50246396800f0e1a02440808305021a1b0c33986990de2002c38a804306720142005c253033e0c7c17e85d1023a002c3b4835304010246007870d0dca016438a82ff067203d202cc329058a109a01dc72d007619d4378403b8e5a00ec3998059022e01860a488bc80b3217c2db8451092e196201dc85f0076016436c804305aa1c540b7864080b3217c2c4872d0b3e101c3be82e3098e1ca4029c569073a1fda01dc00f0e1a00ec37280bf022d00ee1a2858904da16fc08083050f92110415086b901e21ddc25687df0e5211141f884290aba103436c8043034a0c7c38a400f801e00ec38a80530db2095c3d686f105a21034057405385a61d1a01dc059001e1ccc106803b001e1ccc030871b00861cb413983151146133c0cf82530e3a0244372805310b60f0420684348123168c1858147081a080c27d82db10820cc42cd870480c3168c1b983150afe06b413f86e506160464378813b08b6069438284fb0db20cfc0a382da807700ec02cc7310c8e0cd201dc00f0e6600ec2bf86370e590146185873c8077003c3998373062a01640cf813b0f561c14376833f0dca0c2c07582f70076014202cc37302321bc2028c253034a080c0c0403b89f6145c398830b0219003e00785b90cb200ec2f585950e52156c1af8315034a081a01dc3150b72003c32c858506c60d8438286b70de2067c2cf84c5098e1db4396400f862a014402c85b904e600ec228800f06c6024411f812c80b30144030871504e60c5439981190de2067c02c855d0afe0bd4007804303ee04fc1b782c708321df202cc06100a200ec08c86f1033e01641398315047e069436c84070efa1ca422784570782097c1ef847f07a6093202cc0610e2a014413983150266034c02c833105e20bb42dc82c103ee1ccc032861b067e01cc382813b022a1e6202cc05900c21c5401d846d00a61b941858141088a04e439986c5012504e601d8273062a014411f85b90122114431f812d87ca0f0208ac1ad0a3d034e02c80610e2a00ec23680530dca0c2c0a08051088a09cc18a855b0aba15fc17a800f03ee0cc41bc866b0eee024c399809106c204b438240938b061f7a046c44508a2113c399856f0fbd00ee030805104e60c5404685b901220bd4007876503ee178c382803b0afe04b201dc06100a2016404680910eca1c142dc800f0bc60c5413982f503f207dc04980d300a600ec112800d014a154c09640d380c2014402c808d01221d94049831504e616e431f85bf088204540af829680b30c5439886470332106c02c409380a201840498715088a09cc18a808d0b72024417a800f03f20cc41b180d30dca0a9c185814b085e19b433886bb0d2a171c23484fb07b2042640d854a81a7029c402409384e60c5409f82f10b720236399871504e60c54106840d022e001402182950de101860288273062a13cc046806105e204742de86f101a61174099809281a7014418a808d00c20bb40fb80d301ff05740b8806481a70234030811d0de20c5402884f3012709541698162811b1cc4323819908361c7a030c05109e61ccc1a587050b1e1a74033813f04860cc42228273062a168c03082550c9205ec057834d02821cb436c845d0fbe1b9420886c90d9a10bc35d86950b821694234840b09fe06ea030c2d305a20182028c051011901860b186f080a30244049806106c60142046c423031e04e418a8733011a0ba43cc819f04be217c109408d8272108c22e845f011a063c18a80ff00ca042438a87330086035413983150f32067c12f807d0536034c2b0877d07b60a920ccc3150e6216cc18b4109848605c41c440ff884604e40468273062a07dc177855d02121eaa046c111011a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c439640cf8e52032c16786450e8215dc1d08724807b00f4343800c807f00fc43e40c7859e094c1544025818e064c06380cf01be030c012800c819f0b3c067879f0f420384074800d018603b2074c1a1018d038606382cf02fe1f543ce83550ea5033e067810b0e52100c16780c7019e06840b787f5018603a2067c0c703b61c740678105005a038406580e4820b031c074c1930019033e16780cf01cb101439440e1859e1e943d080e481bf031c16781d9008a1da415c40c7859e038406380ed01d2038406f82cf008a07743ae40c781d2070406f80c681d3037c07081b9059e04c43ce837f0ea5031e06382b70ca20192070c10501c1037e09d840502a60704074815901be031c03280c3027204ec1fb83a3037a1c74006802f0752100c1f4415982a607043d082cf01da012c38e84050277054c0e087a102760b3c0ac80ed008a028c394415981961ca2074c7a1059e0c3c1ea80e882a704ec167838303ca00fc02287690fa2159c15c80c3018e019400681f5030d04ee167813b02a6079407082b501d9054e09d879d02b221c209dc27d04f600fc006413984b6089a098c2cf03ca0384022875c825305b40ad8064824f156c2f385eb0fe20d8c11c8130823f120c26a85130a8a0f9c1f1839f0172156c25c411587ce1512082c2490f41040e35486d505a21b42078c1a906b903ae13b87be814716743b487fd102902460d386dc811f139c1f383b0810317bc06584b30f35007e0d3857f05aa002401f82e5053207ac12581d0803b007c00e828e80fb15fc16a808e80e30c2c17f86e504fe1c3201cc70d00fa002c37e83730a5e00e403887330b3e100c20684c5000a102408b872900861bc438e856909061dfc06283c9037e0e540064071910a00e41b9807110be15cc24d40718b26020445e403981461cc401c8733110a01c4382820508a203ac04885b507c60f02048c85f01220812075c8850d0a09bc05dc3ed1036217c2a5403981461cc42d4800b0dfa0dcc2978119067200e40e385d880730ce42d482fb04ce1b3c339866706ee1c6401c833700de029e10f82408147002c37e83730b7e028c3998119024e1bc43f284390866015426e8655113a12242e9804307ce15ec05c40a38b2622142d685e708aa1144394889d0102101438e409188b2042203ec85100fa002c37e870d0a5e1bc404887490e59024612980910146035428980f081470244372825309c6002c37e82fb0db2012c0538733067216ac07587050b76028c327866b02ee1e9c1bb83790312025c0a081e901ce06cc05d819b055e119409440eb859e1f1c17281ed001a18940e080c302a5029e36c804b09c61b9405383330e0a072c16787c7035200343128102814f1b6402584e30dca002c37e82fb014e05dc327861d0ea219bc1bc814101d618940cb810503d21c8c38240eb81de039c16780bb09821c12053c6d90096138c00586fd05f606240f481cb03661c143d786330cb61aec3c685130546119c101409180161bf4297875a80fb002c37e870d0a5e0244336864d02ee1e9c2cf8851031215ac26284cb098e1bc438e872d04a6012c00586fd05f601f436f81e9059e06cc38283330c65024600586fd0e1a0bec297859f10a2131426584c70de21c743968091047601f438c83790e660ccc28981a30e0a080c0e581168123002c37e82fb02fa0ddc1be83e70672050403e847d0e66116412f407d8282052c1f3820308fa11fc20d823480ef082c36c405982ce019201dc43b078100a624e83c50a8900463b98064801f045c20186ff0e51002e00587310c8e0cac01d84fb0b96005c2d785b1078210e4079800f0466094c45180908017003c008827100520c7c02c82c50c921e5403e800b0f5100a601487350e2a03ac1948029002216fc01d84fb001e02fc3d48885022a1a143af881b04de04241b3807707ca0fb403f8449042e0efc0fd843f014e047a08ac03b09f61c540148011099202fc3d480810e3a03ac2ae86f90a35020644284db0d3e02042db85b5078103ae0148011007613ec37280eb01ea045405f86f0822b136c0e988a30f521cec44283e70a8e167c11d863081eb15fc0d685f481d71c740148011007613ec39a80bf0f522214102840908a2116408483ed07c60f043f88400817f067c16381c509ba094c0f340298b0a00a405f83e7081a167c36c84cd02921bc205fc0290b0a00ec27d80bf109e1bc206cc36908b217aa05fc2530d1500a62c2875a802300ec27d800f0e1a1c14008802905f20ca418f86e50e2a1b1c05881af04761ecc26284cb0a9e0f9c38e40b1866609b42d4866b0cda198435d82df016217143d984ef0786131c1dc402980521c12058c305085900a60148011007613ec3d984cd0996131c378871d0e5a094c1a482930a6a12bc10d80a70cc500a6008819f0d6e1bc2008c00f0e1a00ec00887150b12167c01d84fb098a1cd405f8029114500462c4826d0b520bfc199859f0002120432d87510d86188433585c505be0b841bc83c3002101f61ab8571107d00ee03e86f1033e003c38680b10e6216a407a871505fe170c36186730d721d4401d812d0e6603ac08a85850eaa1c14265826d06661c7415583790292036436c412d8e2a0bfc19c82f6822b094c0758755098a132c0e5871d01e3045c10140eb910a0cf203ec00f0e1a02c439885a901ea) (ReplayFast.packedGroup 6 0x7420b802100d1027e129810480db14bc2ab8490803b0c24339844706f20cc432b80990fc214bc00e8289051a063430b83ef00d21ccc03685a1081a0382036c5590b8501a629785a30d5a065200ec3090ce6111c1be823b06f2195c04c86230d4e1a3c3f0852f0aaa170c2cf86b90d7e1b0426787770d3610343be81050e660d0c1ee844d00da01a42eb8527076a0072010c6a7013214bc1d983b701c617641a0834307ba111c1be806d00d200760608191013e007401040c184ca09a41c780c109320a1406e40e381d2149a06ac70d0632043a065c4550e65031637887290e0a0e743a240b9863e093c10840b38a7e14ec1d340758b7207e440c8135043201d41b140818b2e122c33b81c901960202058c5ff0c19016e3b4837f07da153a01dc3eb04c100160028715098a1ccc26984cd114220e405886fd0e3a0f9c2ff84f101721b9402d84350075016e37e80b90dca17fc0bd815b00b60c4c05940b9806e1cc42ff83e709e205ec186847f006e1cc42d183e70b0610ac40386b908fa1ddc222841b0bae0f04291832c8163228405887310c0203b2058c8391142133426984c50e66168c24181d30dfa1c7405880b90e0a100c3948569073a0a7432580a1045e061419883450e1a050c160831105dd02e6071849a8163074c0588705022e100c051872881630a7c20183010e51029e21b86e4800b1ccc1b98004814713241ce80c50cfe15841f882350a1102263c8824f0dc2084202ac3090245011e16580a2806f011c0d08036808f145c01a8037086604ba01bc89d006a011c01b80550382005a01bc1270e66011c0538037011202c2053c037006a053c2bd850f0906135421c8055011202e201bc047006a03540a7857b0a1e10f402a86e501ce1c5437e88510de2138c053818f006e061c0c481e1032e078c006823b04960dd436c81290115035606a80e7806a002a06ac1330a0a00d42d7804701aa04442e58563002e10f40d480e703fa08fc09b80fd0362206c1094133808e00d41e080550a2a04be00b81118636039e01a803881ab011c093873301631c543be8042808f04bc1928046811300d409c4047835600d428285af0642049c04480170b96157c2b1855b0266039c12b81c707120e3444880b101aa1b6417e804706e204fc09d839f10a214143b3822f0e6d0356093803501aa0b643b4835507da06ea058c257006a141400b81c7071a0e2409985af0b9615842ad808903561b9419081110db20b643b482b106960fb42a585230a520ffc1cd86fd0e5a058c05841118a0a16bc01a85cb0abe005c0e383891122158c04481ab024e0bf402383710ac2156c22b860881cf04cc3784047838e0e2434e834f07da152c2a7852909ee169c27482f5008e04440734133806a141412e8133037e06020e3c0ff08e214b20dfc16f0c3d06ae01a843d064e222a053c505077a12142bd80a682730f9c26d85d282670974101412f878210e43c14127824e06ac02a8782824f16b401a8517038e10e41f187db0e7e049c0df813902661154442812900ca0e8c357812f06bd071e0d581c7078104e629981390a95049e28b85ad006a049a0e3c5170b5a00d42288433024f11e43c0812703a9070618d8038835714ac01a81c10bda071c0d587d6838f16b401a81c10a5614142f686350bce159c27c82e7007300e438a41c18a0a14ac01a84590212116428285ad006a11ac1f681d500ca157c2ad8230837f00d428a84390a961cfc3ed81390c3506f62978828820b0f9c08240198096139c37b8569073a00641d641b5849e06d20ddc47f111a11f20dcc3230dc906d6192838c82d305a437241af86e60b5c35486e8835705c41234093821a168c2ec809308261af202ec14500b902d612780b48353094c10140d98b2e03620d2c5ff02b506862198782833714c40e18742820f0f8c0834199901a0c643ff83c0831f138c36e402f805e20f205fc4c7017d03b60798580811703b404580ee830f0f9c270854e82ff002c37e417d8a420c94300825704661e0a0bdc3e709b618120b1c61502c5029e27180b8800309b419982ff0b5200041bc871700de05ec16f8337014d05ee2c486650cba1642014c511005105b62fc84550cb1059e26d86fa82c7161415f413b87ce04ea05ac4e5034602d20aec2570a9d056e1f3860282b3172c2ad86f281f3099407c406b80d60c0a0abc5510639054e04d84c9038a154415d413b825211f209cc22b0bd104ae1888702817b0f9c26d878e81630944386405982ae0162044c5af0ead00062c4833304da19ac3a882ab0cda1aec33085a905fe000417085c30b8a04ac04480b1082a0f0c05e40df85aa012c06f41318b1221aa085c5ff040504162fc880081d308a4111837681c7072424584db0efd03862fc875e81bf13940f740cf8bfe03fc1c5402d89ce00b2040c6a5110a136c1cf84c280ff0714264802307ee0b3c26c87f10aea0ae430583d4805b012c12c4023805a1ca416780df09ae0714011859d01961e6c03f81cf01c6033c33c87b7001a183c2c28755010213142ef85e50a9900b606780230cf20b3c39480df039e038c01681ef098a135c3aa81c481bf033c39480cb059e0acc45382868047033c39480cb059e03b4011804b008a0a1c26b81c1038a019409f83a11021033e39480cb0e821f840678729059e19142b18575050e)) (q (ReplayFast.packedGroup 6 0x14139857f00061ccc2068513035a154c03a86d9014a02b4006401580360014001873300321bc4011851304a6005418c877b05d60032011c0190de2068c002401b801e007438280130b0a045c37e86e50296214437884090e3a012c2cf84c5060e00140d1851304a61e2c0a182810366107c319821500ae019c039833b00360df2010c41f0429007600e800f022e003c2018022801f00140018733001e16e400e80210e0a165c1b084e30bf2202c06c85eb04be114408383c080430074009800500061ccc14f81a309c617e428982530a6a06a405b8107072e002401381d103d10076378801990a2004a007c0030e660dcc00740138026001424180030e6620944428167080617e408f4013800a004c00187330e3a102400c401b84ca14bc335866d0ea2193437a81de8033190c0b6839e8027001424180030e6615742da85b70782004c22188bc80270dcc00187330b72003e2fc8038800b004c45180030e66001437285bb0dfa05fc2f985f90e62003c36184de801f19cc15383310f66003c38240058026228c00286d90032000c39987b30e0a006c2dd86fc803702ac19482c904e208f404085dd001a057c31e401986be004e39687e1000a1b6439680030e660064382801302621c7200cc593059e071403f869700be011401e401380061ccc1b982530292041437e8019093500160028731081a00da002c72d003a05fc0018733081a17e2001c3730baa00c42df80030e5a010c00e817f08c2008401a802b0e19000e0018031005a0014206801a800700c4016800500260b0c37885a306820154203877d0e0a031429286cf0d9219cc35d837700a2083c11d86e509f601b40d1862d0e16000a00dc031005a001400982c3091e006c019806900ba19b41bc8377028a090202ec5a30b06193435d85c501261b3c339837900ba0dda034c031005a001400982c30de2123c00d87050066094c0d1851300da138c2d1858306620d0c034861904821b943498407028e0df43be866b0cda0f9c3bb86bb0a9210b4291848c806700c40168005091e168c2c1814d00de0de4335866d0eee1aec019406f8e0a00c4016800505861bc419883390e1a01bc37285130346094c034406f806200b4002806705861bc42ea8101080e1df406283e709c6144c0d182530a6a1524331821503fa075a034c27903320c6437140138b06175400980970de100d61b980310b7e17540bf8461004201b2009c5830b3e1bf42bf8373006216fc2ea817f09c602440d38461005a001401a8705067e01a4265871d07ce050c1e0806f09f6004c14084a71112129400683e70416113c0f983f9019a0e9412f81e90eea1522037c031005a00142d185c305b61ae40a081470eee1b94046843508ed01a624186cb0a7a1df40b3820a806b1bf40d3817f0afe00d4365853d013500d637e857f06e600c42df85d502fe138c04881a708c2132c38e82750286018c02f83c108a600d4394859d07e203441fe4035806200b42038004805b0c2403886fc800b1b6410684c50baa0014378801f091e00c400d8705059e00b4198806902ad00b601885a30baa0014378848f098a007c00d8705005a19cc16780c706ee08ec172800d018601a4303402d80460fdc16785830d9e100c0a98681074600b200dc5a30b060cfc00d86c30d9e00ce04985c480370cfc33986570cbe0dec1bc874f109a13043d7806f010a006c092822102f2184200fc6fd02fe15fc16a81a70066007c17285430d9500ce37e81a700fa15fc0bf800d090e004c35a854301bd00c63988037081a010c39880310e1a026437886d9012a00cc09086fc806300d4206837305ba00e439881210dfa191c36c804300621bc428e86eb00fa0b543b7857510860032018c04306e60b7401c8731006a048437e864701e6214420186910ee2120c3948031033a15a4075800c806b0dcc16e8039006a1cc204cc5830baa025e002859e80db160c04b872d0d4601b400e86fd0e1a160c37880010e0a02fc2cf40978b7e01b41b980390e1a16ac17f812d0b8a175423083390b06123c04986cf0ce6195c346837706f2167c08c823b00de036c3be84c504821e9c1f3821d0dfa15243f4876080db0dcc01c870d0b560bfc09685c50672160c36c8043091e024c36786730cbe167c2c881190e0a1bc4167817500d31f34025868080570dcc27d812d0e9500860bf85f90e66160c010853d0a82144c42f872d0086167c3be820b098e113c1b640218dfa0c54139817f0bf21ccc01086d900860a541af873480431bf418a837302fe17e439985830b3e04643be820b098a1bc41f38253033e152410d821303fa075c07a802b01790076184852f081a101c3be801d09f613fc27e83e70b3e131426884c700421b0c36786f1013e094c39985a302a2201c0348343082605ca034c3e7020a152441a8732804314bc2cf84c7098a10343be801d079e0f9c27e84ff09f60c2433986570132124c1478177013a19f404b80db0dca10441be823b0a9214a429883c100b210ec06a401d881a1f841848407003a16842d185a90e6605b4070870f06620d8406b8706803b1f84203840f0efa0c2429785c30b3e1b0c26886730cae1bc404c849300da027c3538733004203a429383b70039008618485c30d86195c036809909261afc34d86230ce61ae43bb86c10fc214bc2ec85d70682) (ReplayFast.packedGroup 6 0xe740198561002500ce01d80328037006c24d402f808e00ba00dc11707e2006c45e402f89ba093c16b803e803700e426d86fb073a00bc1528237019222a400d8064807f011401f8396802b06e4026824f0076086c0278014802301d4029808501221a7400840338ad200e426d839d014200ca01dc04d007500b60e18042800700b400140518146000a026c1a30005011e05a8002808b128400140298052000a021c743000500ee22d80028073120c00140338bea000a017c29d000500ae26a8002803f1c9c001401b8946000a00cc5350005005e27080028017144c00140078e6a000e00b800b00061cb434c8006802f045c00540158372158c2ae812b0075002e001872d0d321bc4007872d00161bf42dd84c7099e1c7400a80b100ed002e00785ff0015005616b816f0029001e00786f1000e00ac00b80610df9005e45e800f05ae095c00184e7009600fc39087d5001a03e4040808a800f000c2c1872d0e62003c3a48006802701bc1fc401180ca07dc17640038026003c008872d0006005c36c84d108061ecc39480390e09005e008800f06e6040c18f80350032005a008c0130e5a004438086fc8023003c001872d0036007c00886d3081200bc36b401180661cb4001800f0dfa004420486ef005f0dac02140118a5e10bc01a87470e1a1d2401a824f002201aa00dc00f003e00d400d401f803e00bc2dd86d2805f003c2dd81ae803f003c39684c7099e010c36b82d70ddd006e0dc801f0036093c368401f8036020402b4019833e093c168831f023a0e34028801d003201cc03c801f09ea0222008c2d7007a137444c801100be00ba019c7310066045c00140338066003c42880068067003c37882d7006606d43e9816b0039010e01e825700b100e602286fe802f005c368402b8de20094382401b870a0e34042801c802f005c1c2872f070d005e02d804d0039004e2068003807200ac007805d04ba004c067838b00c6010c033846f00ba09742a580670006011a009c02b0072003c16b805d002603fc021801700da019a009c00f05ae017403880130036060203ec24f015d01a61278068807300e4007801d02e2017412340398072000c007805b003a017405d40178086005a023c095008d01c623f847907ce01b606586ae80d305a40dc8388808f14641e0402b8de2003c023825700ba2144015805900ce1c7406580e4808f003c02e805b003a090c0b8802b07da0f9404a804700060f0202cc03509b6023444c802e802b00540d24057870e016c121405380ea020c049869d04120bb2026c243010d011e23d80130a9500ee3b1807100c900be018801d001200ba013c4b9004e0e7a017c03d006a01a2016c56107e603c4006402380460e2a009c3d10c76004c2ff800e8027107420d8013005a003c0b7820d08fa0fb41f3871d080a132c26784d30e5215a439686f10d56066c0c5402d83021e5c20d801309f600dc0bf800f0e621b64186856b021a082c361879300a6195c42884a905161bc43828263008d004e007802d005e20c420d83e7002611f2017c507005d004e07f8059002500be1e883c0805b1c74418877d080a1b64394800f02de032c23e853f07da007403340278196009c03640138bfe11b400980fe8057214401e401d80b60164032401789ce0f9c2ff81b6802b012c407802f011d004e0218066801300b401583c0800f0c9404c8007073a126c01b4007802a001c1dd80990c021c4426d80130abe029425c8531003a005c02682d7045e02840e68009073202cc01d807d00ae0862026c09909b6004c2af84b90a62005c3d0860104ae0e3200ec60105fa005e08b80368027001c2d88346800f026426d860100260274003801d01360f041f085150fd600ec00b80970a620f2c1d5804d05fa073405285cb0ada159425f40a58abe156c25f409b8b5e141412285ce803b026426d8601003a12d43f583c10a0a095c135401d8132136c30080a48027026430084db003a029426d8183096a004c3f583c0803b0074245809909b6180404d84bd0972060c2ad80130b9a0f0204dc09909b61804294809a803b16cc2d7801d0781027604c860109b6003404e80a5813616bc2828158813b136c300809d07c20f042948505013f095c2a3409d89b618042e983c10a2a0e4c2a284b5074d026e1e083e10a2a057204cc71d081200da03ec07d014e005a04bc4dd0dcd023626d87088107013c049407b89b60452037c3ff027a01ba020c041011a03ba008c18900f6097c0e18010809301241f4804f01050256283810880af040402b409382361b92048c1550dc9013e02786e4811b02a4372408582ca1b92040c1610dc901fe18986e480fb0c9c372407581f61b92038c0f70dc901be2ea845c80db179c39940698bd21cca033c5ed0e6501762fe873280b70d6c399405986b21cca02ac5370e6501461a88732808b0d5c39940438a661cca01ec8850e6500e62f28732806b17ec39940338bee1cca018c5930e6500b62db8732805716d439940278b2a1cca011c38100b5007e0cf80b8803b0ef40be401b84ba042a00cc6790225005619284b6802714143b3400f80021c52002c0590dc9000e228873280030dcc009801d0e0a000c386803910a2001437e812100021cc2002c283003a1c14007801310a21bc400287b3081a131400f86d88007005418a800f002a))) (q (q (ReplayFast.packedGroup 3 0x20c4005807a800b006c002801d8de2140438e401b801e136c009800c8023136c006c5ff07ce095c005854e801300342ae8039007a20c40148008801b00c401c803d1062009a002c00f000a06e400f4005801e004c006801b000a0174127806900920072006c00f0026003400886fd00661c12008c013002100360b482d70096022c020800d032612aa019c4dd005b00e4398870d0db2168c1a284070e5215a41ce864a802b00e439c4011802a217c03f87970021004e0078013007a00ac01a800b013d006e01880550059004e00d885f0936006c00988bc805f1374026824f05ae011401781e710ae0ef436d40138ad2) (ReplayFast.packedGroup 2 0x44001800100a2126a001c00f0302045c0084001802600dc00380130012004c001801d09b60004006871480071cc400780130006060416b801a80071bf400281bd008e15ac2d184dd00721c1401686d90952142c105864f00061ddc00a401b8bfe002c03e802e800b004c0028009803600ac004401b807a)) (q (ReplayFast.packedGroup 1 0x34c12e804d0032002c0f388570041000e00180170019000e08b8001008e0d7a000c00f0006000400288bd02de0b3401585ff0016095c01182fc800b) (ReplayFast.packedGroup 0 0x780070002161400180050b31001e0018180800b0094000800305ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449233 : (runProg 6 (evenMask 217) (s2449233,get4 s2449233 0) p2449233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h42 h44 h58 h60 h64 h106 h120 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u86 := (R (R (R Z4008 u22 22) u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have good : Claims4 f s2449233 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1075 u69 69),(R Z2221 u108 108),(R u120 Z3305 120)⟩,⟨(R u71 Z370 71),(R u121 Z1280 121),(R u57 Z2490 57),Z3670⟩,⟨Z652,Z1506,(R (R Z2776 u22 22) u56 56),Z4035⟩,⟨(R u65 Z843 65),Z1636,Z2999,(R u65 Z843 65)⟩⟩,⟨⟨Z61,(R u7 Z1135 7),(R u101 Z2313 101),Z3336⟩,⟨Z457,Z1355,Z2590,Z3789⟩,⟨Z705,Z1539,(R u86 Z2799 86),Z4107⟩,⟨(R u86 Z902 86),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3105,(R u86 Z902 86)⟩⟩,⟨⟨Z182,(R (R Z1205 u22 22) u56 56),(R Z2378 u106 106),Z3469⟩,⟨(R Z519 u3 3),Z1392,Z2645,Z3878⟩,⟨Z758,Z1562,(R u120 Z2896 120),Z758⟩,⟨Z948,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3179 u58 58) u64 64),Z948⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1228 120),Z2435,Z3589⟩,⟨Z577,Z1470,(R u120 Z2685 120),Z3964⟩,⟨Z796,Z1592,(R u121 Z2933 121),Z796⟩,⟨Z1007,(R u120 Z2049 120),Z3254,Z1007⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u86 Z1112 86),(R u60 (R u44 Z2240 44) 60),Z3318⟩,⟨(R u1 Z398 1),(R (R Z1310 u28 28) u58 58),(R u121 Z2525 121),Z3742⟩,⟨Z678,Z1513,Z2784,Z4048⟩,⟨Z864,Z1656,(R u60 (R u57 Z3003 57) 60),Z864⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1149 7),Z2325,Z3384⟩,⟨Z477,(R Z1363 u28 28),Z2594,Z3823⟩,⟨(R u7 Z714 7),(R u86 Z1543 86),(R u120 Z2833 120),(R (R Z4132 u42 42) u106 106)⟩,⟨Z906,(R Z1866 u108 108),(R u57 Z3112 57),Z906⟩⟩,⟨⟨Z186,Z1213,Z2392,Z3512⟩,⟨Z526,Z1423,Z2651,Z3882⟩,⟨Z772,Z1569,(R u120 Z2908 120),Z772⟩,⟨Z958,(R u101 Z1934 101),Z3205,Z958⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z1244 57),(R Z2459 u64 64),Z3613⟩,⟨(R Z595 u108 108),Z1487,(R Z2697 u124 124),Z3981⟩,⟨Z800,Z1598,(R u121 Z2937 121),Z800⟩,⟨Z1019,Z2055,Z3259,Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u86 Z1123 86),Z2276,Z3322⟩,⟨(R u65 Z424 65),Z1329,Z2545,Z3756⟩,⟨Z685,(R u86 Z1528 86),(R u120 Z2791 120),Z4063⟩,⟨Z884,Z1750,(R u57 Z3014 57),Z884⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1169 71),(R Z2351 u42 42),Z3424⟩,⟨(R Z488 u106 106),Z1373,Z2633,Z3854⟩,⟨(R u71 Z739 71),Z1553,(R u120 Z2839 120),(R (R Z4138 u42 42) u106 106)⟩,⟨Z914,(R Z1870 u108 108),(R u121 Z3137 121),Z914⟩⟩,⟨⟨(R u86 Z289 86),(R u86 Z1220 86),Z2411,Z3564⟩,⟨Z538,Z1431,(R u60 Z2662 60),Z3940⟩,⟨Z780,Z1583,(R u57 Z2919 57),Z780⟩,⟨(R Z969 u67 67),(R u101 Z1939 101),Z3209,(R Z969 u67 67)⟩⟩,⟨⟨Z360,(R u121 Z1265 121),Z2476,Z3618⟩,⟨Z599,Z1496,(R u37 Z2716 37),(R (R Z3990 u42 42) u106 106)⟩,⟨Z804,Z1605,(R u121 Z2941 121),Z804⟩,⟨Z1023,(R u121 Z2102 121),Z3263,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u86 Z1127 86),(R u37 Z2291 37),Z3328⟩,⟨Z443,Z1338,(R Z2566 u58 58),Z3775⟩,⟨Z701,(R u86 Z1534 86),(R u120 (R u86 Z2795 86) 120),Z4074⟩,⟨(R u86 Z895 86),(R (R Z1763 u97 97) u106 106),(R u121 Z3039 121),(R u86 Z895 86)⟩⟩,⟨⟨Z153,(R u71 Z1175 71),Z2369,Z3443⟩,⟨(R Z492 u106 106),Z1388,Z2641,Z3873⟩,⟨(R u71 Z746 71),Z1557,(R Z2858 u103 103),Z4146⟩,⟨(R Z940 u3 3),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3144 121),(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),(R u120 (R u86 Z1224 86) 120),Z2418,Z3572⟩,⟨(R u44 Z553 44),(R Z1444 u124 124),Z2677,(R (R Z3951 u42 42) u106 106)⟩,⟨Z790,Z1588,(R (R u57 Z2929 57) u58 58),Z790⟩,⟨Z999,Z2011,(R Z3233 u64 64),Z999⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1274 121),(R Z2484 u108 108),Z3661⟩,⟨Z631,Z1500,Z2748,Z4019⟩,⟨(R u1 Z814 1),(R (R Z1629 u28 28) u64 64),(R u121 Z2945 121),(R u1 Z814 1)⟩,⟨(R u86 Z1054 86),(R Z2217 u108 108),(R u120 Z3298 120),(R u86 Z1054 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u86 Z1104 86),(R u60 (R u44 Z2229 44) 60),(R u120 Z3310 120)⟩,⟨Z386,Z1288,(R u121 Z2516 121),Z3689⟩,⟨Z656,Z1507,(R u120 Z2780 120),Z4038⟩,⟨(R u65 Z849 65),Z1641,(R u60 (R u57 Z3000 57) 60),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1139 7),(R u101 Z2317 101),Z3339⟩,⟨Z467,Z1358,Z2591,Z3810⟩,⟨(R u7 Z707 7),(R u86 Z1540 86),Z2806,Z4109⟩,⟨(R u86 Z903 86),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3106 57),(R u86 Z903 86)⟩⟩,⟨⟨Z183,(R u86 Z1209 86),(R Z2381 u106 106),Z3500⟩,⟨Z522,Z1393,Z2646,Z3879⟩,⟨Z761,Z1563,(R u120 Z2900 120),Z761⟩,⟨Z950,(R u37 Z1913 37),(R (R Z3180 u58 58) u64 64),Z950⟩⟩,⟨⟨(R u71 Z330 71),Z1235,(R u44 Z2436 44),Z3591⟩,⟨Z583,Z1471,(R u120 Z2686 120),Z3968⟩,⟨Z797,Z1594,(R u121 Z2934 121),Z797⟩,⟨Z1008,(R u120 Z2051 120),Z3256,Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u86 Z1113 86),(R u44 Z2241 44),Z3319⟩,⟨(R u65 Z415 65),(R (R Z1311 u28 28) u58 58),(R u121 Z2529 121),Z3746⟩,⟨Z679,Z1516,(R u86 Z2786 86),Z4053⟩,⟨Z866,Z1657,(R u57 Z3010 57),Z866⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1163 71),Z2329,Z3385⟩,⟨Z478,(R Z1364 u28 28),Z2601,Z3830⟩,⟨(R u7 Z716 7),(R u86 Z1544 86),(R u120 Z2834 120),(R (R Z4133 u42 42) u106 106)⟩,⟨(R u86 Z907 86),Z1867,(R u57 Z3118 57),(R u86 Z907 86)⟩⟩,⟨⟨Z187,(R u120 Z1215 120),Z2394,Z3524⟩,⟨Z529,Z1425,(R u60 Z2655 60),Z3883⟩,⟨Z774,Z1580,(R u120 Z2909 120),Z774⟩,⟨Z961,(R u101 Z1936 101),Z3206,Z961⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1245 57),Z2463,Z3614⟩,⟨(R Z596 u108 108),Z1489,Z2700,Z3982⟩,⟨Z801,Z1600,(R u121 Z2938 121),Z801⟩,⟨Z1020,(R u120 Z2056 120),Z3260,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u86 Z1124 86),(R u37 Z2278 37),Z3324⟩,⟨(R u65 Z431 65),Z1335,Z2554,Z3757⟩,⟨Z689,Z1529,(R u120 (R u86 Z2792 86) 120),Z4067⟩,⟨(R u86 Z891 86),Z1751,(R u121 Z3036 121),(R u86 Z891 86)⟩⟩,⟨⟨Z87,(R u71 Z1171 71),Z2358,Z3427⟩,⟨(R Z489 u106 106),Z1378,Z2636,Z3861⟩,⟨(R u71 Z740 71),Z1554,(R u120 Z2841 120),(R (R Z4139 u42 42) u106 106)⟩,⟨Z917,(R u37 Z1875 37),(R u121 Z3138 121),Z917⟩⟩,⟨⟨(R u86 Z290 86),(R u120 (R u86 Z1221 86) 120),Z2412,Z3566⟩,⟨(R Z540 u67 67),Z1432,(R u60 Z2667 60),Z3942⟩,⟨Z785,Z1584,(R u57 Z2922 57),Z785⟩,⟨Z970,(R u101 Z1940 101),Z3210,Z970⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1268 121),Z2481,Z3619⟩,⟨(R Z620 u5 5),Z1497,(R u101 Z2729 101),Z3994⟩,⟨Z807,Z1606,(R u121 Z2942 121),Z807⟩,⟨(R (R Z1046 u5 5) u22 22),(R u121 Z2106 121),(R u120 Z3292 120),(R (R Z1046 u5 5) u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u86 Z1128 86),(R u101 Z2304 101),Z3331⟩,⟨Z446,Z1339,Z2577,Z3778⟩,⟨Z702,(R u86 Z1535 86),Z2796,Z4077⟩,⟨(R u86 Z897 86),Z1765,(R u121 Z3040 121),(R u86 Z897 86)⟩⟩,⟨⟨Z154,Z1182,Z2370,Z3449⟩,⟨Z493,Z1389,Z2642,Z3874⟩,⟨(R u71 Z748 71),Z1558,(R u120 Z2886 120),Z4156⟩,⟨Z944,(R u101 Z1891 101),(R u121 Z3149 121),Z944⟩⟩,⟨⟨(R u7 Z305 7),Z1225,Z2420,Z3574⟩,⟨(R u44 Z559 44),(R Z1445 u124 124),(R u120 Z2679 120),Z3952⟩,⟨Z791,Z1589,(R u121 Z2930 121),Z791⟩,⟨Z1000,(R (R Z2032 u39 39) u56 56),(R Z3234 u64 64),Z1000⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1276 121),Z2485,Z3663⟩,⟨Z635,Z1501,Z2753,Z4022⟩,⟨(R u1 Z817 1),(R (R Z1631 u28 28) u64 64),(R u121 Z2977 121),(R u1 Z817 1)⟩,⟨(R u86 Z1056 86),(R Z2218 u108 108),(R u120 Z3299 120),(R u86 Z1056 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u86 Z1109 86),(R u60 (R u44 Z2231 44) 60),(R Z3313 u124 124)⟩,⟨(R u1 Z389 1),Z1296,(R u121 Z2519 121),Z3690⟩,⟨Z661,Z1510,(R u120 Z2781 120),(R (R Z4041 u42 42) u106 106)⟩,⟨(R u65 Z851 65),Z1654,(R u60 (R u57 Z3001 57) 60),(R u65 Z851 65)⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1141 7),(R u101 Z2320 101),Z3341⟩,⟨Z469,Z1361,Z2592,Z3820⟩,⟨(R u7 Z710 7),(R u86 Z1541 86),Z2824,Z4112⟩,⟨Z904,Z1848,(R u57 Z3110 57),Z904⟩⟩,⟨⟨Z184,(R u86 Z1210 86),Z2382,Z3501⟩,⟨Z523,Z1421,Z2647,Z3880⟩,⟨Z764,Z1566,(R u120 Z2906 120),Z764⟩,⟨Z952,(R u101 Z1932 101),(R (R Z3181 u58 58) u64 64),Z952⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1239 57),(R u44 Z2442 44),Z3593⟩,⟨Z593,Z1472,Z2689,(R (R Z3971 u42 42) u106 106)⟩,⟨Z798,Z1595,(R u121 Z2935 121),Z798⟩,⟨Z1017,(R u120 Z2053 120),Z3257,Z1017⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u86 Z1117 86),(R u60 (R u44 Z2242 44) 60),Z3320⟩,⟨(R u65 Z418 65),(R (R Z1312 u28 28) u58 58),(R u121 Z2532 121),Z3752⟩,⟨Z680,Z1519,(R u86 Z2788 86),(R (R Z4056 u42 42) u106 106)⟩,⟨Z873,Z1658,(R u57 Z3011 57),Z873⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1165 71),Z2339,Z3390⟩,⟨Z480,(R Z1365 u28 28),Z2615,Z3833⟩,⟨(R u71 Z733 71),Z1545,(R u120 Z2836 120),(R (R Z4134 u42 42) u106 106)⟩,⟨(R u86 Z908 86),(R Z1868 u108 108),(R u121 Z3132 121),(R u86 Z908 86)⟩⟩,⟨⟨(R Z188 u67 67),(R u120 Z1217 120),(R Z2404 u39 39),Z3545⟩,⟨Z532,Z1426,(R u60 Z2656 60),Z3885⟩,⟨Z775,Z1581,(R u120 Z2910 120),Z775⟩,⟨(R Z964 u67 67),(R u101 Z1937 101),Z3207,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1248 57),Z2465,Z3615⟩,⟨(R Z597 u108 108),Z1494,(R u37 Z2703 37),Z3984⟩,⟨Z802,Z1603,(R u121 Z2939 121),Z802⟩,⟨Z1021,(R u120 Z2057 120),Z3261,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u86 Z1125 86),(R u37 Z2285 37),Z3325⟩,⟨Z436,Z1336,(R Z2563 u58 58),Z3762⟩,⟨Z691,(R u86 Z1531 86),(R u120 Z2793 120),(R (R Z4070 u42 42) u106 106)⟩,⟨Z892,Z1754,(R u121 Z3037 121),Z892⟩⟩,⟨⟨Z141,(R u71 Z1172 71),Z2359,Z3439⟩,⟨(R Z490 u106 106),Z1381,Z2639,Z3866⟩,⟨(R u71 Z742 71),Z1555,Z2843,Z4140⟩,⟨Z926,(R u37 Z1876 37),(R u121 Z3142 121),Z926⟩⟩,⟨⟨(R u86 Z293 86),(R u86 Z1222 86),Z2414,Z3568⟩,⟨Z546,Z1434,(R u120 Z2674 120),Z3945⟩,⟨Z787,Z1585,(R u57 Z2925 57),Z787⟩,⟨Z977,(R u101 Z1941 101),Z3211,Z977⟩⟩,⟨⟨(R u71 Z363 71),(R u121 Z1270 121),(R Z2482 u108 108),Z3620⟩,⟨(R Z621 u5 5),Z1498,(R u101 Z2736 101),Z3997⟩,⟨Z808,(R Z1627 u28 28),(R u121 Z2943 121),Z808⟩,⟨(R u86 Z1050 86),(R u121 Z2109 121),Z3293,(R u86 Z1050 86)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1129,(R u101 Z2307 101),Z3333⟩,⟨Z452,Z1340,Z2588,Z3780⟩,⟨Z703,Z1536,(R u86 Z2797 86),(R (R Z4105 u42 42) u106 106)⟩,⟨Z899,Z1799,(R u121 Z3041 121),Z899⟩⟩,⟨⟨Z179,Z1187,Z2371,Z3452⟩,⟨(R Z514 u3 3),Z1390,Z2643,Z3875⟩,⟨(R u71 Z749 71),Z1559,(R u120 Z2887 120),Z4161⟩,⟨Z945,(R u101 Z1892 101),(R u121 Z3150 121),Z945⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u120 Z1226 120),(R Z2432 u103 103),Z3575⟩,⟨(R Z567 u28 28),Z1447,(R u120 Z2680 120),Z3962⟩,⟨Z794,Z1590,(R u121 Z2931 121),Z794⟩,⟨Z1002,(R (R Z2034 u39 39) u56 56),Z3246,Z1002⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1277 121),(R Z2486 u108 108),Z3665⟩,⟨Z637,Z1503,Z2758,(R (R Z4025 u42 42) u106 106)⟩,⟨(R u1 Z823 1),(R (R Z1632 u28 28) u64 64),(R u121 Z2979 121),(R u1 Z823 1)⟩,⟨(R u86 Z1058 86),(R Z2219 u108 108),Z3300,(R u86 Z1058 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u86 Z1110 86),(R u60 (R u44 Z2233 44) 60),Z3317⟩,⟨(R u1 Z392 1),(R Z1309 u28 28),(R u121 Z2523 121),Z3706⟩,⟨Z673,Z1512,(R u120 (R u86 Z2783 86) 120),Z4042⟩,⟨Z859,Z1655,(R u60 (R u57 Z3002 57) 60),Z859⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1145 7),(R u101 Z2322 101),Z3382⟩,⟨Z472,(R Z1362 u28 28),Z2593,Z3821⟩,⟨(R u7 Z713 7),Z1542,(R (R Z2829 u39 39) u56 56),Z4113⟩,⟨Z905,(R Z1865 u108 108),(R u57 Z3111 57),Z905⟩⟩,⟨⟨Z185,(R u120 (R u86 Z1212 86) 120),Z2388,Z3503⟩,⟨Z525,Z1422,(R u60 Z2649 60),Z3881⟩,⟨Z770,Z1568,(R u120 Z2907 120),Z770⟩,⟨Z956,(R u101 Z1933 101),(R (R Z3184 u58 58) u64 64),Z956⟩⟩,⟨⟨Z334,(R u57 Z1242 57),(R u44 Z2448 44),Z3596⟩,⟨(R Z594 u108 108),Z1475,(R u120 Z2692 120),Z3978⟩,⟨Z799,Z1597,(R u121 Z2936 121),Z799⟩,⟨Z1018,(R u120 Z2054 120),Z3258,Z1018⟩⟩⟩,⟨⟨⟨Z35,(R u86 Z1121 86),(R u60 (R u44 Z2243 44) 60),Z3321⟩,⟨(R u65 Z422 65),(R (R Z1314 u28 28) u58 58),Z2541,Z3753⟩,⟨Z683,Z1527,(R u120 Z2790 120),Z4057⟩,⟨Z878,(R (R Z1734 u33 33) u42 42),(R u57 Z3012 57),Z878⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1167 71),Z2345,Z3397⟩,⟨Z483,(R Z1366 u28 28),Z2618,Z3837⟩,⟨(R u71 Z736 71),(R u86 Z1546 86),(R u120 Z2837 120),(R (R Z4135 u42 42) u106 106)⟩,⟨Z910,(R Z1869 u108 108),(R u121 Z3136 121),Z910⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1219 86),Z2409,Z3563⟩,⟨Z535,Z1428,(R u60 Z2661 60),Z3886⟩,⟨Z777,Z1582,(R u120 Z2911 120),Z777⟩,⟨(R Z966 u67 67),(R u101 Z1938 101),Z3208,(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1254 57),Z2470,Z3616⟩,⟨(R Z598 u108 108),Z1495,(R u37 Z2710 37),Z3987⟩,⟨Z803,Z1604,(R u121 Z2940 121),Z803⟩,⟨Z1022,(R (R Z2086 u33 33) u42 42),Z3262,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u86 Z1126 86),(R u37 Z2287 37),Z3327⟩,⟨Z440,Z1337,(R Z2565 u58 58),Z3763⟩,⟨Z699,Z1533,(R u120 (R u86 Z2794 86) 120),Z4073⟩,⟨Z894,(R (R Z1760 u97 97) u106 106),(R u121 Z3038 121),Z894⟩⟩,⟨⟨Z152,(R u71 Z1174 71),Z2365,Z3441⟩,⟨(R Z491 u106 106),Z1384,Z2640,Z3868⟩,⟨(R u71 Z745 71),Z1556,Z2850,Z4141⟩,⟨(R Z938 u3 3),(R u37 Z1885 37),(R u121 Z3143 121),(R Z938 u3 3)⟩⟩,⟨⟨(R Z295 u69 69),(R u120 (R u86 Z1223 86) 120),Z2415,Z3570⟩,⟨(R u44 Z550 44),Z1437,Z2676,Z3948⟩,⟨Z788,Z1586,(R u57 Z2927 57),Z788⟩,⟨(R Z992 u28 28),Z1957,(R Z3232 u64 64),(R Z992 u28 28)⟩⟩,⟨⟨(R u71 Z364 71),(R u121 Z1271 121),(R Z2483 u108 108),Z3632⟩,⟨Z628,Z1499,(R u101 Z2742 101),Z4017⟩,⟨Z810,(R (R Z1628 u28 28) u64 64),(R u121 Z2944 121),Z810⟩,⟨(R u86 Z1051 86),Z2170,Z3294,(R u86 Z1051 86)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1132 7),(R u101 Z2311 101),Z3335⟩,⟨Z454,Z1341,Z2589,Z3784⟩,⟨Z704,(R u86 Z1537 86),(R u86 Z2798 86),Z4106⟩,⟨(R u86 Z901 86),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),(R u86 Z901 86)⟩⟩,⟨⟨Z181,Z1199,(R Z2376 u106 106),Z3454⟩,⟨(R Z515 u3 3),Z1391,Z2644,Z3876⟩,⟨(R u71 Z751 71),Z1560,(R u120 Z2888 120),Z4167⟩,⟨Z947,(R u101 Z1901 101),Z3158,Z947⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z1227 120),(R Z2434 u103 103),Z3579⟩,⟨Z574,Z1469,Z2683,Z3963⟩,⟨Z795,Z1591,(R u121 Z2932 121),Z795⟩,⟨Z1004,Z2048,Z3247,Z1004⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z1279 121),(R Z2487 u108 108),Z3666⟩,⟨(R Z647 u69 69),Z1504,Z2770,Z4028⟩,⟨(R u65 Z840 65),Z1634,(R u121 Z2981 121),(R u65 Z840 65)⟩,⟨Z1060,(R Z2220 u108 108),(R u120 Z3304 120),Z1060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449233 ok2449233)
