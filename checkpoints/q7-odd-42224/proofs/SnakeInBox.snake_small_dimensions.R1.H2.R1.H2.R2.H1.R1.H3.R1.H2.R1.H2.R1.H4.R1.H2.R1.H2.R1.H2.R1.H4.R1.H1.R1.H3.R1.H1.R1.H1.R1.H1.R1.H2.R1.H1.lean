import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2192060 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (lf 123708011454623) (lf 140200686117051) (lf 128108608643239)) (node (node (lf 10470162573) (lf 1106020) (lf 10470162573) (lf 10470162573)) (lf 8486285992611741450374) (lf 127008023060679) (lf 2023635)) (node (node (lf 86321931657349) (lf 14227767340) (lf 86321931657349) (lf 86321931657349)) (lf 12953460911) (lf 1531270608053633044) (lf 9445881521099734106334)) (node (node (lf 10404368998033204142098) (lf 819267) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 14832853205) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 9371806279240076607646) (lf 7047258185)) (node (node (lf 1695919) (lf 13892780056) (lf 1695919) (lf 1695919)) (lf 101716705222821) (lf 119311039013061) (lf 974903)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 122610110881991) (lf 2105569)) (node (node (lf 85835946946058649289785356) (lf 14362001487) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 94905178115550791936065562) (lf 140202833862871) (lf 3522869))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (lf 29140078370853) (lf 106115557171361) (lf 16040911023)) (node (node (lf 7674638256168252833928) (lf 10469629980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12483674283) (lf 663631) (lf 8590901352)) (node (node (lf 118209782210711) (lf 105565599039546) (lf 118209782210711) (lf 118209782210711)) (lf 103915996995749) (lf 119311307448473) (lf 3547567)) (node (node (lf 2080595991) (lf 14362116182) (lf 2080595991) (lf 2080595991)) (lf 35738221977645) (lf 123710025212065) (lf 3522881))) (node (node (node (lf 110511187370117) (lf 12482723847) (lf 110511187370117) (lf 110511187370117)) (lf 56628540153895) (lf 1859779) (lf 1007735)) (node (node (lf 15944596496389) (lf 11274936360) (lf 15944596496389) (lf 15944596496389)) (lf 11745452199) (lf 5839167571) (lf 2007261)) (node (node (lf 88520954912905) (lf 116561118134336) (lf 88520954912905) (lf 88520954912905)) (lf 11437512780695877238806) (lf 14967070931) (lf 3195157)) (node (lf 1318945) (lf 35738356244527) (lf 106993846205060452603936802) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (lf 106113677893777) (lf 140200686117039) (lf 9076870068535266394310)) (node (node (lf 385055) (lf 17046757502) (lf 385055) (lf 385055)) (lf 57727112241161) (lf 1646665) (lf 2056371)) (node (node (lf 117108257235077) (lf 15435874348) (lf 117108257235077) (lf 117108257235077)) (lf 12953460881) (lf 8117540287063797563540) (lf 9445881518900173848766)) (node (node (lf 120407194837147) (lf 17046683715) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703145) (lf 123709890928797) (lf 3424553))) (node (node (node (lf 11074084997) (lf 3359083) (lf 11074084997) (lf 11074084997)) (lf 11208532131) (lf 70922862583841) (lf 15638257865)) (node (node (lf 2214731785) (lf 10201366552) (lf 2214731785) (lf 2214731785)) (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 7986798679)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 9076798002144061571222) (lf 3162371)) (node (node (lf 103914386186389) (lf 819279) (lf 103914386186389) (lf 103914386186389)) (lf 9224227824150620029098) (lf 140202699612319) (lf 3506487))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (lf 55528357404677) (lf 9445602264933595545776) (lf 1958121)) (node (node (lf 82814444134824463330082835) (lf 123155772080156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068316684945203691532) (lf 1712335) (lf 1048680)) (node (node (lf 7896026205551422750854) (lf 13893058618) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103915996881045) (lf 1008925627905540248) (lf 3227913)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (lf 106115557187765) (lf 141302345441489) (lf 3342661))) (node (node (node (lf 110512261177481) (lf 1597575) (lf 110512261177481) (lf 110512261177481)) (lf 88858040197222780681601030) (lf 46734143692805) (lf 1007699)) (node (node (lf 46730922074117) (lf 123156577386536) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 5839151123) (lf 2089087)) (node (node (lf 119309428007061) (lf 126456722931776) (lf 119309428007061) (lf 119309428007061)) (lf 105015642841255) (lf 16846119067) (lf 3408153)) (node (lf 18143888220177) (lf 35738356211743) (lf 57731139018789) (lf 3391829)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 140200551866551) (lf 9076870068535266164902)) (node (node (lf 1187975) (lf 98966247473176) (lf 1187975) (lf 1187975)) (lf 10920940888539839889416) (lf 12101532526851584983048) (lf 9224480056518695862450)) (node (node (lf 117110136348821) (lf 105565196386356) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 9003002018649834291348) (lf 8658083905)) (node (node (lf 120409073868947) (lf 116561655005256) (lf 120409073868947) (lf 120409073868947)) (lf 864792845495992472) (lf 1826911) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 11476983971) (lf 11806492703664705503264) (lf 7449960491)) (node (node (lf 10805715085) (lf 10469343260) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034123400) (lf 647245) (lf 17114783959)) (node (node (lf 84023517546408279781031942) (lf 12214460470) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482805) (lf 123709622509781) (lf 3252619)) (node (node (lf 103914386137229) (lf 17046683727) (lf 103914386137229) (lf 103914386137229)) (lf 9224227823600260169882) (lf 9371950412022486253726) (lf 3473723))) (node (node (node (lf 40134926082057) (lf 10470088732) (lf 40134926082057) (lf 40134926082057)) (lf 810740302977712260) (lf 9445602263833815416992) (lf 16040927409)) (node (node (lf 14161191059) (lf 11274649640) (lf 14161191059) (lf 14161191059)) (lf 4228243499) (lf 1712209) (lf 2089211)) (node (node (lf 1261025489527685128) (lf 12483067962) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9002857885867424759956) (lf 6241869851) (lf 3162383)) (node (node (lf 12819112095) (lf 139653412798566) (lf 12819112095) (lf 12819112095)) (lf 12685107357) (lf 9445746397716005126304) (lf 3408201))) (node (node (node (lf 7379454317793767399558) (lf 1695879) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 127004935774371) (lf 97926681079912863791333380) (lf 13651140118577370775602)) (node (node (lf 46732801122309) (lf 12080021548) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622125) (lf 14295916691) (lf 115457138711704186634616894)) (node (node (lf 7969822190145161576596) (lf 1597519) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7010591510958326464662) (lf 51133398294557) (lf 3195163)) (node (lf 35736342700049) (lf 69823216705583) (lf 1603336999258325028) (lf 3539285)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 8264866511433774596240) (lf 140200551833759) (lf 57731273498697)) (node (node (lf 1302663) (lf 10201096216) (lf 1302663) (lf 1302663)) (lf 128104447402149) (lf 119310502125765) (lf 2023543)) (node (node (lf 7822230220957885309074) (lf 12080242740) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3691405331) (lf 12618104422856248672278) (lf 17249067201)) (node (node (lf 981886983952621714) (lf 126457259802696) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 105785658223678075989245982) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 3506547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8338730055520019054755) (lf 106115691421857) (lf 13503516619794991923246)) (node (node (lf 14026940553) (lf 105563585773596) (lf 14026940553) (lf 14026940553)) (lf 58827831877675) (lf 1794255) (lf 16577650871)) (node (node (lf 118208171548823) (lf 123157516910646) (lf 118208171548823) (lf 118208171548823)) (lf 1387137825643986964) (lf 123709622509721) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 14227898452) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026781) (lf 70925010313297) (lf 3375425))) (node (node (node (lf 84122371432581) (lf 1105964) (lf 84122371432581) (lf 84122371432581)) (lf 98967322140804) (lf 811075) (lf 2105521)) (node (node (lf 15944596496403) (lf 105564391079976) (lf 15944596496403) (lf 15944596496403)) (lf 11879702699) (lf 14027399313) (lf 17114816699)) (node (node (lf 88520954929289) (lf 13087801408) (lf 88520954929289) (lf 88520954929289)) (lf 1499191) (lf 14967087323) (lf 3293455)) (node (lf 14966579355) (lf 12685058205) (lf 6913040483) (lf 3195211))) (node (node (node (lf 42334217805837) (lf 14362402902) (lf 42334217805837) (lf 42334217805837)) (lf 100617059360931) (lf 116561454579844) (lf 2007251)) (node (node (lf 117108257235091) (lf 1597484) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605713) (lf 8043744303020015894674) (lf 141304358756543)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (lf 9076653869361651826838) (lf 12839366271999406604316) (lf 3522845)) (node (lf 106113677910173) (lf 96114251522628260181950494) (lf 57731273482279) (lf 3539287))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521223381137) (lf 106115691372719) (lf 131407143526599)) (node (node (lf 10470137988) (lf 15435874311) (lf 10470137988) (lf 10470137988)) (lf 8486322024707295297670) (lf 7896134315035445444742) (lf 2023603)) (node (node (lf 99516339658901) (lf 14362001452) (lf 99516339658901) (lf 99516339658901)) (lf 106114751733905) (lf 1531274456545656852) (lf 9445881521099734106302)) (node (node (lf 10404369013426501148690) (lf 1597540) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288719529) (lf 121510733455517) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (lf 2617548835) (lf 1581121) (lf 7047258153)) (node (node (lf 927837191354318982) (lf 116558433779736) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318121808009) (lf 119310502109321) (lf 8523800679)) (node (node (lf 17044108140563) (lf 12080414772) (lf 17044108140563) (lf 17044108140563)) (lf 12148170899) (lf 122610110881943) (lf 2105537)) (node (node (lf 85837127663781805736280084) (lf 14362992726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559979) (lf 123710025162911) (lf 3359031))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 55528357437477) (lf 106115557105825) (lf 17114718383)) (node (node (lf 1204243) (lf 13892812828) (lf 1204243) (lf 1204243)) (lf 12483649698) (lf 647239) (lf 1048694)) (node (node (lf 6715326495144419672198) (lf 13087752250) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996995733) (lf 123709622395033) (lf 3383707)) (node (node (lf 4228112411) (lf 126458199326806) (lf 4228112411) (lf 4228112411)) (lf 35738221977629) (lf 123710025179297) (lf 3547567))) (node (node (node (lf 110512261111941) (lf 12483354682) (lf 110512261111941) (lf 110512261111941)) (lf 30239724199971) (lf 1613893) (lf 974947)) (node (node (lf 29139004497941) (lf 13892911144) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 6107603027) (lf 2007229)) (node (node (lf 101715631349909) (lf 117660629778496) (lf 101715631349909) (lf 101715631349909)) (lf 11437512784544503480342) (lf 16846151899) (lf 3162391)) (node (lf 18144022470681) (lf 35738356244511) (lf 15504007331) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (lf 123705863938193) (lf 140200686117023) (lf 9076870068535266394278)) (node (node (lf 647199) (lf 85772107743256) (lf 647199) (lf 647199)) (lf 57727112224777) (lf 40136939708425) (lf 1859795)) (node (node (lf 117110136316053) (lf 17046683692) (lf 117110136316053) (lf 117110136316053)) (lf 864788446912512144) (lf 9003002018649834406036) (lf 9408965512754617893054)) (node (node (lf 120407060603027) (lf 17047249022) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 15101304989) (lf 3457321))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (lf 11476967587) (lf 11806208975238779502624) (lf 15638257833)) (node (node (lf 3288473609) (lf 126454038577176) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034123428) (lf 8560262138234951729288) (lf 7986798647)) (node (node (lf 47830836387863) (lf 105565330604086) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 9076770979996205891734) (lf 3187075)) (node (node (lf 121506572230805) (lf 1695844) (lf 121506572230805) (lf 121506572230805)) (lf 9224227824150620029082) (lf 140202699579551) (lf 3522871))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (lf 55528894275589) (lf 9445602264933595545760) (lf 2105583)) (node (node (lf 10134659219) (lf 10469802012) (lf 10134659219) (lf 10134659219)) (lf 11068316686594672459788) (lf 1695943) (lf 8523833403)) (node (node (lf 1253401) (lf 116560715481146) (lf 1253401) (lf 1253401)) (lf 134702322458773) (lf 1008925627771322520) (lf 3326217)) (node (node (lf 86441664369572614550798358) (lf 139653010145376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187741) (lf 123709622460577) (lf 3227975))) (node (node (node (lf 110512261243017) (lf 13422362631) (lf 110512261243017) (lf 110512261243017)) (lf 88859811084653856798556166) (lf 55531042086981) (lf 811091)) (node (node (lf 46732801155093) (lf 11275108392) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 102157552558725185994768402) (lf 70927023824991)) (node (node (lf 119309428072601) (lf 139650862661696) (lf 119309428072601) (lf 119309428072601)) (lf 105015642841239) (lf 9224371956933029675162) (lf 3424537)) (node (lf 35736342732825) (lf 69823350956087) (lf 1603338648727339076) (lf 3424597)))) (node (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (lf 123708011454617) (lf 140200551866543) (lf 9076870067985174806694)) (node (node (lf 1302673) (lf 100065759117336) (lf 1302673) (lf 1302673)) (lf 10920940892388331913224) (lf 12101532530700077023240) (lf 2007253)) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (lf 3557187619) (lf 1761367) (lf 8657838145)) (node (node (lf 837756402579759250) (lf 117661166649416) (lf 837756402579759250) (lf 837756402579759250)) (lf 833265998702641304) (lf 69825498701911) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 12013854883) (lf 11806492703664571285536) (lf 7181459499)) (node (node (lf 14026940557) (lf 98966515908636) (lf 14026940557) (lf 14026940557)) (lf 8560118009301034107016) (lf 745551) (lf 17114783927)) (node (node (lf 100615582834835) (lf 13893025846) (lf 100615582834835) (lf 100615582834835)) (lf 11363464594523139899412) (lf 119311441764553) (lf 3285391)) (node (node (lf 121508719730837) (lf 17047347326) (lf 121508719730837) (lf 121508719730837)) (lf 1548349) (lf 1843297) (lf 3244351))) (node (node (node (lf 79790579942186610048679940) (lf 11274616839) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 98967322140834) (lf 565315) (lf 2105577)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 12396576851988690042896) (lf 2056411)) (node (node (lf 1261025489527668744) (lf 126456320278586) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9002839869819446395028) (lf 6376087635) (lf 3211535)) (node (lf 14966595743) (lf 106115557138589) (lf 9445746397715736690848) (lf 3457353))) (node (node (node (lf 1155085) (lf 14227767303) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 117111478853765) (lf 2023669)) (node (node (lf 83418980732527781374738436) (lf 12214255660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416622121) (lf 14698602707) (lf 115457138711704186097745982)) (node (node (lf 7969822186296669536392) (lf 1695939) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653869361651925158) (lf 53332555767885) (lf 3277083)) (node (lf 53328528744465) (lf 69823216705567) (lf 1603338648727093284) (lf 3359063)))) (node (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (lf 8265006124671624773784) (lf 7084410014100092207262) (lf 57731273498665)) (node (node (lf 1433735) (lf 13087473688) (lf 1433735) (lf 1433735)) (lf 101716705222823) (lf 119311039013063) (lf 1040503)) (node (node (lf 7822230218758660702340) (lf 13893009460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959840803) (lf 12618104419007622332438) (lf 17249067233)) (node (node (lf 1286173) (lf 139651399532616) (lf 1286173) (lf 1286173)) (lf 33539064422427) (lf 123710025195735) (lf 3424565))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (lf 1351717) (lf 141300197744829) (lf 13503584176538449985582)) (node (node (lf 11879587985) (lf 10469531676) (lf 11879587985) (lf 11879587985)) (lf 58827831861283) (lf 1794243) (lf 1144050110474928310)) (node (node (lf 118209782161559) (lf 12214632502) (lf 118209782161559) (lf 118209782161559)) (lf 11363464594523139899412) (lf 119311441666201) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 126458065109076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064504365) (lf 12987084341976450695248) (lf 3408193))) (node (node (node (lf 92918464454789) (lf 12080021511) (lf 92918464454789) (lf 92918464454789)) (lf 1368103) (lf 1614019) (lf 1712305)) (node (node (lf 29138736029715) (lf 11274838056) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 15101206673) (lf 16846119099)) (node (node (lf 101715631349911) (lf 109964048269376) (lf 101715631349911) (lf 101715631349911)) (lf 11437260579116744491030) (lf 14832853203) (lf 3326223)) (node (lf 12819095703) (lf 864795044787683484) (lf 7181475939) (lf 3244363))) (node (node (node (lf 9887797112474236461060) (lf 15033171975) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875298467) (lf 1630279) (lf 2007219)) (node (node (lf 99516339626131) (lf 13422362668) (lf 99516339626131) (lf 99516339626131)) (lf 35737416572945) (lf 1744981) (lf 140204578693311)) (node (node (lf 32437673631771) (lf 14362894422) (lf 32437673631771) (lf 32437673631771)) (lf 9076653868811560468630) (lf 123709890978005) (lf 3490079)) (node (lf 123705863954589) (lf 106115691405495) (lf 57731273252903) (lf 3359067))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (lf 106113677893785) (lf 106115691372703) (lf 135805726941383)) (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (lf 1384489) (lf 8486430125394151096454) (lf 2056419)) (node (node (lf 117108525703317) (lf 15033172012) (lf 117108525703317) (lf 117108525703317)) (lf 12953460905) (lf 121510599237843) (lf 9445881521099733975230)) (node (node (lf 87421711769747) (lf 15435874371) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719513) (lf 14832853149) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 2886000675) (lf 70922862583869) (lf 57731139051561)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 128104984289445) (lf 128107668971721) (lf 8523800663)) (node (node (lf 30238247673875) (lf 126455917625396) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 9076798002144061571270) (lf 17248821441)) (node (node (lf 85837127663781805736230924) (lf 15033172047) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105016045559963) (lf 140202833862815) (lf 3408183))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (lf 55528894308389) (lf 141300197695649) (lf 140203773452463)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 11068316686594672508964) (lf 778319) (lf 966760)) (node (node (lf 7895918115861830975622) (lf 109963645616186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447589) (lf 1008925627905638600) (lf 3178761)) (node (node (lf 4228112407) (lf 139652339056726) (lf 4228112407) (lf 4228112407)) (lf 35738221912093) (lf 123709890961617) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 12885426183) (lf 92919001391241) (lf 92919001391241)) (lf 56628540137507) (lf 55530505183301) (lf 974931)) (node (node (lf 46731190542357) (lf 116559507521576) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 5704933395) (lf 1810621)) (node (node (lf 101715094446217) (lf 123158187999296) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091751) (lf 14967070875) (lf 3277079)) (node (lf 35736342749209) (lf 69823350956091) (lf 126459072495778) (lf 3227987)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 105015911309487) (lf 8781695141208057757862)) (node (node (lf 647215) (lf 92369177608216) (lf 647215) (lf 647215)) (lf 57727649128457) (lf 57729259970569) (lf 1859763)) (node (node (lf 99516339626117) (lf 100067638165556) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 9002984002601856041108) (lf 2105473)) (node (node (lf 120409073885339) (lf 13422420040) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 14832803997) (lf 3522857))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (lf 12013838499) (lf 11806492703664705601584) (lf 128108608430249)) (node (node (lf 5435957257) (lf 139648178307096) (lf 5435957257) (lf 5435957257)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 7986667575)) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 9076798002144061472918) (lf 3195139)) (node (node (lf 103914654638229) (lf 15435874383) (lf 103914654638229) (lf 103914654638229)) (lf 9224227824150619963546) (lf 8265145767599913156766) (lf 3359035))) (node (node (node (lf 22541666164741) (lf 10201653272) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063587) (lf 9445602264933595480224) (lf 1958097)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 1827023) (lf 8255266875)) (node (node (lf 1261025489527685140) (lf 117660227125306) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 6936804533563976614036) (lf 1794139) (lf 3178765)) (node (node (lf 10805829787) (lf 15435874404) (lf 10805829787) (lf 10805829787)) (lf 12953559227) (lf 9445746397716005191888) (lf 3342663))) (node (node (node (lf 7379382255801213173892) (lf 13422878792) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 88859811120685952352403462) (lf 55530505150469) (lf 811059)) (node (node (lf 46731190509573) (lf 126455112319016) (lf 46731190509573) (lf 46731190509573)) (lf 8781505959783715651750) (lf 14430150867) (lf 70927023595583)) (node (node (lf 6789122479188201341064) (lf 13422362691) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 1810525) (lf 3490073)) (node (lf 53328528777241) (lf 34638576148527) (lf 1603338648727339044) (lf 3473749)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (lf 123708011454609) (lf 140200551866527) (lf 1908841)) (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (lf 97318121824421) (lf 12101532530700077006856) (lf 2007221)) (node (node (lf 6641530511650192507012) (lf 13087703092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 52232641470487) (lf 2105599)) (node (node (lf 981871590655615122) (lf 123158724870216) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845495894168) (lf 105784551419033653416149022) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 15235080355) (lf 106115691421881) (lf 13355992209000575549482)) (node (node (lf 10805715081) (lf 100066027552796) (lf 10805715081) (lf 10805715081)) (lf 32438747504683) (lf 876623) (lf 16577781975)) (node (node (lf 118207768879251) (lf 116560447045686) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136125476) (lf 119311441764505) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 117661971955796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026805) (lf 53332690051105) (lf 3277119))) (node (node (node (lf 79791760533807327459983364) (lf 11275395112) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 92370051022980) (lf 581699) (lf 1908945)) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 15101206729) (lf 2056379)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 9002857884217955877012) (lf 6107586587) (lf 3244303)) (node (lf 10671579287) (lf 12953559221) (lf 9445746396616225063072) (lf 3490121))) (node (node (node (lf 24740957921293) (lf 14228185172) (lf 24740957921293) (lf 24740957921293)) (lf 127005338443943) (lf 116561655931074) (lf 2056437)) (node (node (lf 86321931657363) (lf 12482723884) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 14430134419) (lf 115457138711701987074490430)) (node (node (lf 7969822190145161576584) (lf 14227767363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651925142) (lf 53332555767837) (lf 3391773)) (node (lf 53330676293657) (lf 69823216672815) (lf 1892455) (lf 3408215)))) (node (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624773776) (lf 9371810785588751483038) (lf 7047274569)) (node (node (lf 1433759) (lf 109961363914776) (lf 1433759) (lf 1433759)) (lf 97318121824393) (lf 114912455614601) (lf 974951)) (node (node (lf 7822230220957683957892) (lf 116560312827956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282405043) (lf 12618104422856248573974) (lf 17249067201)) (node (node (lf 51129237069837) (lf 14227767375) (lf 51129237069837) (lf 51129237069837)) (lf 94905178124558541550665770) (lf 140202833862875) (lf 3473717))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 55528357404707) (lf 106115691389089) (lf 13503584176538181550126)) (node (node (lf 14027071633) (lf 13087506460) (lf 14027071633) (lf 14027071633)) (lf 102816082649251) (lf 14631420098) (lf 8658018409)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 1387141674136010772) (lf 123709622493385) (lf 3482023)) (node (node (lf 8117414157133615890572) (lf 139652204838996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33539064504349) (lf 12987084341976450695200) (lf 3440961))) (node (node (node (lf 110510650499205) (lf 12080701492) (lf 110510650499205) (lf 110510650499205)) (lf 30239321546787) (lf 1630403) (lf 17248886961)) (node (node (lf 46730922074131) (lf 13087604776) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 1008921229322158224) (lf 2056381)) (node (node (lf 119307817394327) (lf 12885549120) (lf 119307817394327) (lf 119307817394327)) (lf 11437512784544503578662) (lf 16846135515) (lf 3391763)) (node (lf 14966579351) (lf 1564735) (lf 6778806307) (lf 3260747))) (node (node (node (lf 9887797121270329483268) (lf 15033491552) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875364007) (lf 56630687899719) (lf 2056439)) (node (node (lf 117108525670547) (lf 647212) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783081) (lf 1531274456545771588) (lf 140204310388927)) (node (node (lf 32437539397651) (lf 15033172035) (lf 32437539397651) (lf 32437539397651)) (lf 106115288719541) (lf 15101305051) (lf 3359011)) (node (lf 106113677910169) (lf 106115691405487) (lf 108203214782563847118798918) (lf 3277149))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (lf 123705863938201) (lf 140200686117047) (lf 131407143297191)) (node (node (lf 253959) (lf 17046683655) (lf 253959) (lf 253959)) (lf 22542605918217) (lf 8486466157489704943750) (lf 2056403)) (node (node (lf 99516071190661) (lf 819244) (lf 99516071190661) (lf 99516071190661)) (lf 11879653521) (lf 9003002018649834406084) (lf 9445881521099197104318)) (node (node (lf 102815008792731) (lf 15436636262) (lf 102815008792731) (lf 102815008792731)) (lf 101717107875993) (lf 15101305045) (lf 3408169))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (lf 87650737709102135901454371) (lf 70922862583857) (lf 7047028777)) (node (node (lf 1140957193) (lf 123155503644696) (lf 1140957193) (lf 1140957193)) (lf 128105521160357) (lf 8560262142083443769540) (lf 8523800631)) (node (node (lf 47830433718291) (lf 139650057355316) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 8191327264458147414166) (lf 17248821441)) (node (node (lf 103914654638235) (lf 15034081376) (lf 103914654638235) (lf 103914654638235)) (lf 7010609527555859234970) (lf 140202699612375) (lf 3473719))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (lf 55528894341157) (lf 7121298999747529801888) (lf 1144045712428351662)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (lf 11068316686594672508940) (lf 909391) (lf 8590901352)) (node (node (lf 7896026202252887867526) (lf 12482895930) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103916265447573) (lf 977398781112287384) (lf 3211529)) (node (node (lf 6375596055) (lf 15033204832) (lf 6375596055) (lf 6375596055)) (lf 33538661785629) (lf 123709890961569) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 12886007872) (lf 110511187435657) (lf 110511187435657)) (lf 56628540203047) (lf 55531042054213) (lf 974899)) (node (node (lf 29138736029701) (lf 117659019165736) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 6107619411) (lf 1153058959936684220)) (node (node (lf 119307280490633) (lf 12885721152) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091735) (lf 14698569883) (lf 3375385)) (node (lf 53328528793625) (lf 35738356211759) (lf 57731139264581) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 105015911309471) (lf 9076843046387410583718)) (node (node (lf 9961593105864873607174) (lf 10200907800) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10920940892388331929636) (lf 12101532530700077023300) (lf 1728691)) (node (node (lf 117108525670533) (lf 102266661453876) (lf 117108525670533) (lf 117108525670533)) (lf 3691421747) (lf 9003002017000365523092) (lf 8658083937)) (node (node (lf 120409073901723) (lf 13893173320) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 1008927827197329564) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (lf 15235063971) (lf 11806492703664705601568) (lf 15638012073)) (node (node (lf 9731940489) (lf 92369446043676) (lf 9731940489) (lf 9731940489)) (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 17114783975)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (lf 6863008549520194945170) (lf 9076798001593970114710) (lf 3227907)) (node (node (lf 121506840682645) (lf 15436734566) (lf 121506840682645) (lf 121506840682645)) (lf 9224218816401005428890) (lf 9371954918371161129118) (lf 3391803))) (node (node (node (lf 22541666230281) (lf 10469212167) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063557) (lf 9445602264933327044768) (lf 1958065)) (node (node (lf 12013707411) (lf 139648446742556) (lf 12013707411) (lf 12013707411)) (lf 3154468903) (lf 1958095) (lf 8255135803)) (node (node (lf 1261021641035644936) (lf 123157785346106) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9002857885867424759972) (lf 6376104027) (lf 3244301)) (node (node (lf 10805829783) (lf 17046683748) (lf 10805829783) (lf 10805829783)) (lf 12685107381) (lf 9445746397716005191840) (lf 3375433))) (node (node (node (lf 7379454313395251101828) (lf 1105999) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 100616656707747) (lf 55531042021381) (lf 679987)) (node (node (lf 46732801187861) (lf 139649252048936) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 14698586323) (lf 115457138711704186634747966)) (node (node (lf 7969714099905612644488) (lf 13423370312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 135802505322647) (lf 53332555817045) (lf 3522841)) (node (lf 53330676293661) (lf 69823216705591) (lf 13134550210374361710628) (lf 3490133)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (lf 7084274890716363292816) (lf 140200551833775) (lf 7047274597)) (node (node (lf 1695889) (lf 105563317338136) (lf 1695889) (lf 1695889)) (lf 92919941079177) (lf 114912455614661) (lf 16443416757)) (node (node (lf 7822122132367603810436) (lf 109963242962996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405347) (lf 12618104422856248672326) (lf 17249067233)) (node (node (lf 981886983952629915) (lf 13422592072) (lf 981886983952629915) (lf 981886983952629915)) (lf 864792845361676440) (lf 105785658228184424664121374) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (lf 15235113123) (lf 106115691421873) (lf 1957999)) (node (node (lf 11879456905) (lf 102265050841116) (lf 11879456905) (lf 11879456905)) (lf 32438613270563) (lf 12175328519692063703106) (lf 16577781943)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (lf 1387141674136125460) (lf 123709622509769) (lf 3350935)) (node (node (lf 8117414157133615939732) (lf 123159530176596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 70925010329633) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 360455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 98967120789636) (lf 680003) (lf 1908913)) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 123709085524113) (lf 17114816731)) (node (node (lf 119307280507029) (lf 12885450816) (lf 119307280507029) (lf 119307280507029)) (lf 9002857885867424645268) (lf 104576584825608357357961242) (lf 3260687)) (node (lf 12819095707) (lf 12953559197) (lf 1859683) (lf 3162443))) (node (node (node (lf 24740957888517) (lf 14362001415) (lf 24740957888517) (lf 24740957888517)) (lf 127005875314855) (lf 109964384813188) (lf 2007267)) (node (node (lf 99516071190675) (lf 12885426220) (lf 99516071190675) (lf 99516071190675)) (lf 26941055115281) (lf 14698569875) (lf 115457101795695841518534718)) (node (node (lf 7969822190145161560200) (lf 14228676692) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076626847213796245654) (lf 51132995575837) (lf 3490077)) (node (lf 88521357631641) (lf 96114251527134608588390430) (lf 61029942616163) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (lf 8265006124671490523280) (lf 9371810785588483047582) (lf 7047274537)) (node (node (lf 1695903) (lf 10201194520) (lf 1695903) (lf 1695903)) (lf 128105521160359) (lf 119310502125705) (lf 974935)) (node (node (lf 7822230220957885309060) (lf 117659824472116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550840499) (lf 122610110882003) (lf 141304358772929)) (node (node (lf 51129237020685) (lf 14228774996) (lf 51129237020685) (lf 51129237020685)) (lf 94905178124558541550665754) (lf 123710025195679) (lf 3506485))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (lf 55528894275619) (lf 141300197744801) (lf 17114718439)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (lf 11678343330) (lf 6241755205) (lf 8590901352)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447603) (lf 123709622493337) (lf 3514795)) (node (node (lf 4228128799) (lf 123159664394326) (lf 4228128799) (lf 4228128799)) (lf 33539064438813) (lf 12987084341976450596896) (lf 3506497))) (node (node (node (lf 92919001325701) (lf 12214919222) (lf 92919001325701) (lf 92919001325701)) (lf 30239724216359) (lf 1728707) (lf 1153052362061512880)) (node (node (lf 46731190509587) (lf 109962437656616) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 1728595) (lf 2105533)) (node (node (lf 119307280507017) (lf 13893107776) (lf 119307280507017) (lf 119307280507017)) (lf 11437512784544503578646) (lf 14832853147) (lf 3490067)) (node (lf 14966841503) (lf 35738356244535) (lf 6913024035) (lf 3342667))) (node (node (node (lf 9664831620) (lf 819207) (lf 9664831620) (lf 9664831620)) (lf 6715398561535624495238) (lf 98531217785703672605851654) (lf 2023651)) (node (node (lf 117110136283283) (lf 1695788) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 1531274456545771540) (lf 140203773386943)) (node (node (lf 50031738724379) (lf 15033983072) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974313) (lf 123709890977949) (lf 3506467)) (node (lf 123705863954585) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p2192060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e3634d86c29717166c2798524971304dc0514b878b3a1c025bfc4ef0a0d2dce5b58b730e1a2dfa5c2c2770c1d2dce5b58b7311721c4c5bfcb7f117e2e043614b8382121432030c06108e612aa5c0c6150d321a6c34e869f0d42233c46688c7116a18fc240861104ee232c31188ae96ff2dac31088ca96fb18fc13b860a96ef1a143814b73918622f452d8b7316d62ddc4678b7b8e1e1b0a5bbcb770c7e2de25bbcb770e061abc5bcc8cd0c2e232a5bbc61511862144204840b01462d7c32f84d916eb232c31088be96e71a6434d869d0d42233c4668b6d11692dc631f8b6f880e1c0a5b5c6c50d321a6c34e86a1119e233445a8b6b11921b24389870d11722db62038ad58da22b525b5c6c50d3e231c34e88cd0d36233c34c8b698b422d9e38d863f0da21c025b2c9ef0ba92d8e26a85cc96c3230c45e84bc96bf0c2418080a296bb136405147d781760b7c051472b8e561f5c25b4b5b827612042954b5986220ed419a4b578bb217b25aac4870c5a120a5a9c1d70325087e2408acd0d16183a10dc21b0126087a5a8c1d90aca16ba37ac4e10a3102b624880ad091d1bce37a86610de52d3e365839c969b1b2436186210d36273a5a5c5ef169327f419a4b478c4e1b225a2c721136d2d0e32182ff0cbd2d0617482df05611fae41f87ea967f1a9c1f7835e967b27bc3734b3b87de0e7a59cc6b906e92cde240852e8eef1f6425b473f8e7e1dda59ac62f05612cce21986c30f76199439c87e90a012cc63598374965f185435f4b2d92520eec4794b2b882610540514b29877623da593c717164b1684591c6b10e092c861f7896a963f0edc4784ac187ba2b0258ec1051637163434984ed0a152c661e883aa95930c940c3840f15912ace1fe8ab2962f1c8c2244b158b261bc2572c3ab075e07445724b1387a21b9a588c41106e92c3e139840d06e12c361e283c311e12c2e345850a96131a4c583c58d07ae1b9a582c07f03712c0e2e6859d09792c062c5820715ff13542a185d495fb1c4c57dc69f0d852be635086c295ef0f041da88f495eb1c642258af38812102c0514af1856208a41594aef87f60dd2576c26f06ed2bae13980a295d328b42804ae785fe0ac2572c2e301452b8e540843295c31a843604adf8bde206e40d873d0f3a0cf256ec69d0d3e23b424088e68eeb21143ba4adb95020cf256cc5cd0baa074c10b4ad78d6610641ba4ad58c7e1c0a569c62f122d2b461ef842a959f1b641d84acd89021ad42954acb8e261b0a564c375158f19f41d54ac58e4a1142561c26f064e0dda560c6d507552afe1878338957b101c35987029577005c55cc45b08ba12aa55bc339156b27f42f74ab387fe028a558c81b106a1fb2557c27315472a8c2018aad8d060de2555c26f064e0dc2554c2dd154f07440514aa585fe028a551c40306e12a8617e827305612a7e39e879c8ef31d043bc4793906a1e4a54ec2fd01452a6e422881695330acc158822904ad2a5e126834e952b13bc2854a9388f212aa548c4e10a012a3e3588528951b1204307479b8aea140a3b8c8430ee11e3e422878e8f231e443cd4a8b8d2a0f541a84a8986462a1e07b83508f2320fc3c84a85860a23da541c79d0e7a206c2f84a8193be1eea53fc54101f205ca53ec38d071e244253dc5d90be129e630b86c692ef25dc00b4a7789aa12b253ac875133e028a539c4d50ba929c627880d4903320fc40c4a6f9286218c00b4a6d92d61c5c4b24a6b8a86084c0ba4a698e4a1752533c305056129961c5838d11b1298e4e389cf1382168436886b10e012986182865e8ec721043b14a5f908e201252ec1d90329296e36984bc8e8714643f987430ece053252cc35f0f4705343d188490ecd295e04784b70ea6210c3ec4a5586e60ddc0ed81448b1316242854a538b1a1b9a528c3ef125d293e2c3850a949b0fac505ca0b0859292e2de8a498f7e2036407880c948f1ee42164a4589da14aa521c32301fe0d423d5c7410f5529062ba81ef0b79211e4248846947f1b543484a3d83aa034c0a14a3b8b2616f251cc4ed0a5128de2bf84bc8f431d043d04a3589da1492519c64d0ba128c60a787998f3228be4228768945b1fbc3cf4a2b81f213c42854a298422028a4f1c40713c520de41b8670944f0c140fe844e944b023c02b875110821d12511c18707551d6e08883548e6f023c39b875a9443090419a4a1f848e0cd250ec2011437085405149e3871e102c18280a300ca278a50cc30700ca0ac250bc245066928560fa842e8fdf1cfc3f74a1389b61742508c6170d89283e30b8a00941b0f541c48448904321244104a0b86ba28263dc8a0790921e8a502c00700220952501c22f0bc91d3e41f87bc8e63000c047872d10861d4a03ec1a5034601f40be874f0e5f000c398872e94031a7436249ff8bda27f63ce89f5906a206a4f3c9e70c7e266434e89f50d8927ee279852e93f30c3c19b47c18e821f024fbc52f02420d7a4fac9e70c7e27b44cc49f3880e10441ed49f1908a1fa24f7c57d0979279e38086af1332279c4f6c617132d1b1e38986c693d7024c04a841a93d3000c25b872f107a1f6a4f3c70113cb1a6436249e385620acc11482828e771cec3cd49e189b60c1c32f49df908a1e624eec6d70979276e10581fb0145276630b8623133209dc46f49d78c5609dc15849d588ce13f24e9c22b057d) (ReplayFast.packedGroup 6 0x15601d805480a700ec029447f808211fa098c03d02612e3e3158c388e17104438547d7899e1f5a5bcc4cd16f12dce3498b7294871a5c521406f808601ba036c04300d901c6021807089bb132426e4145808a05120a4c0450291050e02281428503011c140427f808e09fa141c047050516be26685ae89f3117c27c447588b611d223bc45b08ed280e2308a028bcb11842f245b1899a16c22d6c4cd0b59121e22e8486890711742414647899e191a242c45d0909051e022814685cb0b9415f41ab83562e3a5a8c4cd16a128f60228a3c9937101c38e844e99331ad42408608992f1384096851897cf12045f343ad875a023a64ac6150561324e3938afe8e171acc36c870a8e5b1cb40014c9180b60aa2646c39f191a0cd2647c39f191b1e5c3d6c8490f59322e1bd829b072d2aa605d8aa899131a143054c87827e0dd2642c61d0d7d320e31386c4906f135429b85cc8fb3212441b44b7896e18e43ec884310593206032870902ee31fe016808298fb1ae40a0837498f71a24382455d8aba15643824c79808a011c44486b306f531de3448372987704ec2934a37929230ea418c88d048a22a23abc3cb0eae28da119c2330d211d5e36c840107960c045af8187074e0eac19582be8a5b025404984208a4f149c340852c875b20c43ab43a7875a1a241d34bc58d362f1263ac245120d31ce1878b9498e311ec2544c6f8aba157c1d54c6d8d3e1a8449b4c4f989e12f223cc45b08f128de200844c9287250c51b88b698d718a431f865e98d30e3c2284c678d42319631186c498c704d42944c6189c213fa575c37506e604dc5754c5f826605b262ec0cb18b700cc08e4c59824205b262bc55b0ab214925d7c69b175d315620284030145314e123824111d53146350893c989f116c22e84a6953b0c0c54e4c4d882e10640514c4b89ae174a624c13b02e91c2603280c08e0f1c2433e8706988f133c264865e988b138428d4c4384ea19143054c418cce19946114c3f8c7e1c0261ec305089d30ee43180a293bb1b644a189dc987319cc33b82750c82182a61bc307186b01a41584b858ce619dc5c24c338ce619dc31f86290c151ca64208729000530c61ee835c985f01ac1584749907a1d22616c6af0c7e1822615c6af0bc61a42614c68708be19e4373855b09792abe1c18aae984f14ac29684f30b5d309660a892698470cdc51684fe98432b2c4b54c1f8c4e1fa260ec3890699306e60788ce9833233c1e1896a982f25ac60ac3c11215304e46783c7121530460718c04981f0f144854c0d8d8a18844e747df8fbe12da504c83f141210ba605c0eb1809302651784fe980f176430d8b930f0e17b2600c315180130160a98799066d300e18883b5066d30061ef883e893f13b424f4bff8b1a142a5fecacb13952cf64c589b316792fee07183bd066d2fe627685330a152fde2c0856a954f0ddc1ba82e7154d2fd64cd8bf38c421b125f8c3b71215127e294849f0a5d2fbe1b88375052e19cc1a94bed87a60d32288c0eb02a5142628486790a212fae33e837297d313842338501156217aa5f3c06b09552f961ef83150856282441f4be38cd213fa092c129024a1cc25f0c245157d2f7e233899a97bb096c1bb4a9f88ce2f023c5ca9f0f152f6e12289ce97b309bc52a483f825a1ab41af476f88fa17fa3b5c83f0ed51d063a0876e8ea71d4c0474333862209141998bd78f32054a5eac10b06a12f4e1ee844e83b307640cc473d8e7a1e2a5e8c12d179f07ac0728a58979b0b64160481784ee0dca3f4c7130d911ce639c87e9102e13fc33585ec97971a7c3624789907e1e225d9c0e517652f2636286630cca17bc5588500978f04fc1bb4bc387722f0a5e2c6a1127d1f6e3ed84b6978707ac2174a2f945e1fa23c3ca9b0f0d2f062ec85ea977f04ec29545b58b6a05325dec1f502992eee0778575176d2ee62338a90976f119c2814bb582760dd25d9c1ed176301440a94baf8d3a27425d6c13b070e0dd25d5c23b06712ea60758500974f2ad45ac4ba58d3a2e8e30e86c4974305641544a5b8da2262c4d98a5a973f1a7435089d1127e04ec5664b9d84de0dca3eec3b708591cce25b87330fb91db6407876c9737188c4e7474f86ee0dcc09083dd029a10ac3a7876a97330eec1888a20945307fc5144b9782760dda5cac6ab04c20d721abc6a10d890d361a6867b06ad2e4e30d8261051d293618783c114992dce2c08b72972303ac19e47f390921fca12cc32507f60eaa129c253001209625c7c0cd1703157c0ca47b5841e0c0c1c7844e87930f2418f834e87f3023c1fc875710621ed25bcc1d316eb02ec0514b7389de143a5b5c3d50dcd230e5b588c316e92d9634d8b038e221b0a50dc5a313df04e429448c396d62dcc4648a1b0a6e231c34f86c30e1a2c0c46787111172232c26a88bd118627bc30a88510c46185c45788cd060a197c32084bd16ca28742e84b65918621442cf85c3014601a40608083006200bc254860705592c0e5b58b731192286c29b88c70d3e1b0c38686151186214436888cb0c46185c45788cd09aa2d0c31f86af13c21c0c38081df0145286e5b58b731192230c45e84d517021b0c3868a1b16ca22e438888cf13de2c0a5b2c70d118622f44288b5f04022d9250dc70d0c2a197c5bc870d118622f442886410c7e233c38888b913de17342ea81d31435)) (q (ReplayFast.packedGroup 6 0x1d9c3b4876d0ed618d43df8809057610bc2df87290736071c3aa412383ce021c5de815319ce048c14582890b7e1ca440682bb044d10c638a89b085e71b0c33284bf0a021a8434f856f19d207d42cc8431009a11a40a9876d0ed61efc40482f28b331c54443443183ea10c43b6876b0f7e20245a382f2886307d45d881530d92188c146800108e20f843e287c708621f0c3f187bf0b32134c40685be85e70bcc3a883ad0fc2200426985990b7d33de22f84610d210bce17983e1086133d626084c50b7d33ce4d8871912b912fe27f84bf0a01155e39987fd0af1153e271817f0ae2153c2ab4cf188ae114c2804cef85de0a3a601cb8d180603ac6784c0399d233c46018cef0f3e013c0f8876d02a533c638a892699df0ed460186c90d8631043cf89df0c46189c332869f0d421db43f787bb0a0212fc6758ced0eca00040f283e3085d1d9639089a48003333c3a883ad0f8a1d942388001009a04c40a74ced85e60f842164ceb876a0c440fa8c0b051a2b8a674c7230e2a25aa673c1e5038e05322a7c4e30a9e13fa672c0eb1805338e280846f0e59338639188f699bf1b4c66dc8e319b533761f286f099b7002c00a80130ff533662028b5e8adf138c2b784fe99af17b414785d704b6182a12fc00b04bd33561f28bc299a70f643734cd18bde207c40e87a10fde0ce43378ba8819309045c8879d0f261e7c65382cb058a01e403b80c898e3272466889c28e5f31c428b40c981d60c4415b82b505721f6c3ef872f0e6e13940be81230191327e4af8c9e99a313846594c75848231d2667c03d0076053a571cc03076a2b8a65accb50a5533265168cb2976703942ba8cc91765333654d87d099971fb44fa85ee99931da44f88bb6998f25244284cc58da632f2650c91b1941330e12185ec998304840a74cbf83ea07ac4644cbd926600540058013106932ee3dd8cb993e232ca65bc7f30ecd32d60a085af0a4932ce072857509fd2c563658b1496af186c5ab4cb188ce17ba58ac6a516291f2e39a87cb08a932be35582610c3632ba2dac12d09c21e5c3cf87f30eda1fbc2da4caf8bb217fa2dac8410b6a13fa656c22f0d21214600588509957075c0ef856a99531e9419c4759809e07cc0a945df856e177c3ac4ca785ee01d41654bf791fe2fda5ccc0eb173231d419c4bf780162fda652c0131005328e48d86e70da6328600a8013001620a264fc0150026002c4154a218f76277c5104c9d81d60cda64bc32301f60d42627c5270a52012427984f5002a117a5fbc013002a1fda59fc68b0a491f7617a87dc96170054009883890a300540098a6e84bf0054428425d84be0972567c83f10820f742c88704958f0ad4398425d84ba049255cc9e311620edc45b49e387720f1447a498b84860a4a353c6a706b9261e4e3862311d1260e33a86870a1505961568165055525fe33b8b0a92f719d41d54977861e21c419b87a593be1e924b9c6db0ad525c629385290d6a12124b7c32508222b3a4acc32d065612ea496c06709b2030248ac69b175e09ec3ff48f98db621a41d546d9864a104436c83a891bb016c06048bd8bb61f6244dc683158d21d633d868f0a1d21c6187835e90df0c3c1ae460d8c1a19fc3084869832212ea428c0131079212622d850e908b10244f147578e3a1d5a421c53b157121063568c96802f21f400b4839909a20e241ac85f106920ae433882a90532174414483d90ea25da412c8791049204e4428812901f214440748039102200a3ffc8890ffd1fee42a87fa8fef21643fb47e590da1f9241dc6d317ed1f562658b3e897b21c425e47b790de1eda22ec04908b9121e26584868907132c24144858996121223fc8710fa91156261845508fd12f643484bc802b005425e400b801612f2009c0130979005e4bf80169073226c00b4835925a005a415c959002d20a648a8016904b25ec00b4813930e005a407c8bd002d200e4c180168fff262c00b47fb91ba005a3fbc8f9002d1f964b780168fab25cc00b47b792e2005a25dc4bb002d117622e801688bf117c00b445b88b6005a230c461002d000e3db80028f0b1edc3c2474b8f6e1d2a047c803011d116641e845889d720f42754781907a1e023e5c83d0f951dde42187768e5b210c39647c790861f1a3b0c8430ec11d4642087508fa7210441547c390821ffa3c6c7c30f191e563e187948eab21143aa47af908a1eba0e5c80f0395032640780c88eff203c3fb477d901e1f523bdc83510491d7e41a87d28c6b212431a45579092155a3acc8490eb119c641c86708ebb20ec3384635905218d222cc81308b1155e3fd855689d71f9427542278efe089a3acc77d044d072e3bd81ca81931d7c06447558eba0322047c759011d1d463a8808e8e6b1d5404740038e6a000a575c38715d52e7e6238c4e824b00f40924a4d8d4e293225bc4c7096d2ae634d8b9e95272ae45494a258076289210fc6b5043d324e34e8a78944f0e3c5134c378c5e30da621c6af188530e61098c92928725244a14bf789de2fda030c54100c12d5630b8b56967f11745aa4b0f864a2c3a550c315167d27661c18aa08c7b131c31e45e18c422762136c03f04d909a601f826884d700fc13544eb88ae13aa22cc4590bc118ee263863a89a71304269447188a611c231cc4c70c71166626285988b2b13142ca4597898a165a02bc03b00ad) (ReplayFast.packedGroup 6 0x356631089509aaf1c341d9894910c6355c4a888510c2e188c369895311ae1b9c1828b8f16ba2554387894f143a11a4226845103be0e0c2104b5d98d635445ae4d5791ea1c344a4886312a2214430b86230b0a15f44a988d7116e253c18283c70e1e243c4aa8a0d18d613645794c69840a31a23ebc4070d66112c2248c7b0fad339e2408ce69aab16846a9c71b0e01354631f86af1a9f1c040ef87029a9b1a7430f86c09a9706242b54d4986a6009c0364d47861e0cd26a2c12d061e03ac5188c9c9a870a1c0a74d4183ba050a69fc321064629ba69ec66f0a35297e2d388508de31bc452f85bc81bb0374074872c9a77091c47a4ccd8bd633342474d398d02143269bc9f109f905260ee81488ef71dec3f64cd98b22336269ac0e303d62f5e5eb833c98f7073c0e98c7a9a67009c01982ae9a63012c158411f823e201a697c13b177e149c34786f906e934b6345867f177d31ee63d8374984f0c9c35b827b06f5194e32986e696ef1abc31f871b16ee184a524c52b0a4a077406581428ea329242df474d8a4e14ac613868f03be31f203dc7510e9a01ea695c4e10a2d34a624785fd10421f3a693c4ed0a0d349608183509a4719ac2fe4d218212143401581729a3f16042854b8388e62e0a5abc24516ad1f2618780eb0b6a3272238c47100061f2250bc30f142d347636985810dcd047e4f884fe82330464003811e9a37082418184509a330f540914d159292345268bc9f10fe934562c288509a2718942338cd09a2303ac4bb4d0f8bd62ac655884fc99a303ac6684bc18fda27d45e04d0d8fb21e5a685c32106fe2f62684c1ed0299202e127824d14dd1d7e3af880a99b333643804d078d1e142a605c17502e6080c08e4a8183ea302a170c42f150210c2118c2e705d21c0a073c2e1046100960738d0102a61da44ef89f1067200945d44d0584960ce2680c01f00423402652c83f194a2102118c231057d2a961838aa49a0700cc08b4aef864a2bba668c24519a219b43358d0195d20ce2668c24519a133fe3328cb299fb073c0a14cfb89aa12ba50dc68f0d06286a3d3c77b0f4d33e62838ced8a1600d423b40e1809a03840a94b89870a31541b9837504fa2e22675c31d07020dda673c6b902762912398c3270652116a18cc12b024e1cc218bc31706321cb266cc6370bf932ee174827e96671c9c5994cb981ca07ac5d84ca58efe1ea2601c8b1192e1fda585c8cd021a2c2a5eec8b5021a20d25ccc13f09ea2b325b5c69b0d3e2cde4e5899b138a2cce26a85370ba92cc64ca8481137d2c2e46680fb1025298e08680fb1079176e2ed85ea917719ac2ff484f909e22ec52b4a158c521f8e35b85e304f6182a3f0c40716611f761e988b08f8b232407d810d002d1e3e19188348cc326a44c0887f14ad000600088d70d922394446878f0f8a234c33088d90d861a6434d86a10d3a23bc52d88d516e223b2330c8e310aa33941da89df0d861eec34c869b0d3e1a8434e88ef14b6239c46a88ed0c7e1c0c33083dd142a23a23e9c40716491f163e288d916ca1f1446c869511de296c37388eb07660f6430b88af19b623b40f5863f0d5e1c0438185a70b3a0f7447388e9085e138465d478f8f1e1c545b288ee8f8f13cc34847c599be1f0e34a8b6a8f1f1c8c46c47598d361b123aac6b5166d1cae1be845119b2112a394c35d04ba0d7a330c5a114263134383463d8cd21b3436784bf0fbd000600086c90c6b188c4dc425f933e097a000c001010d166634d86c085f71b4c450800b05f5021e364862311510006043800112a215be31186c880032e3400045578da6327a269c6d303390e6e17b829285170a440908bdc83e3013c0f48152833b26ac00a800b1949000652d800101d60394364862312461a5437383d91195000614586c90c3e189c31183b3033a248c1cd86c30f3e199434f86a10fde2ea425f800112ce0f5c4618cb3139e273431f8a628003296c1cd89df0f761e7c3b6890709a633ac57181e503e233b43ee85570001153e34f86f488d313542e8428b94b61b9c33b86730d92185431186270c3e273c4cb89cd0c7e18242408afb1381067652d86950dce0f541ec86c90c46232c4b38a5b0c46241c31386e7076607ac26984330d862ccc23487b90f761ef433386610cca1a7c22987ad0f1e27c43b5854f097e13fc0a9804d051611c43e282cb058a067415c839f0e56155e1ee89a513622c944d044d385ea241a234c1eb08661b0c3dd8665197110c61888c9c87370c445cc40898d422432043c08701121c8c4a04395863a0df41a7408996ca1c544aa4087810e022217dc8a10da62c2a044cb8d01110bce1dc81ef085d0aee25f855681131c5445640879806021c0448b8d03cd02265c6808883e701441484089811233a2091c31d06fa0d42044c0e501ae07d409181f308461a5421987bb0f1e230c1ec81bd038e01cc11d82cb011107ce17a8088838f0d541a6831d0729021e5c6808703ce07cc3ac876d0f7e33a417d81c6810f021c0f342278e321c944e541e78e2a1c844e54087810e1fc43e087410d9233a40fa8153051a071e2198123876e0222043c43119e215bc36186670cc2198c332869d0a0212fc1798ce903ce10c41f18087009a054c3b687bf0fba022638a890a810f079c1f18089010e1b245a3862308e21f143e387d30e561f8c31e84d30246))) (q (q (ReplayFast.packedGroup 6 0x17fc3bd85009be311f427085d90c32119c2f78815103a1fcc3be87ef0a36124428081210096035c0b94def820e37b612783529bd7161c4e54bff820a2ffa6f4c12d1a11379e3ce89f50bda3796123890a9bc726cc00a80130ffd37862ec86190bd936861fe89d3075d06460c8832d0022001c47c8da1075d377e0c8832d0022001c36a83cd1b3623e2691c7f31042348c28d4ddb86063642648c3031921367e1fd832506e52a3631686b704ee1204546860f06060bf46ed4a8d84ee18b4546868d0cfe09dc3168d9e9bbb374468d8c549bb71a346eb4a559b6e29526ecc60f090701242414dd798aa31f40514dd5864a09cc20683729ba7141c28580350196118202dc30300b60aca6e8c44908960bf46ac4dcf8bc609c43054bd980222f626a4c4770a1d02de05b8d489b9b13d409f852e8edf18642ec876e9a9335241574dcb86ee076c1b94dc98cbe02f426e4dc78c8e197a6d5c8cb021a36aa40cc8190fd6119c0728a5e8ce3146c3bf86709b8b114422484091ab1370e12388f69b831dfc40e4dbf865205126dec4f11b761a3c1a94dbb849a093c22f4db988ee14326dbc045008e0dda6dac273082e0dca6d9c2ab00520ac25ecc32717b12e761938b9c917722ec28d41d584ee0dda069c0d303a9367e6cf8373056201a462a4db18bce1f6208fc1ef0aea047a6d7ca431b5b093412787fe952f0c8454b4dab900603ec4654da98daa0c7c1e783aa9b4f11e42544da587a6048a6d1c50b0a0e03fc22d4da185c60afa6cfc043008e0ac26cec3fb0891366e1fe82bf075d34c612d8d308b7b10243218702823f047c2de4d99899e13343804d9781462bcc22781d30e0936561e7834e9b2701ac1594d9180d20aca0eac1d50289293e2988a4e9b1f167436b87049b1b0c9c13d83769b1705c401381749b1300ac23c4d87864e11726c2cb31114e26dc4748d7b9a26271a170c3b505c102de15580b7055d35e600882569aeb03bc07188a2978f0ca45e34aad939e266c4de8bbb124d0dc6556837094c31c8c5304cd38d2a334a5bac1cd16e9184635a862d090218426b7c09f014210823e3c6d70d621f1a543c32307162a1a6b4c3bf073d27ee25d882508ba011435889fa9a8712f4009801508be117441285a10d6214bc292853902850cbe00a8013001612f41978cf696e30014014802f01822bca5b7c53d14e52db66a18360967f1c74203844894bf140433585ea90c7199c362472f8e5e283c4a947d39292297a397cb3f12822dc4397894f16da0c1438789550e1a296c4a488630d5e1f4c31f894516de18841ab892896db1b0c59f89410d321a74350869b12a624a44aa871916d90de61c7830305fa3154051813706f1359e0998a7e99cf2a6c1238b54948b04ec35c8535148930e6182838304ee1adc4eb8c3700d631542278379039e08624eec723089d250e39187b48fa71c74635863f09b22772397cb3f12821c943e9872f0d8921463578ce68e5f2cfc4a08b710e4a1f4c0cd894910c618543108617128a254c4a184d5060a355c32088f510a22874123857d18722ccc2ea8469112a253429e85910b3e038c4a580a3067a1384034879701821fcc04180310e5d2dc659f894111ae188c6b3870d16e2253c36287d38d3e1a8434d894d1252255452d87d296e31c343878a5b0d8a1a6434e8b7112a5359e2b788d697131adc5c44d6188ce2f2269dc69d18c92b563688d510d5e2b545af840916b9339e32284090e052cfe59f89530c2e358259fcb3f11ae188c6b04b3f99ce252c6ba83c31a7618b407786990d3e1a8434d8c41129a24a44aa8575090209dc4a7860f0a6e168459f4d3b9596253c36187111ad1339e69d8ce69acb1eec4ef83370cce1b0a673cd671af627fc6bd873b0f7a1e7c3b68d751ace0f0c0cd833110c2251c30b89531ade339c44a81eb1aca253c389842f08662d94361814d1a6a0b3435081c501560fe26b2cd791aca360657d894c9acb14f46b24ce78c2e254c31188d70c2a1e744fa854100d6339c6c0894e99cf339c5654d83870e04dc0ba4ce78a821a7c350894d19ce24a26bec38713ad35be30b89530c46235c30a8d7b0f3a27d46ba8d671292218c06b80e3112a15040358d7d12521a846b78d8199f6118c2f84d7f82ee073c0b94d7d870e09dc158817702e6073c5524d7b9aea0f0c0cd83311292218c19a833d061a0c3c0718929112a35ec30a86230c2e235c4a9838704ee01ac35b8377056204dc5524d7b8cce35ec363894e9af7199c6bc86c095bf142c28380d708c62b7a6bcc4230e1a1c441ed86930b0e35de52d86e69aeb25143108d609ae71e0439a4d7188ce14026b7cacb129d35b638a86af15a935ae31186c09ad31c844a48d689acf17644a989491ace1c343898711129e35a64aa8a5b0c7e1abc380859d10a1359e33186c29acb252435a8481171621426b0c6c50d3a1a7c4a98d611299358e12285f296e31b24362870f0d4225545b889289ac31ad43648b650e26255452d894f0c7e35526acc2091ab1357e18283890555250e30a89430d3a1a7c350869b12a6253449489550c7e25443108623128a235c24082770c19357623d8d2a9ab7091c4a84d5983f2028a4eec6af0e3a277457987029aaf1c9c26a865e92871b0c3868d59128a355c4a08b650e26296c4a789430d2a278e57b890e92870ecc37389e31285) (ReplayFast.packedGroup 6 0xd3c1a88d6f049e0ddc5a4c0cb08fd107e4c789490bb21b9c2b689a71236283420f8683063a36646b749a78bb21c2e18882470776186e5a485ec883f384c1c4834f06a208ec12780d70bda11fc40e8a430fde2edc4cf42a1813e1b54713861b12360c7c34a83af05421c8c3e1838903560d42150c6d50c36246c18f83af0752107c12682a08c37176438587150e4626cc4af86a30c2e186a385c2470daa176425c84c9099a133c30b85ed103e20743d087ef0e16257c5308e150c5e26cc4c78e230e1e269c70b8b611a8e1b9c2b68587133e03bc5db4d478daa19ec34983a9133e0fec0778abf12651c2e2ec82470c2e17b440f87a10782351c38589329c4f0ecc1e683cf12be246c123870b1266351c6efce070f391c2e26684cf0e1626cc3518c078c2e0a9e38886c08543257c36a85d90d3a185c30d891b063e1a541d483af083e093c23f80cd06a20a8415386c10e1a311a20fc6950142027c1aa834f03560dfc3738715083d186e12383c10bda207c3d08d470d8224cc38886d913650e8e25c80a10992133c5fb819d05820afc07386d5046e389c30d88e31c4a26bc1d18a6112be185c38887131366269c6aa8bcb13450e8e38684cd099e301c1e683a312be1c1c38889b2980f18bc4c786150e1a1b542678c0712be1c4438989b3134e36646aa867313461b9c2c3899f09c22ac2603c0110daa12e404f84c9099a133c7098e15123626cc123870f16aa269c40f8e170f422d840ca83c704b2351c499461b8996133c30d89af1bbe184c30a89e48c37090c30d895f05ea133426787111366301c38589328c37186c26684cf1c2a26cc35186c49c4f389c7148ddf1c5538a67148e2b935e35344714e298c2a132c26786130d321b02713ce21135e38963158dde9c471a743604e218d3a387e30b86c09c3b0bd412082c496af09145ab89fd93fa2d6270dc24516922d5a70cc5850029385e392820d0b16174270ac4010e321c1a709c3890d2a2a5a6e8c3cb1a362acc6e84e119246188c4694e05838a0532613c9b901d622a21b1c9cd048a24921adc3630cce0d6a0adc6b704f60044613837302b6051231ac63511c9380e3cc814c8d4b1a9448f4dcd8daa35de3498a52998b0c3c41f4bdd836e06ec058807e8d4f0fbc3534b178b0232f2431c8630671288e2c58d76874f0d341a7832117b907e64998a230412217c0fc8af3127e083449c8bc516f507e651181f9088a0e9c102893310be35647008b17121a23cc5968929121a0c441c9893b197a091c36983350dce1e745c78e10962f331470148f98d1216f20fcca231266217c0fc8b5f162d0e9e511885f126635646e683a7057a32f470288f89b9b063465e4a239c02217c4998dcd036e288c49f8757125224fc38e88f31c02296c65e8e030dce24ec2b2890d0ce6091c59683110e020cd431f879d1c2324f4703c9f516a9288e5118e011b9a06dc18486e90e46113465e818d0a59373606b88f31c02217c4998723127632f43698e030dce24343498247126a373449f8757165a0cf43cf879d0fde27d45aa893d15aa24bc3108a5f88ce297a6e6ce010e4632f436986e70d2624ec7018a230612114422686e90d3614b47028dcd031a046c0dc816918d202cc2ea88d5127232363118b058e1e1b02511c8f31c02217c4998c8d01ae288c4948b0507ba2bcc49f86cb127632f43698e03121a2cb4188824706721e5c3d6839f02f2381a582c7231c02217c499844d16be2c140048cbd00fe06240dc4b059266217c5af8c8d1c022c1441a802d1c2206e2582cc8d1c02001c0668b049447217c4998ab31445366e0c681b89447217c49987230daa11346cd8b5f0656288a703c1b9005a01fa646ce01036e05e40de88f310be24cc03f80071c262d7c391844d07ba2bcc559893f1252066470386cb0ad2380c49d890d048e0c446464e139c0206dc708c18919791e3e190878e9c1f01444974e0d88a2112c1848af29c170b045e682e30899382636d818d0755381e1d987231c0a2cb465e890d0da616143e14e058012366e36a8723197a16140c686e70cf6366c1d54e038e461f0c700c5851979318e27a8c6287d7273c1f5893a9bff372c1b9823905c61072428c6af0c1a182434285e3157a214413f4dfd870a0dd26fdc5a10a72173a4c5c625131537e63d5881e9bef15d407784e1184525ce0c689729beb0e3c032816c9ba719dc6e94cb5801e32d25adc6b916b52fee3598bfa832300340c84a4f89da293a6f8c047009218326efc4cb099e1832064c3c70191365e6cc8d969bbb1aa46f84319807a0c62691c6a91a452a361c18a8c9ba71a2c6e94da38d2e368a69ac3831bb9342e1e18d3495ab1c5456a4cb58022342a427c8c1109d31ee35c8cb4954f36dc5534b5b8a762d6a5ecc00f17b12fee20c8c7a92b30c445fd48f992b223e22efc31b0bbd064636d81909b9b00346ef4a9f8c322a7a527c693149d16f638e85bc9b6b1acc6da4d558d6235525dfc6b9177d245648a8bc4978f1ae45e34a6d8d72373250dc53914351f763ee88f094c704445314227844e29b269fc31f1a7d1f5602487d4890f01242434485809212126f1c9b30016378a654c30f01d632a41b04d01907e1eac3ae401d803a34026f9c5590b613066109820718311e2e3c583349563119c33e86730dce15b45588a9e8ef71764270847d08ce)) (q (ReplayFast.packedGroup 6 0x25944ca8987048a014468588c90e2a294c1d9878b120939061458add0d3e1b4434d86991c7e258c674863f0e02169c64f4e3f8e2638ee5a3856f132d2b7614586991c761a7c56e88e709da14cc29285a719b538ee34e8e3b12d227243898e3d8ade273271dc6a10516334429984ed0d26199c34c8481159a28d42d38e3b193e1fa44e38245088a163446480e306721e744fa8a0a9c771854311893b1ada18fc1b6860c99a31a7c4b18bdb937e1c4c2b789c08517052c19883970d3623bc71d8cd11c521a6c71d8cd113360144313869b0d3e271429884ed178a22243498587149e349c68180d70e622f6c1454cd18d3638f44de869b0d3e271429b8baf09022eb423189cf0c46334271ec69b0d3e271427685370d26161c4e782450c46111271bc69b1c6d38ee34d896b1c73272c71bc7131c6b2e6c3644e33808a01242954e31989a1c1438185ab1c5f190c0514e2d890a14926bdcd7b136d38a6714899a8faf1f5c55e4e2b808a38aa266c667099938ae02383709c5323bc4e78d131379389e52d8a529823199433389b7182226dc4d589c69c4b26ac4b34e238b4e097a70cc9c90d5624e270bc3dd1ad91e2e12082f50f15385631f860a9c1b07141668a248ea3197c268875098eb1b5c66d461b848a186a3a8c1f50ea210ba629cc5318ea23426a0cd410a49025e04b8e189ba3025c6e84a8d812e2a3254ec0971539371604b8dc49bf3025c7064b75812e2dd25b8c09716e10de604b83789a87025c6a1432f812e0cba6ebc0971bad34d604b8d349873025c61c4b5d812e2d723a6c0970e99356604b8d5895ab025c56a4b89812e2e22552c09715491cae04b872a8017025c0054013812e004a627c097189d005604b801498ab025c62a4aa9812e2aa2626c09718992cae04b8b2a95e7025c5794757812e1d5a575c09715d52a9e04b8aa69853025c6144b5f812e2d7a514c0971451287604b8a1c95cb025c5724af5812e2bd2559c0971565211604b88448147025c05149db812e276a2afc585193d06d62c28bf6833306d40de855f0331374e04b8c6f0026002c25e8cf69b9b15f45b04da1945a32725dec0eb177935be3168481170928b651689aa9a8f0f446e64d038a0e00d42854ab7878223ca2b1c5630d21111633186670a0e142c06b8463156d10fe222843f06e9311e2798972982328b464e428b8cce1a6419c879f0f3a1db439e828b029d301e4e68d13133127fe4ff8338976f26d44c98d1313812ed62408bad8c521354253478b8cce1e2c1494b498a1600d43984a4d82a61e6419c4a478b1a16045b04a0b8cc617b24d9c32506ed26be2f1868b090214cc5668a3518f601142ac8dd29357119c5d446dd87b21b724d1c3df0859267e23184a8931f1ae41928bac92bf00dc23b4949878e27e23e6c0030f9924ce12784ce923704b468848ff88fa145a471c4630be51d6e34b875a914336841d5481987162f52385c385040a111a136cd7304d91b7634a810309711a9e278845e899f041c1a644cd83da3042265c31d07020d4a264c13306ed12e618e838106a111fe35c8bb4883f19fc11c43e587be0bca1d1c3cf06a1015602a87490e690a9e18a86a685431a541ea83951a06048a050c6970245025e04b80a1053f185436240a18d321a6c6b789b2813f37e45aa4097813e025c39180a1053e0a844d7429f9356188c14284cb099e214414f42a19c4226aa050c9ab0c46028450089ae81431c344d58623050a132c26788510eb226ca04bc09f050a028404b84c9099e0a84386830b0cbd0a8604f89ab0c460a1405080970616311c38a829f8b3226ca14dc2450521027e471809f0e1a1c545c689b2813f0a9c47f83a30992133c14d809f12be0c1432f89ab0c2a18ac3178299135e0a844a4829f1236091c18883bb1b310a7e34a83d5069e1a2420f409f854e0e8c4d58423053623fc04f83e508fe246a14dc29f0536311a04fc0a1013e133426789b314b635bc3838d470d5e106c15089ae88ff096c34d87111c3e26bc3158277188e24cc1778a4c87cb12e434a847f188e0f9414a83b3076e0d3c18f8cc688ff1a54211825b099612e426686150c5618bc14c89af131e0a845db869d129224cc18e826f069e0d4c36e83d901ae351c5b089b30e1611fc07f8a6d133e1dec4d1470b8e22044c083899f114220643de8cd487cb311c17782950e1635bc1f284cb0142133c346831d0642182414143e593661c4434d869504b60d3c1e7894907ca282c49982771c4226ba505c31514151c2e14a82ef0d2a108c12d80a1013e133426786830d320d3c1e789490e1624cc20d83df062a1c1c1ae89b3140e1c44523470b8d321acc58189b2854f23fc71289af074612e40ce82a10e160a9c4998bb712661c344d3c61715c10a9e15389490e16257c71289af180e2d244d3891a9b33377c19a4d6f8da21c546cc4b498d2a0dfc18e8351152e0d3c1bb80331691301e34c86b3180e26ca153c70b12be38944d786df0dba1a7430b8bb71266351c15389b29a8f1acc6cc4bb78c2e257c050809f099a133c1ac841b0e0e26cc506c71115c127f60f58be4934f1764123861713fa17b2385c9491c4a26bc2ec84c9099e1c8c53083050c2a18bc38583b307aa246c18882470c351c2e4a4870b0d2a269c48d470b9292176420f86890cfa1b44506870b123528367098389141a) (ReplayFast.packedGroup 6 0x38c0f683c7048e0cdc602879f0f3a1db44fa814d02422abc1b88375008e0ca454e8d971026113c05e8a0b0bc217b2505c04b0a6611cc25786151415393e34e869f1385361e6c38751099a0cc434c8e4f0e321b44349863f1ada1c0420085a7065d393e34c828b099a301c3a84e4b8d1a09dc3078db30665361e3a884cd05161a646368277080e0e0c1b986891cb5301e13b840707060dcc3448e528933142c24c850e8ea31a8434f869d099a0a2c19886990ea225a44b1892b04ee1b44315863f1be22a0e3f18d868ea31a8434f869d099a0a2c6038751127a27244e187131506266472089cc950713b438a86d10516198c33386990a6618bc71989cd1c6201a426c84af1212118c1238a8306691d4614584cd180e1a8434c862b0c7e37c471489390e261b4438a8d6d0e0235441ee8591154a1d42714c28b099a344c315863f1be20cc434c82770fc6182c3428d878e2a38c438083070b4e197c05c800b1ac3095c1564d138c5618fc6f88c6d04ee1b4438a8d6d0c1a354420b848319df2a945ae4c078d421a7434c83b307860f04479890904ee18ac31f860b148e19dc3428e4a90a31a7c34e869918da270c13b885097571044192837a90a31b441e183b5118e2534208832510a22c625b3c27301452146069837a899b0a2c34d8889178a2ebc34f8277138a21441c18a8d133613344de80eb0c560c14155823b139e2d363108d60899b1a6c52d869b0d3e27144448baf178a0a2c4288a8d070609dc0a589cb0c561c8c18282b11b662d9c025806d016a133422883d7119d214634d89cb12d61c4c5a6869b175e0a2c4b589cb0e2621444de8a5b0c5603ac34f89c5178a09dc44486650d3212043088d6f0c1e1904345868d0bc6301c5d5875506f616440ef811f083a16bc46783d10b0a1b9a5d5c28b02822a945d54c078d362ebc1458bc504ee1a7c4e2864b0c212eae075828b0cce1a64090813f177a33dc3b4806313be2eac15648518d36296c34d89cb12d61c4c34f89c5175e2f1434c8851169b2d344cd43338652361a145c3330d3623bc14586a111aa101c34e8d6d11d92d26279856a86670ccc1458c070d421c7c0a583310da22d242d08bb7164a101c2058409127624d442f8d13143a028c49784d7199314dc2e94c0786661a6c5d789cf0d3e091431189c5088a26f471480eb1792120429b8463175911162c3869309da14c42224b498e3e1a7c34c8c6d080e29366c789ff8016004c00a882486c7161c27685310d222d2469343338d421a741458c071c9e301c368869d149a27fc1b18c070d4233bc199436381d60cc4332866706c633244664cef99de301a664ccc906713956009800b002a005a6f3c575077a308a4ffcc070da20a2c5268c0713fe1a841eb8e5303f127fe075869d0662198c3338e55139a0d8c35e89fe980f2934075869b0cc6199c4e782450c46379c19c4a4d980e1b445264e5d8c4e188c4cb4a4d980e1a8434e828b149a26ec72989349cb7394c6364e59897a395e009801508b529365268c069ca71c7431f8abc949b1a8434e828b149a393e4e48c75127129361458693160e1a8434e83310cce393c199899906c6233402880e303da2932199c28b0e32394c07181ed0c7e35b455e8401127624bc4948051077a0cca729cc751169393e14587190d421a7c34e869919de24f44e184071b0b1c142d38d7b80260054005881299df0a2c3c58c7b98da31d62038d6c960f1c645834c078d3626f452d828b0d361a7c4e289cb175e2f1434c869310a2266c028872316ce133458388ce96cf1a4c1d986e7135f16046f148518d2613b44d7853309021a445cc8c7b064e160468187fe8f171c74240863f0c522142170c63f1aa90a2e170828b0d3e1e2c473869d11da18fc63a8d548f170b84145878b16cd2c461928b1096cf1a7c4b185a10d3a25a434c8b66976f1c5c677478b85c21e2c27d869f0d3a0a2c34c87171af62edc2d086d10e0218fc6034d7b85160b8438b8d7b05c214dc14585a10f1603ac34e86650cce1a64368870109aa18fc2e6856d0b16308c1e188cc9af71c5c34f869d0d3231b44e186d10c5218fc3f187010b3a004c00588248f170b84145814b06621c5c6c2869d02960cc434c86d11af61a7c4c98bb70c4e01442c386930dce0ecc3c589029b0b1c5c34e86990da236146bdc5a10e0235ec677c69319dd361634f869d136a31b44e1853d0b0e18a46b684d50c7e2dbc20b8c6b0b9a37c45bc4d7b8c7e26ea677c6d10b4213b42988587149e2a3c68186e70b9e032c0d6811495c7032c08a4a5384f62952170c28b14a60b844db80eb0d4224e434e89c911d21a7c0a586670da2271c6bd89871b0a09142b7899506721c343ce863f0c5235b439e8df10c1a105c5ae825b19dd0b8652982e112c2236407586630cce259c122862313fd0b86350869d14a60a2c33286670e2607d472788e111ca23b446a80eb004a23ac72888d7076a0b8457183e315021b2416680ab0c422892727c71314a6199c7298e4f0c6a1b2272ac69d1c79394e1e0856f120d39462088d6c9c9f07d438980eb15021b246b2828d086539363688e4b8e2a1b9a724c6291859391e30a8c2c9c8b11cc2844add802a1f92529cadd14a623644748e4391be1c4c4758e418c421b22529cadd14a61a744cc8969183e2722529cadd0d260a2c3688e41138e)))) (q (q (q (ReplayFast.packedGroup 6 0x1116148869f05160cc44528495088a2edc451444585161a7c45284950cc622a431182851062111440f85ef08c613345da889c892b0a2c4548623112e1fa4453444585161a84449889705221e845ac8e5111290a4634f869b05161a645e288ad138a0a445b588ee85231a6c5e2828b115a222434f89c502760a4424a896b1c52111224ac3851b2e09f4551444585221a6c14588ad0d3e27145e2813b11121a647128a29183209f44e78623048a2d2c2318445137a119c4cd884309021a2c347861305d60dea222c69b0d3e27145e2813b0d3213b429485c10a12058c0848aee85231a6c14588ad0d3e27145e2813b11121a642228385052223bc13b8dbf1c1a2f1c1bb8c55064e01946fa857b0ffd0a4634d828b115a1a7c4e282910a72272c29d899b0a6a26f45e28445070a04ec31389cf048a119c266881d0fde12544ea85b90d910a465e2869b051622b422283850d3e271409d888902ea0a444778e0d00ca3152148c69b051622b45e28445070a1a7c4e2813b1b1605c457789bd01ae05d402588890cce1d3450d89cf0c46091419c879d0e7a27d414884cd04b6266c5518b6894370e142028a1b18f92bbe34d869f138a2f1409d8699148a03e4199891506ed1d3606b869b051622b434f89c5178a04ec34c838515de2554332866713961d341998377122a03e407a89bd1bce233a222c69b0d3e271414588ad178a1a644b58b6b11de1114714c53b0a72266c60f89ca96d704ec444838704ee18ac4288e28888b1a6c4e782450c4638944b5828b115a1a7c4e28bc5027611144de8b6b08ce30545a54b6b8e4216cc34d869f138a2f144cd8b6b0c522e6410f857d00162452712c69b051622b434f89c5178a04ec4448699139638dc477838704ee18ac4288e249c6f1a6c71b896a9c67188c3f44e29978e0ddc19387fe9c4b1d3419983769c1b0e1c13b83709baf13646354ad7826e2b5a6dfc27706f10d8e36b83628b5716ac0514da184ee0de415844958cca1df43f784950a02012c06b816c9b2f083c0fe80a29aa704ec5774d438dae169c3804d35802620e2699c00b1a851e1e3c384cc8df71a2434383750df614a20afc15f1a5f2a944eb4cb18c8a1f52625ca291895322613d860e98ef36dc6268aea98a312146974c41848a119c5a5c6630cce2d2a02cc05902ed30fe6db8c4d06e60dd413e813701452da603380a293ab19944ea4b2d8b0a378a505c62b10a3017c1c3827706e20ddc7258d33155205b2312c05f1b1605cc554857b80660aa2266c6630c4a32c21b1c5a70e090a2e34c828b099a15ec34e86a106c61c7c4288e4f127a168420383830e0a2e743448b2d1415214634c814b051613342bd836316d21c7c34c885118d930462cd8de286c71a6c60889bd178a2ebc52d836298231a6c145857b178a0e0c34c8baf04ee367c4aa84cd0d3e27144448a8d0e4e30444e7899b0cca199c6d04c1191120ecc1de8d35119d282e6da8dd7143a0c0c64d485184ee101c1c1885106e20dcc2d28dbe90a309dc203838318ee1c122bdc4cd0cca199c4288a0b1c9e2ebc34e89cd0af626ec0758c9d18821e7c2b687ef135626645b1c5370b421c5c5b1457b94161a74350893d099a2ebc72785a105161a6429884ed146a38cc294848502821c6c31784d5154a17342bd8b9e9417214426686650cce1a645058c110d4231b449a8c9d0f3e1fbc49d89ab125e14dc2408b8b1979305e3688d529823282c5e28331029613345db8c6c956f18fc3158ab68fab184c3ea860a980f18ac6034ab799123552505c4cd0d322adc36887171416344c1454c078c7e183255bc69b14b61a6c34f89c510a2133433286670d322adc1b1c69b0d3e271444484cd0d32161c349853109da0d8c6938d030bc6116c5cc8cf8956f26f464e879f0fde2adc29b84811716378a55bc9cf1356266a428c851156e1a746284ab790a22ebc72784cd0da21a744b483b50e2e254c2088b2490a31334145869b02961a6460b86d10e2e2144505c5a1187d17861e183b5116d13361458699099a178434e86a114162adc4dd893d139203ac2038383173a2cb46038c410aea23341eb8bbc980f101c1c18b9d165a0ecc5dec7190da21f5a596c00d000a204a55bca0b0d4213341458699156e301c49c4ab794161a842f08ab71c5224d40758c410aea22d41eb81f8956f1a8434c828b099a282c6038d6d08022cb2505c6a10d3e1a742f084cd0516282c4e489bf127209dc541863f0c2230444ca4a8392ca2a061e0890494171a742f08ab7141626ec540896894172adc3338a0b193a2a043cf87ef177a2a0c4ad4bbd8cca3892541cbbd099a282c55b869f1502365c4b14a0b899a2ef4505841708321b4414582770d3e1784198869912c226d453a871301221b2430a8a82977b2adc35085e1125624d4540c6650cce32743cf87ef17521cec3de880d0eda0a2c142871303ea2a045de86c90866009467a842f091a02ac7064ab78d3a13343688ab712d20f044844ab78d42397c55b892a9cbf282c26684111cbe0034002800f10560ed45374e5f899a0a2c13b814b10a20cc434c862b150718fc5414d97851609dc6c3c63f0c21282e6b684cc90a31a7c42889628ea30f5c69a45e1899a1d446c3869d1392273414586a10d3a24f41c18699080e2e7472786630cce1c643688693160e1c1446689090b56) (ReplayFast.packedGroup 6 0x29fe53f810908b92ffe3498bfe9b2b18bc6ca4de7802a33da58ec3111639365626c84ac9b1b160464f4d659aca10ba6c3c6370de534d630f86c49a431a546ca4d138d7204ec686c17302e202d45534cdd878a10ca668c6d50d261a42644c24316a913a63478333177d031627480c50a3531ee3178aa515e131d607a881298a309341278016989f185c4e34c4b954a0aa2620c24d049e20aa60cc24d049e200a605c24d049e20f25edc24d049e20925eac617138127b630e89ec976f041c1a941f780be0404101816d03ee028a424c45f1091080e032820302d92dae30b892296cf38ac5b3837096d31b2c66e4b4b8d2e2f5258fc6dd11852c766868b5896371b9c58bc5851ca92bde0218b6895df0f0470e4aed878622c256fc585036d10b61e082f508592ade07b810710552a8e5b289ca951f2d94541cafd1389164e2c9854e88670bd421946bd8d7a0d4a540c0f7020e33da529c57501de318250dcb65124d282e080882893df188435f49e393aa25ac5bd896493ab2b2c58189ca90872a0449047cb89861f2a01ec03d0082311443b48318e5e2542282c6930b02141434884bd0016005400984608fab1174297478b8d6e36323a6c6d300151bee4f183b5163d0e8e34a83a28d7b024c0e8816d005201ba0afc38704ee1adc315860f0d1a0ddc6e5815e8d4b03d408088248ccf1adc13e840d06f517be1bf8277063a178c1268dfe8b57178c644457b805200dc25444cd82222c6a248c01114a50a4607f811319ed0a2e04386a5124d021e34c828b0d3a1a840438e4f175e22ac49e813b052227242d085390a4e12142d0813b0a7214a4343852700921c5c60b8b2505d6312c6264291810e393c34e86a1127a0a2c455813b175e1a641488407070a37f4715868909222abc38c84cc89231a7404386a1127a0a2c4558e4f02760a4434c8baf080e37f41c283270d120dc42de82808523021c727869d0d4224f414588ab02762ebc34c896905220e1c5888953076a12444dd89cd0af614ec4cc84670c422d2c12389088af7021c34e89cd0d32393c14588ab0d4224f41488491137625a45d7813b070e2c444a983b50e260cc433286670af6035c61186c90aea185431088cd133203d4080806b1526302c1998c768af70e1c09d86fb02e6010c032806b18a238c2248c387027614d4522848500d629fc0b9810906662bb440942918d3a021c4b4826d8e2607e671e88ec810f1a8414586990522021c0fc826d18da224c46a885f0a72168431f862b0e360b8455b89e10e0e1a1c17389ef014509b634c829103f209b42488277156d124613681f905221a7c1458699114a0e1c13b863f0c561c6c3ea89e10d1a31da136c1f9010e0a4434f828b111a239c09d85a10a7217ba056c491015a014a0fcc2910d421a640fc826d18d913363da84958b561c12136c63f0e2a350c65e41f985221b44350828b03f209b472986bd010e1a7c34c8363027613341c3827706ee2f1c33d868f064e2d6c24a874d0e2620ac0028a0a899b236438988e886c7258c38989be84db229c2bd8713112d07e60fc82910d3209b409d8363070e09dc1bb868d099a1b223a6ca83136e26544e38467169617061238904899b185470a4495827614d45228d2108b90d8e148826d010e1a6431f87151a86336a136c08705221a7c68988e683f30a2c043888d04ee1a7c452829111521b243108d871139021e043828505221a8414586630da209b435e857b03f2396c266878b125e24ec1228495126a14d42768693162e2b7a0fcc3b306c635b40fc8401116a0ef4494457b9ca6224a136c6a10cc6199c13684cd0b8224ea266c29118ea021a136c291010e1a841d9826d06c615bc49d4363880e0e147158bbc84db09b414880870e321a8414586991126101c1b184458016005469a426d852231ec043c291088a021c36882e0810f021c22282910d321334043844504da0a2c44b853b168e256a043c57b088a09b43a68713010d1d3614588a7138e14d429d89b7092a2652043c44504da186c14580868af70ed414886a10af61c4c49c8e51129d15ee222826d0af6186e29d8e3a8af70f04145888e888b09b434f828b12c62294668853f0a8626d44c98445138212563138c40888b0f0424a426d85221a8434f844504da15ec4b1892b0b4204ec2f7ca8f0d0e0b822f0c6d7002915ee136844505221a8434c86d10e2e15ec2d087010c8a1784022813b145237ec2be8cbc8bc3168454784f30016313a2bdc44504da15ec34f86630cce27042e0c6230c3515ee14887170da21a8434c83c3078212542d087010c8a15ec42f88b51c0228a42e7457b8da21c5c592841115ed125634f890284db09b434f896305221a6424a895b168e1336386863f1a86327a24ac26d088a1a7c4b186a10bc224aa136c26d092a111435084cd127638cc49c44cd850a0a4434f857b099a261c4e382451696119c4ca8b310b81178614884810b8334b4724457b87822414266c7131c761c4c14884811a5a391c364426d892a111414886a10cce13342bd893b126a24e41228b1d0e260cd4461873b03de1ef4136457b85221a6409d857b136e13b429485b98b4e39522bdc7131c760a443318667090229146968e470c3626e2266c4950d420f04479844505220f042668e510bc1133658e8900892b1a7c5ed426d9c2e10ba01fc03f04d9)) (q (ReplayFast.packedGroup 6 0x3a7a52ec56514b925e636186c90d3a2724753898690ef25e443b8a569dcb16444204ee3919e232446682e1118d356e4878b911ab623d218dc31b056e2d3a6e6c7210daa1b9c7458dcc9d3f01a4060481786fe0612405c695071a2a2454b88171d3e040c4054817916e205c4ea4ee19cca245a76fc57d173d3b7638889ee9db700cc12b4ed98c5e197a76bc00d000a20e253bc48114ed3b563108e9a9da7188c7144b018e422c02768c8b307a238246504ecf8d3603a21afc31d070211fa092c35d06be099c132812489c72f5c0a6842b025602ac27182f11449047e072811e9d9b3a5c3734e599a0639642834ecb8d16178c6d14ec18bca1a4206dc4d51b2a2b62063c0db018e0532516c4e1145a3392195c32b1d813b2668f819c9d8f002c23b4ec58da6097a761c0e317ad3b06668832d08b93afe2978a3d0ad53af608980ff002d34f60968a070fe634f275dc0e312ed3ade75b850a9d7303f408780168ebf1304261875e9a7b34f441f4da39a06368a3afc5bf0ebe124a75bc5071a0603f422d4eb5869a0d3c1908a629d6707fc0b18c7a84f309e41b84e4582123912758c03708b5016608480589d5f1a0474e4ead8d2e04442c683d90a161a3c1a84e87822603fc41c483388c62a423c2c0d50d022a9a318c315140e1eb442382a7169e1bbc16b86311d0e18e43c288329d57150c53b4ea98d6e09dc1bd4ea786fe15520eac37f0d6e0752752c37f16721ae41a78351152e38ac09f803319ed08de11b85e49d471b541e7831f1d460ea259cc37f16713a8e1bf80e706e13a8629b84849bcf002c6f34d259a4a040c1c683231a420d32405c80b06993a7e1e8831f1a493a2634a89229d0f0c543658e89054d368614c8e8680771adc6d0401b8076006a428c6b710a131de3598c7689231adc2484be78c5a2f9a6a9c6b91aa52c1e3688b069a031ab46804e8784ee3a1a35ec1db0d79138e1e084e2989736dc6254e778d2e39da58ec087163936861c18da09d3b1a4c67c401b814e006a1d1c695074517be35b85ee8c4b00143124e318d6638c2428c00510a10a4634b829092ef021c4bb4e9b810e1b12732c0870d85392e1c68e6483ef00140fb4c77870e31da6dfc6b71b7d12461938490987f1adc61f4df98d06392a5f3c53b17cd246e356891a93fb0ee44fe415b864e056a3bdc6a90ef532a60438ca8971b1c3c5c64d9b8e3a37e2688c0871a2104f6194813c91ff0f446cd47cb8d5223fa020c0410f952e0e2a08b829b2b01a46ca476f8d521dba6fec3811bf937be1c68dee947f1a5451f4b198daa2c626a9c3851aa5389e3498e26960f1a4c5834df5841e37d274cc087159521c6043887090df021c4374a0b8206282a5f1c6b917c53a5e2c38a808ccf0c943334d438d62350a5d5c6b317552c463598b108b571adc2d54e1387aa384a3c7c31d0f1d3a5603282a8862f0c5c1af4e9383d603940a64669978e240a15dc66905752e5e35c8b969d2315fc4b94e8f861e3272746c01300162b726b1c79d13ea358a745c58b0af136266c484ac9d130e74135c22504d53a1e13982951b8d3a162548537090d36463f689f5153d06163178aa505da09cc155413d827a061406a42ed8c5e2a946c880a285870b0c1764e8380ca05da740c679177d282e07a8a0a9cff150c0358a769cfb15dc23584fc9cf7121c53bc62f14ed23fe27088fe8ef718643bd48af819a0ec240bc8af049e203a2aac6b7102d009e013803519f5060e2aa84e503053486468824d049e1fda4eac31f1a4103a637489d4809b03a40264be389ea04fc294429380a2189c14942bb85762f8a625cdcb189539e61148254988f0c8c3fb4b1381ce0eba03dc31d06fe0d4200dc01b00f52b6e311890693171b4c5fb497585ea262a3bac585188d15e636a8b1289d713ac3ec404d809a054a271c2f504822b6c215418189c613940c0455192ea1b9a0d0c4bf0aa215e203ac77500ea06826cdc5851b3525d6637858e8a0711ac28148998e8e015a22bc5c1138d114e22b845312ea2ea444c4e7782162a241a683510d1e0c8470e8b830ffd133e1c68a97151236b426787fe9ceb03dc08387fe95832b04739c18d1bc539c630e86c89cdf18844e34e6d98a20d32735c32301ee0d4a734ca89002d397e64f8d1f8d2613bc68f4dbd8d2e36f2682c00d1cbd33b6310892295d333b46934ab18c322ac2111c22304d503c6078846f15d203c46824e67871a2a5c544883d1816133a732ca97151224cc4154d258d2a0e3469246f3898e13143794e6396ca2582730cb6511ed2b7e1e88ade9cbf0e3407b84f5026a05cc0358970874f1a5445a83a707b2325c126824f1069396e0f783c5085d0e9e34a88b507b2325c1d34e3d875238f41d7432b8bc60cac6684e518b020672723c7e709f938f60eb81949c772a4c01b84aa9c6f18d43604e298e221b22540c5811ca90e8e18f86d515020e8a510c0ef13f1238e4718b728abf157c66947cd863e0e8a22ac7cd08a910b61e08a2108592dee5bd8e2895bf063456f4cbb8c1e18241148cba9c532c0c4b24a3f863e28fa712c46714f538766dc80370a19385e6ee89ce9bff091c19e46a7863a0e1c3538dfd1bfd1a9e035805f0086042c34b8353049a1a9c6dc4dff82161a5c0b983531bde01141268dbb08b614326fec0f7026605ca6fdc387154a0c1c09b8aa71b05) (ReplayFast.packedGroup 6 0xc747524bdf800229de3868a4d978a1b0a3c8ce3511dd1b861ee893f07be255418f8aee830f00045b289c5030e00045b28695124e021c74c89cb0dc229321fcc9d102423aa2168c0eb16ca00044c489b1110e090406487911722342c168879f009e1db41fc418780022d940c389271d3200045b28187124e021c4e289cb1bc615f4526418796ca000453b89cb0e260f740c3831d1c6a23bc7538baf15952f566598665159529de0008b650fa6233c07283dd14b6061c18e89c5167a1b944858a4d175e3a9c47789cf1bc6188c121859b179220dc5ef4a4d96ca0004511cc110b73273c41b8bf4830f00045b289c5127e061c34a8bc5124e273c5118b650002305418780eb00022d947328c67085223bc60286c50096188430b899b13a214dc53b418796ca000449f84fb07ba296c1ef8955138a16e40c389271447021c5fe4187863e36a473981868b7300045b2893f07be255452d85b9124e2f1403a81210d8a378c4e7859b09e6188430b899b0eaa27422dcc3cf167911c62be8de2858f0ed4198842307b6066c00d85b9058e0b2c15b824708e116e605582f5144910963828b270b7100065268001010e1094511800107ba3bbc732870d0e262f54245c08716ca296c35987051ada122c2ce8d99916a2722245c14b08462d9452d851301d6138404386b30e0a16443a181210db235b424387031b3203ac043830d064e0ca464e8c050f2e1e7c02587f30fde34ac548864d0c92122c231800b09521f926d3c30d0cf6308c2b68e4c9b3335b4359833106ea0dec1cb826f17ee06740058013198e091c40983111b311b66359870517561b642b28da68db31b645d54da781ce25ba36cc3250d66039c52086e30db12f5600083dd1ada24f449d8b498c2e3a6a526c4291499288e511800107ba021c3628d6d17aa270a592c5a717ed293673280009447288c74c800094470f745b28a5b164e1ac40008e650e1a381245acc4f0d8921861cb837480eb021c03a8425884a1b0a03ac0eb1cca3a3c2148e028003000403a842515f5201e4a783df1271163e46483c512090fa62c786e685cb1acc38a82e48283169c5a44075800201d40a0800100ea0fa448686b307ba1c5c6c78ca087d3000403a86ad07d21abc2aec9250aa32dac36243e9800201d41ef890f07ba047c0a0cafd1241047e0968b6514b61c5c382859110821fe43a08e9311663a2c33d8ed080eb01d408f86b30d3e1a545b28a5b09c2144c1ee84fb028232fc38a87050e0616446b6864307d2048457d87430e26039446443e9863a0dd41bd837f100d0f9e2b0869085cb1b9c2ae8a4082832d9452d86950d660c7438b83dd1b1e290208fc075063a0f745b28c790d66296c0a0409799a6161452040758e2a2d9452d851307ba01d408f868307d20f7c04b8b6514b613ec1f381878d2a0f3c2a8409799a63454669858507b236a41d48187012e16b4172870687d32bf449c411f96ca296c27083dd0e0a1644526811f07be0f9e57e894e823f2d9452d893914461c4c08f88b480eb3b9c3408b650fa616cc34a8a5b07ba369c1ef83e707d204b4778854d0afa16742b586e702f20f3c59288b7128e218447a859703d6039474988010ed201d41d64ef1825a0f7c2708cc718131a541e78dcd1c9a0394749856d1811369e28986af090e1a0434184fb0296217c49e8ef1197a15f42ce856b12761c1c32686490c8634ec2e885cd11aa07342a38193014601a40038da69de31a541e78e4d18de32f2773cb650fa6296c1ee87051b1e16445268cbd164b0f7c0968841116e1fe43a08e92949b1a5418f8da90aca290625e8ee69447380466949799ada1c1411888078502004411a86910ac213e23e9c69507b2288a000c7d307be0f74000891f100e24da463c7171445201e18e8b6518f21acc52d84230e2a1c142c88141118e086c4df8363100e290210dc7151499050634a8ef080031f4c00083dd16ca296c3588ef880030f745b28a5b000207d467f400187ba2d9452d80010e2633fa000c3dd07be2c940a0831d16ca31e452d8b27073213ec211814b1de6086c77a8000900f201c4f8897911853bd65b28a5b09f61c542c7cb270d6215742c74ef3863a1a543588ef187b21c54726855d1dcf004c6f34cff964e3b9a0a0c31d16ca31e434a8a5b164e1ac459c8ea706fe2e747528121028204fc67b83d9049e0d4c06b814d0ed227c446189790e2606144e48ba5132925e618e897919fe1b0a592cb6514b62c9c49c8d6d0e263bec49e47d387ba2c943e98ef09ba715d40d147d38d660f7477a8dd30da21f4a6e9c3dd0da23bcc6e98d6d124a3bee34e86c29ba70c9435986d107ba374a778c3dd1de23bd277cc7150e0a3bde2d38ca09deb247c4a68695079e0c7c7268c6f13fd3bc61ee8b250da21ac477887d38e2a1f4c3824ef187ba13ec7788af91de71c4c7734ef18d62243438a8695079e1c1472685a71c02163a6e9c4fb0e2a1a541e787051c9a169c6e980970b1d3b9e35887151c0b16e43824b258da21c5c592891f129a1a541e78e4d0afa27fa577ce091bc50fe60df83f88f2309045778791172132de2628ee6807b144c01e8cb7199d07260e48ef0837f06fc7024ef1837e07143a14877934221da777c0eb1d1e3bb60968e029dd71384774c12d0e853b9e2618d2b134138be38d87050e0616947174e9f954a))) (q (q (ReplayFast.packedGroup 6 0x18fc09689bf0633350c72a4249812e006c5b28a5b01ca07ac000842b085e0bbc389897d134a21f41ad86b30d5a35b431f8417189a1c045ae80a50b2226544e38e5508ce18844828d4317920bc44df8249047a138434f83190e850d6e000809703d610bc389801b16ca296c072835b12721abc31f86a10e02164472a8d431dd626fa356c0970f4e109c35647a7812e07ac000842f0e261ab64e4869d11690a3604b801b06b60a34213c7bb13e22f521adc097003607ac000842f0e260a3670c8d9882832aa405a82b080372d9452d835b0d66025c072819b0846109c00d863f0e021674356401b812e066c1ad8b6514b6109c35980e503d6000427d84230296393c243801b0122024c26d86ad0afa16746c786e70b9a284c38086490a8e02d44f984a9063a118c23c81410af61a4440b84df0a021fc43e087410856054c362828d11da185c47546ad8d6627fc52084e1063a0c9465083db1b4d006e21384230aba026410b866f003615f425e466f8b3a12f2213c6b30b422c9c2138a4100260054005868f06d61f52213cb2708221064213455d8d66313471744278afa109a10dc21b0a5d109e27982e10b422d8c2b5848514da064a1adc7a716ca31b452d855d06b619bc49e86af0c7e109c380466f942224ea1adc09703d631b4072866f012e0004577831512a625340968e930ece281c356835b0bf61b12577c09700022f3c09689c3142227022aecb65012e07ac6368a5b01ca00042ae8931126e138465e857d0dce24ec1e788f3121a091c5c88bf30f3e1cec3b687ef0f7a1404271c46f09c5157604b80e503d61574337c6af0c7e305c2ce8caf09c227fa2aecb6514b62bbc187855d079e1b9c2be830f0cde27fc650812d181132be2c8859d1dd227fa577cb6514b6025c0008bcf025a270c4ff857d0dce27041e789fb8c2e1ff674d891e8f4f2d942118a5b0ee72c9c2d086b1182e0bac170841517e2106c3d381db090a14bc34784f3148110562d08b270a261054699857d09e615ac1d286e684373a84294414188f200242f240978e2a230c04b8087043605042c28acb1ca9050610d809701d6021c27d814b0af20d8c67283110f2e1e7c3f987ef08a6050465b8acb0d8a0aec4df84e1152236c44e34141829613ec10d80970af20d8c672879f0fde114c3cb87ad06222d9452d80eb010e000456589a505760e7c72a817902810d8e4a781f50e2632ba10dc21b1185068618882bb073a0e7c15a83ad0ee61ff40c081a11845086e7458363012e303c3cf87ef01d6021c4fd821a85771b3436782ba8437162c35984fb0296086c54884631ab6167460b863f0c92193457784870b9a010c25485469ab7067400a800b002612f43628bf308ba118430b87e51c92204a10dc58b0d6621e44ff821b189a16741058a1293f71acc28985a1182e162c577800d000a003c4fd84bc981f0cc46728d5a8ae7246c4df45038ae6140a1b1c09716ca000421188c31aca303c043833116ca296c00084231d7e2b2c3618363123624e275fc6b10af20cbc6a184f30b4e15ac32187050312106a6b2c33114b613ec0a588c70b163a2c75f8d650d023b442ce856b034e006a768ccbd123627fa6b2ce8b1aca0cbc0fd859d1da2363a75fc6b1164e168475f81d11da3305c175841a92530c3c18889289acb162c745832f0b3a359275fc6b10b4235965198c16995f03ac0008d64812f1c5404b8caf1c0b24845658afd0d3a247c492863f1a86328269ec71315f1338e2c88ca4999313cc2d38ebe995f025c459858b10ba248c650859d15de305c34c86af14222492577c6430c9a276c2e8409791862bbc38a80970e2a2d9452d8cd3181f161472a871315f232f204bc31d0d662d9452d80968d5b1ab469e4bf183a2106a577cb650e2e1f4c4614ac180d212a23d3c71b09aa168466446e18d862be4043890c8853249448d893c884f167465e42c7972a1e9c65741c988220dca06ec0dd19c5061e690834e80eb0c746db837f10a9009631789e0803711a42a385ce8003006c5b28001181e00045b2801b184a00045b288cf00360ecc0128bf1119e0c74560402580360ecc370401b96ca00040128075127e273c34a89270cf60f7400d8e65084e242c1638de280372d9400080250dc61a5449380eb030e1384289828b0392273c33d89b107ba233c577895507c233943cf879d1cca1db43f787930852109c2888ba9097e1b1400d85e90596242a03ac00116ca1a544938187025a01d2608c1210ed63a4a1fcc3d91c090b461888c22804b061c5b2800107ba108c6088927004a066c0f58e651dde1c34213893f1da2242c1ed89cf1bc60c94163c2470a9a2e44168879f0f3a23bc3b689f51d262d541fc402580022d940c384e10d3e304449380eb039226244d88887119e305476883d112aa242c1f08ce506221e7c3ce8e650eda1fbc3c984290a2205345d484bf0d8a0094093848d058d30460c3800116ca1a7c1ee8c11079e25541ef893f139e3b9c778cc6511dd3b9e18e869f1d4e28444e84c11830e1a7c6088ed196ca000452d81870dce2bf4739c4711395381618e807b06fe03ec6d6834e97bf296c5968cd2830f2d940008bdf0d2a061a5efc00116ca2f7c0c3c927030e30560438c118e1a1b0a5f8cbf112a91b860008b650dc12f7e0c38b6500021b7c38689c514b60f7471a88ef17be) (ReplayFast.packedGroup 6 0x296c0788695064a104417240f1800203c408f81bb83762bb447841bb878a0f04459411f823e03c400081bb0e26163a0ddc00103762be447941bb878a230a08fc69516ca296c00083b30e2e1b9c2be83b317ee0f146e640f18002047c0f28713037619e4078884283cb047c37040f181e206820ddc3b31c9a16140d0cbf70782328208fcb6514b600041d98695118e047c38687131635047e34a800107662be47008e4c81e3167474840b18afe12f2015c1bb016206da00dc4f30b4e14a2000cb65003600ac34a8927139e013400088ee809b021c632400196ca006c0158695124e021c56589cf1daa266c000804d119e07ac07589b101e2242c1238b910f3e1cec3b687ef0f7a1b1430b89d11ade0682078c01b16ca00ac34a892701d6021c0008423029624fc1c88e8f061e1e5c39d8c05140e1ef4025886f08561b1412d82ef192901364e587210d2a249c04389cf1112162c485824717221e5c3f986c50c2a188c30b862111de27444cd8b8f09aa276c2e88b370b22246c695893f08f62e12015c01b16ca03c446781eb023e24fc0268927010e2b2c4e580eb111226c400089cf17e6266c485824717221e7c39d876d0fde1ef4362861713a200ac0d0c9c509c62a42078c01b16ca03c4386804d124e021c56589cb01d626244d8819b0b163a2c5118955181e273c4e283110f3e1e8427087ef1d362ea415d85e70eb9047e5b2801b009a249c0438acb139603c43868001123627142388a2281e32d9400d804d016f3994493404d96ca006c52d8889000202dc47780f10e1a1c4c4e587d3167a233c1e781eb01ca255448582f508561ee43de8a070ed6013465c81f11336047c4e786230d8a1a7c5d7802b1389047e4c489b1127e2f1418a872881e32d9400d8791016f2d9400d8a5b0002108c0a580f10e1a1c4c4e587d3139e233c0f580e5023e0c7405b848909aa18bc59e81a105de10ac3de876b1d2604840ea89d1175e28420d0c3cf06fe0c744e589cf0fa6197c37281a11b8e1adc75382771b9610720d0c14b012a027417582171dce2cda05bc37f063a266c310846717e62f245d7823b04ee18ac05b411f803603c45b28bc5127e1c3438989cb0fa6233c52d8de30afa1b9c1e7895506b627142cd85b881e32d9400d800101e20c741fc88cf03d61b0c2178baf0f7a30440ea40f18036293201ec1e70fa500ae31484d50a6e12045cc8bad095a16ac015845a804b152c716401b804a0a340438acb023e006c33a86730cee0f9c38a803d0d5a272431f8d6d0e0210442c8836319ca28b43cb87d5132900f61f3802509c20a340438acb01d6047c170801b09f6052c356803d0832105c20881a1014a07946728311145a1e5c3cf80f10fe61fbc65b845315221b142f386230bd22c7431e82bb0e96015c68541e58036047c14686ad007a104438a80870cea19cc4a9863f0e0216746ad41a18cea157451b800d000a003c0238885145a30cc3f2403d8d5a006c14683e70e2a021c0758025007a2b2c08f86750ce619ec0008b6518f21c147178d6d091616440528985135a07ac0f28909048e2e443cb879f0f5a1fcc3f781a10dea254c09086d88d5b0a345a483e7851a021c56589c7003619d4339871b07ce273431f87010b3a06721f3c025051a03ac043811f05c2006c33a85f5090e22042ae84db07ce10444a88ce50f3e1fbc54886c5174a118c30a861f132e12a403488ea87cf006c38d86731b1e0672012c28d010e2b2c17089bf10f2047c00d86750aba1c6c4e086c50c2e188431189c31326239c31f8024851b0a3434f8acb00360f9c34a892087cf0a3408f801b07ce1ab42a847d59c921fcc6ae46ad8cea1c6c31f869f0d2a21742ae87d50d89154634a892487cf0f9c146869f14210f9e744801a851b0b84356801a823f0b846368acb00360f9c000811f0aa2246c146885f12760cc433a86770d8a185430b86210c46109c49788d51aa2310c677455180360b841f3811f18da000449b8e8f0f2e1544503886f0d8a096c30b8621138630cc4c943e798da2b2c000869507cd047e170801b1d121ab463686750ce6000438d869510ba243408f8a11124a18fc60b8591194a0c5448786c516561f5630a89e11c21047e0008705023e164448787a7862a3292356c695123d15ce23d899e8aa3270448d893a85c3006c33b82e10aa2021c56589c70ae618fc36286150c4232644ca45738aa2021c56582e11b31154617086ad0e2a3812170c6ad0a26006c33a867300022d942d985a10e360b846aa87050436190c0ed8121008a028c2a880eb12ee15cc3ea84111692254c672879f0eda3a4c0a68ee303c21e9a3eac00101d625dc0438a11127915ce2d0867505c2086c09086730e361c1449d84110ae62544749879919c91546492869d0aa11e9e2c58a128f4b1e94437421b8cf219cc10d46ad8d2a006a2b9cd550c86168438d88cb1102276c7188a130afe06721f3c3e7127110a6525842e884f10a44e143e78ae624821adc001062a2f42146c7171271006e38a801a84931acc2d3856117b23b0204bc6b3173a1c142f283e680372d9404b801b14b609243dd87bd084e277c54d876b0f1221f47498121051a1acc3568d6d0c7e105c208894f19ca248418e81d511d232e44ca8b5d0c520bbc48289c7130e090c66b428d8036025c12487bd0ed63a4c213828d1272)) (q (ReplayFast.packedGroup 6 0x66c1e98a7f152e08b447689cd080e188c5d786c48e53025c1ea8729022603fc409809709da1a5c35c837d063a0d3c1178691163b1b4c6bd4729812e1a5c68c42498662154404b831d06fa1ae409d837707aa12e4544834f020e2c7473c41f987aa0e5204bc969049226ec00088ab03f2025c4e488850e2e1b442aec55d04221ca46bd426d81ee317a124c1f90b721a5c04b89c9063a161c38b86d10dce0f3c6bd86d10e2e1acc2ce8d8f09de2d8a0fcc9d116ca25a20f2ce091af5025e4b48b6512d21c4c2d9831d110a274435987150d2a296c04b83810dba23340f781e5137615d40fc8c771bde024c0328249002203dc73581331bfa0e8c675816d08f20a6405e826d09ea14ec06a8485032e1594297426d890e12a42a24249863a31dc03286951bde0e043598b1d102609bc62541f987021b74466888511da242466e8b470d861eec4cc86651c9e27c427f813b1c6214ec06b806702e5079634a871303f20e0418e810b06a61acc4428dbd049a3b0204bc9d114b622ac13681e5000226ec2dc837f0d2a1acc18e8d7b09de025c1248b638d22106441d85e50022064a59eca051cd52c766f7824d10252c6e1c3832704de3a5463b4aef870e04cc194820318ed2bb66b9826a94ff0d341a78321161520de39088370b36292a28ec0410a39145e175864688ab146428b812708a91e0e29b8bb4844701ac31682ae83b301ac29a83870d7204ec5228ac314fe05ca0dfc08709e614945c585a713c502a62b281d8811f00c423c401f825a03ac18780870fce1fc450387f30f421d046628361188a0ce40a7814d037e0b545b6801f01522894047847d0f06088a56cc08706221b2c3ec4ac78c5637e42aa413589ea04d42954ab988a211241078ab2956b1b2c1cf8b4f02f605f456341478196051a526c155019633f2525c4731cad28ee0968eba8b13021c34f891e892323644b48d3b12cd009e2c3853d0d260b840138d1e85c312f400a800b0026116c22f8506804f035c29e8a5b0b0e1a4c39086e709aa17542c483b30b9a074c277859d0a0e22244e7890b08c60b8449f8491124e091c187833b0f3a27d42f885f30bb218544e8862311de2a9432f8641143a28a401344918a7a161c39084d50b9a1674170893f14b6242c2cd89c511121a4c37385d50b120ecc0f081d302160f541e78347069222b44b58ad912aa2f9404a82f505da23ba170c53d14b61c842c384d50b9a16742cd89cf111213bc2ea81d30d261b9c170810b068e0d246d18185092223bc69d89d085c31a4c29e858709de141c2318a5b0e4213542e6859d1216273c4448d030b36035c37385d50b120ecc493824705c223bc3118d6306790b8629e87210b0e13542ea85cd03a618bc5168383070e009c1704a2d8c5e2a9454c818500d6095c008811494471a4c68f8a230a15162634981ad0b12347c3478a238d022902269c3d70b1a35dc34386d31d8e143a143c3d709a635da111c2870445284e0718de893e708ec1238a85056527862db86c28abf157c45c49db8cbe11e40048037055a0ba41414809901228ea4cfc3ef12ed261619a847b12fb1e5c3f98d2a9197332c5dc48c79b8622d655a833a915f136432f42f38d6a13b434883211b45036e3e082f2804f135401387210b0e04545b78ad901b6004405d80b513c2181c6b041c98d66072244cc6d7170d0cd6188824707760cd20f2c3cf0daa10440f248438b3a305a40dc6b306e630dc6264817810e2dec52d47d381ca37a21a5c7d307660d2c48880d70476259c40b833d0f3a27d45aa862b12d1205e1a58911102e259c1178229010e206c5c6896b10861b1240dc34b1222205c11782290fa60ecc01980d70476206c4b280111132161c29f89670e422d544b488af1d3a1a042768dd8915f219c0358eb315fd22664888967010e04540d681b317e6256c361870d16dd205e1a58eda8fa71a4c1a587d304a50b4e1f8839d05a61bba3e9c34b0066205c3e982570022045443ccce91c4d210e30a86170e9625a23e9c7d3171a259240bc34b1222259c043803301ae08ec07c8105105622e4114822f11ee0f1c19e879d13ea205c3e989e2902f2d544b487918c561d2e3578e1486970d2c1a4874b0f211f5636a86e68f23259c6c688d90f2215be386856e8fa71c842c387918aae1b9a3a5c0ff18811cee08780fd10551ca62ce857d14251c6e359862b16f91b66616858e8d5b0bfc11882a88ceb18ac61645e98d5e18fc30945e184ea32c22dcc58d0d2e0f647264597863a0dfc6f6458f9026154e30b88028a9717846564145839e051228dc6d70ad5138e1828c9b042a28742ae86891b6908b6114822d06e5122e1088d9713c511c618e837d06e5114e1918ea704ee0aec6268bc7186e120a1f3c32d115d0d8e1948c8686b7169c41d42e59c0627e2170c48701b50aee13b8c06851b04844bb411f973a1fda086c2471bc103c628d851d0aa6165a01eceed13f100065b280f100023094078800116ca306c5b280f10d2a04341fc88ef007a38e2086c0f116ca2f145fe803d96ca16cc01e40fb821a03ec3ff40f1800203c408f8ab883e316a46a540dd81ba22620d0c10d1805047e07880010df6000434a80f1076639342c28bf7076e3452078c11f000206ec00083b301e20c942088e09023e06820f2c695064a0eac75280d31d45047e00083b316ca) (q (ReplayFast.packedGroup 6 0x3b544cc830509aa18bc4d68a610f3e35ec3b6857d00c6138c2278b3307ba109a271c1e1143a14440258b4080c718bc18280731392009444284e31026191c62a809d13b22e740c2806304ad26b6455800112d201cc4e48025124a22147478431127a254c1fd8dd5143a113a499c06b027614845578d9691071acc36884070e321c123abc39707260ea61fd8325075105766cb815d155d148629d8c48887f2c7437343cb91da273431180251d362492180c3cb07fe08246ac8ab306010ffe225845106122aca039c025124a2734039804d11d907960438c8c80e700944928073087e2214499896913e601cc1d9830507fe254c29089991ba20794226875710262aca1ffc073004a0ffc49245218a4224f44e687eb8c420d5a3c9c38f15711dce2c08bf683cb24cc4b4838f00e616cc0128925087a1dcc40481e512a60ffe1dd890883cb27cc03983b303ca19ec1ff85788ee72214499896900e600944928d59087f23341e3890880e727cc01289250a4224f4187893312d227344d68885170e1c3c4e88a5b087e22ac3f583d7079a23344a9890901c607b44ac8247007a0b94602879d1daa270c094879313321ac42de849500e610e43b944958d622bcc24a4073850a029404984d91d3e01cc04182c900320ad451247eb887e22ac5c3870f13a2148449e8025124a27cc187893312d20c144e68087110a1fac22683dd0802102c57989531106233407181ed12b230143cb804b140e21bc3628bf304b618544cc82ad09b23a7c5b88082910722144e88305089a2bcc052840112a6102c1ee8025124a0c3c14289ad1106389c4dd8ed5193a34444cc87970f3a04a426c8e9f140e1e4c039886f1212091c16482b515d91fae5da843f115627cc5c3870f14b62744290893d004a249449989690b66221421e8773164623347138d591376190c3e487ea964707844558025124a066c0718219007a074c59189c28ee7078421f88ab13e62e1c3878a5b13a2148449e8025124a24cc4b48209119a038c01e8772976b10fc4558b870e1e2744290893d004a24944f9893312d20c1404388851b8a112422888cd07ba2bcc07189f90f2e281c43786c504b618540a0443f8a4224f421f88458c2a0d5a21fc93312d20c144f98b8b119a0e3c5c3870f14b62744290893d004a249418785b3110a21142278d970c8610fc6e48487138601ac6fb8a9900c226ea5ccc06b17062a625c5c3d718d12e1e0128e65124918c61f786308a431484385c70b13992cfe043829e8e1726640128ed51249148601285b3126625a41c1870b170e27441828c9b167e1acc203871d17f62e7444281850e3a18bc1eb8a5b0432095c382806909b200dc2bd84af0a42121a5c3c025124a2e163878e6493e724cc496c72312d1204e26c80950c5e371a385c93312d20e0c1828025124a021c4428b85080e315420184050916019438589990c5e376c4968c7b170d1c2e4998969170a101c4e88025124a021c5b6870b119a0094492893312d22e141fd8953077a0c444428c5500ca021c203840309160e0c18289cd13e60acc57882b106da05b406b80330676204c3cf80f90fde2eec4dd4b85926625a444288f913a22e14442893312d20e0c182806b0c5e27646cb89dc970f00bc12b48f987060c1438e8c9b0d661ed46cb88f918ed2e164e689990c4200944928b7d810e2c125bdc3cd1b391c2e499896907060c140128925010e081464d89d10e162db630a8b048e1724cc4b48383060a22145b689d915e20ac43858c5506da37d40fb8c748e1724cc4b483050e152db64998969060a22140328c550e170f5c3854b63877a254a4fbc4ed0a6a142a1d0c311074124ce0128e9912491dce4e186b11b09154639089c8875b2d944e8402586620eb44b48025127a15443508933139227dc4dd8001115627345b289d114b61c5c3b984870d8a2b16311862111da39fc4cc4a7f961639324fbc9cd075a25a4012893d0d422fcc5b28027133124ce1d689690e26009457c893c9013025404e82188fd710fc4e143ff8b0a35ea1d6c3ff07121faa078c3ad0082200407847c78252078c0a643ff87aa0ffa394ca0713ed0ffe4e683ff0e4629fa1ffc809066215444998ac5004a24f435088851af616142c08bf313320ffc1908b8d13a21024579828318ce30dc47643ff804a24f446689bb0e520d3c50187c7171a27420d5c31f0f9a27541ff81ab11412b164e48ac5161715f46bd4ac58e4a29fe58e87c2945f08345624933866215444558a8712661fae47687eb139924ce54b8933102520264e68809060a009449e84490e1a2be2404c8ed0fd70094633893c8e5316cc4e18c71145e1f4a21fc6b10e050c061808448812f044c1a64025812e0df444283d5177a2744012870d0e1e272409f872b080628721e4c4510896101454e42498fd62022012c0251c9e1b0a09fc44908960c0450e40258662154404b8d190d72025c1be802512a60fec1e48363006608b44094025812e07e453f8b0b04921ca435c809706fa0c7444283490066204c1b1813f178e0f74202840718aa100c4e882810d962a7414c829716c610fc22880250de31c944e44025975e274427a819b115626ec35c85b30aea07b43788591004a2f8c536849b0106030221fc43f017a371a5b1c70d0e1e114410a89c894ff092439486b9012e0df40088009022e) (ReplayFast.packedGroup 6 0x3c1e5882b110201cc389887d0dd201143508063109a0ff402480431d55018e039871310fa026c04c809100023b540318a74879722043688005001e01cc38680450d421f0c12b83cb10aa10fc1fe43cb808a01cc38686d10f862174187888110b20014006800f00ea203c1e38a1f0f3a27d41238623051b01141878049008e386c2f688850bae17a203ac07503330d5c02240b181d6091c55f407580e6003c002800d00ea005c38787ff015318542c7863f1be101d6058819909c601cc386804506b2026c04c800f000a003403a882b08361c443ff866f079501d603a819909c601143508091000a003403f8881037202a414683fc8333138c0cc80730e1a01143508005001a1b546a38cd3023622045f98b0110d901d61e88045001e001400680730d420d6404d80990092011c1eb882b08361c443ff8b7700e9138e039870d01360264048800f000a0034103820d1dae20ac000871114ea389c01383d910da220476a885c833301cc0228359013602640248047001e001400684e3033220ac20d87110ffe2ddc2c783568333138c04c8091000a00341eb807f03311576357863f1131154630f835689c72b7c25e44698d62332221fc047008618bc1d64415860a11321d6c30505590dee38c87c280e72be4022c85f008a1acc0398889001e0034002882b0e2204fe34c86c280e701cc02289e510be011435b8025008e010c30a861f14ce215203ac58f0d8901ce42f80450d6e009434c843e80c7009c4364045808a217c0318075027d018e44086230d9201160078005001a011400b80630e2620aa031c063001e0014006885f00e62174043837b0ffe101c715838310aa394c69a802486f7003c0068005008a1c3c00b4063801e00140068045002e1c3c52d4045801e00340028415107a1c3442f8047008a11a41d6882b00022134675885d001e00340028415107a217c3868469075a20ac000884d0ffe018c1cc809106f631dc42a84bd108618fc4408b5700490dee1bd800d0d1e12f42be859d1086146c5a9864d040e1742234c85f0e22219c34d8047008611a442a8383060a0ac431783fd110111a66328880882b217c0078005001a105400b87130e1e219c3ff8a5b00e6101c729885d1c560094043843f870634d442a44158d261c340318399001e00140068587082a20ac38887ff14b6009c3738477097a2dcc2ce8d8f09de146c0d48b52882b161c349870d10be011c022807310ba10541bb83710d121b9c21c8b6f11023b54436441580e62174043870d082a109e36984bc882b161c34986e7088222045b783fd97e621b21d6c00f000a00343ff840706f7363c25e407390be00143c7837d1b6d018e42f809b0132024451b807300c504fe732885c80c701140238bab1112003c0068005064a0dec1fd806280e7217c02280470132024404d8a3717561adc03983fb1112003c006800510561c440128e21110101ce42f867d0ce60264048809b146e0034039813f075a1c941e686e71702226a1d6c85f0132024404d8a3700e604fc33987251d150a363938468827f01140238bab1112003c006800500c501ce42f8045008e0264048809b146e2eac444800f000a00345c6801680c72d94415402580e6272458589cd00e6272409f896900c6084c3928025124a2bfc2428ac51d35086e1c783cd1572112c1818ab2827f242403989c90e4204fc10d89d100e627242c3869300c614fc44289cd1af63b4c27788ed0a0e3a7403588371cf5086e09f80731392161c031853f0dd2009c757806300e6272444282e91af504fe03989c9004a24941e089bb16ca274438b83ad0daa109c46680ef07fa24f409f8b27082a168410d83dd05190ff603989c90e2e1b5403188850ab904fe0128925090e01cc4e48063010e04fc36243ad884601cc4e4802507fa0eb43398b6513a229fc1ed842780c601cc4e48025124a021c580842687fb01cc2a843ad80c601cc4e488851af60eb4174c57d0b3a210c321864d1452174209fcac51399018e09f89bb00c60ba44b44063827e26ec031807313921c9c1fe84e308821a4c21f44e380e6272409f89bb0e4e2dbc38543fd80e6272409f858713750f2e5198706827f04fc455800112d2009449280eb00c627344848247157e24f41c188ed0c46218a09fc025124a22ac04386c50c2a1e7c3b687970fe601cc4e4800112d21c9427d8063139a188c5f988ed13320e0c18284d5127a35ec2be813f03c2144402589db1d0a33ea09fc0731392135400089691666174477289c280c70f2c09f896900c60ba63788711170d04fe09f895300c60ff44558025124a01cc4e484e3041a23344ac86f10d96161c3cb8847110a287417e8201010e273476a89990a7a135431785cd1aae164431b82e90dee35ec6d983ef1a3e28b449e46f180e627240128925010e009c21344e387fa018c012892500e62724043858716de109e4cc8bf3139904fe1fe806300e627243498587079a1f52031c9bb004a249445589cd027e3b544cc842700c600044b480731392021c4428909048e2e443cf876d0d8a185418284d51aae138c22786fd05d6371a09fc4271156000409f8968884f22ac000892c87fb01cc3784063915600044b48063027f0ecc03989c9004a24944428305027e11445178a1d119a0ff45b14063939a22ac000896900e627240128925110a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326a53dc285130f021c39ec9870d890c261c2844b08a20c244d640558f3a27d439e8797140e29ec2378054951b2a3454fc72312c92a7609b8370951b021c07481e68aab0e1c2aa4a7f870e09dc1114a7583ee29be09b80a28b830ecc2e088b494cf1b9c531c6d31ca9292e1de833a917704b455042cd821627da14dc47d0d5231146e08a9e838b1fcc41088ba8157112c16d81cf0176028a02ac261061e021c1b08c73038a2e4c14d82cd0156015251fc3030e11206627684870d210f2634b8818800b00141e44751800a1d4210dc00504350ba600282e892670014499415d800a0572180c00506010ffe00283fe8f2700143c94495800a125247cc00511f1122e002848a85e700141794a37800a292a229c00508a5206e002881a946700147584a31800a2ae20a0c005028128be0028eb6945b001474f486d800a21b2514c00518f50bb600282ec943b00146d14185800a061250bc0051b7928560028dfa82bf00140af4849800a21221d1c0050745280e0028bbc90ab001442a49f3800a365a3f1c0050fc51f5e00287d68077001401d4291800a0a4235ac0050d6927960028a9c93b700146cd49d7800a2dd21bcc00506f127460028dba8c8f00143234645800a19124e6c0051ab118b6002862c8e630014398462b800a18aa4e4c0051549270e0028cf68e5700143954869800a21a222dc00508b5118600284608977001425d49bb800a2aea22fc00508bd25c60028970935b001462a4999800a2aa24b4c0051899254e0028b2a927b0014579492d800a2baa492c00516bd24260028b7891db001450e48cd800a2b92455c00515e9226e0028ab2814700140514835877e2ad2407c4e902760e146c5478f8e1a1c4471347298c4e3a6a36cc5330a490dee0718d0886871b4404386a110521a540fac005106a1e3c3598cf6832b2d9400287ff000220f434981f5109222ac0ca41f58846000441e86930db2052c3ff8a63101e0dec1cc83b903ea0d0a1bdc00508be118425d8cc706f628fc00b8699159506560028423000220f434986d90da212ec424858d03ea331c69f83cf1c7a0d544e9809d082606546d441f5800a000441e8e9703ea1c4c523856d08461a4c36c86d108be117444d88250d6233dc186878f07be0f9435084290f721644394489b8732226a455ca47078a1fda44dc001107a1a4c5b287ff06862bf474b437b800a20e4000883d0b661ffc25d8cc706f6045434b87171d2e1ade1e787d486f720e4000883d000a12ec66387171a8d0d0e0028a6f0da212ec35b837b1056000441e884901ae298c40781eb1136379c3c783430d421b9c38b8acb002d226e35986b1106a20943d1cc01025a1e8a36cc0051052021c230845d1056399438886c50ffe185436c46b79052021c36280050c2a052c230845d0aa6180c35b87fe913318bc26c8ac09113121421387fb84ee0a323c1cd410a551ade002869b08b612ec22e8839171a1b0c5b280170e1a20ac0ce8bf70aa6188c31087fb0fca0c1435b84d50f06355c29e84a9104a179441e804b00d228744428829048e03ac4448383106a04b45188abe91130014228844f07660f7462a8ed0910b0f541c484508beb164437b455d8c86102438340258aba009228bc5f50a2d204e2fa8812846f17d411b46758cea00922f0c5e100490bce1798024892317d4248422384460092440cac70049114e22980248e371c6c01247918f2200923a5c74b00491e0e3c1802485770aec012432b8656009243ecd7d004921b6765802490cf17d46e348639d52009242fcdcf004907560ea802490bb3a9c01245558aaa00920afc15f0049216665d80248ccf199c012478b8f1600922f7c5ef004921566df802490a330fc012484d8bea393a421cdf9004920de6eb80248fc734bc01247558bea2eba393ce0d00491c2e72480248b5716ac01246f197ce009235dc851004900ee01d802482b7056c01246b7975a009235aca8d00491abe3aa80248cdf2d6c01246118c220092323cc39004919165ae80248c8335b4012463f9aa20092316cad5004918ae5c480248c532cc40124613942a0092307c7e30049183666b80248c172e3c012460998860092303cc6b0049181661580248c0730b4012421f843e0092300cacd004909f613e802484eb09d401245e98c0e0092138c271004909ee13d80248903120401245e58c8200922f1c6450049163e301802489c7178c012427784ee009225ec6af0049121e35a8024890b18ac012443f8c5a0092213c6b700490ff63148024850317d414042838bea0a0a1e5c61300490f0e3068024875b182c012428d8c1e0092122c6090049066631f802481531814012409b8c02009204cc5f5140502462fa85e480eb17d424340738bea191a031c5f5090901264eb8024808f17d435d4045862a3402021c30f001f287c1238dde801b0c3c1e180ef18450016007800d000a010c03984bd0afa005c38787ff0332003c002800d0151010e039870d008a1a8402488890e22219c02380430d89011e21387c28087220430a80470086003c002862304ae0eb442a40498da201d4039870d008a0d6404d8099001e001400683cb10561c4c43e804910ba1a5472683cf097a064c20d859d1b1e1a042b54049801e003400283cb105601144408075101e0f0c02488550c46285c122879d13ea0a32024c005001a) (ReplayFast.packedGroup 6 0x38a44e540f183321c0204cc05b18ce23a202dc05b01e2026449c86a113c603a449081cb079e271c1c686310e2a1b442428641033218fc4f5841b13920b9c5a182b10786127426e409981d2248411b80f103960d04628805b0d2a04cc0ea869d13c61b4435980990d2213dc009423781d22484078838d00b6259434a8e6b046e0d4c6f780171d9e272c13586b318ee2b0c58d806502ae2852135c0f101d2248434a838d046e016c4b28ecf14b6272c7358def002e24e43508715138e09ac0358a29142218fa135cbf3132908de074892101e20e3434a8e6b03960f3c02d868d0d061a2418e83211272005c350805f13c61c54356860905060aa415789c90ca2353a0e5c0e912420e3434a8a97151218e473640f1938e229c074892104d60dfc49c8237137e04b4350805b12ca00044db887b134a2d944e581e70da20c641e783d9129e201c48288c9197e30044fe83570f520be417886170c421dfc0cc84bd01e21c040bd859103950d6e24283c2846f03a4490826b06fe24e402d8965114e00044db82371d7a1a844e384ed17e626542998d1f102d0c6607489210d2a272c5408e4c846f016c4b288a7000226dc07489210642093411b83d90eb508de0748921138e0c8402d8965114e00044db84ed04d60dfc49c86950632253c11b86d519a220643588617141a272a11bc3cf049a0c8400884ed0d2a19fc34284e3046e08d474b87d5075e38f43298659147a1594156852f093e018a18cc8c9138e016c4b28001136e0a141cc83b908a60c644e5426b80b6259455180e912421a541358a9707b20f3c02d8965114e00044db871506320d6c3598cb486b7271c368893906ae185c271860886331b4438a80110d6239541ad85a7107d09ae02d8965114e00044db828501d2248434a826b07660f3c1ec894f11923af418c89390d42191c1a9868d0d12271c22989cb03ce2844304c4850c8218fc304841a8c8f03a4490805b12ca229c00089b71d7a0f6446483cf129e0ecc1428341138e114c4e581e714b618c424281990c7e395437289c914462dcc6a1865f09421522318c6a11421114e35087110d9633543dc89a70c610c66074892100b625944538001136e3af434a831d0b2e0d4c00b831908a62a8a18cc0e912420c7402d8965114e00044db826b0d2a0d2450b8aa30da21acc04c869080b703a4490869507aa0e24709826b136e0c643e2819b0c721c8c1828885089220240e880a3016a02f44e3805b0646032c1a7864714061f8c4098da1132a2f1c1bb89bf09c22ac2323c0a3060a1c8c2248647090a298472a819903221082323c283174a30dc4ca405b81d224841ea83891c260c6431c87c5033609ac150811718a2016c6488283090918e607489210d2a041c734431981d224841c483d50d2a0d441a6832318a109ae521801718a2025a074c0e906323954482896514f623a42c086d30d26021c39186e716120ecc1e689c71192253c1238311066a1e5c3ce8a070f5a211c4fa8b551d3618844ca862d0c8e272c49c86cb07de0a9c6b48b4f02f20ad415c826b10761e042c8882f0c721bda41fcb530e0920de1c186d5079a2dec1fd825908960bf44eb48178d263a5c72c4675863620d2314c6810d1e27cc1078403125917ee4f981748b83138c21383270d2107660ec806314890c664c383191692271a24cc0871c3d0c6607486931caa271c74b831915461b4c21183310e2a190431f8e4d13920f6c4a988371daa265218cc905138e091c72a84ef1d2e1a4c18c894f16b21e744fa85c11d722dcc2318b651d3617c44e586210bae265424c86748b8309c4271879115450c666a38b6503cd03a6546831912ca205c53d88e9010e03a44e58905138e17044a78e9b17e6185c4ca86410c7e254c4e488368b8326dc04380e91396091c19a8bf30f2e1e744ca87f313ea2d5421f84bd0332190431f87011392164432282e7078611ec69586288633261c2e089b701d62a340438305063224e43a8838311922dec4a789590f3e1db43628615189e115e13b8427108601241bb804b19810c6618280eb0296021c1ac830f0632272c36186c50c2a39544e3890517e6185c1238995157e1e5c50387f3108e17ec22b894f032228c451389bf107e1bb44204a27890e13cc2408a270d5d28c60a181db039e1132513c6d316a2156437386770cf62c4c1464457810e1b2c1f783bb08ad17ee04383b3079a253c36583ef08af0a9c550891b04b604844df861109e618dc2fa86ae86c3226c1d54319861e03ac043831908ae2afa18cc6d106c226fc3628c4f03320c621b0c12d0f2e281c3f98acf06c2311436285fb0979170654688a714f623a41c789b7060a2e2c5598a3112722ae42e087b5144e113c4408b670146057409d815904e626fc4ec82a90c5e08ec4e38ddd132917061c78305158a2b044a783111716232407789ad00ca21f44098995138e176423385c0958b0c24224840313e52b061e6879295730c141c786151572265430e803b1577220403289ac95730c141c7806b0c8e276440989f3156b26b42274a31871e0c145c588c914622acc4e589b7010e0c3c5108ab9079a253c1f78ab495730c141c7844907ba2ad2518c3b3077a28c44a74ab58f2e281c1ae86c504b61854158806b1cde265247cc40711f12ace4e38e9b0c42185c316899495530f1c6ff4aa5870a)) (q (ReplayFast.packedGroup 6 0x96174895d16ca12d4042808d011612c4259866105d22574012813f123200ec47080270002227c25a8085011a022c25884b315f621dc4d881471262161e3118ae0828f14ec2408d2d0e1504fe09f83fd028d04fe174895d004a04fa0a3c58705d2051a2c3c2e912ba00942c3899d0002227c2d5853b101116ae174895d1362009425a84b30962023404580850b562bec43b84810a4a169c3c445ab85d2257401284b5096612c4046808b010a1a2c57d887709021c2a2c3c2e912ba161c4d886d10d2a16ac74b886d05e6268434f82e912ba009436145ab85d225742c386d10d2a12d425984b1011a022c0428acb15fa1a8443b8931090213b42d5831d146a28741488559146e14322c3c5330a7a2bf44d042e98b0e24641ea869505d21c343c3887a85d312d425984b1011a022c04282e90b761982174c6bf0d360ba22ddc4c5114e13042c389190d2a0f5439188430dce15b42dd8805108e188c470862d07120c144d8844907ba1bca453c7230b0e24641ea869510f720fc421c6d30f1120fe33a86e69033168438045d38ba63b3240bc0a3124a202e2f2865e90132bec4d046ab8a86084c2ea46758afa1e221dfc3bf0ce9115e2428456824b1aac09246a38d463212169c6cb05a518261c7860880930e3c02442f9870a0be2403c53d102d1f163548ba28f77186450047b7850a202a3d4c09314591e4e1428d2480b718bc02d42bb871e0aea04cc53b0131083e1078a3e8eff0e144994005870600122e9c53d0efd157638e855c8917025424545b38a8239122a2c5b30a8908662d98218843b16cc10e45498b66152226ec5b309b916be2d985ae8b5b16cc2d640178ba6005a2e8c5d1002d173e2e780168b9b173400b45d58baa005a108c211002d085610a801683f707ec00b41ff83fe005a100c201002d166e2cd80168aff15fc00b457d8afa005a2e3c5c7002d084e10980168b87170c00b45318a62005a29cc539002d14de29b80168a87150c00b45c58b8a005a2e5c5cb002d136e26d80168b93172400b44d789ae005a26ac4d5002d168e2d180168b4b169400b459f8b3e005a2cec59d002d16862d08016840f081c00b420b8416005a2c5c58b002d14fe29f80168e431c8400b47178e2e005a38fc71f002d083610680168e4b1c9400b453d8a7a005a012c787002e1c3438889b1004a1e222c3c03b11c2021c63289a8804f19644c68639133a1a4c3c9870d0f0e005c2c380270a7a1c443bf895d0dce0ff45b788ed088617946ab4793807623840438d6b13511e462c08789802a004c00587b6807719644c686390076005c73287878e26257438782e98c5a26c210fc3cd0e460c143c9403b85d200ec0a3cb6512b900ee1748659131a131404387250076227c10f8931028e0c3c29b853d1342267409680eb194a13841ee83ef0e86251c0f083cd0829087e32c898d0c7203a20a3c2e90076227c39286390cb2263421f8931028e087c26a83051dbe29a210fc7250c7219644c6843f03c223b410682751182038c3c3899d043e0f1c47e421f8cb2263431c82e51dde048410f89a08f0f16cc34985870efe293c3c44147926200ec44f87250b6618e432c898d087e0cc406b81470f0e0784476820d04ea046410f86930b0e1dfc3c4c9a10dce0ecc01e47878e4a19644c683310f0e04642c38b6e8f0f1c942c58a72828f293406581470286121c2408a4903ba13b42e7858b023100ee39286390cb2263421f854300d60e3c109803b126229ac0bb821b11fa048406b89470776267a3bfc6870da6205a39ec48709020a32174c659131a009c4ce89b10e2e18e425e843f0e7a2574000889f0a8601ac67d82e9001611e239ec659131a26c431c862c8c8f191c44f46ad8d8a18844d446599daa26a2263c4c7098613042ec861908ce34a231cc6390bb226a2323c001133918e647e89a90c2e021c31c8ce7104519161e38a1e80b70c1402d46398986131c2fe46318022002408a460d8ce634e2304c9f304e62e845574049957601222a5c48709022922015c02b119a06da264c0870d81127e0998b10893b18bc6c94453865213221a0c31d06fe0d4a18cc4e304e21e4215dc20f1d0509ae2de863f124a191211bc31d07022abc6fa89f3135a2fbc0b6403b80d600ea0e5c38705761f8c035848281d309dc1c18305186e26b4440405b871e30ba00bc237162e005c4b28723039603a449083d500b61a54135893906fa0e5439582f9140a0a8217ccac503fa2492178c3d50d2a0e54091803306fa281412a82a102aa1e2a135c05b0d421cf211bc01712ca1c8c074892107aa1a5453341cb94c603a4490801712ca0f5434a8ecd153e005e00b89048133120409a4017938e016c47480e91242026449c8237114e0e040e5810701ee005c632869d0d3e1e2c09d89be839709ac4db8099127203a44908237114e0e040e586b3063a016c47482430c460bd41788bcb137d0bc6311813b1a260ddc29d825b132a0a3c3c386c484d7026449c80e9124208dc453838103961acc18e805b0d2a042c1a98a0504d50a4e29a8d1284d703a449086951caa13bc5b9854b146508de04c8939039608dc46483c50d66016c47482f5197e09ac21583dd1a761902135c05b11d2090c31187bb0f7a2a6c3c48293132a32240cc83fd0c1908de07489210dba16e44538001136d072e02d88e90c46) (ReplayFast.packedGroup 6 0x8da0fcc69503f10ed61958c0c8537048414d432b871a1a7434f8bc504ee271418e8b96846f0f54267416f81ee04cc11b413d826603d4101813d014502a608080f50ffd00d64e785bd11de1c4c3868423015226f400088ad1daa266c2a189bd09aa18bc03584af1216118c123832b0baa005c2be8b9f08f2272401a81dd02dd0cae04381ff0916081c4e480a3119e197c07785e50c2e2f22054ca5b06621a4c74b86e70766242c6f1824709de3a6c30a86170c42266c26a853d0b9a175468f8d030a0e167c06b81ad08c6272419e83db0cbe1e742f289f5014617c46ca85d701520caa007c00f0ebe1b645b289bc801f1ccc48e894b076a0c44480800f13711f6e10580a28fa3161466947918c3a1f422b3c59d01e111b623685668e673b1441a879111461f6c4de869b16ca1c3c4b087331c6d1f6e41a86950fb603c440483d512c22bf471189b4906b1a5441a47918d2a1e4441ac7350fb61b644de83d51cc51b6636886d88f23210c472814b0fb61e444b0875f8e262d944de819904be1d7c36148098da2393440480f08f231f6c2428389060a0f5441a88850892025404980b5017a1e443f1865f03321082421c695108625841ea87350fb6097c36987c30ab203c45c689bc908726e431187db08461fa473189bd14b61b6636c80f0907f1934383483587121a541ea88850f1211240e88218902f0c1c40948118d3a2c12407c31d15ad20262ac825e900b18bc1828b9e8e6b3b1439a47df97e626e23edca0f13711f4636385a08d471c3c35147918daa06ac3e1478f935a085400247899d6a325c605417d82fa05fc2d5478786fa0e54224844b041a080415089e5140910762f2819908391dde32180a28ecb168429245ed8bda2d542eb83be8ebf1a7c6a189b48ea7121c2408c568e7314dc2e64737840208540514735968a1ab437347338d2a0f54733470b89aa12b2379c4db002d1b6e26d85cb15691b662ce825e8aff08342bf85d0884b1ac421246af80d20ab2015c6db031a00aa356c57d04bd198634c80870d3e198449389c504220c741c0813b154d1986043869f124e271429c86608ceb04ec1c2821302ea203c03389ad08fd198e2b285ae8cc32f1418e8381172e04ec6898d8b01ee2452323c4d505a918f626a83fd0a6e12046c4814685ab1c9410a8201102d04fe276848709021b641fe813e851f187c3aa86c4807f296c31e88cf0b7a249c30289bd007e2554147896b19d226bc3e1428f8b7a249c1e7862314b618144de86930d921fa43868ecc807f188c2de89270c8e0ecc1ea896b121607ac17a82431a761984661881f0f821e543c68ad10856329c162828f07c60b5415b803e8cc3188c32cc6630d89191e3118605137a1a4c4d786e719d21fa4390463d8b7a249c30289bd07b221e43c78e348c73166c4034605800233a4485800112d6296c2de89270f8615b44e78de30486188c69d855b0ab216142be88cf03da2ecc072899b179627143578121029a1ce43b445bd97363a6a2ddc3d3192d0efe18e84270d2103c625e80f08117121c276808a85e721b41794025804a0efa02ac02500a900fe012803e803f009400f45b9804a20d22d5c02513d1049601281248ad3009431e40c9804a03222b3c02514ad158e01287328a4f00943bb44cd804a1f7a263c0250e6d1316012875284bb009412e44c3804a1f6a260c0250e6912d60128a24896708a4140430996ca327a17cc2f9061112c6016811b0322004a24ac5610ac5123e2b385690d210ba6447800111ed07d610080a2828f120429b84a6827f135429e859b090228dc25340db89da2ba2046c4db1279022e24086d8810b173c05e85cc804b0ba40a381f512ba04fc01285a116ca26c2012c1470eca123c0fa813f004a18e448c86950b9e173405e84d500c6149c0e7808509da1334285810b042d02160a38765091e173426a898d004a1a7425a84b309620234045808501b5123e0fa895d028e04fc29c85310c8d0ba60a3867483eb210c0a38725004a18e448c83d50d2a20fa0a3c13f004a18e448c81f5091e25741ea8e1307120ba4386870f1362296c35881470b7a0c144ed8495050611243c481410c92350a247c025096a12cc258808d01160214649866085d33bec01241f591c2009469d89a8828f009431c891912ba0f543748cf30fad04fe01289a10d5212d425984b1011a022c04286c50c2e198206dc99d098e198201dce970b9a13543268e9d0d021c02013c61703390096012898d0cb2246401389b10c820f7438a86d1097a0664380803b079e251c25a8085011a022c25884b307b2213c1ea895d027e16840f7871319ea036c408413f804a26344d0869f0d5900ee01389b1097a1b44012898d0cb2246434a84b5096612c4046808b010a131401d869f0d4221dc498831d028e04fc4ce84ed0b721814427829109720d5470e807b113e14c447081eb00a21c4c72e875e827f24c409f8001113e12e409d8381006603dc3c581f4828f00ec3508931004e26c43688025131a196448c895d19e60df43eb413f863a0d3c1ca838112ba000444f403b807600944c684b5096612c4046808b010a27bc330403b804e26c43688025131a196448c86950986130438686e70ada1e444ce89a90c42119c2478ccd0fa219ac69b4027804e00944c6869b17e5009e25a84b30962023404580850cc1))) (q (q (ReplayFast.packedGroup 6 0xdc214ec6db0c121d7c1c3829d02da035c391800507660de40248305089e127415983fb0c2a17ac4e280971336249c4aa89cf03b20c442ec89bd08ce379445a45eb870e01241bc829d060a0acc30a8755160a0e1c39186090bd609bc3af829d02ea05b436d8305089e26b429c83d30d4a1e1a36dc78f0e46182400283870ebe0a740b681750db630f421b89ad03620f4c107478f853a0e1c3918609000a1d7c0b681750db630f421b89ad07a61e1e63f8708853b17ac3048723070e019414e8ab48ecb01ac2a181748db701243918609000a0de41c386db187a26b421b88128db7144c3af8609070e1b6c3b289ad00ca15140ba47658ebe17ac3048723070e1ed42278b67053a15146c146db8db617aa3afc5eb04e61c8c3b245eb8e46182400283870bd6279421b8a9c8db71c8c304837900920e1c139826f0db61d7c02f816d0ecb04dc1b687b501451d7e30483790e4601241c386d902660c146fa8ab48db7042436d460985de18221bcc72306f231dc20387b48e9f27cc1c382bb14de05c236dc0f90db31f9435187fe8cff15642d64379870e0de418282a90c120da44ee45ef8e5e22da1bcc6830bde0a741bc45ef863a0ca4193805f105201944d683870c123054227404990aa01222f5c387055218240328ab48bb714c427686b10ec916ee10881ff014510965b28a5a883f1ac429c84250e02021420f85ce8af31a4c766456f8e021c1420fc96912a60bac5f844158422135c00b427189c609c439e43f98ba2173c26a8546876b14f426a85d4875f1c9420a433f9d2e1422180c53f1d2e28aa177c2fd13e50b8e34a8e4a858306dc01681b8851b1884483422b879e0f544a0420b8e1e2be20b3c7250426113a059c383060a02cc392844881671c943c740af816602bc254416591361132073c68f06461e0a01fc9cf007e305449380970ade23ba01fcbdf124e00fc76a89ce807f00fc4cd40d189aa059a01fca5b165a059426a8167115a00fc106896b000226f46bb853d035a142468f8a36807f2cb40b284d502ce22b448589cf01a226f4000803f12d623bc1eb80e712aa025c4938c15165a273c0b280871c4e26f46f1833517e61e5c4cd87f309aa059c456800112d61d44106857f127e3b9459b4167840e150c2ea40e7812e249c60a8165165a296c1e88d470af219ec33c8de3031a06440158e0912e60ebc0ef80e705c6272405182bf09b6082c004822b0baa046c0b481670551059614688ef02ca378a146cb2d14b6334c11bc5bd124d05965968a5b19a6249c485823707a2351c0b28579031a25ac33d8b19043e0c04015843d096223fa11bcb2d14b6334c4938087139e255418883bb046e25ac58483d70ea20c144de86e7127e2e2c33b8673115a3b543e48e8f1d36010c4cd89c50f2e18543058481051a281c4e6825b1862113211bcb2d14b6334c111c927010e00d43614165982a2cb452d83d11a8e26f400088ad0dce19ec33c8de3006a38240c6802b12e60ebc0ef80e71392273c74d8e210c2a182c4e9816481f7038c4e780fb1552242a07dc0870f3e1db463286c515962fcc477861712d6266c0748533127e284c4e240d18a7a37ac2ea4097939e08dc0688223115a00044de869701f60fe446781eb06fe0ed404b83b3063a1c4c74b8de309de0a846d6834101ae044c0ca826f05820bbc5e6841f0e9d0b0607d80d1044622b400089bd046e1c4c74b86971bc613bc1508dad0682044c0ca826f06fe0ed4155862f1d3a14c416042a18d2e001c00880ff143a143c29e8476846f08dc3aa8e1e846f088c45680d1000226f407d837f076a108c18e84270bde09dc11b8a5b052108de11188ad01a200044de80fb06fe1a5c2cb8195178e2bec4e240d192d608dc467896b01f60c7411188ad0d2a0cfc0fc83d51c2626f415089cf0476048c52d80d1019607542dd85db138a1ae42eec0910d21176e2708cb31c0e1fb22ddc3d50d2a089c3c7878687a71c9436d42c18d2e03ec18e837f04460d0408980ff0ffe2f64137867f055208e4036809505810cae1ef8315141103ee53b80fb137a0cac19fc38907aa025e34b8a43152e36b404b87fe86572f1407d896b06560f4c4de869714b61b9c1a3833f1596296c4e78a230a7a2fd21e9c0fb135e26f2195c96b01f626f411188ad06560f4c4aa8ead119e07ac2ed89af0b75176e49f8223115a03ec4de84ed142e271406b87a28b7725ac1958a5b01f626f434b86e71d5a233c1e98955178a24fc111850b01ae0d242dd8e9d0e26201c26a85cd0baa167c10b809505d916ee45681eb062a0f7c5e187b90f7a281c3b5835d04b6054c364804b0c2a0aba1e9c0fb137a0ed61e78daf13a90cae07d89bd065614f44cd8bc518190cae5e28aca81f7088c456800112d6296c07d8223115a000467440fb87aa1a543e180fb0712088c1828de3110a11242be81ab83a206ac2968218846f1a5407dc3d3071216ec54b8dad01f62fb2111c3b513360cac1118543046e1b0a111c32b04461b1211bc713046d15c6317850789aa12ba267c5210276122c5534223871a01ac30a89cf0c2e1334195822304e239d46bf81770916028a111c9cf0c2e1854035838d04460ac46d689c901ee35fa266c27515cd008e18e82771b961f8a001c62108ce17ac52f85f30bb619ac2ee802301be13f400185710aee133211bc96b0d2a) (ReplayFast.packedGroup 6 0xe1c1948c7700ca001c23b8d6708f10126024862f090a2e944c940498362070c0e2817b18ee076410780070091083e0bd8c770126272403286b3070e209454c8133093e37f407b8aef02da08442a28a710d2e0244247819683b305ec63b8065070e0c1c578404980ca024c1c389c905662f6c024891f138200944b18713093107160bd8c770126072a0e1c1b1090605ec359868d0ff627040d889930c320c743fe41b182f60e1c0d88c771036226403a8276836327040bd868d063a27ec38d417f870e29d20bdc02512c62d944e2416f80ca028a086c05f00ca0434412415d8d3a05664f686be821b0c9c63b40c38d2e165a02dc32716360c1c63b40598baa162c640405393da2802024c3070422136c0864025870e009414b829d0546056403289ad13b9009614e8049070e016403080250efe04ec35c8b97178e018c2f5805306e22b0c347852f006614e420384bb0b5d009602c838700c22794158861500921a7414e80c300a604cc0ae816f004a00cc0e186be804b030c1c38177040a05bc012815d00a604cc090805900c22794158861500921a7414e823b00b623e436c824f02f505be02c838700c22794158862f00b20e1c03089e505621854024869d02de1c3435f416f80b20e1c03089e505620a7402488f9049a00940ae80c300a604cc09086150d3a08ec0b78177040a05ee0bd8b05138905ee0bd86a31c2d05ee48b899b117e164c68b8a5282df093427d8b8b18b505760618059070e01844f2821311f207140b387250b6215644d684db0ba9030e0ae80c3070e04cc02c8371004a13ec02d8545036105760ae8059070e01844f2802509f6002402d854502ce0f4c39289ad0e122e2c04140c382ba01641c3806113ca0ac401284fb053a030c0b789ad02ce18bc2a2416f821a12942a284da8187030c19882570539030e0ae80490d3a030c41485530d7e1c341ea80048187016401280490d3a0a7411d8387049e00cc48f89230bd6048409b830313ca2cd448b4059804a13ec14e8049070e09cc137829500b204cc09b813b06da28cc051807501860a7414a838704e627cc02c836d089e1c34024813b00ea09bc0998a33053212ac3a780331ce21f92086c02f11b9030e0ec816680b309cc4f980590e46001202cc5eb053a0d241c38033052a0a6454c4025870e00944ec89f3021a0164107883d018605bc1948133123a17ac0ba87e101ae03d4462817b04d20dc20bdc9bd10e6012434e829d04760f744d683fb014a252c18883790d960ef43cb87ad108e0e7c0bf817b03621c3c58a86ef05a61afc2fb84eb098109a614e8295070e2772107c02500b227644f9829d00920e1c01b8033005e17ac3a78137027627940518075056223741b687b50b92076644c854480b304344ec829d070e016401985eb026e279405182b106da250a086c29d070e08a457889e500c3101454e405980c2043429f805900921f9473881c38e1e09a2086c06100b201244ec89f3070e014c6c189e501462bc415887e506da39c438687b480c301240ec807500b227644f983870a8201846c189bb13ca2bc2012c62f0049014e1c385fa804b0a741528049070e0094029810d006600bc47c89bd0d46084c0b38177135a0f4c384410d853a0a94024838711f226f435181670e4a26b43a884db0106083a029c02500b2014c08681c304d323e43ff41c38092018c52282bb0c2a0a74110824d11f2242c4e789270e460be41d9826903862552134c29d05320a941c383fb1b3e2aac22786730d0205740aa8db88387012434e829d0476108c1ac8285038620545aa41c38622176423e87ad10421dbc2fe82d704d21e043d9882f0c761b3415c839d0742070c1fb42bb91f22712086c0490c2a1a743918751160a14fc08641c58426059c39286f313590436109829d054a0e1c0b389ad09b63202029c049004a0a741c3824f006617ac47c82bb00a61a8c49340538092018c090829d11f200cc01b8a4505320e1c1b589c50e460be4029862902ba10e470e860d0cf60dca029c04911f20a744e785d908fa242c4c4802f00320a9430a869d070e052c14282f9089e0ecc1ee89ad07f6029446e895509a20c441b7846500a61b3415c839d021a27d43d8405388fa130c2938749105a014c24987cf038a348c16b863a88cb1194666436f8d9e139c338436b8092185440842bb842614fc0bb4025853a264402c82bb0fca093c01242bb853a0934012c025122d016609980f90bd50096024829d054a0e1c4cb80250ce61a0402c85eb1c3a0dbc0ae89dc80b308ec06b8105117e087c4a28ddf06f1009602488f91336265c2ec8063148a264c4b6886b053a0a6430a869d04760e1c6cf894506221b2c2298609004a1f941108b9d11f60f744d683bb014a1c8c3a888bf00b20aec06b88b506761e5c3d68ad9169e35a42dc84e705720ad40bd846c80b32c1429f4025853a0a641c38d9f128a0c4402488f91336018c522899312da21ac1528019006623ec349874d0e462c2417c88bf06d60dcc1ee89ad0872029402c80250a7e1ebc387884b16290dae14e83870d1e0dac70e815d089d182614e8387158617ac01987e48bf72abc2fd45eb870e2abc4f9816c86f30c44525430388fa31146e08e24836326b4181829d155e27cc1c3829702da00cc05983d30e1206c40414297853a0e1c14b8065135a)) (q (ReplayFast.packedGroup 6 0x23bc09b831d00be0dd4147842680bf0e04407806f026e0c7402f8acb0d3a1a7c3c589c51cea19bc07c405f8702203c0e8805f026e0c74054878b0ffe39d46c5854301f31a5435e40a9851e23ba037c05f0702203c09b8093063a1a046e58aa716ca23bc03780a91b16117c147827a815314ec541854280df0e0440788ef026e0c7434083751b9619e44cd86bd0c4e041c48a86c480bf0e04407813701260c7400380f700be05b40b8806f0a762a3c2a1405f812607343c2405984ee109c0248513070e31dc4b4868d06e21784537405380a603e41088065012602a402f8b65124e1acc024891d1246144c1c381cb1392136c03a80c1011e226448b805902120a6c0b6410980920e1c06b8157005a1dec561882904b6114a02cc21100b103e60548b65124e1acc0298c7712d21a2438187050b4a1dda054cb65124e014c38b405f80a614fc02f810d02aa02a426d8e970e421752054c049124604f402f810901f220a408681370a260c9c63b828b124e028c054871113de2b4a086c13d00be042407c8829064e0414029853f004a0e1c0868175154e07fc33e80a3161e0f6c3908578827b017c08480f910520c9c49180490a2601ac032891718ee0a2c76e892680bf04f4029805f00d614fc74b84770a1104f6029853f004a0e1c6bf8177040e084405180a90d263a5c4c1850b0d0237541ed8652826b28cc19f40f580d6150c38540a984e60e1c4e482b080a7014c0248b65124e248c34f81370a2629e40e5407d913200dc176405380a6012403e872680a7014c13b804900fb1aa45b586c680a7014c1c380a9105201f422940a9870e2b0c03ec6b31435014e1c38049143625a4312851300a630dc2a240538e261a7c02f810902da2cbc0a04049870e012409d86b9158604d429d805300c609dc5e3817b08b9014e02481350a7603d403e813b1d3202a40298917063a0752054c0f500fa3a640248b6502761ae409e852f01520e1c0b089270dfe056413b83cb0d1a2e5a0b0c31d03aa025c0acc69d0f2104f602481350d1e0e1c5cb82770a76014a09ac38700921ae409d8ac302e604f45df813508bd04f60b98049070e05645cb8277027a1ae409d8aa7017a344c0b080a913322b0c031845d18c61a7450084cf0c2a1be437f865e832f08ec0c24173815204f44cc838700920564689816100660acc30a8b97140209da0acc0a9009204ec1c383690c4a13a209ec0a9009204ec1c381751b1601ac03284e9172e09cc13b813d014503d605480490d7204ec1c3853901ea13a45cb827304ee043455380a30eca04f60ef8063187504360328101842205d207ac0490a7202a435c813b070e362c312821106d22a9a054c0490d7204ec1c3847f0d1e02a429c84e90a52362c2d1821116cd02a6024813b0e4e01f4649804906be01f474c892280fb01241c386b902762b0c012807d105605ec0b98025009203d429c810d070e1ae409d8ac300fa20ac0848961027a2444054895b020222e46c88bba81eb009402483870d7204ec561807d105602a44ad813d122204340848961020222e4019805f02ea03d4312899903a209cc13b82b301461854108815902e503d609d838708fe1c9c3478063177d02a61c3805f0a42043429d80330d7204ec054847f0d1e14a40e9818481530e1c4cc849c80fb012408680d7004a04f4488808712ae219405486b902760e1c1948bc701ea03e412d8277117225840cb806b0a4214ec26781e1154e04d458880a5042211ec4a0857512ce185c2ec85ff104e208c3d0877913e20de42818247049608fc03e4197804a012409e8911021a03e44b080f511720e1c5e3827709ea256c0318bbf0a7227b40ac896682e700944b3415988ce2f045dd410d870e1ae409d8ac3004a05644158329178e0d8c689827304ee14ec031810c82b3009409e8911010e04ec1c3805f02e614e40ac8095013a09cc5b3841705ba25ac5b682b082b304ec0ac817b890a1aea0acc025070e04ec0fb88b902f60c9402f81730a6a258409e891101de14ec05489ed02b105ee012813b070e017c0b9853512c204f448880ef0a7605b404380a90d722e5c5538277091627b4588815992820c444b0895b12ce176423388c6827b0e1c35c813b1586009418e81d519d62ce455b82731a2614ec031810d038620aa086c3871a2614e409d84f5027a035453681d70aca198c5888196815300941d980a905c602a435c813b004a0e1c4888087021a2504192898f162237544d9840f12d609dc05180650916133c0ba85390e1e0562086c0a9004a2ca2054c3b301520e641dc83b70df61e4c45840a982760e1c08680a916ca025c58888f481531bec58686b9070e04ec4c7840f1baa028c0328b11158605ec043848b02da02a45b288ce81530e1c35c813b15862d94054417b9166282c101410d87660e1c35c813b15860f041e287b70df606ec6ea8ac91416080c051404982f61acc0128963070e2704024846303620044193826f021a07244a681c50bb2185c625823b17b62e9c48f41c583620c9c137817b070e1acc6e581ca836301240bd86b3070e06c4229810d14660abc15486b3060e312c328865d12d21a2438141b19206012423189c1004a258c13b85d903620c74192891f129a091c30b8ba6836309dc029817b18ee024c02481b114660e1c0c241c38d2a37ba0d8c04902f6) (q (ReplayFast.packedGroup 6 0x33448542718d8a18541388adb11a103360508059110603345298b251205033602c80cd11050a5e1e6805883eb04040fa86890cfa0dcc02c837501561c340fb40ab815611220fac05911e2305422487d70896242c732870f02e70804492410183f20162050c05902e623c40fc817311e2016414b80a108e21ae4080837d06e20a94480831d140a0f545a58145088d028602c817311e20f54480817311e21a5c02c837d01420e5411481f4854b0a5c0b988f1063a01641be892518fa240c34f8135020324040b988f100b20f5408042a3851a1afa14ec28d11f50a6e30b8906852f05cc478817b00b2101c485869b12020f54080823591a235ac483417b80b2101c48584030e1a1c3c39b83d50e5505ce480823502e605ec149c8fb010e083a0bdc059080605ec468890b00b2021c56d86c10e1a1c3c74b8737076905ee02c89ad080a100c4f2810d09b218bc0dd410d84ee10fc0864173846a242c02c83311202108c60a869305260a5c0128a8507061d44227817b171a3a5c29e817302c22aba14bc8d1009a241a149c8fb05030a0439488d0850301640438423150a0e0c5d1888083bb13b429981dc84e301642118a8507060aac5c6827302e509a63928578847f1c742ae87370ba108d602c84070c82016e5a4890680b323dc02d8059047e1c343888713006a1b4411a88f5120e2fdc5ab856680b3016c02c88f71cca08d636a870d0e221c4c01a86b3082208d2125cb651215016646888f700b6021c125890116ca242c4838059049b2fcc47d405985d2016c043806b0d8a185c02c830710f9092e02d833111ee08fc38687110e2600d452d85791d2e1acc1ed8bf70b3a1c0441d864d034e174211fce6500b508d638280cd8b3a2fda02dc98b00b5017e27684f10d021a5c18e837f13a20d4c0858bd90521016e478805b120223dc02f80cc80130c7434b86b30d223a5c38b857901221a5c18e8011001208d452a83471a91033647d80cd041f2fcc48340cd8d2e1a7434f890309da033429889070e26390202fc8f100b6240434b805f0d361a7434f890b12061b4427685330199080e3b98e4c823f09ec27183fd0e79017e478805b120223dc02f8901023e04d608488d0823f1a5c18e828506fe04d41a089071a42080c508820304ee047a101c69d0d3e09dc334413586fe223c08980ff032a04d434c869d17b2061e21f8270826b0c741bf888f01fe044c0ca826f023f1b0c388881b121504061bf8697152e07d403d405f91e21504353813511a1016e47888f705d20e0402d8b651216203c08f841715ee1a540c381010e26080c02f87f71cd637f429d8907140a240c13b869f1c3d017e34a8381063a070c0838bb700be2342101c27b04de1a7469a88d08203150c080418785d223dc5b2890b023e105c4b481870e1a1c4c2dd84d700de2fda0c3c2e9063a0e045cb8186823f0c7447b84fb16ca242c35982e907020dcc1af8695084a047c101870d12f1080e174835f030f2bec481411f863a0e041ba81330386047a084cadb0d89016e47882e911ee23ec02d88d10406307c46888fb0212061c481410987020c740848b970a72041c07b87f7045209ec1a780631d01080e478805b11a20ba447b8b651216083c101834900bd083e34a88f0840723ec02d88d10c4e0ba41c0831d176e39ac3fb8203120604ec500878a840723ec0c3c6271795016e174838109f60c7447b82850092144c5b2890b1b6a31dc34a81c300ca061c1018e6b00b61fda101c3811a420d246fe81330a8a16ec0b641879512061a0fbce6511e101861c2802513e60a045528061124903363b985c103ee142c50e8d030fee032c06689070406199c15f896f07ce242c1fd8e60840723c40438bf311f63994362870d0c461b9c46880e907b507de2c68a2e83bb12043008a3503ba16ba0faca4302261fda00fc01f1355068647888b10fba06846d241d983be19fa0e5c58109de3a720e4c58116fd04d618e838102160a4c481813512162b6c388869f0d810716392888483771c8c43341b1880e2af438386d70b5906164d6843b102d05ee347868109e213b40a2837482e71c940b981f5089d05ce10a8725089d05866818ae30a1505661c18371089e051410a81cf000e004412b82a9030a01b20abc59f0ba1050629882f2821b0e0c20289ad13ca30d204dc62f13920bb4051809b153103d631780f4813713642bd406f8b3a15f42e8405f80be0e0418e89070c4601bc5cb8bcb120501be2128a050d6608a412a80290e2a01bc11884b280df1c543598381063a2144320819901e20db4037816d021a266405e809b0cbd043618e83bf092a147c27c405f82820e0418e805f0d2e042c1a982930d6608a412a86d10e2a043401b823116e612cc2d680f082830e0418e810b05261acc229869702160d4c0ab81410d0a1a2c2718461170628cc70e85050a1d055e30f8a00826b0c741c0869702160d4c3598135045208bc1168969027a055c3f4821082af1b2438687130a7e3a5c0bb80b90ba905063a5819907fa120c1e5413d8c2a187c3a54135826a188c09e85411cb904f60858ec8826b042c34b831d07020d4c3f4810d8a7e0c0409a40f981f2273a084c381063a14e4689410186da0b9c0518af7020103e6477862301f2198436240f99c6623ba054c69f17e501be1c0831d1a19017e5b28381101e) (ReplayFast.packedGroup 6 0x11ec163401b89e607f447b814b02f623441828249003614a44858b8d0b35092603083b303fa23dc02c8a3d1462001c0658bdc846b0164479810903fa23dc4838c6711a201841d983dd0202162c10685cf089a168c4f2410184060402118c2490d8908160fe88f7040a01841d9845113ca06c20d5c10900c20ecc0d5898b1aed06ae45884ed00c2016447981ab11ea0ef4478823504a2092a0d5c693021201841d987730fa904260fe8ce080c3093402c88f30356042448081fd11ee1a84483872304e2018447d82310f2e1fcc36286e10c2e1c3c31e84d512062fdc16a857d0baa17442a185911082223a118c1fd11ee1c8c0d588f100b223cc4838c6711a22a140848231120109c602c884511e509260fe824911ed09364858203036508c65108e8f11622e2c447420383fa23dc02c88f30d4208c431641ab83fa23dc391890700b223cc13881f7036a080c0a5869503fa23dc1ea86a10d8a188c30b8bf711a218b418286d30712221437381ab089106d60da81fd11ee262c3e141f780b223cc3508907049a241c0fb817b11a107de0fe88f70e4a241c0fb843f150a135416a888484e307f447b83d50d2a223c54380cd03423482101c05911e61a8412640cd83fa23dc1c5869507aa0d341a78107019904260d9805b80b623c410181fd11ee0164479827102120e24125c8d118ce241a084c24b00b223cc34b86a114860d3c0848d2084e323c40fe83d511ed080e02d88f10d2e07f447b805911e614f4105890b07aa080a128c1fd11ee0f54709838914861fda0eec4ed0a96347c0ee424b8d1e033411ac69708e6044c286405b846a242c0d981fd11ee016c31642498c2e18b211ac1f5053a18540fe88f700b223cc14d820b045b1c8c74b86470769077624381dc841f13b4298850a83fb01644798d3d04961c5c368890717ee167407881f78c2e07d602c835711e507ce32687008367018447d41b191a20686483817b80b2319c479417387ae081402c88f3071e082c48587191a3622aa09bc71307c904d6287895f06a903361908c4680cf19ec683406180b223cc350820e80b30164030837d11e2021c1c1813480c3016403380cd121604dc1ee840307f626b439b88f500c21c340bd81b311e210dc154406180c223ec14680cd0b32242a09bc06111f6016409b83d5050223c209bc06702e5033606688f100c20a4a066c06700b21c7c3598407063a11c43f083d50155019e066805900ce242c20386b3045a04dc478831d054a1f8209bc05900ce242c203806111f63a6c30e86408143189c0f940678e1e1a6c03082a311f50186033827112060184485870f15f5018602c80a1111e009406681a111e209c40fa80670d6608b41288033005204dc0b681fd00c2399209bc1f5019a1acc11680a1111e09c4033813703ee018602c870d0362190c030819883ef07dc0d0c05903ea033418e81a112161acc15d87e083430284447827112061a7c033870f00b2009411a40a1814209c448184e103ea019c0668059051e0dc4114829711e20c741ba87e10ce6242c0d0870f03da15d41248cb2852f0a3c138890300ce028402c8e650e1e242c50187e107660f5c1868df711610a3e0a582711206019c066823b00b20484069828f050a0a5c4788d210196048a14bc0a100b203ac14b8339067a0c441d988f50daa096214bc69f0f2e1e7c3f9876d0a9e27840a6428f91a20a3c1698296851f109c359828e85a707d40668059057708b4152c1230066032c3fb427183ea033402c86b906c608b43fb803304e21ad4129812387aa1a54091429784a60332138c69d0463284448341f580ce01642038101971a242a033c0590e4a016403384030e6e1014492827108a1019e06680670d7208b41b187f7005228cc29b8059017e01641ea88f11d361854283406780ce223c066823b0142240c34f84e103ea0ecc1528b910d8a0a5c3cb879f11ea1fbc5d4810115b2179c4834101854a04040fa82bb1cca240c34f80a100b21b1430a870d0fea1384066890b14b61acc441822d0b22169428c8d2b024211ec3f08371065208c43fb80a309ae15ea152c2a503e90aee02c83dd080e0fec4d68437087610e415d890b11ea0aa447841f592061a7c02c8173080e100c202890b03ea1b0a15dc9030d3e05ec361410180ce223c066823b0202277c05083b317220a96152805884e301641ee840707f626b421b843b0872242c47a82a90549040602c81730806101439b8725020105ce02c80bf8e4a112c0b9844880cf016403387250426150c33a844b08a2101c20289ad017e10546f985d483670164386844b080e100c20281f51215019e02c85430426033405084fb05761c3413884d700ce17540bb817503660d2462e427180b209c474d82a484e3016438689ad089e009446880cd014213ec30f862b124a0c74194813704e2316c0b842bb80b23994152c3d511e1033602c80cd07ba101c1fd89ad121623d41528437087210ec15481f911e10aa61d986cb0d36028402c8e6506221c3c1eb88b109b603bc19b8797108e1b1430a865f0dca18dc2fa85d0854b03341528059080e242c4d68b8d04290a9602c80cd080a0404391805883eb1c3438787370203249422840cd8142040447881f504e222c407780cc84e30f5c02c40cd820223c404381f507660a5c47a8311066e1e7c3f788b104e2))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc5f1856b0b9e08040c941858e4209844568b65112e094413188911152061413542718d260722102c4d507fa0b520c2c72104c222b45b2889704a2098c448801b1152091c13883cd112a021c19a87970f3a211c4fa81851daa22720c2cb65112e0c1436584d50c5e197c31b8b5505aa03a42e88205112504360c2810c82b309cc0ac42718e4209844568b65112e09441318891010e22a413884d517e62272138c72104a20bec373867b04c222b45b2889704c6224400d88a9048e11141388b55103e1e8414080b31a762232140c24711260c3c55f83350c8a035c44a802b111509c6390825105f61b9c33d8261115a2d9444b8263112222a4222808704e2121418280b30c160b5422685d103be2fcc2b280a3084222744508b130d5d09c6390825104c222b45b2889704c62244454826b809a2232131c2fb0f8509863688721115211142ce8a0f01e109462be8444849b1a6c34e869f115a22940cc87151a861112125c7170b4203c2124c3ed04c621ba118c9c1126e319c473408b8d2614f474b8d4880a7092450d82310d42022c486891d000222440298e10811709245b2892704961a742c48ced122e3bdc045424b96ca249c124823195962dac11842498d921c443898927140208c211ac5a1083d08c6368872101e21674650413f84c20a1430a82890c4604fc72e8231139e082c26a823512ce0b54124857d03390926105872509aa080c1da85d1115218d42c8812d10821fe43a087ab04362a84613895112463a2435b42358c4608c45b289ce8463397431186a10c2a098412d874b0d0a08bc4b3871501e20674565859c845f12f438e826a838f13542a182d50406156400b413f84b6098431181c7139e188c72e89c1171a04fc31e421b825a053a102c59107de1bda101c4d50d5507f642384c3096e158c22c86f710022b6428a859483ef0054005801308b907d61e38df683e3000445441c78c4e18544cb89c1090206641e141bd89c611820dac8a5000226d20d9c311077a37da0d8caf1050506ae70788d48343162c5b0419189aa1c5c2e6417b9246188448b416b862a0fbc5a741479d2e13b426a86390b9904d63498e971a4e1ac42d08717146a125c2e6410f8d5211f43f9882119b21f2a084c9690e09039e1c780e713e6102417e84488203082c4b540fd89aa0ff40a340e78896114420589e4819b2564418409f8706280c04b8927010e1c8c18280050892100c4d680bd053e06ea03dc723106d01861e7857880b3187c3ac402d83f61f6a014c029005a01641eb895b0dbe018429e83d71cbe01842c681ad076901861eb83d912220184387896b12ce01ec39d8e9b0c46185c18c88d880f70f5c030870f12d6163436f8a5b193e13bc0f883d91222259c0438b731a3e12846328a1111b22724303406187ae0f64732891080b300b4014806112b601ec392826900b21b4c08780fd15b901ee3918b0713361c3c02c81111dc1018601686930b1a01847138d770ba61c3c03381111cca328a030c72100c21c8c60a891080cf1a4c34386d3146e143a030c723005a1a4c2c681110aae0184495831d00f61d6c2488a050ca6192c64f860f14662dca030c20b10f100b64b080290e461ccc4dc891d010e28443918733123a00b449a875100b718d474d402d932218b44de835900c218d45c68723060a2e2c316873307ae162c106873509aa0ebc30585d104be077c2b28421036e06e40c8802d023500a6014805b12c22394313806180c23a6c48e40618e461cca02dc96107ae016c48e869507121e2202dc0870fbd00c62c885d0805300a41eb83d912223b544b34029891200a401886930b1a1c8c651811100b31a4c269403180523b5401840558daa2542018ce650e1a0a1a014c0291222155c60a8d76805304440148b73193d00a608886930b1a1224014895f1d6a1d6c03383210646212401881c702d606f2014c1110d26163424480290eb63104278813480530444349807b12561a246bb870d12ce1a844f7401b836607d400d890300b223cc02a820b120e07f447b872500b6240401488f1061e01841d986150c46185c46884d5060a0b54226845117ee0f741c7857d111e338c1fc40558406242a014c90700b223cc35081f7041608c4485401b8036040429b401b80b223cc35089071422068446881090356006c458802900c20ecc0fe88f700b2121c240843f00aa23c41de88f50daa30a43008783147a001c196836100d22a4a02ac481090e1a541c480e7069e0d4469084f50a9500a600d88b100c20ecc0fe88f700b223cc02a817b11ea0c541de88f10d2a0334543823b1a420a144838029013e2e52014c1ab00b2121c24083fd10b238ec11780290fed05ee0fe88f7043e06c202ac05517ed05ce177821a80ab1b4c1ee801b116206ac08480610766016447986a1120e01542be87530c2e05cc1f48b05121505ce03083b30cf61a5463788f1077a23d202ac0610766042448384f30da6052c00d88b10356240424481fd11ee016447988570dce1f0c33d867311e20ef407788f5043e0eac0c888d118a629743118be10a4a0154240401b846a2fdc08481fd11ee01841d9858513161b9c33989070036223c0b98139034208141c788d082e72fdc08481fd11ee01841d98585120e06d4478898b0dce19cc00d888f01a213cc02c88f3061e05cc300852b11a2) (ReplayFast.packedGroup 6 0x236c1e380ef0336091c60a811d067604043cf879d003a1fbc4fa800316aa18b446f411d982a0c4418785ef11aa0f3417c4101878e091c043833b02021e7c3f7811d004a04c4387857514a61afc27f88e70c2e137c3374131804a150c10186750ada3184473411d86761e7c3f784fb1d36185430b811d170a080c26a863d038e15b44028c61046104765c285428203091c1e3833b0f3e1fbc3cb80d1023a04c41ab8101125d04c631088df170a14e44c9821f09c22a444a285e715b1047601282f911be0ecc310810081a3091c1e380d111be18843f5810111aa19b418881e3051103461e3824709f60094068892f0c42040410f89288203119c19d88b50f3e19ac3f78d7081a30c141c783c70336091c1988357157e2e1430a87970426059c50383dd10de25dc12d81211b660aac0b88d790239031e00e80c7009a2d9407780d1010e23640358aa90f3e1fbc36286c30c2e1c3c01f85430ae220cc4b140d1848e2d344ad40c7803a2d9460a80d10e1e031c4ad81e5020204c201fc53b090e120401f81bf001504c65b2892b11862364143862f070e01ac289813100ea109c13b84cd0fc628640bf83331b9504c6035862f09f62df430b815f1c7629fa068c8c316ca021c2c580d1020b2fcc4ad40f98bae176444440c78c42132205bc0ef1551005e2ea8df3002d026608288c2803b007409a40978afa098a00ec9cf003a23bc6338096806b0f0407c401d806a025c00e8927061e273c0f3809912d6084c1c7830508a2113c1d9801b07ba287c3cb8a0710e204843b287eb1335026600e8222807f121c04c4035939e00d44de8097003a249c0438c15007e230c0778e9912d605cc4aa81b3077a2714510879f0d8a1fbc30b8aad018e1e6a01ac0b7003a249c01a896b060a0e3c09886150c42266c4d7806b0b662a62098c357012d03e61e38029118502de00e80b6812f00744938e6501f223bc49f809712d6009409a40f9803a08da04bc01d006a249a00ec01b01f225ac391809711de273c121801d14b604c44cd846701f225ac1ea86950c461b9c2b685f3103a1fbc27e866517e5007607c896b07aa1a544de801d115a0e2c54383c902160c841a68a33135e21d207cc135012e23bc098899b01f22f146414131826225ac1ea813502a226f4098814112d505464e78151178a025c778415189f600fc4e7813112d6025c4778623063a0df41ea81f9024600cc5028255022e08a45cb89c50d3e1afc38682f882830e2c2a08e768263273c09889bd000222b404b88ef01f22f146324131826204d600e88ac82631504098870d0e26051c0ff4131812e23bc07c8587127d049e39788d70712243a08fc62f115d02fe39282bb017d03ee2ed8531026a018a070c10b01fe044c0ca8e86813310fc0358187013226ea06cc6950d6d031e23186f0814f1b3445e40a1870209b203cc67b12f50186182838308ad013e2ea85d10b36151a00ec9cf009e00fc46781ed1ce6013c01f88cf03da01844de860511de07ac4b581e1003a0ebc1ee80b3127e025c493822700360f1c76a891b166d007603089bd0c0a23bc04b8927009e00fc46781eb12d607b411381e1079a3b544aa899b1d36185c37280e9166e007449f4061809e00fc46781ed03d6089c52d896b03c23a5c1da87c3139e266c76a8926809f006c02789ce80a3049c06c814c809f029c493809711de188c0308d3b007e181446789bd00a2207c3a0878d01c23194364804f0d321a7c5e287131336271418e811f14b625ac148812280a3029c493809711de188c32c8cc2809f025c47782430c46013c4c48051176202840a8897501ae09744b58123127d018600d803f119e029c49380c70d2e025c4778989110e1c8452d806117363a5c2bc89550f86273c1d9896b0486378c17a854d09de01e440f8c890bda050449f89fd138901e617a87c10f2a10ac65382cb058a0f8c1f084c500f20ae429340c7814e249c04b88ef0c0a26f2053c0a7007e304a053c2c7010e308401f88cf01c616f447782c7010e262444381dd0f2e1e7c07d8a070eda1cfc3f789bd06f614446e98cb30f361b142ba8a53018e07042468021034a029c02b84b50e8e1d143b8872d0ec6060c124813083bb038c4ac89f912aa01ec49f40fb810e1e7c3b686c5139e00fc46780fb01c6021c0a58bf30c2e266c074893f03ba37a44e242c7858e26f4169860511dd0b4e16389bd000225ac04389cf1daa266c36286170c7a03a44e28eef127d0b1e4e782c71daa266a167c0630c150b1e59f89cf010e284411686c3006a25aa15dc89b042a0ffa154c4ad094e017423c42a78b3a336a0d8c1b10561007e270801e854b04b465442a393821f24454407d8126226403e8478851f0054147429d89ca037c27f429b925624d40008892852f07c44dc42938b02002a147c01300160a360ca8838821f13842ec8467021e391a0f8c1f112cd08962be8cda83c7119c465402b8b0a00aa0b5c6b11031013e027839a825f1eb450386cb07de0a9c550816b15b20b3c112812f0bce18cc0fe401d89c2039418a83bd007a28ec6a281e903c60fb400e84b482e705cc56040e78e32039a144c04911ce354c46b42879256012446c420f8216083a140c3df164107fe26a85430e423a5c08583b50b9a347c0ff85b084d71ccc48e424d830a1c4c12686c284c7166c2e742518b36)) (q (ReplayFast.packedGroup 6 0x6561d98721004e15f43698009003a06841d88565032906863468683064a195c01d8b65075a2444021892a82ff1c84013857d001200740bf818303a6065632d85cc830727245b2819082ff0ecc05d8999004e15f436985c302fe060c4e4821701460e5c0d382db0ad60dc427984f7028906464b38911009a23620c1c999039a073c2b5868f0d02322c1ba417f8b86002400e8185004e07845b28967122224ac63388d913921fac0e681fb12b620ec46185371aea00f44b1416b81760f64185809d813a085a0a0c2810f4d043e00e869b03c2266442e892b021304b4140831514b1009e004801d004e0c2201dcb6512cd009e0ce80270076188c66d40fd8c2a03c41168e5d028103c630b861f11d5009e01d802701e200ec30a822d021e0672078c03b0c2a04240ce825f002a002c009845b037a117400d86210fca03f444484d501ea27fc65e84a9030a012c0a880f110510546123830f01d60ce43cc821a821f18847464109804e00ea07dce9b11a500ee500803b06ae32f2078c485060a0e240e282050e6e085403684cc811b0024045c759003900ee005801500261174230888904aa07e474d8ca080131c84368800900761f0c046859d1942022c74d408d80760024390823f011a20fa045c6d1033a188430b822f1d1900ee2be819d002a002c009846108ba00ec30a86170c0500ee2be80150016004c1a186c4801b236400088e48013003450780090da21c840ce859d0afa00ec0c885cd0b9e021441f89b9132e03ec2b7400d8da21c84078824b0b3a0054005801313fe1a7c230845d053e180a004c0090b42167464f819d13fe0a3c34f854317e63a32004c6d10e42002426d84d50116003429f89e7107e254c0c181f301f71c8436880f10dfa1f140b5408b8d660422037c28f193d003639086d10012171407884d500c6003464f895b0f8a11a44b1400d8da21c84078800909aa018c2e2828f08d2002414787210da2171426a84db0b9603c41fc8579107613bc326865b0caa1c1c4a981d701460b9c00683db072206a40458db302a2154469d893a801b15e4669810e80131b44390800919fe1c1438386810c86003407d80a300de171c2dd81cd0ad60a3a037c6d10e4203c42e8806f02fe0a3c2a187c513cd03ee368800919fe1c84382800d0d6603c407d85d100de162c0058cbd051e154466d830701061c2207dc0930da2002467f87210e0a1c1c00686430d661a0433980f103c2171c01685bb017602d472688c304c20a3c00d86490766000428d80fb0a7a043c1c881b102a21544486824103563b0a087c3cf0542064a07dc733123a26d414d8d7500790036368872101e22134508896680130024368872101e2283c4b34009832a0254368872101e2002400081850a8614e410889e70ba201bc2b6858b034205fc270861d001a27ac359810f0339003600980150da2104465e800d19420c7c1e782bf1c7900260ca8721001214fc10886ad0ba100260ca80950da21c84078801b051e01bc01688c3078a002420880fb0e66247449a8043052d03ee2bc83a51075002636889eb030615e407d853d09de00241ed41958da21c844a98195030615e474b853f0ba2074410b81a7005220ec14741958da21c840788195000206142a1853913ce21345d141958da21c8407889670c2e06542e8856f0d6206ce5e58962832b15f464f4183801e25820b5c7210da205ac0d98993032a060a0d9c4fb09aa1c84368816b02fe065411f819112c6150c0da41958b3a1c84368816b13fd060e39086d1174a03c20bfc57d13fd05c6031852e829305dc0b6852302910226043808882a3235446f87eb11d5047608888c280cf05c40a888e500ce3a5c0bf8183023905fe033815111ca14c40bf88e680cf2d9400e871311d6019c72088de80cf1fa424488eb0846185c69e88d50e2a019a0c1c6970d361a7434f8a5b05e6239a0a8c17116ca00740c188e700022234212815108461c343898225046905464738001111a2d9400e86c315f21a7446a831d070205445cb8d1304f6041c07b8342830f0f64461418382e22bf40b8817f8d3e0476475811d0d8905c61ea88d882cf035c0818c610aea230a0a8cb65163e05441e2801a82a300740a888e5063a059c47385390a7611fc38981ef0aea237c1ee84290b222e94212871501e1059e34f8afd0a86050436241518a82390c29f414191be1884475411d8c2e2d94390801d14b6047209ac7210d260f6c2e9406791b2237c09a83d90dba09340008733022216340338d76826b230c66f869511b2109c18e88df026a1ccc0a0871302a229042c084ef077e170443680e116e612845b2860700390546213831d0d2a193c52086130b0203845fc8afb11cd0506213831d0d2a3a5c26a853d10da173424a82e0826b1a5400d83c5084e0c745b28135003a03c42ce8a40826b066c46f8575026a007452d862d0c8203c446c83dd0b221c4c0f78428826b13ec5b288d9026a082c46a413587aa0bc439541318cd6179c28040038006236474c8b65084a3a6c0f3801d0c2e047615380f08007214c46d83c701de066c12384fb010e0cc4001888d1daa2e4474d88df0f2e1e7c30b87f30fde3054316801d171a081426a863d11ce13845488c6108de179c2b68ad90ba217bc2c883cd0daa21042a7845507fe235409082210eae199c15f400390a6) (ReplayFast.packedGroup 6 0x15f4045800d12ce244474d86210c46256c46c84d50a7a0ed405d85cd152a16ec2cf834b07220bb200fc009003a022c01d8b65122225840228011001200740458b65125625844888865007600340c2839118ce23640168963025a007c4ad862f0036091c0a88d31195100b60458009003a009c2be801116ca2444495830f12c21b4c2cd84f3010a15ac3ba801b02f2250436583bb08620a046474011801200745b2801b00c602d44b0808b1222002400e8721004e15f401d809d001a031c2a384d51d36185405d86170c46197c21388d904ee00b42cf85650b86028c3d486af011e02bc017858f0666095c041849500221b8c08d8bdc805b002400e8721004e15f405a803b011624444b080c7030a018c4b18e9b0c46185c006809d0a8e135405d8615091203ac12384e110ca255c34d86d307f20784069802d11860f1c05b8bd70f2e1e7c3d0804b0fe61db43f78051152204c4361846308de2b64254894108f60c9469580a90dd607443ae80a30626029406e40b5813a022c29e80b512ce244476a895a816b00240b540a9884e218c430409d8e42009c2be8009003a022c006869b0da602740a580a90d2613bc2bc81cb03922a5468183b309aa0ed439885cd03c206b42c8859f0aca0f6c318821704ae025405a82bf07620f740768711085e1b143dc8615108e361c32f40ed92ce244474d8a110322185413b82ac8153006c04e814b00c6022c004801d0e42009c2be80a909aa17342ea85910b3e03b446182171cc602a401d869b16ca24444b180b71d361e5c30a87f31aba0aa2076c0270b3e002400e87210076018c045800d0152135400b802d16ca02ec74d89108177185430b880a815300ec34d8194813b022c0048027030a02a42b0809d00362ffc05d409d804e02a42b0859f030a018c04580090e4215f404e84d5002e16ec00d80bb0d2628ac09a8a951a0610340aa816304f212ea05dc1a90039027604e801c815306140458009003a1c84013857d0b9a135404ec1cb0175018e013859b09e61ae40318185027614e4294406381160024042809d004e15f42cd86d309e615ac35c87210b9e1734292802d034e135403185e504fa1b9c32a8677075902160a580270afa166c36984f30ad61c8405485cf039a0212054c0090116027629b809c810b173c0428216813b007401d809d1daa2d944ad409d94362442045c009003a1c8401380a9011615f42cd86d309e615ac3e8869b013a025c29b81aa813b052c34d81cd042e00ec0428b650a6e0412045c0a90296009c36987210afa1a543e888c30dce002400e869b011600ec3998b6501ca08ac4b180f50b220fe40f080ed013a042414d409d863a009c369857d0152052c07a859101161c841fc80d3001200743998b6512c61f4446180e5007600340ea86170bb22fa44ad84d50139034e0a280d309ee15aa07ac0a90296022c39080270afa002400e873316ca1b4c34a86e70456258c0a0892b01ea0fe40f084e10fa2230c072803b001a1a6c5f9874312b6048426a80ed013b0c7431781d510ce205c04e40f58012009c36987210afa007434a86e700762d9407a859f0d6e00341bf810f0c2a185c310888112b6107426a865e821f002401386d30e4215f400e86950dce02a4045803b0e662d944b1856101ea0dfc18e859f0fa2230c072800d0d36043c3fa8d2b0dea11ec09080f903aa2fa44ad84d50c5e205c32f851716cd043e1bf89f115362ee42f6819712b503d600e869b01db3194033408b8152052c39080270afa1b4c34a86e707661f4435b801b0012007407684d5076a14f40f085cd152a16442cf83470692085c04a82ed00ce03d44b38623011503d634d871108661ee44238b691b0103b600e869b01da2c0c4b340ed803a2d9400e869b020902a634a80270afa00240c280a909de14fc10781ff19f102a60c280270da61c842be86950fa21adc198800d0012007401d8b650e6603b453e810f12c603d411d849d0152256a087c59b09e614e4682856b0b9e07340c940f5866203b453e8721004e15f436986950dce08ac1d987d11186006c006854d12c605fc4ad80f500ea043a0bfc86512ae188406f410f890a135407a806b0cbe17a415840ed804e1b4c390857d0d2a1b9c0068009003a1a6c0338bf312b613542a185d50b7634ec1fe880a81bf138423385f3103e20743ca87ef152239f427e80ed01be067c16482b7057216aa006c721004e15f4369810f0d2a1b9c006865b0ba2167c4e48067001206d400e416b96ca0072087c721004e15f4004801d001a196c2e8859f030502ee01d8b6512222584022c0c700350036004801d0e42009c2be86d3008a15e4373801b00761a5400681a10309003639080270afa1b4c02286e70d2a19e43398677001200742bc803b0cae193c00d80bb0b3615ac4eb82ff05b6003469d83ac817700ec34d8b03029624444b08963048e3a6c30b8623075a236412d8277054a0a6a022c0bb1332002400e8721004e15f4369817f0fa2230c0df818502d6085c0e681cf03a615ac41d868f09be1a04279803b0e662d94072822b12c6043c2ec804512560dfc1ba4045803a1b2c1408044837f05fc004801d0b760bfc03381b58d36319401d41ab807606565b2810482ff2664004801d02fe16ec103801b05b20b7c16d83db032a14fc0d4c03b03432d9448880c712c1))) (q (q (ReplayFast.packedGroup 6 0x19340018a3d12e2172c01c8043076601042278393050a00c2023c69b00c5010600e869b086a075c5a9842105ce001c03682b10081010e373844d0cee19cc0eb842105ce05c41d64039879a0592001c02d004e15f4006802f09b6020427986d30b3615ac3908011004211d402287c30232000c1e6818f075201ec05182bd04a601c401c8868800700bc006865b004e15f4369801100120074010802d11861a6c39087c3003609441e983830d8a384472e8635000623aa020c6c51c2239744758ed511bd00c6362817b019a24a43cb87ad0062254449d86cb167500c609386210d9629441cf402f811a1c8401080270afa0044022804f001a18544f682d48043009c2be872109aa00842cd8738804300bc0188020805f00bc26a802d1186002400e869b008a009c36987210afa00343e18011003615340208051008e08142e885910b3e01744928bd300c100c626a8045004e1b4c390857d001a1f0c00483050c5e02cc074810d02b206ea017c011004e1b4c390857d001a1f0c48e89b900b63a6c30b80e90043009c36987210afa00343e18011001200740228185005a230c042869b003600843b387690fe6277c362802f00622434554893a8063135401386d30e4215f400687c3002201140c2802d1186021400d89491246247c30b8841040a00c2017c91d126a00d44fc40218912009c36987210afa00343e18011001200740228185005a230c042869b0036008448e89b9136a24d401a808b00862aa43e3803d147639943cb81e90dda0fd43f9851c8043023c025800d060a0a1426a8489004e1b4c390857d0f860044004801d008a061401688c3010a1a6c00d802f0042243449d80b71d36185c3cb82050fe617442c8859f012e153a010cccf0d3604b43e3814d03c207a42e8859110821fe43fa87ab13e233c4548802100ae12d43a383f5062d00be317800d09aa298418280270da61c842be87c3002201140c2802d1186021400d891f126e27041e383571442091c02180bb0f3e1e7410287ef13ea1744098859f0be2028c23187a90952020c2f4802f0d5d023e317800d09aa298418280270da61c842be87c30022002400e8045030a00b446180850d36006c0a9814f03c217442c8859f0116025c48f893713820f1c1ab80430176028c3d48069011e020c254802f0bd20ab204bc62f09c204b4486893b016e3a6c3cb879f01761fcc3f780a31a562ea40348572811726d40968934810b0394071891c8083002400e869b008a004401387210afa003402083f9040a011e07886c48083002400e8045030a1c84013857d001a006c36987c30022016c244802d11861a6c2a68591008e0f3402e892310fe260403089c111d6254406683f307e2032474d879705ee03c43f980411a5501763628e110c46000a02dc05b1239011e0138565008a1b4c390857d001a1f0c1c982590b3e24942c88009003a004400d854d008e248c03083dd1d3611340788204808f002400e8045030a1c84013857d0da61b9c33d86770aca00343e1839304b2167c49285610b221354008802d02321a6c00d808508f6011c39b820501762802023c253089a382c4d6836706ca035411c84bb00ba030404780af0c2a0ff469d80fa805b002400e869b008a061401386d30e4215f400687c30022006c211854d07ae0834014804709aa17542e885370b22167c2b28925005a06dc0dc844d011e12c41ee852d01660184042847b015e185450083fc810b021470886c4810b319446b88e7077625f42184061830a1a6c4918981184e270427089510d960eec18884310f2e1e7c74d87ad0fe61fbc078831b169e1bd425f82b5057204ac0fe40478e42009c2be86d3001a0f5c37386790ce60834030804500221f0c004804f09b6196c016844d0aca06340c4818b135a0fe4210814307260b3c2974045804e1b4c390857d001a1f0c00482130406011429c828b0906011c1eb86e700c219dc3398169036e15942bf807f8caa1934122806393da1b12023c0471185018600680270afa1c8422889250cb6055a028c00d079a02fa023c0270da61c842be800d0f86002402285390516080c01d8721004e15f400682030022006c004801d008e014439783111d363974310899101de0402028c1731d3618d472e8002808f009c2be800d00361b4c39087c30012011429c828b040600442a6801d1372265c4e0804712a205cc39488ea808f13840778981078e0c4416883370e5215dc3cb879f11d61fbc0128a91174a1b14097893a808b1c84013857d001a006c36987c30022084c10180970b9e167c2ea84db0aca00b4051848300120a2c00e803b008a265c4e087290f8a23ac2f2827506b50116461804517e62642022c0ef009a0342016c3d703720b0403f4011801a1c84013857d0022080c29f81ca802300443498721004e15f4298814701b5004639080270afa1b4c00687c30012007434d8185002214f4016803b92462fcc48b402d8e42009c369800d0012007434d8269079a2c2446180cd01c61e5c3cf8a070eda1b144f680fd00c2007c3978621125e264c1f78cc4803f25444e088bb1275004639080270afa1b4c00687c30012007434d8269161213bc34981cb152a340c0b084d5076a18c408a85cd040208542208439040a033c0488495008e2d9c07e86c4801b002400e8b65004e1c8400f86930022) (ReplayFast.packedGroup 6 0x45b28e510d2e011c0308cb501c2015428780030a92128c52d85dd004500ee5b2803b0126067201dcb6500da394434b803900762fe43648a5b13da031a01dcb6500da13b405a801f1152000434b80390036035c070803b0a66296c348815d09c500ee03684ed03d600e41e28529024205343b587bd085e0f7452d807f016d004e5b28e51007223ac5a3899700522704299801300ba03c4364402980722bea00fce510d2e00e400d8423021600ec47580290702132c59e804f0a1225fc5198229003e1b22027c5411c7e14fa01dce5100a2270434f810b16ca1a5c01c80b5071a285c287850b0a8214fc241804f12761f344a881370f72281c01d86c904b627b407440c780fe014a05ac423019e0a5c34b80c7016a03b40c3835481db108c06782970d2e03b41a28b6514b6291c03f86e681db108c06380b501d9033e0638423016a033c1c680ed86623a240c38350819f108c05a801b11d6033c01440df813a0dca067c3311d12061c25c40c78036108c18e80c7005223aa063c3210646200c00088a9084602d41c6824f030e0d3205ac0bf023a0a5a055c08b00c202d2029c08100390006006805302960c84191828d08460004149800e80a7014c5b2807e80a7052c006832106460a342118001001e038443a84730d1e19ec681831f0d121b9c5b2818700a61a3c34480030a9201bc0498cab019e20ea029c6890d0602dc037800301261522006c00d00a5022604080b480e31a4c52380c70dcd013e027847680cb396c0014029927600a44b3404d80c2027405a403785d601cc0d88065006702ac05480a2802b0a6414a865e802701c40ce400b80c2022c05b40078e4600c403b8a5b010202d400e80a90116001c3e185590015001e00387230062020403b8a5b016a02ac49280a9014603b4045801d0026156404986e7090619dc122861501121b12009c7230062020403b8a5b016a02a4045800b801607dc0098015037a09141e5848504fd001e1ea8007090a0134003803100ee1c8c52d808107aa007404986150b121b12003c03100ee1c8c52d8081016a10e421a83d50186006c1d980ab124a02a405180ed011602341ee801d0cbe1b8c05c832f0a9a158404984830786096c07a827f15320acc003823b006e00cc0a48b7301fa04041358917121e216c489892302f6037c48f41019aea1e944fc40fd925e243476a893a81f7125c24d8270809b336c0ce804d194103461a78a8b140a00cc06840f589c608ca077c6931a3903b61fe88ae81d302041ad40e78a7601d2072c09913ed00260048a9481bb272476c40db83360f6a06ac19b0431034e0cd821c81a3066c08b40838336020a067c19b032503360d788c28193082446140c787a2230a061c3d7118502fe08188c28177063446140738dd201ca00ec701003902de382801c816b1c0c00e40b38b520072057c413003902ae205801c8153102400e409d882e007204bc4190039024e2d3801c811f178c00e408d88020072045c40700390216321801c8103066400e407f8e2a007203bc4bd003901c636b801c80db1ac400e40618d66007202fc533147100ee18a803a80470dfc011405d8d2e0bca02dc307023d007e09e801e80af121426640558d2e2872028c6970599013e08980c2808f1a1c02f400f801e2582006c4231cca1c4c00640458346069403b817c80870df418e847101560dd2020ce9900a500ee1ef835c801f00ec31a804100722d9400e87150c82003c5708411126900ee4dc803b16ca00740cc803913721b4438a864104d6003c31f89531392132408f8621132101064dc803b9926000a01cc713000500c6374801e805f039c00e402b8d122faa014c029005e000a014c42307660f141db83c1118625444918029063e07c4081802a805f1c4c17a803112a201543f4801f0c3e12f401781990e2a1a5438086b70ab20672018c7130d420c544d183df0f72281c1ae813f0d9100be1ac8923061e10b457083dd07d6187c320402d849e3072014c9b902220ecc01483b712a20c7c015c02b0339009e38780028043179417383c2803f000c5c6801c802f161446140118416000a004c5831185000e004801d008a009c36987210afa0034008869b0042000c2a38483002e007c1e6889b0dce19dc33980790aca01fc2e6401f802e008400184830012007434d80270da61c842be800d003e1b9c33b8673005a1cdc01785e5053e0912017c0210012011c00e402d8e42009c2be86d3002e007c37386730cee00840018483002201142a38009003a175432a864d008e091200bc011004201140018547001a0024390809309b6085400b401f800600b401084830022002400e80450d36009c390857d001a007c21c83f90b3e028c17582e70d8a18544f683c2805b0114008800d004e15f439089250886167c1fc401f8766000c0108009003a1a6c006802f03c2080439b8441003e018c0ad85e504fa0b0a00fc0030022002400e8045030a008401386d30e4215f400687c3005a230c042869b0076011c06689290f2e3014503804b003e1b1402686210c2a133446f402f8042000c2418011008a151c01386d30e4215f400687c3001200742ea83f9089e1954326859f0146011c1e1827504fa0e4a001c021005a230c004801d0d3601140c280270da61c842be800d0f86166c279856b02f200bc26d865b0caa)) (q (ReplayFast.packedGroup 6 0x1403b80810022015c42f8ab700ee296c03f83a30056003420d4005802e002c142801914ca01ac52d869500520014030801f0091001600280030016005c00c8029001e1a54725822b07660a1453280150002255c432801b12560024016896309c20c542ba86170bb201ac3178d0f08d6009c11d823d093a0abc17f828306420d4c06b81670fce1fc4053802e804f176430b8d0f08de11ac18a8b55102a207405387d90fde1b3c14e8026805b01fc52d828514ca01ac317806d005a00cc0e881d3016d00ce4e480d3012a06c2004c0170016003c002800300020a1453281e1005a258c27085750c2e1764035862f1a1e118c00480330476196c24e403383c22d547108815103a16dc3f987ef0a9e059c62c402d850a2994035853b02ee05d455b8139145100a608585411cbd007e18e803b0a26070c00f8075138601f40998aa70141009e01385aa8033005c488800b000a000c52d807f003201dc040803f0056016c00e802d03be028c057860b01b61b9a00cc001002e2d24488401780060004649800b00fe296c0018713000a07bc00d8077010200ac00e83dd0b22077c03289c90f7e009440684d10b7d004603b838d063a008c2aa801f012e05ba006c1db03a205b2004c4af01ce12a2002c005001200a4488400980060024002801b0016000452d807f001a003c5238c9f1daa283c277895b090a0204015805b1956037405180fb0041003603f8a5b1daa256c006892b141e0204015805b009a0042006c89701d601fc52d80b1141e16d403b80810066258a002c009001a296c03f8005002e01ba004c00b006e002434a81871c95002601b80390d26291c07289631222006c27d803501320004123800b050a00540a58a5b00fe01c44a08c9f06222dcc54a8463001211dc4ad8483003218843f588e31256205440e80f902be1fcc3be88b508fa031405680f30ec21d1a01cc00f0002006c01b89110072002a01dc26f064e372c514403980fe0a1400a8a5b1daa256c3178a0f00ee0204015803f00b600744b1859103be028c0578021130a250201bc00b00061c4c0068695030e02fc1c684b915f20e9a004c0990a82002451b400b806e000c00088d914b6010434a806700fe1b9c66d85590fd2185c00540378006000431187e919d2188c52d8c9f1a7601dc040801d012606ca019c01d012601ba017c779008900b6040802b03b20072015c077011100a652d8ce90abd009604084850cbd007e030827301bd005634f86a1050d004604b80a2801701dc02940058d2a061c3734001800600144b380010081001639180310006000400a8923010e296c00888a9004a007c49d807b0706002c055800512a2030c18881ed01c63014025819d000e021404980b30d8a27b403a809a803f007c4dc80250006004445480011246021c01480c303da038c362803d05ca2704090819d00da001c049805f13d9007e01280011246296c0018015005624ec03d800b12a20c4400280c3033a37dc00f40058116296c055800b0706001404f808f12121122015c0111152000449180eb004a000c52d8015010e260443f8359061e3a3c15187970f3e01b40ce8a070f5a1fbc003830501261b1405b801d0c2a27b41ee808d006602a4326897710de25440528069025217e413381250362131c2628019087a15a43b880c10fb20e7c0418180804b00044918025078e241a012c3b30002248c00d83bb12a2067400b87d5011a02ec03c4011800200544918087071e00bc37180251372001c182819d09de004403140258002005401780c3003605cc491802512520e3c52d8003010e07d44e0819d0d8a01b400383050126185405b80370039009e13285de803f024c4e040158002248c74d80f1000d00463178b988003000c008800112ce0f540138015003e23ac1c4802d15160c8c401401f8002259c00380590075005600a893b0002259c00f8006804f005449d800112ce001c6d5801f9c26154447540158002259c39183d506623a24091837d03f21cac6d580cd019208a437389ad005500460008967000e0054013801101e200e4570893a8023009c0008967000e1a74008872307aa0cc47448389060a2214545834f089230640e880f701aa025405e86bf0c2a01cc32f4015802200044b38723000e00543f8874107aa0cc47448a5b003e00ec3e1893b11d606741c48e130b02156c545834f012226e460c869101ee01b445487d313810056000896706623a240038723002200540138a5b0f8606742b685810ab626e401d88eb0712384c545809101ae1a44630806d138100ee00089670e460f5400f893b0aa2001a00ac00112ce001c00a88eb0072154449d40398002259c008872307aa0cc474482f906fa0344014c0ef03390056008800112ce1c8c00383d506623a241c48305110a2a2c1a7844903a2035c60c80f701fe032c06a89b9012a02f42ba8c6113822be449d86b9013e0ddc039801480230c7449d80110002259c39186890f8606742ac831d12760c841918683000e0074042864900520a0c4758c191abd00a62a88080803f022c0308042800300e40008af9127500062118001052e0e0418e8695007200a44e08049172e23ac59e8d4d04f6200c083861b1a25000601d89c1016a007c45481eb16ca394401c801b078a000449d832b12a2004e03f80d8800300ec009801f1152) (q (ReplayFast.packedGroup 2 0x296c03f802b003a077c4e4802509ba02e464f809500461564009841a801b005c00080050f76256a002c0170016001444b8009010201dc3178a5b00fe00ac02d801d07ba077c2c880a301ba027405782e70042327c49589410c2203ec18a8963194a003a004ca0f00010016005862f002e0a14035801914ca) (ReplayFast.packedGroup 0 0x310012001c0018017000a256c000800b1daa2444006808100ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2192060 : (runProg 6 (evenMask 217) (s2192060,get4 s2192060 0) p2192060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h44 h58 h60 h118 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2192060 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,Z794,Z1583,Z2624⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R Z3928 u114 114),(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,Z966,Z1799,(R u121 Z2937 121)⟩,⟨⟨Z477,(R Z4008 u86 86),Z477,Z477⟩,(R u120 Z1217 120),(R (R Z2141 u44 44) u58 58),Z3258⟩,⟨⟨(R Z621 u5 5),(R Z4091 u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1423,(R u126 Z2361 126),Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,Z1605,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z332 71),Z3950,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1007,Z1855,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z493,Z4027,Z493,Z493⟩,(R u121 Z1270 121),Z2201,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z673,Z4116,Z673,Z673⟩,Z1472,Z2414,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z875,Z1644,(R u120 Z2839 120)⟩,⟨⟨Z386,Z3969,Z386,Z386⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R u37 (R u7 Z1962 7) 37),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z538,Z4050,Z538,Z538⟩,Z1319,Z2264,Z3339⟩,⟨⟨(R u7 Z716 7),(R Z4141 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1511,Z2465,Z3619⟩⟩,⟨⟨⟨Z182,Z3907,Z182,Z182⟩,Z926,(R u101 (R u65 Z1704 65) 101),(R u57 Z2919 57)⟩,⟨⟨Z451,Z3988,Z451,Z451⟩,(R u71 Z1167 71),(R u57 Z2067 57),(R u126 (R u118 Z3201 118) 126)⟩,⟨⟨Z583,Z4070,Z583,Z583⟩,(R Z1365 u28 28),(R u101 Z2313 101),Z3413⟩,⟨Z758,Z1555,Z2511,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,Z798,Z1588,Z2641⟩,⟨⟨(R u7 Z314 7),Z3938,(R u7 Z314 7),(R u7 Z314 7)⟩,Z980,Z1818,(R u121 Z2941 121)⟩,⟨⟨Z481,(R Z4012 u86 86),Z481,Z481⟩,(R u120 Z1228 120),Z2165,Z3262⟩,⟨⟨Z629,Z4101,Z629,Z629⟩,Z1431,Z2368,Z3510⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z840 65),Z1616,(R u120 Z2679 120)⟩,⟨⟨(R u7 Z339 7),(R Z3954 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1017,Z1867,(R u57 Z3013 57)⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,(R u121 Z1277 121),Z2219,Z3317⟩,⟨⟨Z684,(R Z4120 u114 114),Z684,Z684⟩,Z1495,Z2424,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z883,Z1654,(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨Z410,Z3973,Z410,Z410⟩,(R Z1101 u54 54),(R u101 (R u71 Z1988 71) 101),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u188 188)⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,Z1331,(R Z2274 u124 124),Z3353⟩,⟨⟨(R u7 Z725 7),Z4148,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1527,Z2478,Z3641⟩⟩,⟨⟨⟨Z186,Z3914,Z186,Z186⟩,Z938,Z1727,(R u57 Z2924 57)⟩,⟨⟨Z455,Z3992,Z455,Z455⟩,(R u71 Z1174 71),(R u57 Z2080 57),Z3211⟩,⟨⟨Z588,Z4074,Z588,Z588⟩,Z1378,(R u101 Z2322 101),Z3433⟩,⟨Z769,Z1559,Z2557,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,Z802,Z1592,Z2645⟩,⟨⟨(R u71 Z319 71),Z3942,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z994 u28 28),(R Z1842 u44 44),(R u121 Z2945 121)⟩,⟨⟨Z485,Z4019,Z485,Z485⟩,(R u57 Z1242 57),Z2169,(R u60 Z3271 60)⟩,⟨⟨Z644,Z4105,Z644,Z644⟩,(R Z1443 u124 124),Z2382,Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z849 65),(R Z1631 u28 28),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z362 71),(R Z3961 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1021,(R u37 Z1873 37),(R u121 Z3037 121)⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,Z1288,Z2250,Z3322⟩,⟨⟨Z695,Z4130,Z695,Z695⟩,Z1499,Z2434,Z3594⟩⟩,⟨⟨⟨Z161,Z3898,Z161,Z161⟩,(R Z911 u86 86),Z1658,(R u120 Z2892 120)⟩,⟨⟨(R u65 Z422 65),(R Z3980 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1143 7),Z2011,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4059 u114 114),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1337,(R u37 Z2285 37),Z3382⟩,⟨⟨(R u71 Z739 71),Z4161,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u126 Z1536 126),Z2485,Z3653⟩⟩,⟨⟨⟨Z192,Z3920,Z192,Z192⟩,Z947,Z1735,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z460,(R Z3999 u86 86),Z460,Z460⟩,Z1184,(R u121 Z2100 121),Z3234⟩,⟨⟨Z595,Z4083,Z595,Z595⟩,Z1388,Z2336,Z3443⟩,⟨Z775,Z1568,(R (R Z2566 u54 54) u58 58),Z3715⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,Z806,Z1598,Z2650⟩,⟨⟨(R u71 Z327 71),Z3946,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1000,Z1846,Z2999⟩,⟨⟨Z489,Z4023,Z489,Z489⟩,(R u57 Z1251 57),(R Z2193 u44 44),(R u126 Z3294 126)⟩,⟨⟨(R Z651 u69 69),Z4109,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1447,Z2408,Z3564⟩⟩,⟨⟨⟨Z87,Z3840,Z87,Z87⟩,Z859,Z1635,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z367 71),Z3965,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1032,(R u101 Z1895 101),(R u121 Z3041 121)⟩,⟨⟨Z526,Z4043,Z526,Z526⟩,(R (R Z1312 u28 28) u58 58),Z2256,Z3331⟩,⟨⟨Z702,(R Z4134 u114 114),Z702,Z702⟩,Z1503,Z2449,Z3614⟩⟩,⟨⟨⟨Z178,(R Z3902 u86 86),Z178,Z178⟩,(R (R Z916 u86 86) u114 114),(R u37 (R u1 Z1678 1) 37),(R u120 (R u118 Z2900 118) 120)⟩,⟨⟨Z441,Z3984,Z441,Z441⟩,(R u71 Z1158 71),(R u120 Z2056 120),(R u121 Z3144 121)⟩,⟨⟨Z577,Z4066,Z577,Z577⟩,Z1341,(R u101 Z2304 101),Z3388⟩,⟨(R u71 Z746 71),(R u126 Z1545 126),(R u57 Z2490 57),Z3663⟩⟩,⟨⟨⟨Z267,Z3924,Z267,Z267⟩,Z954,(R (R Z1763 u102 102) u114 114),(R u121 Z2933 121)⟩,⟨⟨Z470,(R Z4004 u86 86),Z470,Z470⟩,Z1196,Z2112,Z3247⟩,⟨⟨Z599,Z4087,Z599,Z599⟩,Z1392,(R Z2353 u62 62),Z3458⟩,⟨Z787,Z1579,Z2598,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z795,Z1584,Z2632⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z3929,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z969,Z1813,(R u121 Z2938 121)⟩,⟨⟨Z478,(R Z4009 u86 86),Z478,Z478⟩,Z1225,(R (R Z2143 u44 44) u58 58),Z3259⟩,⟨⟨(R Z625 u5 5),(R Z4092 u114 114),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1425,Z2362,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z814 1),Z1606,(R u60 Z2662 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3951,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1008,Z1859,(R u57 Z3010 57)⟩,⟨⟨Z494,(R Z4028 u114 114),Z494,Z494⟩,(R u121 Z1271 121),Z2203,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z675,Z4117,Z675,Z675⟩,Z1475,Z2415,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z877,Z1646,(R u120 Z2841 120)⟩,⟨⟨Z387,Z3970,Z387,Z387⟩,(R (R (R Z1074 u69 69) u86 86) u117 117),(R u37 (R u7 Z1971 7) 37),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u188 188)⟩,⟨⟨Z540,Z4052,Z540,Z540⟩,Z1320,Z2267,Z3341⟩,⟨⟨(R u7 Z719 7),Z4142,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1512,Z2468,Z3620⟩⟩,⟨⟨⟨Z183,Z3908,Z183,Z183⟩,Z928,Z1712,(R u57 Z2920 57)⟩,⟨⟨Z452,Z3989,Z452,Z452⟩,(R u71 Z1169 71),(R u57 Z2070 57),(R u126 (R u118 Z3202 118) 126)⟩,⟨⟨Z584,Z4071,Z584,Z584⟩,(R Z1366 u28 28),(R u101 Z2316 101),Z3422⟩,⟨Z759,Z1556,(R u121 Z2529 121),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,Z799,Z1589,Z2642⟩,⟨⟨(R u7 Z315 7),Z3939,(R u7 Z315 7),(R u7 Z315 7)⟩,Z986,Z1822,(R u121 Z2942 121)⟩,⟨⟨Z482,(R Z4016 u86 86),Z482,Z482⟩,(R Z1229 u86 86),Z2166,Z3263⟩,⟨⟨Z632,Z4102,Z632,Z632⟩,Z1432,(R u126 Z2371 126),Z3512⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z843 65),(R Z1627 u28 28),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z340 7),Z3955,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1018,Z1868,(R u57 Z3014 57)⟩,⟨⟨Z500,Z4035,Z500,Z500⟩,(R u121 Z1279 121),Z2220,Z3318⟩,⟨⟨Z685,(R Z4121 u114 114),Z685,Z685⟩,Z1496,Z2427,Z3579⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,Z884,Z1655,(R u120 (R u118 Z2887 118) 120)⟩,⟨⟨(R u65 Z415 65),(R Z3974 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1102 u54 54),(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57)⟩,⟨⟨Z546,Z4056,Z546,Z546⟩,Z1334,(R Z2275 u124 124),Z3359⟩,⟨⟨Z728,Z4152,Z728,Z728⟩,Z1529,Z2479,Z3645⟩⟩,⟨⟨⟨Z187,Z3915,Z187,Z187⟩,Z940,Z1729,(R u57 Z2926 57)⟩,⟨⟨Z456,(R Z3993 u114 114),Z456,Z456⟩,(R u71 Z1175 71),Z2086,Z3214⟩,⟨⟨Z591,Z4078,Z591,Z591⟩,Z1379,Z2325,Z3434⟩,⟨Z770,Z1560,(R (R Z2562 u54 54) u58 58),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,Z803,Z1594,Z2646⟩,⟨⟨(R u71 Z320 71),Z3943,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z996 u28 28),(R Z1843 u44 44),(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨Z486,Z4020,Z486,Z486⟩,(R u57 Z1244 57),Z2170,(R u60 Z3283 60)⟩,⟨⟨(R Z646 u69 69),Z4106,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1444 u124 124),Z2388,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z851 65),(R Z1632 u28 28),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z364 71),Z3962,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1022,(R u37 Z1879 37),(R u121 Z3038 121)⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,(R Z1309 u28 28),Z2251,Z3324⟩,⟨⟨Z697,Z4131,Z697,Z697⟩,Z1500,Z2435,Z3609⟩⟩,⟨⟨⟨Z162,Z3899,Z162,Z162⟩,(R (R Z912 u86 86) u114 114),(R u37 (R u1 Z1666 1) 37),(R u120 (R u118 Z2896 118) 120)⟩,⟨⟨(R u65 Z424 65),Z3981,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1145 7),(R Z2034 u56 56),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4060,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1338,(R u37 Z2287 37),Z3384⟩,⟨(R u71 Z740 71),Z1538,Z2486,Z3656⟩⟩,⟨⟨⟨Z247,Z3921,Z247,Z247⟩,Z948,Z1753,(R u121 Z2930 121)⟩,⟨⟨Z462,(R Z4000 u86 86),Z462,Z462⟩,Z1187,(R u121 Z2102 121),Z3235⟩,⟨⟨Z596,Z4084,Z596,Z596⟩,Z1389,Z2340,Z3446⟩,⟨Z776,Z1569,(R (R Z2567 u54 54) u58 58),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,Z807,Z1600,Z2651⟩,⟨⟨(R u71 Z328 71),Z3947,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1001,Z1849,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z490,Z4024,Z490,Z490⟩,(R u57 Z1253 57),(R Z2194 u44 44),(R u120 Z3298 120)⟩,⟨⟨Z652,Z4113,Z652,Z652⟩,Z1455,Z2409,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z864,Z1636,(R Z2830 u56 56)⟩,⟨⟨(R u71 Z368 71),Z3966,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1041,(R u101 Z1898 101),(R Z3050 u124 124)⟩,⟨⟨Z529,(R Z4044 u114 114),Z529,Z529⟩,(R Z1313 u58 58),Z2258,Z3333⟩,⟨⟨Z703,Z4135,Z703,Z703⟩,Z1505,(R Z2456 u44 44),Z3615⟩⟩,⟨⟨⟨Z179,Z3903,Z179,Z179⟩,Z917,(R u101 (R u65 Z1692 65) 101),(R u120 (R u118 Z2901 118) 120)⟩,⟨⟨Z443,Z3985,Z443,Z443⟩,(R u71 Z1161 71),(R u120 Z2057 120),(R u121 Z3150 121)⟩,⟨⟨Z578,Z4067,Z578,Z578⟩,(R Z1362 u28 28),(R u101 Z2307 101),Z3390⟩,⟨(R u71 Z748 71),(R Z1547 u86 86),(R u57 Z2493 57),Z3665⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3925,(R Z269 u5 5),(R Z269 u5 5)⟩,Z958,Z1765,(R u121 Z2934 121)⟩,⟨⟨Z472,(R Z4005 u86 86),Z472,Z472⟩,Z1199,Z2117,Z3253⟩,⟨⟨Z602,Z4088,Z602,Z602⟩,Z1393,Z2356,Z3465⟩,⟨Z788,Z1580,Z2604,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,Z1585,Z2637⟩,⟨⟨(R u7 Z306 7),Z3930,(R u7 Z306 7),(R u7 Z306 7)⟩,Z970,Z1814,(R u121 Z2939 121)⟩,⟨⟨Z479,(R Z4010 u86 86),Z479,Z479⟩,(R u120 Z1226 120),Z2144,Z3260⟩,⟨⟨Z626,Z4093,Z626,Z626⟩,Z1426,(R u126 Z2365 126),Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z823 1),Z1610,Z2663⟩,⟨⟨Z334,Z3952,Z334,Z334⟩,Z1009,Z1861,(R u57 Z3011 57)⟩,⟨⟨Z496,Z4029,Z496,Z496⟩,(R u121 Z1274 121),Z2217,(R u126 Z3306 126)⟩,⟨⟨Z678,Z4118,Z678,Z678⟩,Z1476,Z2418,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z879,Z1651,Z2850⟩,⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1098 u54 54),(R u37 (R u7 Z1973 7) 37),(R (R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60) u188 188)⟩,⟨⟨Z541,Z4053,Z541,Z541⟩,Z1325,(R Z2270 u124 124),Z3351⟩,⟨⟨(R u7 Z722 7),Z4146,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1514,Z2472,Z3632⟩⟩,⟨⟨⟨Z184,Z3909,Z184,Z184⟩,Z932,Z1724,(R u57 Z2921 57)⟩,⟨⟨Z453,Z3990,Z453,Z453⟩,(R u71 Z1171 71),(R u57 Z2074 57),(R u126 (R u118 Z3204 118) 126)⟩,⟨⟨Z586,Z4072,Z586,Z586⟩,Z1372,(R u101 Z2317 101),Z3427⟩,⟨Z764,Z1557,(R (R Z2537 u114 114) u117 117),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,Z800,Z1590,Z2643⟩,⟨⟨(R u7 Z316 7),Z3940,(R u7 Z316 7),(R u7 Z316 7)⟩,Z989,Z1834,(R u121 Z2943 121)⟩,⟨⟨Z483,Z4017,Z483,Z483⟩,Z1235,Z2167,Z3264⟩,⟨⟨Z635,Z4103,Z635,Z635⟩,Z1434,(R u126 Z2374 126),Z3515⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z845 65),(R Z1628 u28 28),Z2683⟩,⟨⟨(R u7 Z341 7),Z3959,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1019,Z1869,(R u57 Z3015 57)⟩,⟨⟨Z503,Z4037,Z503,Z503⟩,(R u121 Z1280 121),Z2221,Z3319⟩,⟨⟨Z690,Z4122,Z690,Z690⟩,Z1497,Z2430,Z3589⟩⟩,⟨⟨⟨Z155,Z3896,Z155,Z155⟩,Z892,Z1656,(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨(R u65 Z418 65),Z3975,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4057,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1335,Z2276,Z3372⟩,⟨⟨(R u71 Z733 71),(R Z4153 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u126 Z1530 126),Z2482,Z3651⟩⟩,⟨⟨⟨Z189,Z3916,Z189,Z189⟩,Z943,Z1731,(R u57 Z2927 57)⟩,⟨⟨Z458,Z3994,Z458,Z458⟩,Z1177,(R u121 Z2093 121),Z3221⟩,⟨⟨Z593,Z4079,Z593,Z593⟩,Z1384,Z2329,Z3437⟩,⟨Z771,Z1564,(R (R Z2563 u54 54) u58 58),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,Z804,Z1595,Z2647⟩,⟨⟨(R u71 Z321 71),Z3944,(R u71 Z321 71),(R u71 Z321 71)⟩,Z997,(R Z1844 u44 44),(R u126 (R u121 Z2979 121) 126)⟩,⟨⟨Z487,Z4021,Z487,Z487⟩,(R u57 Z1248 57),Z2183,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R Z647 u69 69),Z4107,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1445 u124 124),Z2404,Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z853 65),Z1633,(R Z2722 u54 54)⟩,⟨⟨(R u71 Z365 71),Z3963,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1025,(R u37 Z1880 37),(R u121 Z3039 121)⟩,⟨⟨Z523,Z4041,Z523,Z523⟩,(R (R Z1310 u28 28) u58 58),Z2253,Z3327⟩,⟨⟨Z699,Z4132,Z699,Z699⟩,Z1501,Z2439,Z3610⟩⟩,⟨⟨⟨Z163,Z3900,Z163,Z163⟩,(R (R Z913 u86 86) u114 114),(R u37 (R u1 Z1672 1) 37),(R u120 (R u118 Z2897 118) 120)⟩,⟨⟨Z436,Z3982,Z436,Z436⟩,(R u7 Z1146 7),(R u120 Z2054 120),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z573,Z4064,Z573,Z573⟩,Z1339,(R u37 Z2294 37),Z3385⟩,⟨(R u71 Z742 71),(R u126 Z1539 126),Z2487,Z3658⟩⟩,⟨⟨⟨Z261,Z3922,Z261,Z261⟩,Z950,(R (R Z1759 u102 102) u114 114),(R u121 Z2931 121)⟩,⟨⟨Z467,(R Z4001 u86 86),Z467,Z467⟩,Z1193,(R u121 Z2106 121),Z3236⟩,⟨⟨Z597,Z4085,Z597,Z597⟩,Z1390,Z2342,Z3452⟩,⟨Z777,Z1571,Z2594,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,Z808,Z1603,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z330 71),Z3948,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1002,Z1851,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z491,Z4025,Z491,Z491⟩,(R u121 Z1265 121),(R Z2195 u44 44),(R u120 Z3299 120)⟩,⟨⟨Z661,Z4114,Z661,Z661⟩,Z1469,Z2411,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z871,Z1638,(R Z2831 u56 56)⟩,⟨⟨(R u71 Z369 71),Z3967,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1060,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u60 Z3057 60)⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,(R (R Z1314 u28 28) u58 58),Z2260,Z3335⟩,⟨⟨Z704,Z4139,Z704,Z704⟩,Z1506,(R Z2458 u44 44),Z3616⟩⟩,⟨⟨⟨Z180,Z3904,Z180,Z180⟩,Z919,(R u101 (R u65 Z1698 65) 101),(R u120 Z2903 120)⟩,⟨⟨Z444,Z3986,Z444,Z444⟩,(R u71 Z1163 71),(R Z2059 u102 102),(R u126 (R u118 Z3193 118) 126)⟩,⟨⟨Z579,Z4068,Z579,Z579⟩,(R Z1363 u28 28),(R u101 Z2310 101),Z3403⟩,⟨(R u71 Z749 71),Z1553,(R u57 Z2497 57),Z3666⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3926,(R Z270 u5 5),(R Z270 u5 5)⟩,Z961,Z1773,(R u121 Z2935 121)⟩,⟨⟨Z473,(R Z4006 u86 86),Z473,Z473⟩,Z1213,(R (R Z2138 u44 44) u58 58),Z3255⟩,⟨⟨Z605,Z4089,Z605,Z605⟩,Z1421,(R u126 Z2358 126),Z3477⟩,⟨Z790,Z1581,Z2615,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,Z1586,Z2639⟩,⟨⟨(R u7 Z311 7),Z3937,(R u7 Z311 7),(R u7 Z311 7)⟩,Z973,Z1817,(R u121 Z2940 121)⟩,⟨⟨Z480,(R (R Z4011 u86 86) u114 114),Z480,Z480⟩,(R u120 Z1227 120),Z2164,Z3261⟩,⟨⟨Z628,Z4094,Z628,Z628⟩,Z1428,(R u126 Z2367 126),Z3509⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,Z833,Z1615,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z335 7),Z3953,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1011,Z1865,(R u57 Z3012 57)⟩,⟨⟨Z497,Z4033,Z497,Z497⟩,(R u121 Z1276 121),Z2218,(R u120 Z3310 120)⟩,⟨⟨Z681,Z4119,Z681,Z681⟩,Z1494,Z2420,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z882,Z1653,(R Z2858 u117 117)⟩,⟨⟨(R u1 Z398 1),Z3972,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1100 u54 54),(R u37 (R u7 Z1974 7) 37),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u188 188)⟩,⟨⟨Z543,Z4054,Z543,Z543⟩,Z1326,(R Z2273 u124 124),Z3352⟩,⟨⟨(R u7 Z723 7),(R Z4147 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1517,Z2474,Z3633⟩⟩,⟨⟨⟨Z185,Z3910,Z185,Z185⟩,Z935,Z1726,(R u57 Z2922 57)⟩,⟨⟨Z454,Z3991,Z454,Z454⟩,(R u71 Z1172 71),(R u57 Z2076 57),(R u126 Z3207 126)⟩,⟨⟨Z587,(R Z4073 u114 114),Z587,Z587⟩,Z1373,(R u101 Z2320 101),Z3432⟩,⟨Z765,Z1558,Z2544,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,Z801,Z1591,Z2644⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3941 u86 86),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z992 u28 28),(R Z1839 u44 44),(R u121 Z2944 121)⟩,⟨⟨Z484,Z4018,Z484,Z484⟩,(R u57 Z1239 57),Z2168,(R u60 Z3270 60)⟩,⟨⟨Z641,Z4104,Z641,Z641⟩,Z1437,(R Z2377 u102 102),Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z847 65),(R Z1629 u28 28),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z361 71),Z3960,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1020,Z1870,(R u121 Z3036 121)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,Z1282,Z2222,Z3321⟩,⟨⟨Z691,Z4123,Z691,Z691⟩,Z1498,Z2432,Z3591⟩⟩,⟨⟨⟨Z158,Z3897,Z158,Z158⟩,Z904,Z1657,(R u120 (R u118 Z2889 118) 120)⟩,⟨⟨(R u65 Z421 65),Z3979,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1141 7),(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4058,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1336,(R u37 Z2278 37),Z3375⟩,⟨⟨(R u71 Z736 71),(R Z4157 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u126 Z1533 126),Z2484,Z3652⟩⟩,⟨⟨⟨Z190,Z3919,Z190,Z190⟩,Z945,Z1732,(R u57 Z2928 57)⟩,⟨⟨Z459,Z3998,Z459,Z459⟩,Z1182,(R u121 Z2096 121),Z3233⟩,⟨⟨Z594,Z4080,Z594,Z594⟩,Z1386,Z2330,Z3439⟩,⟨Z774,Z1566,(R Z2565 u58 58),Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z805,Z1597,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z322 71),Z3945,(R u71 Z322 71),(R u71 Z322 71)⟩,Z999,Z1845,(R u121 Z2982 121)⟩,⟨⟨Z488,Z4022,Z488,Z488⟩,(R u57 Z1250 57),(R Z2191 u44 44),(R u126 Z3293 126)⟩,⟨⟨(R Z649 u69 69),(R Z4108 u114 114),(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1446 u124 124),Z2406,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z856 65),Z1634,Z2806⟩,⟨⟨(R u71 Z366 71),Z3964,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1028,(R u37 (R Z1888 u5 5) 37),(R u121 Z3040 121)⟩,⟨⟨Z525,Z4042,Z525,Z525⟩,(R (R Z1311 u28 28) u58 58),Z2254,Z3328⟩,⟨⟨Z701,Z4133,Z701,Z701⟩,Z1502,Z2445,Z3613⟩⟩,⟨⟨⟨Z164,(R Z3901 u86 86),Z164,Z164⟩,(R (R Z915 u86 86) u114 114),(R u37 (R u1 Z1677 1) 37),(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨Z440,Z3983,Z440,Z440⟩,(R u7 Z1148 7),Z2055,(R u121 Z3143 121)⟩,⟨⟨Z576,Z4065,Z576,Z576⟩,Z1340,Z2299,Z3386⟩,⟨(R u71 Z745 71),(R u126 Z1542 126),Z2488,Z3661⟩⟩,⟨⟨⟨Z264,Z3923,Z264,Z264⟩,Z952,(R (R Z1761 u102 102) u114 114),(R u121 Z2932 121)⟩,⟨⟨Z469,(R Z4002 u86 86),Z469,Z469⟩,Z1194,(R u121 Z2109 121),Z3237⟩,⟨⟨Z598,Z4086,Z598,Z598⟩,Z1391,Z2347,Z3456⟩,⟨Z785,Z1578,Z2595,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,Z810,Z1604,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z331 71),Z3949,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1005,Z1853,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z492,Z4026,Z492,Z492⟩,(R u121 Z1268 121),Z2197,Z3300⟩,⟨⟨Z670,Z4115,Z670,Z670⟩,Z1470,Z2412,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z873,Z1642,(R u120 Z2837 120)⟩,⟨⟨(R u71 Z370 71),Z3968,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),(R u37 Z1910 37),(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u188 188)⟩,⟨⟨Z535,Z4049,Z535,Z535⟩,Z1315,Z2262,Z3337⟩,⟨⟨(R u7 Z713 7),Z4140,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1508,(R Z2460 u44 44),Z3618⟩⟩,⟨⟨⟨Z181,Z3906,Z181,Z181⟩,Z922,(R u101 (R u65 Z1703 65) 101),(R u120 Z2910 120)⟩,⟨⟨Z447,Z3987,Z447,Z447⟩,(R u71 Z1165 71),Z2064,(R u126 (R u118 Z3199 118) 126)⟩,⟨⟨Z581,Z4069,Z581,Z581⟩,(R Z1364 u28 28),(R u101 Z2311 101),Z3408⟩,⟨(R u71 Z751 71),Z1554,(R u57 Z2503 57),Z3670⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R Z3927 u114 114),(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z964,Z1788,(R u121 Z2936 121)⟩,⟨⟨Z476,(R Z4007 u86 86),Z476,Z476⟩,(R u120 Z1215 120),(R (R Z2140 u44 44) u58 58),Z3257⟩,⟨⟨Z609,Z4090,Z609,Z609⟩,Z1422,Z2359,Z3485⟩,⟨Z791,Z1582,Z2618,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2192060 ok2192060)
