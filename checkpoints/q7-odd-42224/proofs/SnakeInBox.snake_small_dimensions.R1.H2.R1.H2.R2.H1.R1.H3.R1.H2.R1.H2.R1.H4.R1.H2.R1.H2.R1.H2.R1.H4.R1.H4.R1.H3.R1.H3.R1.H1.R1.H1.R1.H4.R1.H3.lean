import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2292555 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1409091) (lf 155653) (lf 155653)) (lf 1044931881915957412) (lf 132505178579089) (lf 70926889492541)) (node (node (lf 1302663) (lf 16107724912) (lf 1302663) (lf 1302663)) (lf 3959873587) (lf 122060556427418) (lf 3244303)) (node (lf 119307280507017) (lf 69823350956063) (lf 13134568226422340206628) (lf 3408225)) (node (lf 106113677910173) (lf 127008023060679) (lf 69826572574767) (lf 1106020))) (node (node (node (lf 10000343173) (lf 109963377180726) (lf 10000343173) (lf 10000343173)) (lf 95119232770189) (lf 12544200348022960848916) (lf 140203773386943)) (node (node (lf 14027071633) (lf 14362001487) (lf 14027071633) (lf 14027071633)) (lf 93696104730988573316399126) (lf 121510666272924) (lf 3195179)) (node (lf 120407194837147) (lf 105015911309471) (lf 130857387475110) (lf 3309935)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 62129722695761) (lf 10201194520))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 122060220711062) (lf 70927023611969)) (node (node (lf 10268876947) (lf 16107044948) (lf 10268876947) (lf 10268876947)) (lf 1531963) (lf 140202699612319) (lf 3162439)) (node (lf 85837127663781805736230924) (lf 96718788228421268288176160) (lf 57731139051561) (lf 3416479)) (node (lf 11342749829) (lf 1925339) (lf 9445818463007429755056) (lf 13087506460))) (node (node (node (lf 1207006482650996740) (lf 126456722931776) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 106114751783085) (lf 5973385241) (lf 141304291786944)) (node (node (lf 118209782161559) (lf 1015908) (lf 118209782161559) (lf 118209782161559)) (lf 1423172670715281436) (lf 123710025179345) (lf 3260753)) (node (lf 10805829787) (lf 1614019) (lf 16040943787) (lf 11275395112)) (node (lf 127005875364007) (lf 15906480269) (lf 8523800679) (lf 11274838056)))) (node (node (node (node (lf 1335429) (lf 1695916) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 132506252353681) (lf 14020088513050138345532)) (node (node (lf 927837191354318982) (lf 13422420040) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 68725718605853) (lf 3277079)) (node (lf 720660063086346376) (lf 69823216672815) (lf 57731273482311) (lf 3375461)) (node (lf 123708011454623) (lf 1646665) (lf 140203907735787) (lf 1106044))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 97318390243469) (lf 103367511432038939215151126) (lf 1153061708313116862)) (node (node (lf 1812127763) (lf 1695844) (lf 1812127763) (lf 1812127763)) (lf 12752183446) (lf 69825498701911) (lf 3359031)) (node (lf 102815008776339) (lf 140200551833775) (lf 57731273498697) (lf 3482023)) (node (lf 11476967587) (lf 647245) (lf 132507192107241) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 131953878499386) (lf 92918464454789) (lf 92918464454789)) (lf 12819226795) (lf 5973401685) (lf 70926889525345)) (node (node (lf 10268876933) (lf 14362116182) (lf 10268876933) (lf 10268876933)) (lf 94905178124558541550600218) (lf 9371950412022486253726) (lf 3342663)) (node (lf 121506572181645) (lf 141300197744817) (lf 132506789404873) (lf 3539325)) (node (lf 56628540137507) (lf 7315529805) (lf 974899) (lf 10469670940))) (node (node (node (lf 112711552868493) (lf 13423370312) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607919) (lf 5973286937) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 139653412798566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107373) (lf 123709890896033) (lf 3473749)) (node (lf 10671579287) (lf 55530505183301) (lf 68727060930661) (lf 12483354682)) (node (lf 8486322024707295297670) (lf 909391) (lf 7986798647) (lf 13892911144)))) (node (node (node (node (lf 1335443) (lf 1409124) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 5704933395) (lf 115457138711704186634747998)) (node (node (lf 5436219409) (lf 123158724870216) (lf 5436219409) (lf 5436219409)) (lf 12617810068) (lf 68725718556749) (lf 3326235)) (node (lf 972865490711117960) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3506533)) (node (lf 106113677893777) (lf 99135754527527676485877828) (lf 140203773485287) (lf 92369177608216))) (node (node (node (lf 7231862348606289805445) (lf 131953610063926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6936768500368374268044) (lf 122610110881943) (lf 70927023841393)) (node (node (lf 84672462880915) (lf 1015887) (lf 84672462880915) (lf 84672462880915)) (lf 532535) (lf 69825364418591) (lf 3359035)) (node (lf 981886983952629915) (lf 9371810785588483047582) (lf 62129454243881) (lf 3424627)) (node (lf 55528088969251) (lf 1695949) (lf 132507192074417) (lf 10201563160))) (node (node (node (lf 110512261111941) (lf 13087801408) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 53332287348761) (lf 8657969217)) (node (node (lf 84022336846697872777953286) (lf 139652339056726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855787295844155546) (lf 106390194929471084095537184) (lf 3162443)) (node (lf 8117414155484147122316) (lf 1153027620231151792) (lf 131957033582792) (lf 3441023)) (node (lf 96218610196643) (lf 14832771277) (lf 811091) (lf 126454307012636))) (node (node (node (lf 918828892453707908) (lf 1597524) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 123709622395033) (lf 3326211)) (node (lf 2214797335) (lf 12953559197) (lf 9445746397715736690848) (lf 3408215)) (node (lf 14966841503) (lf 97926681079912863791333380) (lf 132507057873069) (lf 1105999)) (node (lf 3288670247) (lf 1958095) (lf 8523849851) (lf 11275108392)))) (node (node (node (node (lf 1089541) (lf 17047060606) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 51133264076869) (lf 115457138711701987074490430)) (node (node (lf 10805715081) (lf 13422788680) (lf 10805715081) (lf 10805715081)) (lf 3691405335) (lf 123709890977949) (lf 3277089)) (node (lf 50031738724379) (lf 140200686117047) (lf 130857454854342) (lf 3457383)) (node (lf 123705863905425) (lf 119310502125705) (lf 9372026984762365821102) (lf 105563317338136))) (node (node (node (lf 581639) (lf 13087752250) (lf 581639) (lf 581639)) (lf 8707709974640019669132) (lf 999917878962077846) (lf 8658083937)) (node (node (lf 46731190542357) (lf 14362001492) (lf 46731190542357) (lf 46731190542357)) (lf 4362412057) (lf 140202833862871) (lf 3522881)) (node (lf 51131384602653) (lf 4362592305) (lf 62129454227529) (lf 3187075)) (node (lf 11342749859) (lf 1794255) (lf 9445818464107210014896) (lf 100066027552796))) (node (node (node (lf 110512261243017) (lf 12885590080) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 6510288981) (lf 141304358904001)) (node (node (lf 100615582834835) (lf 15033401440) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026781) (lf 123710025212121) (lf 3342667)) (node (lf 2080595991) (lf 565315) (lf 7449976939) (lf 10201653272)) (node (lf 127005338443943) (lf 15906480325) (lf 1040503) (lf 11544100904))) (node (node (node (lf 9961593105864873607174) (lf 819267) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 1794139) (lf 3178761)) (node (lf 84122774184073) (lf 1564735) (lf 6778806307) (lf 3211615)) (node (lf 53330676293661) (lf 1630279) (lf 1957999) (lf 14362001415)) (node (lf 97318121824393) (lf 101553901283135817486237712) (lf 8523833451) (lf 139649252048936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597612) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 132506252353737) (lf 14020102025499227553884)) (node (node (lf 1433759) (lf 1597564) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 1810525) (lf 3260687)) (node (lf 88520954912905) (lf 69823216705591) (lf 13134550210374361710628) (lf 3440993)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 69826438291503) (lf 15436144742))) (node (node (node (lf 11074084997) (lf 12214460470) (lf 11074084997) (lf 11074084997)) (lf 130303739125925) (lf 12544200349672429617172) (lf 140754603065566)) (node (node (lf 14027202705) (lf 14362992726) (lf 14027202705) (lf 14027202705)) (lf 105015642742935) (lf 123160135041180) (lf 3309867)) (node (lf 102814874558611) (lf 140200551866551) (lf 1908841) (lf 3375473)) (node (lf 2886000675) (lf 8560262138234951729288) (lf 111225898279995991999184976) (lf 13892780056))) (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1777753) (lf 8658067569)) (node (node (lf 10537312403) (lf 1015892) (lf 10537312403) (lf 10537312403)) (lf 94902964506261946789871642) (lf 140202699579551) (lf 3211591)) (node (lf 86322065875085) (lf 106115691421873) (lf 7584161865) (lf 3441021)) (node (lf 11611185285) (lf 1053962173398220994) (lf 1007735) (lf 109961632350236))) (node (node (node (lf 86321394720901) (lf 131954281152576) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849709) (lf 6510288969) (lf 141304291655872)) (node (node (lf 100615985488019) (lf 17046683748) (lf 100615985488019) (lf 100615985488019)) (lf 12953559227) (lf 123710025113761) (lf 3375445)) (node (lf 10805829783) (lf 1630403) (lf 130857723322538) (lf 1409159)) (node (lf 6715398561535624495238) (lf 663631) (lf 8523800663) (lf 13087604776)))) (node (node (node (node (lf 1597573) (lf 1409108) (lf 1597573) (lf 1597573)) (lf 1342130966160039970) (lf 8265082710607389065360) (lf 14020102025498287898684)) (node (node (lf 1187857) (lf 13893173320) (lf 1187857) (lf 1187857)) (lf 12684927125) (lf 68725987057749) (lf 3408153)) (node (lf 972865490711134356) (lf 69823216672799) (lf 61029942616135) (lf 3391845)) (node (lf 88521223381137) (lf 44535120453701) (lf 140203907735783) (lf 17046683655))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 130304007577765) (lf 103367511405016791359471638) (lf 140203706269886)) (node (node (lf 10134659219) (lf 15436734566) (lf 10134659219) (lf 10134659219)) (lf 12282282134) (lf 53332690001951) (lf 3424567)) (node (lf 120409073901723) (lf 140200551833759) (lf 57731273498665) (lf 3506545)) (node (lf 11476983971) (lf 745551) (lf 141303419363565) (lf 10201366552))) (node (node (node (lf 110510650499205) (lf 12483264570) (lf 110510650499205) (lf 110510650499205)) (lf 16040452267) (lf 48934106603545) (lf 70926889525313)) (node (node (lf 10537312389) (lf 126458199326806) (lf 10537312389) (lf 10537312389)) (lf 105015911211163) (lf 1843297) (lf 3375433)) (node (lf 6936696433977169445004) (lf 141300197744801) (lf 132506789404841) (lf 3359103)) (node (lf 56628540203047) (lf 5436448781) (lf 1007715) (lf 117658213859356))) (node (node (node (lf 95118293049477) (lf 1597519) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766697) (lf 123709622509769) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 16107143280) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685107357) (lf 9445746397716005191888) (lf 3490133)) (node (lf 12819095707) (lf 55531042054213) (lf 62129722662989) (lf 12885426183)) (node (lf 1384489) (lf 1712335) (lf 974937) (lf 11274977320)))) (node (node (node (node (lf 1597587) (lf 15436447846) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 5839151123) (lf 115457138711704186634747966)) (node (node (lf 9731940489) (lf 13422592072) (lf 9731940489) (lf 9731940489)) (lf 1499191) (lf 51132995575837) (lf 3522845)) (node (lf 1269787) (lf 140200686117051) (lf 131407277777063) (lf 3359079)) (node (lf 123705863938193) (lf 99135754527523827993837576) (lf 140203773452463) (lf 11543969816))) (node (node (node (lf 73735) (lf 12214829110) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 119311441649815) (lf 70927023841377)) (node (node (lf 1220629) (lf 1695868) (lf 1220629) (lf 1220629)) (lf 3691323417) (lf 105784551419033653416149022) (lf 3326269)) (node (lf 981886983952621714) (lf 9371806279240076607646) (lf 7047274569) (lf 3506547)) (node (lf 55528088969221) (lf 1679555) (lf 141303419347177) (lf 139648178307096))) (node (node (node (lf 92919001391241) (lf 109964048269376) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715651750) (lf 5973401673) (lf 8657838145)) (node (node (lf 84023517438318590189256710) (lf 15033204832) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366643761306) (lf 106390194929471084095471648) (lf 3195211)) (node (lf 8117414157133615890572) (lf 1153027620231151776) (lf 131957033582760) (lf 3473791)) (node (lf 100616656707747) (lf 15906513101) (lf 811059) (lf 131951865233436))) (node (node (node (lf 647185) (lf 14362001475) (lf 647185) (lf 647185)) (lf 132504104607917) (lf 123159866687688) (lf 3514795)) (node (lf 2214797333) (lf 106115557073053) (lf 9445746396616225063072) (lf 3424599)) (node (lf 1318945) (lf 112163609419970) (lf 132507057627309) (lf 1695879)) (node (lf 3288670245) (lf 1712209) (lf 8389615723) (lf 126455112319016)))) (node (node (node (node (lf 4630618117) (lf 102266795671606) (lf 4630618117) (lf 4630618117)) (lf 1053944579064430763) (lf 12544200349672429731908) (lf 141304358887647)) (node (node (lf 11879456905) (lf 139651399532616) (lf 11879456905) (lf 11879456905)) (lf 4228309031) (lf 123709890863261) (lf 3359011)) (node (lf 10404368998033204142098) (lf 140200686117039) (lf 130857454854310) (lf 3506535)) (node (lf 123708011454617) (lf 128106595147913) (lf 9372022478413690945710) (lf 10201096216))) (node (node (node (lf 1122439) (lf 109963645616186) (lf 1122439) (lf 1122439)) (lf 8707709976289488437388) (lf 122060287959190) (lf 8658083905)) (node (node (lf 46731190509573) (lf 15033172052) (lf 46731190509573) (lf 46731190509573)) (lf 532521) (lf 123710025162911) (lf 3178821)) (node (lf 51131384569877) (lf 4362592289) (lf 62129454227497) (lf 3219847)) (node (lf 11611185315) (lf 1925327) (lf 8892402629997261095088) (lf 102265050841116))) (node (node (node (lf 6198790635083801870468) (lf 117660629778496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62126769446929) (lf 53332287332377) (lf 141304358772929)) (node (node (lf 118207768879251) (lf 139653010145376) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311931) (lf 123710025212113) (lf 3178833)) (node (lf 6375596059) (lf 581699) (lf 7449960491) (lf 10469212167)) (node (lf 127005875314855) (lf 13758931085) (lf 974951) (lf 100066832859176))) (node (node (node (lf 1302673) (lf 1597540) (lf 1302673) (lf 1302673)) (lf 132503030800529) (lf 14967087323) (lf 3326221)) (node (lf 119307280507029) (lf 69823350956091) (lf 57731139264581) (lf 3244383)) (node (lf 87045020344130017658339344) (lf 56630687899719) (lf 69826572574827) (lf 14362402902)) (node (lf 97318121808009) (lf 101553901350691461298487312) (lf 8523833435) (lf 12215222326))))) (node (node (node (node (node (lf 1106053) (lf 13423181896) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 123709085524113) (lf 14020102025499227553852)) (node (node (lf 1695903) (lf 17046683715) (lf 1695903) (lf 1695903)) (lf 3691405331) (lf 68725718605909) (lf 3277077)) (node (lf 119307280490633) (lf 69823216705583) (lf 13134568226422339960868) (lf 3490145)) (node (lf 106113677910169) (lf 8486430125394151096454) (lf 110620845065368920025317422) (lf 16107044871))) (node (node (node (lf 13221568645) (lf 13893025846) (lf 13221568645) (lf 13221568645)) (lf 130304812884139) (lf 1761367) (lf 140754603065534)) (node (node (lf 7674638256168252833928) (lf 15034081376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465886920854) (lf 1826911) (lf 3326251)) (node (lf 120407060603027) (lf 140200551866543) (lf 62129454243941) (lf 3408241)) (node (lf 87650737709102135901454371) (lf 8560262142083443769480) (lf 111225898279995991999184944) (lf 10201235480))) (node (node (node (lf 79791760605864921497911300) (lf 12483067962) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 53332287348821) (lf 8658067553)) (node (node (lf 86321931657349) (lf 17046683732) (lf 86321931657349) (lf 86321931657349)) (lf 94905178124558541550665770) (lf 8265145767599913156766) (lf 3227975)) (node (lf 121506572230805) (lf 106115691421857) (lf 7584161833) (lf 3473789)) (node (lf 774711505958748292) (lf 5436448837) (lf 974947) (lf 10469629980))) (node (node (node (lf 95117487743109) (lf 12885917760) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 53332287234073) (lf 141303352131776)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 106115557187757) (lf 123709890961617) (lf 3391829)) (node (lf 12819112095) (lf 1613893) (lf 1941613) (lf 12214255623)) (node (lf 8486285992611741450374) (lf 647239) (lf 8523800631) (lf 109962437656616)))) (node (node (node (node (lf 1204359) (lf 14362706006) (lf 1204359) (lf 1204359)) (lf 96218878664867) (lf 5839167571) (lf 2089087)) (node (node (lf 5435957261) (lf 13422461000) (lf 5435957261) (lf 5435957261)) (lf 1548437) (lf 53332555767837) (lf 3490073)) (node (lf 972861642219094152) (lf 106115691405495) (lf 108203214782563847118798918) (lf 3424613)) (node (lf 106113677893785) (lf 57729796874311) (lf 132507192058031) (lf 17046757502))) (node (node (node (lf 13221666949) (lf 12214632502) (lf 13221666949) (lf 13221666949)) (lf 130304812884133) (lf 103367511432038939215052822) (lf 2105473)) (node (node (lf 10403094675) (lf 16107044943) (lf 10403094675) (lf 10403094675)) (lf 104465886920854) (lf 69825498701855) (lf 3473719)) (node (lf 120409073868947) (lf 7084410014100092207262) (lf 7584161895) (lf 3359091)) (node (lf 93469629776035) (lf 876623) (lf 132507192107217) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 139650460008506) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 53332287348809) (lf 70926889394241)) (node (node (lf 702645114753925252) (lf 131955757547606) (lf 702645114753925252) (lf 702645114753925252)) (lf 104466222637226) (lf 53332690018385) (lf 3408201)) (node (lf 8117414157133615939732) (lf 141300197728433) (lf 128108608430249) (lf 3383707)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 1007699) (lf 123155772080156))) (node (node (node (lf 112711552966797) (lf 1695939) (lf 112711552966797) (lf 112711552966797)) (lf 97318390276241) (lf 123709622509721) (lf 3260675)) (node (node (lf 1253401) (lf 139654083887216) (lf 1253401) (lf 1253401)) (lf 103916399599773) (lf 8302034753247350751392) (lf 3539285)) (node (lf 14966579355) (lf 55531042086981) (lf 68726792429645) (lf 12886007872)) (node (lf 2751782949) (lf 1695943) (lf 860249) (lf 117659019165736)))) (node (node (node (node (lf 1597603) (lf 16107536496) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 48933972369477) (lf 115457138711704186634616894)) (node (node (lf 10805715085) (lf 126457259802696) (lf 10805715085) (lf 10805715085)) (lf 4228309043) (lf 68725718556701) (lf 3178785)) (node (lf 32437673631771) (lf 106115691372719) (lf 128108608413863) (lf 3408231)) (node (lf 123708011454621) (lf 99135754527527676485861384) (lf 9372026984762366017742) (lf 100065759117336))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 8707655931444491223180) (lf 122609976533143) (lf 70927023841345)) (node (node (lf 46730922074131) (lf 17046683727) (lf 46730922074131) (lf 46730922074131)) (lf 450601) (lf 123710025195735) (lf 3350935)) (node (lf 1286173) (lf 1581121) (lf 7047274537) (lf 3252619)) (node (lf 1315073083908046852) (lf 1794253) (lf 141303419347121) (lf 92369446043676))) (node (node (node (lf 110511187435657) (lf 12885549120) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 5973401625) (lf 70926084087873)) (node (node (lf 84023517546408279781031942) (lf 126458870415456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 104466155389082) (lf 106390194929471083827036192) (lf 3244363)) (node (lf 4228128799) (lf 1153027620231053472) (lf 128108541313192) (lf 3506559)) (node (lf 127004935774371) (lf 14027432077) (lf 679987) (lf 10469998620))) (node (node (node (lf 647199) (lf 14362894422) (lf 647199) (lf 647199)) (lf 132503030833297) (lf 119311374549144) (lf 3547567)) (node (lf 84628054144109948558278664) (lf 12684992669) (lf 6913040483) (lf 3473751)) (node (lf 53330676293663) (lf 109964384813188) (lf 131957302051020) (lf 688135)) (node (lf 97318121824421) (lf 62127843418185) (lf 8389615707) (lf 131952670539816)))) (node (node (node (node (lf 2483200005) (lf 105565330604086) (lf 2483200005) (lf 2483200005)) (lf 1053944579064422562) (lf 12544200349672429731860) (lf 141304358887615)) (node (node (lf 14026940553) (lf 688207) (lf 14026940553) (lf 14026940553)) (lf 4228309015) (lf 123160135155916) (lf 3309861)) (node (lf 10404369013426501148690) (lf 140200686117023) (lf 1071984270166769830) (lf 3309933)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 1974385) (lf 13087473688))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 118761685827734) (lf 70927023743073)) (node (node (lf 10182728842672787832836) (lf 819284) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 532505) (lf 140202833862815) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 4362575921) (lf 7047258185) (lf 3375485)) (node (lf 11611218085) (lf 1794243) (lf 9445818464107209818288) (lf 105563585773596))) (node (node (node (lf 7379382255801213173892) (lf 123158187999296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11215908654132681310224) (lf 5973385289) (lf 141303419248833)) (node (node (lf 100615985504407) (lf 15435874404) (lf 100615985504407) (lf 100615985504407)) (lf 68723570860061) (lf 141302345490653) (lf 3211601)) (node (lf 4228112407) (lf 680003) (lf 16040960235) (lf 10470088732)) (node (lf 100617059360931) (lf 15906611405) (lf 974935) (lf 102265856147496))) (node (node (node (lf 1433745) (lf 15436636262) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 14832853147) (lf 3162383)) (node (lf 88520954929289) (lf 69823350956087) (lf 59930430971973) (lf 3318163)) (node (lf 87046201075363972919787536) (lf 98530627489893313900199942) (lf 69826572574823) (lf 15033491552)) (node (lf 128104447385737) (lf 132505178579145) (lf 8523833403) (lf 12483657786))))) (node (node (node (node (node (lf 1204357) (lf 1409103) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 132505178546321) (lf 14020102025499227422780)) (node (node (lf 1695919) (lf 17047249022) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 51133398294557) (lf 3227927)) (node (lf 119307817394313) (lf 69823216705567) (lf 1892455) (lf 3514795)) (node (lf 123705863954585) (lf 8486466157489704943750) (lf 132507192090855) (lf 16107233392))) (node (node (node (lf 10000375941) (lf 12214501430) (lf 10000375941) (lf 10000375941)) (lf 130303739125901) (lf 103367511432038939215151174) (lf 140754602934462)) (node (node (lf 1543675923) (lf 819279) (lf 1543675923) (lf 1543675923)) (lf 12752183462) (lf 69825498701915) (lf 3178801)) (node (lf 120409073885339) (lf 140200551866527) (lf 7047274597) (lf 3457393)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 111225898279994892218925104) (lf 117657945423896))) (node (node (node (lf 84122371432581) (lf 126456320278586) (lf 84122371432581) (lf 84122371432581)) (lf 11745452199) (lf 48934106603593) (lf 8658067521)) (node (node (lf 10537345173) (lf 123159664394326) (lf 10537345173) (lf 10537345173)) (lf 94905178124558541550665754) (lf 9371954918371161129118) (lf 3293511)) (node (lf 88521223348365) (lf 141300197744829) (lf 7047028777) (lf 3506557)) (node (lf 1368103) (lf 6241787981) (lf 974931) (lf 13892812828))) (node (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 6510288921) (lf 3187075)) (node (node (lf 118209782210711) (lf 15436054630) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187741) (lf 141302345474265) (lf 3424597)) (node (lf 14966595743) (lf 46734412161093) (lf 68726792478821) (lf 12214919222)) (node (lf 8486322024707362447494) (lf 778319) (lf 7986798679) (lf 11274936360)))) (node (node (node (node (lf 1335431) (lf 15033794656) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 6107603027) (lf 69827243663423)) (node (node (lf 5436088337) (lf 117661166649416) (lf 5436088337) (lf 5436088337)) (lf 1351829) (lf 68725987057693) (lf 3195163)) (node (lf 972865490711134344) (lf 106115691405487) (lf 108203214782563847118798886) (lf 3457381)) (node (lf 123705863938201) (lf 57729796874309) (lf 140203907735727) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 130303739076749) (lf 122610110881991) (lf 8658083965)) (node (node (lf 10403111059) (lf 16107823216) (lf 10403111059) (lf 10403111059)) (lf 104465886920854) (lf 69825364451359) (lf 3506487)) (node (lf 981871590655615122) (lf 9371810785588751483038) (lf 62129454243913) (lf 3391859)) (node (lf 1351717) (lf 12175328519692063703106) (lf 132507192107185) (lf 131951596797976))) (node (node (node (lf 110511187370117) (lf 12885450816) (lf 110511187370117) (lf 110511187370117)) (lf 16040452263) (lf 6510288983) (lf 8657969249)) (node (node (lf 1237015) (lf 14362312790) (lf 1237015) (lf 1237015)) (lf 104466222637210) (lf 106390194929471084095537232) (lf 3457353)) (node (lf 8117414157133615939724) (lf 869299194305052832) (lf 132506789159081) (lf 3408255)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 1007667) (lf 10469802012))) (node (node (node (lf 918820095555379332) (lf 688195) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030833321) (lf 119311441666201) (lf 3293443)) (node (node (lf 1677910037) (lf 17046683772) (lf 1677910037) (lf 1677910037)) (lf 12953559213) (lf 9445746397716005126304) (lf 3359063)) (node (lf 12819095703) (lf 55531042021381) (lf 13429734148749317144652) (lf 13422878792)) (node (lf 22542605918217) (lf 1827023) (lf 70376663875672) (lf 123156577386536)))) (node (node (node (node (lf 873787397950718084) (lf 1409148) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 46734814781461) (lf 115457138711704186097745982)) (node (node (lf 14026940557) (lf 131954818023496) (lf 14026940557) (lf 14026940557)) (lf 3691405351) (lf 68725718491165) (lf 3211553)) (node (lf 32437539397651) (lf 106115691372703) (lf 131407143297191) (lf 3424615)) (node (lf 106113677861009) (lf 128107668906183) (lf 8855513644349823500462) (lf 102264782405656))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 8707709976289488486540) (lf 122060287959238) (lf 8658083953)) (node (node (lf 46731190509587) (lf 17047347326) (lf 46731190509587) (lf 46731190509587)) (lf 450585) (lf 140202833862875) (lf 3408193)) (node (lf 33537319477269) (lf 4362592317) (lf 7584161893) (lf 3449251)) (node (lf 95119098552483) (lf 1925325) (lf 9445818464107210014928) (lf 11544002588))) (node (node (node (lf 110512261177481) (lf 13893107776) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446959) (lf 53332287332425) (lf 141304358904033)) (node (node (lf 87421443301523) (lf 131956428636256) (lf 87421443301523) (lf 87421443301523)) (lf 1548349) (lf 106390194929469984315408416) (lf 3293515)) (node (lf 6375612447) (lf 1153027620096835744) (lf 131957033337000) (lf 10200743943)) (node (lf 100617059377319) (lf 14832738501) (lf 13651140118577370775602) (lf 139648446742556))) (node (node (node (lf 647215) (lf 15033983072) (lf 647215) (lf 647215)) (lf 106114751733905) (lf 123159866572952) (lf 3383707)) (node (lf 88520954929301) (lf 864795044787617948) (lf 7181475939) (lf 3490135)) (node (lf 53328528777241) (lf 112163408068740) (lf 130307833036972) (lf 1106004)) (node (lf 128104447402149) (lf 62128917192777) (lf 8389615675) (lf 11275305000)))) (node (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (lf 130304007577771) (lf 12544182333624451366932) (lf 141304358756543)) (node (node (lf 11879587985) (lf 1695828) (lf 11879587985) (lf 11879587985)) (lf 3691307031) (lf 123160135155868) (lf 3227943)) (node (lf 102815008792731) (lf 105015911309487) (lf 127558852591782) (lf 3285391)) (node (lf 8265006124671624773776) (lf 7969930299079227113608) (lf 62129856946281) (lf 109961363914776))) (node (node (node (lf 1368199) (lf 12482936890) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 999917878962077846) (lf 70927023743041)) (node (node (lf 86321931657363) (lf 15435874388) (lf 86321931657363) (lf 86321931657363)) (lf 335897) (lf 140202699612375) (lf 3227973)) (node (lf 85837127663780156267462668) (lf 4362575905) (lf 7047258153) (lf 3391869)) (node (lf 95119098552453) (lf 1925315) (lf 9445818464106941382832) (lf 10469531676))) (node (node (node (lf 1155085) (lf 12885721152) (lf 1155085) (lf 1155085)) (lf 97318524526761) (lf 48933972287513) (lf 141304291786976)) (node (node (lf 118208171548823) (lf 16107044964) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311901) (lf 123710025212065) (lf 3244369)) (node (lf 6375858207) (lf 811075) (lf 15906726059) (lf 11274616839)) (node (lf 127005875298467) (lf 14832738445) (lf 974903) (lf 105564391079976))) (node (node (node (lf 1695889) (lf 16107044931) (lf 1695889) (lf 1695889)) (lf 8855234388183685070992) (lf 14967070875) (lf 3211535)) (node (lf 119307817394327) (lf 69823350956079) (lf 13134568226422340206660) (lf 3375457)) (node (lf 88521357631641) (lf 98531217785703672605851654) (lf 62129856897071) (lf 819207)) (node (lf 792726454291169416) (lf 132506252353741) (lf 70926889492573) (lf 12886310976))))))
set_option maxRecDepth 524288 in
private def p2292555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a6e06d843a9533038421d4a97881a107254ac5330bdd26b615482a701ba26b2549c0d902112a462df85c107ba15741e14a8f82de0222546c47b086d28362ec8a0c926715e4499496786a60d5c0b7896695170c5c18a80889513112446449239246151c29987f2950f0d841b1839c9247248c3f24a8584ee259a541c32906560222540c40509e129fe070810e94fb014c0524909876e242253dc3f107d616fa53cc53714ef140453ac5c50bdd29ce30385cd083529c61bc84a3881a10aa24fc4a3076a127a537c561043129b60db8211046129ae10881ac94d307642c6851a94cf09ec532c0570409298e2c585490a3529862f886330c29297e2ee8a5d8c8a17ba52dc0670316054a35fc7350d7d29660ed8a5780b20812528ca5110bd1af62a185ee8d2f05ec35e873b0d2d2956067842a94a701641d34a5190c62174324844f1329293e2c58518949b110c2f7405b81320084081805a94970264010810300b92926288890d0e79291e2fb8a45891e181a36cc6d9075d25ae15582a9049a25aa521c2ef10310e6621d83990881290651c89d70c0d28862b28a20947f0bc41484a3d8b9e174c304870f0a0128ee02c83a29473122c20e4a378b9a107251ac1c705551cb61b5872c946718244c8c9d70839169e302893f0b4d25160e989448d4f09c4130808884bb0974353807892df13fc387c9910e1d1a364b7868c946315a43024a2f88a617ba33fc67f00f128b627a850c945703840864a2985761fe2513c3fd0b8128960ed82a6944709341994a218476206250fc3f709ad28760de8818943703941554a198bbe20d2396c4f509fd1bae27a840d0bce107c37586e30e9a1cb250bc0e1087928561b585390a0927f605789fc9427140c2e8841e9423115c508495d86d62572508c36b0845283e0c68152941b176c4744a0b81c20aa2504c0fd03fd281e2a785c0932f176c2ef88e9106a03844cb4a0583a60a9a501c1c70a212806036823a93ff091c0d5821c93fb05a40994925830e24924fdc0e1055526d62fb8631060617944da86048ddf1d3437749f9861a0b3a4fbc0ad08fa04ba4fac19704ee0d524f9c16713e3027c04449ef81be10ea4f6c171011127ae06e8088925324a4358426784ce02224f4c58b03b6146a4f3c435073d09a613e826901111b4604f82450111199e33386d1075d27962be84a90c2d278e27a850093c30e1c2a6838293bf17c43024619881a10a230bc6190b86185a4eec5fd058917262e485cf0c29276e2c782670b7d27660c6818f10b9275e3a186e78e6e1b9a4eac9c70112274e08f8321059d271e10789c693a309941a7824d0409273e2be85a2939b0e0422046d38da60eba4e5c1bd0f25272617482ce938f0c7c16649c58a4617ba4e1c64f0bdd27061928327011119de33b86b1058d26fe10882d286230c3c18849bd895218524ddc161134b0b3c1698165134926e612f8088936f0c8c15449b58c2a1d2c39e49b386360c7404449b1840a069c103494b8c92122c26b471392961c4a4d7c30d055126b60eb80889357084411949a984ce08124d3c471031e043a4d2c2490111268e3c989a1837a09bc103499f86560aa24cec1db0405266e22485ee933314dc2f74997870210f24cac5370bba17ba4c9c5f70c0d26463948744931f09ac4c6c1bd040d262e4c2885e9313074c155498783a207fa4c2c4f50a4e140a4c1c3190c49260631685ee92ff005c4bec36106c60e8a4bdc357069e0c6432f4979846208cc1f0806e92ef176c2f74311862202224bac70f0e521ba24b9c1d712d125c60e982a492df1c1c3a3496d848625ae0b2808892d30c54152469387d60fb41d246758cea1a4a4b3c26501112596392870b8e821c2a4b1c313059d25861d283a3079e0dda4afc44912bb103420f49418702147a347c73b0d1d1b964a086e492b709ac0de81fe92b32564135826f10c525663ff82791029255e246845908451a8639d86a092ab06f4408487190e2005a47fc403074920e6434876f11fd1c3639b870c8ed320e43b4801692a7217c0cd88d292a309e42df494f8e961bfa4a6c16d025d252e3a6872292930c0c30a494780f20ebc33f873b0da5251615382ab02de03aa382c7070e09250e268873f8e7e25063a08700927f243c392493d8e961c8a38bc7370e2d24ee06c82a892731f0c49bc48d02f213423a5c74d0e9524d625484d09267129430846ab8e6e1aaa498c1db0a3d24be214892d8ea21bce39b86f29257175c303872d12531d3439e4927892a181a492c1990111248e29a8894920f0c6448349218e5a175a33cc279030a0d52022c079008a19f439c8678923f019c11d491d891e134248dc067014924660d581e8922f06240ce8088920f0c7413c808900a6241a48ac365083d244e13d805304091bae20685d68ce719cc3754911847608dc0d4821c8d6f1adc487c7410e7d24363a687128d531d34354490b8e521c3a35cc6750d711b563a086e48cd7000c1d7866b0e6a1b52484c3c10941241e1028207034e07a2482c5f70c091a9e33e87390d4d240e0de855485970bb416582369203149c29f889503b61f9247fc1b90382005a47ec54b03b608122bfc83b108a20fc1b5841a877f0efc00b41cb839615fc28748fb9172113c45d48f991ee237429688de91ef14dc29388e491eb20b429b883091e71d9c478c2b10ed9) (q (ReplayFast.packedGroup 6 0x2b4c3534b3d86320aa259dc2f105de1eda59cc7cd0186032c3a04b37947e08a41a74b3587c60f9c26741b189f206c248ac0b3122921e645388790efe251a599cb2f0fed2cc62ec85ee965f0afc3d8491f923e2a2a589c35716260d4a1bec37d0a212cb618c82a6965722cc00a800b00261cea594c2bf0f491dc644f8770964f177430c4b25857e1e5a0d8c1b10a012c8e2a285ee96430aec3cc4b1f8186032c39c43c7878e0f1421143cd879a108a09cc1390839055e17c89e082ab05540ab8614963b0fa41f38610963706c427c841712412c662fe83050b02184a58bc1c305212c5617d8af696270c5c1344b118dfe1342587c57d0bc21842586c06912212c2e49e85a48ee3002c3b8496186ae0d4c18b86a6920f215c4b043018016241a17fc2ff060219ba333c3f90cce1b6a584c70b0d992c1e374890b0a0527f64fe814e960b17f417d89bc96070a9c155816f015603aa580c825002a002c009873695ff116c05c848d08392bf612681e495f717f44de4af9802200240664af78bfa2782555c5190a3e093c2cc4a878c2224b421349e786d6140a4dec5e3137927862f0857d0c25275633786c506b526ee27a8510932f104420e4961802a004c005873492331d2c3094907802a004c3974887894a10ea3b8c0150ee1220e3a585fd0c2615e429048818dfe1294268487d8846135c1b283f3074d21ee03d827e90ef234c29f87ee90eb0c34172834f0d4e0374154487184d60d3a434c869114921b64458463114921ae41584670f2921a622788a285ab0c8c16a485193ce13b240fc055080e0292113c227044600c2401c5d9141a077c39347778eee0b3a168c11f06420b423f1c32305991e76172826104e21e723e0c7f10ad21fd23cec3110112047c168477b88fa0b4a3bbc12d07791dce44f8211042a002c3b8c0130e991dbe18d89068ec7190c4cc475d85da2752042c46f12c102060408084802f1e1c00b47418efa1d0239dc7890e751ce63ac87388e6f1d9c39b47358eda1cd23a6c77710e11cce3bd87328e631e0c398472f8eba1cba394c7810e511c9e3c687268e3f1d8438f47198ec61c62383c76f0e0d1bf61f689e08d6b1dc435a436380820d8a1e1c03f12310e1e1f6838687070fb41c1438587da0e121bfc7730df90d6e1f2835a86fb0f941be435b86b60dfa1bec35b06f9005600a83c28017002c1e1401380260f0a00bc881002d1d0643b80168e77220c00b47398f3a005a39bc81f002d1cd642880168e6721d400b473190fa005a397c7c1002d1ca643d80168e4f221c00b471f8fc6005a38cc803002d1c1e43480168dfb21b400b46b590d6005a1dec3bd002d0d8e1b1801687670ecc00b436186c2005a338c6b50ce11ace35a86b28d4b1ad435246918d6a1a4233dc6b50cf50ebe37e83ae80071bf400146c78dfa1b1a336c71f0cd91b8638f86e08d3f1cd434f46878e6a1a1a362c7350d891b4e39d86d28cd31cec33440798e7201e2360c7390d811a0639b86808cfb1d0433e46f78e0e1bda36bc7290e4d1b3e39487188d371ca436741a58e9a06922ebc7330bad1a0639885d68cfb1cbc2eb43af8dae0eba0d2c69b034901e633e80788cdf1a0403c40038cde000a336c66d000519c63388002871711341c54967807a259a4beca7b150d25862ec8996810b02144dd404592fa2582019c0330089297e2278a5e93cb18f44f241cb8bd2072a533c54f14cd278e29389e293c30d8c4f049018a7a24020e6c0370399034601a80d0839f00dc0e743f987c60fe21b8c35906e116161f4858489670f9c259437f80720dfa1bec03906f90fee1f183fa81ab00d406a40d3806a034a534c54b14d129be191862a8da30fc436849f387de27ca02ec03b00b9102e1f5840a81d700f407540e9807a03a248cc2471231079e01f81e683cb00fc0f2459787e2165a0f1c03f03c507a601f81e891f72aac47d44c787de131a1b9c36106e50dd61b083748b2b0fc42ca459987e21662264c3ef099113161f784c4870f0d8c1c3438386c60e0a2cdc3f10b350e161b183849497092c53749f78076292a02dc03b00b505160a289f695cb0fbc1f58ae495eb0c6432c835495e715f4578c4f50a1d2bbe51b860695db014c5654aeb8632196c1aa4ae98702146251dc38114751a0e34180788cd319a40014ae7809207fa572c4ed11492b8e29f854511bd2b8610982328d631d34358496d813e25b22e9c5d30a012b7e07282a892431d34490426384ea098c0444add8ac2087256dc2110599246e02a891a95b3084c0d64ad7880a13b2038c05314fa04441ef802700e12b5622484610f4d2b4e07382a895a3117435e4acf8c8618bc4764acd9322181a565c9c5040d2b260708438958f00f401f82a4958b27f40854ac380b20442560c2ed042a0b3255fc65f06a52af62ed852d0bdd2aee04d803095730e044304ab7825e0b3a1c5c4cf0716109a34ac45d08b222420bdc07902f619f439c8694956b01f403d83328b2316443124ab387de0fac2784ab18be2181a21fc381087d2abe1d883b909411a0e38f86829433176450c4aad88b211843d44aab88b211244634aa98bba177c4144aa79086213425488409237101c48d4aa58ae616f2548c5f10c292a1e5438a90954706fc103437786c20dda550c5490b1616fa54fc13509412a762c485710b79105e2e884170a05) (ReplayFast.packedGroup 6 0x27e2605c5e10afa15a42928b9b0b4a0be439182a7121a071c5f5493387022ba4499843698130f642e0471382f212343894b9b8be215a45cd40ef8bc603ba603c1b903821c9a077c4a901dd24fe2b4893e980b02e44bac495159903c639480c30f9d03be20680ef01e603c44ba8a3886770cec4a140ef88a2122c26886ff0e021bbc36a861901de112a601c3d906ed1c6e20685e709521c6c2be81c7125d2e662b48b9917f927961738ba9069d1c6e2be85e317d61c6c38b80cf0ea20aa417c89e492eb25d430c4253869e094c5d44c01849208625ffc30d06a12ff62b484f50a4a140214dc29b13c11c4e38984d097f708144d881e897f3178c25486ef0e96186414e89bc97eb15a42f88bf497ef178457940e381c61ce25fac60316d717845b54be795162f9a5f9c2f505212f9e5f3808897e30fc41f786228d1b1a3407a4bef8aba166a5b5c57d0e7a24345f5471b895215f45f5871b0e2e1bdc3a88b6b08512fb6140830305412fae27a85250a1d2fa61d883eb07da2f641ce4be781c60aa25f2c059040d2f8e02b820697c319044de4bdf82d203aa4e7c5870a4113363a286d70e7a1d2c292857d139e13343084bdd83be0aaa5edc10b0042043a28ac515070924662f885e10afa277c49f873d067224625ecc02506ed2f5e3f587ef088a1fb25eac4950895294642d8a5110c92f4e100809b04052f462f88bcf891e250a3e3c5f114890c063e383008dcb1b942674b6d86f6178c22684a916da172c2e88a86979b193c31b88da93e305844f84bcb909a0b743eb4bc9849209340d64ae18ae22b825e3ca370c052f1632c831906a12f0e20f8bc18ba213fa5dfc1c703fd2ef613b826515160224156c0dd05592eee23185ee977311742f74bb78a7a17ba5dac0dd021d2ece08881630219257e1b5895e976308ec118857104392ea60c88ba8975f161c5744bad84f208025d5c26f14012ea60c08088974f06341ab4ba586320d4c1a88b830da1048609084809747075c1534ba187e616fa5cfc90f0daa106c2e68608973b09bc2dc4b9b8a4a2e425ccc70f13bd1ab63568510972f12e421b4b9588b6122c268494f8c2a253c2684b0b9616184a5c9c74f0e1613fa5c8c9e10afa2c2a584c4ff16120e425c7c1c7035e08025c6c71517171b5420d4b8985f205cc1a74b87921e1bc25c2c6cf0dd12e0e0b182a896df06440c08a8b16dd2e0627f85818b96180a2bdc5810af6251a520c40d091629024a1c9430c0d2dfe012802f04052df62af821c8e271c4c38040d1921e277a053c0a701a12dee382838b08352de6301873f099d2bce2928af296df1a9c1a846af87ae0dda355c6af0d561bdc3a88b6e925f0a9c15582f9019e24bc30b46e58dca106a5b9c5f916e52dde206842696eb0e44286890d0d9525964b284fe96e717ec4a34b718b8216dc122859a96df10a42e689bc83df14a427a81ee8e271b5420e43938e2614320f7c6f10dea1c2c34d86cf0a060e4c0f7851096db143438d87170dee1d442138b6b8b9a2c6a4e7c63d139d2da60c88b6784ee0d5a5b2c40d083a109c4bac6d50de120ee27f8975083515fe206883b088e15fa5b1c1c1077d2d8640d85f710652d7e340874296bb02e424a899110a12d6e126824f0c492d5e1238b5696b3048c1674b5783560862133c27b04cd2d561b2839e93d7100c1d346ad8d9e1ab2142ca8b054e0aa40f089ea85070a0c1428668954b09d42008aa4964b0bc43dd493d8c2224f42d1493f93be24fc2d24b1b8bc612a43084a118c0a24fc2d1441188ae122c30387430e1a1b9c39e836b0a8228445a88b25083615b42b385d50b8e104420b86d9163606cc3384b47817212545a3885096a709cc177835696a30dac2a08b4f89fe174420d4b25881e1214599860692c30bbc4b04a978fa2032c592494b8f72032c39b42b988b6122c5a3860285670acc15c881c88bf214439f845e8897112c54b445f88be0fdc0bb894a9697116c51c4b49921e181a5a3c7430dce108a599c7430dce106a1b0c3610a7e0afc3d54b258fa2030c398496186a60d5c13889b286c30d8415f8b210f461d643c982ef12c22c7e15a87949107032c061874c90a317dc16e892689ef13dc27f47bf8b12188a3adc75b0f7e251a1b0c361164917ae0ef851a86c32ccc15f87a5164217dc58f87af11060d842b487aa86c30ad43ca836105de1e4a1b0c6050e8a1b5c3a1870d0dce1cf43a58b1f0f5e1e8c3ac8b470886117455685eb15aa1e7c32d87b316920d3c15482a7167e095412080e50b4e169413f83f30afa026c3d6885103be0d84016802f05212d1e2f785c50b8e17643d9865b0f5228e40598291035e14043d54883963e1ebc3d5856911052c7e32e8659155a2cc43d9488385ae0ad43ca879305ba1e3c3ac87a3168e2c7c3d585f70b3a2d2c3d9865f0bb217bc221845d15aa1e7c441874f167e2d2617c8a8b0c2a101425284ec910711743cf8ad50bb20ad43ca85f70e16243c5a7860309ea2d243d687230702077c15382f911052d3e385890f09fe2d3620c86029697196c18c8aad054e2af40ef87ac923f247c1a74b49856a1e5422e8ad508321e7c27f850509ea06bc0f987ad052216941c08b1f0af2077c290471d8606184a2b7c56f075e1c725a3cb3702a52d163e982f510292cde0338a8b166d2d0e234888c968315ec3094b3f869e))) (q (ReplayFast.packedGroup 6 0xb4c08f89b915b6316415d8c6518c62a3a632c1bb05f2084411881ad179209540f387e313d9318e10881df037606b2630c7eb0a7e22f262fc64b0c62219a62ec3dd029d316e158882c98b331641768211045e0aec3fb89b9023e0b4a62ccc5510c9315e0dd823898ab0bb40078211045e314e3ce81bb046131464328c4f856220ca626c2b1106108be176822f15b51cfe0ea873e9373003c536826d1371310e15d8860987b0aec4334bf9835e14025f6c65115792b963ef8a8f85621f6a4f6c7f10fea1fe45cd87f28a7723b447585318be226f2117c211001e252c176806d00ce005418889c105a605ac3ae83311792094411785628a5727b429588dd0a62237a295c52b0a7623924f6c7f10fea14943f949bf8ad214124cbc5c30c09252e1768127137d02d605a89968443209c0a18831106620b447a86430ad227b441581951296286411087db0bde110c230845d0f2a20840638ac2929720cc416814311ea20c4321856913da252c41549ed88b227b450ac5c30bdd27b6245845914ea312c30185c70e861b9c3868a390a0202cc0d78a3e92971d9c41281950cb625843fd42219066050c418864311ea2864625882b044206bc5f6829084432fb411082bf0f2908860ca8a3f1066050c47a882d1062252c0a987fb0452019c110834e929720d42f88a190ad2190c41284830c061d0c3868bfd142a17bc417882108861124085811110522a3c1c084dd086d21ae23085ee8ef70c4c16642cb841a08c20a1c143104a1d9c5d4813505961dec14880c3129608343fd477b828606343ca87fb037a30f2165c143031a1d9c412818104d21e5415f87db0ff606f414881470461050e3fd8273069e050c3fd82730ef61d9c412831100ce053c16581270ae615c458046778a4e17ba0a1c7fb04e61dec3b3882510d619dc5728c43069e2ad40b582210112050c5fc8249046119de43581130ff609cc33b82f9069d21ae3fd877b04e61d9c412814f029a009c036806701862fe439b8ae116020d3c5e489ed090119de3bd87fb10662d8440d82730ece20946218b53069e20d455a862d0cba20ac11080b3018e209c435848b15622b3439e85d50ced08863b3882502a6053451f806d00d605ac11081bb045e022439b8251024a158c5804c4b88b217ba624c2f91521311e29e8bc386d611745e14c458916108a5f6c2bf018e1e523bdcbed0ef6065432e83568ef71d9c412877b106a310e32c8c1b17ea06041344c3f987e0a423bdc77b188630fc3ed4c43905a183450c882b104e11644198633188314fc2f74c3f837a1fea3bdc77b147d30f615f87da97eb0d5c1a9827d13652fb613987fa978f1b544878bc68ef71fec0a4827301961dec5f68b6117ea08c45fcc0c303761cda5fac3dd0ae22c0424c882b104e20cc2b282730166120c11180c701861e5439b845b0356191430187430dce2d2c2e385ef057e148c10087da97db032c1398149046e08ec0d48bec8ef7032c13981490ef62fd411b477b87ba15c4580877b17eb08445f6c0c30e6d2cae2af82cc80c70644031815295cb0b5c0048007026a1fec0e1894b05212a3e01d835706a6090c04d8a8e81ab1a0c34480d4955f2abc5724b1b98460a9c0d68249065d29ae0dd81c30e751cfe0db8a6a8e3715cc2b88b2a8d8b014c084463d888a18f2266c5e1099919be3188bf48717193439f412d801a04b211fc3ed07e214720aec48b0c6617c4303873d0e962c6c22286ef081a178c25484270e861b9c20d87470e0a0e2c4de823f0c3205741f4803509a2133c047866f0d8a0d6c1e280790db615f41fc463d8c7a1c6a497c5e3125d24663188918899b18f42664b3785de2cda5f3c44517f12dbe1798b6e8af70fa42bd4a878bc62a1a49fc631127d1cfe16f873e948300345f347c5888a29023adc7c50eb525ae60c896a973318c45cc4b9b8c622e6a4a2c00f1289291e16e8a4697d30cac5c14bab8ae62eaa573c26d15cd1cb6294872c8d272fa43494b158bca2fb2582c641160918fe31f8b14964f1124593480390062862040c07b01012ebe2a48bae8a2b00fc28a46fd80821bf21c3c041070d0e16020838493d711c44f54c3b83560792608c4951821300610782cc888f11ec264441f89ea10341bd844706d614445c2841e8eef081c12081e88a5f08541694435912614bc4644431886a10c41cf412d825a004400383c10eee3004169491f85e6247a61cc27717c530de1b5841e986b0c341534ae7837e2b9a1cbc441072e10ea4a0c1db0a9a2502619cb6d16d22a2a618c5f10ad2180a57bc7170ea22bda1c1c041070530be5458ad3011130b60eb831f054d30ae13b8049040d2db61a8835304ca2ea2297c52f0afa18f45b64c2985ae250a4ddc529137525160088944984f03942204c2585da048c0a8429f853e1442611c2ab02de0a9a610c1710881307e2f886330c21102e2dc85bf07a6028420540f18f9e032c0784c1d864618922ebc42b0dee175a60dc35706a20c6c5d4445f8c92117a356c5e90d5a0a825a7c6090e861b9c3868b4e87270e4c2d1473f891e05e439f4a738daa243c5394c19807a00fc155473f89ae1cfc3054c1783ae0ca41534c158402008c1024aa384da01245514c1381560aa2608c5f7146503be228863301dd303e0ed82aa97bf02bc5ef4c0d861a0b9c15482a703ae279413b808902d2) (q (ReplayFast.packedGroup 6 0x26921f7c07f0eb90c4603f831087db01fc3b7408980fe02221f5c14b02a611f4099437f921613fa17fc37f169508fe04e80a30409086e25486aa83fb1a7c17f41b58ce21b2203fc07f1165021e0e0879c80ff021c03f88b710da215c1f783f10bbe26e441240878d3a01fc45b886d10ae0fb4221823f0cb606d441e407f80fe22a42ce860d010e197c26583eb111616543d1844310da215c3f4821b155e031c18081fd0221222e436885700fe167430680870cbe066c2ca87a287d701fc29b85d9044b190c2f740878be201fc321886d10ae227c45788a914f62294043822507d611b423884831146222c206857694f717644a5c6430a6e312a457c89f0f4611842ec869d80fe1d8c45443eb87d60fbc0cd84ee8773190c55e41b5884a21b41dc88568007000c34e81b48fd322bc3f4486d90da252a536c40d159921b603f864b057a21b43d149ed86f6109a4ebc0cb00d605424dcc3190c5522be15a8825057e1e8c03f88b30c8621b643688a9113e228c09dc449132904de09d813709a121b61f683ef10d922ae0c6834e827304dc09c4809881a12a4389479d81920a422bbc36b0ad2106c1bfc9d70c050c060638a3e834b13e40d241e38356078a0d4c33f066e253a03fc07f115e0fac1f883010b7606a43d182bf057a1fa413c885683530fc41f5807f115e0c042db85bb035219741bf41a98352202211fc577114906a6457830100fe0fac1f885bb0b6e06a411f457788b2227a11fc82504e608fa1bfc85706fe20221ddc0d905550dfe137879c83530dfc0d4862d07da0fc428c88a90cee22aa1bfc3ed07e2176c28c88aa860322cc180837f115e22942bb86470a460aec3f4854f0776222a2bbc5d90aee195c45b430186fe0c043ce494b85622092180c8af0996191c2a5854f1156176c180437f80fe22bc1f583f110ae0dfc3f4854b0a9e09e445585bd0bb618b432e830090db03842204869837e009c11d4693837a0a42112c44308c208921bfc37f10ad07de32c81f68b2b118444f437f8a4622bc15a82bf104a1e8c1bf862d0cb2197445b85d9035217ba1d8c4a9137a2e2426841a987da0fbc22181a886ff01fc45783eb07e21a4c2de407f80fe0dfc1d845778bb215da1bfc8af0b2a16cc03f88b306fe26e241ecb9711450dfe291837f10d222dc2ec883d10da2292434c3ef07e207da41ec5ef057e110c112459580fe22bc454853f0b2a21a441e86590cba22dc45285d910db312c44f483d87d60fc441e486987d60fc4316883d8b7e1a4e13988088b2b0ec403f43b9888611544348225810e1e8a0d4cac910d1021e0cd8ab280ff22bc40483b90e361fa40d4808700fe209411282ef047f0ac442b42258562215c0de894a80ff22a42b2807f0b6609bc0de820080ff08fc45585270bb609bc1f683eb07de0fc42df837f0b2a153c445807f0c0a1d0c38689e30bde0c040d7844308a611a40ff8ab311461e8c07e843880ff01fc16b81bd052207fc010805d018e25e2043c8af10120ee438d87e90352089404345958be215de5f888b686ff0fbc1f886470c5e215c45b81f7863218a2043c26f07e20fac2df854f1116148c1bf80870776191c3178857116e0bbc5e2408784de0fc41f585bf0a9e222c0fb854b0a460dfc043807f03d200241dd864710ae0bbc1488b530462051c4bc43bb8bde117444f42258fd20dfc4578809115218b42d98225104a086c2f7853d056e222c4d080590f4508961bf88a903b60894455437f8bb6177c45581db104908fe2a5823e835306a44044301911621b454a41a9860222bc0d4821f14f618b445485db044b149c10d85ee835322bc0d483010a0e16cc112821f044608442ca83bb17fe215c15e87a305220304064837e87770894111882507860ac44a5885687630aec42b4301915e06a41dd83b1115615dc10f8225060216cc2a585958fd20ad415d882517fe215a180c3ed07e2146210dc89f08861174349888a835322cc04383bb107a087410d81a90356087c11285950602215a4dcc2b510490c0645985f707da0ee41dd83b112961fa414880b3113e0ad415f88250f462f1415580c701f6285c45b80f706022abc451862f05ba1f124a5cbad0522256c2a785b313ee2d4a2cac8a90b2a22ac3ce85270c8e176c2f782bd088607fc10087a300b216cc148886d02062aca3cec2bb0fd116561f683f10a4110d646e843511a50b461738b6906222db2159cc23185a0222129c22f18c6315439f8ae5045e318c62a82ed056606ec14880c7164108e657187f4845f0bb40078211045e252c11c82d10b2a094c17c8ada8b2b098c2b9823684a70bb4117821104720b444dc87e312960edc62c800f0b2a094c0dd823104aa27b415d885f10c2219c5cd886284a70c3410882ed045e003c3ce8231034e094a11cc94b18b20bb40078211045e315c6338a6d12da314c0db89b90472047c62e4a6d842229b411b857318c9319e1768ada93db095413189ec98af07ac629c2ed042208bc0dd8231035a09040f3494b85da08441178c5705da08bc10882d3023e26e4633894b18aa1f7a4a5c22f04220bb400781bb04621e7410881bb035a0bb4117823104aa319c4a58c5910be314c62fc2b51039314e3f181df18be219c60588609297319c007894b002a15c4176822f0422314c4314c6985761fd2633c94b002a15c4176822f0422) (ReplayFast.packedGroup 6 0x3ec3be8bd101c2036406e810118ba236446984730ec6235c2a78267040d2f4607d885d0c7600640ba844317a2016461080c1019231743a0892f83a624ba610c0fb003205d442e8bd100b2110c0848c210efa0aa446c88d30fd21d8c103854f11ad31760dc81c10e812f4631d88d5112214cc5e84c21837a203a5e8cbb911752bf6064874081f7006407d88610c722bf25b1c1b903821cd2497c9c5040503ee0ba8019125e033c07080d901f619042218c5516c612a46108c530f920a440bc88c305ae2f42610c4a90c822c9c37786f30dfe1d4449b85ef0fa2149c61088e098ab2e845f08c5305220bac17a8c5d107d314e0dc81c10e992f862548641164e1bcc3a885ef1842239c29388e0974319045b1cc53119524be0ba8019125e2d8c02c8be1119622fc5d087d114b6239a5f0c175125e19042218be10952314e2f78527119130ee06080c90e652f8602c8641088617bc55e85230a4e19042218ba117c230ec46187c90be20d7261dc64111c217c424581a902b93086530833702b92f8646689a110192e860638c5302112d8e4978472927319042f7492f82ea006423782a9070a24bc49c84a5088124e617c8641088624e4582c8bf152a223249cc641088624e43e88179091a253c2f888e6927319042218b050eaa1c142f7853312712c16221864114c22a5444c492f818e24ba57ec443154f17bc542c52710bd296e16f815c93cb2b1c4f282a4884f1bfc377874b084e185c4e9c50b0bdd24be0708c1905520aac62a824d0212014c610808882eb05d4491cc3d0ff104e609c84d08c3318e42f74175803205d443087df0a6a217431c8a4c82eb31cc15d87eb05761d7c3f087e700321fcc32087f70c321fb462b82d705b60b7c3ee87b502ea1f6230cc019088611bc49185ee83df0dac0f7458384c608ea1f7c2ab15fa0aa2117c247187505d620684a918321904221822f138e0fbc0f2808b054e0aac49782f9019e03ec2c1861914b61bc437786f309061b5437f8751099e134420d8be1078a05d45b9449d80762a1200ccc190032076c15582a71846038406c8101167e1bf41288599093a06e45b1449d83b60aac08080e118c910a612886fc8033110c00c88670fbe217431c81a48827030406487348033006463941b583861d0200cca290ca606d400c844305761fdc3f687b5076717c4254835d82f20b7c5e742af89522c9a0daca2908de00642218c730c76038415482f90cc60aec3fb87eb0fca1ed42f8848d02f20b7c2f786070a46150c39e87490e8e1fd43a586b90e0a184c1a084d70af209545d040198032219c3ef885d0c72110c0d2cc4110bd00666398a2918e22ffc22183b3093a0e2400c86ff0bde0aec63087f70fda315c24584a9067e134200ccbff0dde1d2c00c8b05034a0be417d82a9154e210441f80cf164d069629882bb0fd900660ef81c7018e141c22182eb0522274c0d782af019e0a8c166820918ea1bbc2548429164e10b42ea835d08261dd43a688bd06b6069400c81b498eb1ccc0e1880c893b11cc1d9cc7117fe110c23785ef057624043f842af98aa031c0848c1905d60abc4e98093008e054c1d983bd093931c66388c7385761fba638ca29054e0be415580e1019e2ffc15d87f70fda12a429887550dee2c9c3f54c6f976e217a636c8530a7a217a635c4a916ed27561f289d4960b233c582884a98cf01ac3a64c65933a15342394c6389522bec496861898bb12a458287550dee18644054c5983b6152c28f4c578fda05743f54b7b881a1d3c3aa86d50dee2dea62ac0ff18a5274e06c812301610abe15789d301110abe0f0831f055d314e0c586aa9867076c0dc8b1a985f008c01783a098372cfc4314c0d902e0bcc3ea4b4b801600545a54bff8c8e194c46c4bf58c8e19444754bf1972e07844b44bbd86aa09a42618628975303744cf48b783b622da5d2c1db116e08125cec3d709392e5e0cb818501112e2607089ae96df152c5ce44bf897e188a5b6c0db02192d2e00987389687042c08880df00a6022259fc26711f9246e13a818b12352cde0ef851e962702243d18ad2956730643d186c8955f2abc2228457111d2abe45c844d11192a2e60c87a3054e0aa40f080dd01111b0602a86c0950b015404446c18316044235dc35b0d821aea4f3c5c706d6115c20d45418b8a15044f34a8396662ac2522c46116851bf629086fd0a3529062a5858b0a3922ce459803f1869287e2ed85dd119527c64f888df0a7a225a4f8c5430a6e224a4f2c1d7011127062a3853f112526e62c585490b6d26ce2a48a4e85ff122c32482fe935b163c04449a5870a10da4c1cba51305195632a8a1e92db162c28d45e98bd2179c41442d18b861934522407f80fe0b42159c07f0565094e03f8252845f01fc117496b80fe2a124b3c07f1835258603f8bf4923f01fc48f492580fe279248bc07f13e122de03f8bbc916701fc60648af80fe2902454c07f185d229603f8c32914701fc5b7489f80fe2ea2445c07f12c10a1603f828484cf01fc133487580fe2cfa436c07f166d215e03f8b12801701fc005401380fe004a353c07f0d4d005603f8014907b01fc43a482580fe2a2a3f4c07f12d91e8e03f8a828f3b01fc4e0476f80fe26ca3aec07f12cd1b2603f89ac84c701fc13146ab80fe25aa134c07f04d11a7603f89248b2b01fc48b43f180fe)))) (q (q (ReplayFast.packedGroup 6 0xbf419c87970f2a1e4c15d8ac70f2206f414882a9054e30b450289c90f5602ac0ed8bdf02d22ae439c87ad01122ee45518c0b0f3e153c3d740d581aa183419a8019057a1ea219dc2bd0f6103563068335067500d601a80d48b9324b42e44acb81ca10ea320cab90f550cee15e80190f62122c55682bb05620cec3ca84a90f4e1e4432087ab0bde2ae6293853d0f5a25043cf4aaf8496244252dc1c10372005a529cc2304ce07fa516c0c30196005a4d5c24b0b3521f60dc81c10e7117ee0e3866e894f17ec25386148d83119c55687a48baf031c5f9419f80ca00c200cc19f10ce006415888348b9703040648726833f067c42e8019056220aa14fc37b0a5213d433e85d70e2a0a7a0cfc019033e0ece4d88826833f0ecc16b85cb003218e4360881d10ca1164245815d1562216c39e86a90bde148c636846f00b226ac0e3887d145a081c146819e945b0a2c5b68b6290fb0bac0638837021a033c58a46c188b20b5c6278a53145a0ac402c863909162ac43a387050e861b9c0ae8767105217bc19d8523094a2a6c49c82070406090436087b902f221f4059819f82222ecc04f819e8d83031c3608bb30111294e16b8c4f02ba28b42378a51856220a2516c2b10c722aba1d9c5cb003218e41d9886508b231bc42987ff10be01643b188630a9e2682198c21115b60b4c5e4816b06610ece52882b10c72207441985f10916116451687b902f20b7c1ae83b30f8e12943a1874715361b9c38289390bde135c148852307e602cc2118365071e294c4104a518c72110c52d8ab9056231bc429846f00b229442a789a10ffd2ae62218639103a0ecc2378aaf904217bc29e882c951f02cc1484a5b94b61ef40638291037a1ffa52dc2b10f7228b60638c3e93630ac442c49ab80b2148c101885f0c7a149c55c49858a4e28b230bc3e907ce185a49cc1b903821cda0dac1b505212026166880905a5248e2148a8e8af715ec5b986128cab115c32a480982d604ba3c6c0c9162d14be06f8438867f048c2978012867717c4320833f066e0cea19fc5f10c822a444a7874f067e2d22372c0c101921c7a342c1bb135519b606080c90e6d18f6022802f0745109e0d984268767190441983b31051172e00c847d95ca10a615d8c5e817b19b434280bc86ff1ba42e5837e884f0dbc28142b380d6054c0a5803108fa2e720d2c81106d620120bac2fd05f6206a07dc36b130900660ba88c502ea219c46d878d0ca6109c00c804d00a6016444d81a508b22a5200cc175084e006463a8c0711b6116443386530566032407d42b382ea109c00c8c75180e236c159845910ce194c0888bb3033e027c56542b388b2219c329878d08520134029805911362a540d2c8e903b60acc1558c33034910a6063878d18ea04445d98c07031602240eb81ff0fd20a9a213c1751245069606c872682eb05d442e8639034a1db400c885908b2109c5eb81db10b6308c2f78c6d10be01644ca8c1a884f05d442e885908b20694430842700b2214c31c8a94884f00640d28c7502ea218442e885908b218e43b68809070e216c54a885313622bf431e886282eb069400c81750076014c2138bd703b61b2461184290111109e0d2817500a6006421380c101b21aac0854427803206940ba8059070a285c21388d511a618ec62b442780b2014c026803b12722abc3208b05155e190436482f9084e1cc40e989890566033c6318846884f10342548aaf0c82109c54a8a5b0e0e1b943e18c55131124e602c8aaf174105d60d2801918ea05d460c89390a9a24c44ce81b903820d8a49cc1db18462cfc5eb8939118e234c46b863b11f6265249ccbd7070631c4498417582ea00640d28c75183220241c389b11272235c46a8bcd0a5a23ec2f749399272113c6324c73932a2392632c64118c92bf655e88de9363153c63980450382081a49cc6411196315c464480981c2308450b898910111b9605980c70e261f0a0bac3850032285c0ba88d5112218ec47d8a9487ef262457e4175803206941c28a171832190455789b102ea24e42548677117e2254472840d06d60fdc372848b11cd24e64658527127126c6557864118ea31c463982071362070439886770e5131d606080d9021931ce133827b01ba1aac5da4c718a4624e262ac0cf18a924e6557893898cb23e42f741a98a9e06a262bc8fb0ced296e22289368353101c1d241a594b606a43ef88590c7211640d24bd781c2308421e8bdd110f0304404c0c906c506a63208887003206a405982bb0fe6030406380c918ae1ed43f587ed17ae202262bc0e1087a2f741b141a980320aec61087ed089e1fdc2f887ed095219043f58c57091606a25f0c2e9102d221e4438a5b98e62172443c8870c721f7c29a8c4b10b1221e5f08a5b18ca317400c80e1018e0aa417c888702f20aec3da4a5b97c200646388c5d018e0aec3f687f714b61ed2638c50701c210f415582a907de0e140ee82f906421274087817318ba221e320845905761fdc2f8848b110e253a5f0c01917c1319662e82bb0fba1fb43fb82db02b92f8661088fb17c2317615d87ea97c3308428382bb0fda1fdc0ae82d705221f645f081bb019e0fba610c0e117a3043408580990d5524be1f984d681f724bc393401981f6236c00c88e910ce194c221867711c510d60db81ff04be09b40444175886a237a07dc1750886) (q (ReplayFast.packedGroup 6 0x6406a87a482d301644d0415985fa0be42ec863b057605a419b87a50fd622f441388c31416289445c88bf006e23040ac888d08a62a5249ac451126914962f88a30899314942644afd890a103c5664a6b8ae617024baca6b102d1a760d68211163515060d7890b0a8118d6238805911fe267434e838682b311c402c8a0b144a25d201bc6350bc200da054c5330a4e224a01ac159015200d2579c46b0709272e2ec89ca94b30304383456b962e0a4219ec36d0ad60cf251dc45314b127562228a3a8c2f15344ea457b8c2e15ea215c5dd08550a7e2f3829e889b11345bd4ae58c62302a529cc1914a52b1e32c8bbc950f19146254875958e21d2540c637157929662f38a9486bb19341ae436183d60d823e3c6330f8d28ee2f18c6a886b003c21a49d588de28ea20fc5e7083d258632c8960807300e44ea41a980ae06a2342c2e90d090cfe176833e85a30b7c16849d785ea275a110c2f1044114c631985308d8b065c36246c189961b0252ac2ef0d25078e12381e2946b148c47c8a5913e1284602981fe8843174421040e7807a039c044435988e20d624f5c8e7102e06f45f0873f0522257606480c10e7524fe12f808892471d8c40844c993c213d45c9435f819e128a1acc0591245096e19c893b07790686206895d03421b8a0e6c5650b6d06861bd86ef14aa132201bc5250afa15a42f889df173224fc508873d04b6095c1f1890d0e962bcc309803703420bf40e641cf914210341f283e907ce2a1a0d1c1a3039d07f61ac835f09fd07360fe81cc93970af418f49a78a9e099c3e081d704011f062a7826717c60222372c1d304010c7e31d8169063e1b9443e82b10a561f04626854b01aa20b4501891908e2016447f89eb07020d94528840d0892248c3dc8c4f0be2269a491c18f018e04423e0c7c1189d23d609d8a508f83167447a882d0a562b4448c854d0ad203442bc85ef08922ba4528433d97821082068c5f10c262c2c3a7833d01a11b9618f81690dca248c3e089bb856220ba4bac38711fd1dde3bb8b7e8d3b153c02c84710d3a080a3e0cab712321f0415889748d3b081c12082670d3a037c087497580b220c42a789a10ff51f063e08c4e92330ac441047c18be227843a7890f12321f044e44923863e21f615887948dcb0c7c295c3351245147602981108a37076c37e44c9921a28d44dd431f90fa035430683350a562bf418f88870a36076c60c82a718461bf4128869d0112014c59f859907821324330851d1132224c447889708921d8a28ec4711501146e06a8887112a0e1c465847100b2112447f88dd11ee17ba18fc31f15c910ae4e2851a863f21f42958afd01aa17c415d89cb0fca1fcc3728c190fda10342248975160a078415382ab063e090c12880cf0fba0b6c3b187f5080615242dd851d0aca0de43028b87085525d605980c70f6a0b7c4ba4b0588e21a74085811101ba127257ec38901aa2bf44438383160a280c46e4b0583b6147c2918bb895fb0aec3f88a038a7a2ee2372c46d01c230845ee86e4934f125459987c08a5721f429580d515ca280c443c46d01c230844d38989110d280e4708a03119d2b9615d87f69407149c4cd49a788da285a295c87d02d214ac5018ab70be2141c06a8ae50f822bf4238805918ea2c1447f838701c230844c489a7162f03243974b058fa6296c0638b4505212bf63e1892710092b96283873d0e962a442528ae50bde148c29388f91126100c2388059074a2a641c34ae58886112455c805915320e1c46688ff8a9e23fa55cc3851592223a501c16910fa272c29389cb0be203545dc8a030f820aec3ec87e50f6a11c40c780c70bae042c06c83bc940713d406a873d121a1d2c54884a505761f942f7847108921fb40708ac905560de450149cb85761fc2295c5f113c21d3c48787c10a56272448cc5250ad224624e4c7cf1022249e0de85d68f830b7c493452b8b3a141c29587c1123317c448c833d17211f0615d87c090fb1ec415d879110fa1eb40ed8c19184627243d7854b04ce272c10049c995a21e7c2a6893107021e9c56a89950f55268e0d78a8e90fb0aec3c880d513921ebc60c87ab15ca2bf43cf854f10fa074c0eb89a308d6014402b8ab90e712bf62938bb895cb1eac2938ad50bdd21f66118a1b04ce21f41004ab9811212ec5654ab788ba2a524e4c5f102d227843a7890f0f562e6c2b4833d13bd25c62428606883f14a420f493f8afa149449f476996ae19b61e08ab68aff1f7417587b486631ed40e0872e85f71034224841c82d30bec17c81690f620cc44e48be110950cc617e883282eb0aec3c8416985fa0bec0b483310afe05d417487fa8aff17c419b82fb05f2035433687fd05760bd43ee87bb092a181c3a186e70afe03043b4457f958e0aa436480e100a60664420811108e215fa3b4cac701921da40e9897101ba03e421a466d8be20cdc17c80d505d20bac3db84950c0e1d0c37382bb0fb2282c406840d0892106c2f7852306ca2b1c15386c9102206940ed805313d623da198c79705d21e4a0b4c2fd05f60be4306833502d2272421481750ff61f6c0de83310cda0a424e4c93b13920a4419c80c90ed20a9c15d81d30fb9272649d82bb077b0ef4496c1bd0372070438c43bd8fb2070c0dd871e867324ec5638291018e032415482a7059e0b3406e81ab077a04ba0b4c2f905f6) (ReplayFast.packedGroup 6 0x269411d490185aa012450288e7117e06a43d68a3f05221f4416b82e301721b7c42342d5809224043f982d514aa204a16ac78300920c5c48087f312d60b54473831911d218bc50681a90f5a22fc230891b152e074c4e28200923702cc48087f305aa0124186884711ce06a409a82dd15f21b7a480c8e700920c64474862f141a23740d487ad117e118462042d591ce012418c88e90c5e283446e81a90f5a22fc23082d518821fca38ec2bf0fe51b7e02487830dbe18bc322864311d223545b688e48dbf22fc24a81a90f5a11840248b5d15de171c3a785ef0a461c7418c86df11d11c7602482a705522b7c0eb87311856039a36fc78305f220945488c39185612941c28c270e610bde1778812835322fc024867b141a23a407082ab035211b423788d5112a18e446e8901177106a60248783141620940cb80e1021e01541c28a168093218402488d505ee0af43d681a901c22c5a0d4c86111ce191c46e88bf057a1eb402488d5143e1b7c0d484710e3906a645f8a1f10c2239c32388dd057a1eb417b8ab303521c7650188948353232c22483870c8e06a463946b781822a4a17bc861057a23a401b88608093218426580490c1a176400c8b98809323a44308b9910c201243e885d71235012643082bb0fe6012416ac1bd1025012643088e705761fcc559805300f6305c09a871d0ca61e0c02480c101b20a444db80b1021222fc17b8131122e0f0423f891d0b2e188a024c8610ca6239c0bc82df091e0aec3f98ab300f6014c09a86b711ba1c7439880c9052222fc22c82d505d209b45518065108e247429180490bee23941b28569169d0b5617b832305aa18d431346b7940a1afc4f482f9064609541a086b717351c7645f88e70dbe218415e87ad1566014c38e86530996199413d8813123b2374245845905d206f417a8041108e07fc3e88895120221443a185ef0dce279a1f7c01101b20fba38ec86109961c74332491b85761fca38ec2bd0f5a0aec3f98ab304f61c7434988128e3b0a3c06480c10d7e1cc2381c70d05d515062a088128dbf310c3f946bf83a6284455945d7924e204a2a0c1c303761cc21edc2c7125218121b8c64314610bae2b4853909fd034642f8691018e0344432885909161164322853f05d620dc2fb8603150e1d0c21485dd0dce1c3442d8b51184211bc42942eb90ca2164245845901a2191429f8a750d22031c17583710c061d0c3868bf905210dc62e18c4081a303443ff42b3803e0dc2068c86510b207ac068885f172205fe24584590c8a31044f386e90a82175a068c86501a215a442f40d190c6214c1ed856509961a4448d80d108521db43d1817f0bae2d2439a417f8f4624ea068c0c705ea013c0e180d102fe0aca348c1eb17210f6e26581eb10ce176400c8b90840701642a68202805300a41ed83768d17036c21e467b8632282a2f9c35706a2065c1884433832e0d5a205c35106ae2e5c128840a87971ffc15e8792878f0af43d9433f8bfa1c720adc70312690476583895e80031ef416e800081eb0bac3de408d92de180a030c5f30ace180a000c17708b6125405c8855109e2bbc38084d7123a03d437686e70cea1d0c4a3814110a20cfc303815b011a0f2c2f986d90cf61a4408e800100c103d605c845b092a108c0bb8a370c0e1d2433a814100362bbc38084d7011a0d9457f85c715ae216c1e383f30d1603b42f782b71722148c1c7881d10a603d460788610772149c1fc83710d7e1b7a07ac0cf01ea010c1d3843307412bbe36a890f15dd24c62a68930863f0c7c3d24307861e3002182c307058e056c30a416185ea034403589d702c2054a11ec305058a08f43094bd58a9625b25e6c62f10c9035e06b80c102112f06486874b17ee27840e382f9054d27a60e984348eef152c4f44025804a1dda5dec54b149d2e8628f85210b16155a5cec82b056221725cdc6070bee1ff25ccc2bd0f592e4e0b180ea97232e143ef8b87857e1e625c2c2bd02e92dee32385ee96e71c3c2824b6d84f22bd40ce88729693069c1534b4583322e5c00c451b8c6e11844cc42d58a360b5259fc569117925360df894c927f2f4c49f82009483076c5204b1d8196030c39344c19222019c04441218982048258dc25707f12c5e25c8a4a934b1f042ba415182a202540a6426784ce09bc0068005001e1c62024c049037e00c223bc47713492c2e5c28ad6960b177c6204af385621ee256bc0b917a9281e2038a06952b0d9429183a090e71e8c4394a4b94961102535c441072e0e12525caf3087526b62358ad692eb0594196497180ae0e822b0c323054d092e2b0824b0b2d103e207841c929b019411a4947891a04f2200c975052109d6200827514d523fe1f388868b0722842c1488787ca2ddc45048738cae189c31284bd1359056613381588c6b11fc4a6458390e61de44a3451b9496189219fc5f512e105a658e85f11161056602b80a481ab07440d6406d984a01b419f40d1800a01ac0e18582806f0c7c15d87eb006e1f243d28927101500de18f87a502b2035415d88bd006e230a020c54f02d100de16f87eb006e010446040378fd60ac441388870bb218ec01b85690a6e22fc06885790a3501062ec863b0562209c44388b913422234238854f00b231d447f8c53008218d24d0c53d145d0cde2a785be863f176418f415982b203562ec860d066a))) (q (q (ReplayFast.packedGroup 6 0x8660028218928300145a245f3800a17ca260c005098124fe002893e82b300140ac47c1800a1f0249ac005134d21ce0028872926700145894931800a2e5a497c0051685204e0028812925300145634925800a260a3c4c0050f1101fe002807e923f00144b5491d800a259a48dc00512c1245e002891e9207001448b48a9800a22a2452c0051149228e00288a2913f001444f488b800a222a142c005050921b6002886c90af001442b46a7800a1a9a480c00512fd0efe00283be907b001441e4825800a20923f4c0050fd11e8e00287a28f3b00143ce476f800a1dba364c0050d91098e00282628da300143684269800a09a247ec00513e50fc600283f0862300141884089800a0222111c2b70f5d087e43183130446087c41847e3856a1fd210fc77b0626205410f820f000a0adc1a78b970f5d173643185cd1091088e43182230b9b0b9440a4223800a218c3f18815043e271c4fc8b2b044624945698adf0aea0ed4097422385c6003c3bd82a7165626dc5ab8bdf04460ce2256cb3f1181050e40e87b9028620c20aac4ad02aa134229cc54f080e25c2046c58f063618a201dc48b0c9214e41b58569007617342e8808c8a0f190c56842f78a0e0bda47cc507135507a628381e88433141c10c43ef8a0e0fba125c507049501265de804891ef2e84024420384060122479c93100911dde3bb804891e32f5402448e992da0122012c5070049239e2838a6a91cb2904024442b8856012246ecc0f0091235651280489197141c55c48bf98b2012245bcbdd00912256619804890e722dc024486195160122423cb6f009120be2838a0c90272fc402445918b2201223f9c9b900911f464d980488f5b2cdc02446178c2e01223c4cba500911bf637e8048845f141c117443f887e01223c3c94100911e0e4e680488e7f1cfc0244781926601223bec9cf00911db62838b708ecf2ba40244761949e01223accaab00911c765d780488bd726740244285850a01222cdc5eb0091165e53480488b272a84024458d94c601220f0c1e1009107660ec80488a2f145c02441d583aa01220efc1df00910e061c080488b17163402445138a2601222c3c593009115de2c3804883b7076c024454b8a9601222a6c54d0091155628385548a93152402443c38a0e0f0a0f3c50703cd079628381e48aa7141c2cb45218a42012228fc51f0091146628c80488aa3141c47c44858b1601221c3c507070d115e283859a881f141c2a943858a0e15421bfc507070900fe47e8048807b141c481403b86d6115c324848b0aee0dfc20d400f85c6258a002c0050f12190c3c386450efa191c3b6862d0e3a00ec01e82b7056a1d643b0819b04f2003c084828b06ad003e01f803b04f207fa006c485081d001600288f10e390016002871d0bbe17bc38e82b50ec200fc01d8523040a09e43b3400588861c74149803b001e001401e800d056e23cc3ac810f03361d3422c87408ecf1e0429b87868e631294530471d98321d9a36fc01504391a7e02c80e10b2a25cc5cb4679861a0b32336c48b132518d6179826b12f5175e0c6805908de044207fcb9701fe25ca2cac46f14fd11de1ab835304e20c42205c5f515f90fb61868a0486b30c4c1a842f7880e01f42a785bf17de281a173c65913ea2aca0d1c2e7061a22aa024c1a310c201244dd42d58bfa25220d1c2f7034507a613c83ed0cb219e44fa8355011205cc49789da8347012441782b705aa012441787830f5a237447388bf0bbe068c0f488d50b2a116423b8357172e093452e82b50a461fcc52b840a83d3066c1ab86350dbd068e024882f11ce1eb446e82d505f21e0c1a583490e3a235432e81a3108e0c4418785d70fa20c0436f805306b206e42a881e88baf196c47485f10cba23dc3168049105e177c45f81350cda1cf43a582b50c2a17bc5dc87f3094a110c224889500a6232c2028111153626b453e80c9121201c41ef87310aea1a120d1c8e70e3a235432d88e90be21eb446e865d11ca15a447b862d009220bc2ef88bf05aa0be414082b50fe6175c3e8866d05ba1cf42f783db136a1aa4358874b0892045408c84a513ba2c6446584b314961bec067869f03462c5238ec62d009220bc45f88dd10261c743f9481391ce22fc16a83490696012441785df0f5a237454385230a7a225402c89d117f507a60f482048e3b1164582466d8c5a197432d88e711ca23a424a8c3085ab012416a871d0cda01243c18b9704ca204c0cb818d037a2954064810312f20f0c4ad471d809220bc36fc2b50fe519b61a7866d00920ad4417466d8fe618d613588128b2b177c23b8273102511de47b8a8685ab1eb415b882e8093012447341a986ae0d4c18b896a82b71b9c0ad40498352232c0248449117d012616a81a9143e232c02485ef0a4611dc2ca87f311ba268447b889504f22eb461c820703ae074c02888af0e6116560d48a1f188223722a0c49505f511de0d48a1f0bde204c0de88dd0a7e1fca16ac1a900921e0c316862f0c8a190c47488d511ca0c645b682a705520b5423b859506aa09f4439447781060904075819b15d50b560088b5b03c906a616a8adf0a8206a43d6871d00920b5456f82a711ce06a43c18a0503ae1cc448080b3051a2a5c06580270432211c16e86de84330aa40738ad312d60d3c0ce8a0515be27e4166866d025e18d410c83b508ee) (ReplayFast.packedGroup 6 0x1d2c0b488b50c5a0eb41d583a900ee01d40398659108722b44cc88788fa31f34444862d116222741f383e30b86176445a850d09162de43e88659115a15a445347d18a1a176c1d6807300ee01d41d483ab0bba160c1c085d9116a1f44278450d8bb60eb4039807700ea0ea41d585dd0b060e042ef88230bb222d4235877b0cb62b2428647cd875a0eac1d4807700ea01cc42187cd0bb2176c2ee85df0ef622d42c188230cb6215415e87a108da038454d8c21116e1ad606486b48f9b210c2f187cd1159178e44e86570cba178c45a47cd8a861f32421c62d113a0eb41d583a900ee01d40398843140621e2421c89d11620fac38086d509160eb41d583a900ee01d403989e710f120ae2318bb6901f22c42b489650fdd0b2e29382ca8fdf22c41f483e30ad214dc2d142cb89ea0b2a3e6c22511611dee1d683ab075201dc03a80730bb217743bd88b48f53121425f86c286fb22c41f483e507c615a41be4789880617023bdc4b90b05143628688548bc7272c42a41a18bce06821edc5f707b508f62fe823c860b17f4182421b8bc6086a345c5e713d9056603d815885cf153c173466582ca2e0a318c46f0d150cfe2f2833e85ab179416a45258c621492046c6590119197e03e89408997132c32f46638996198a239c4cb08e513c62658664898f132c26344c58996131224fc4cb093d0066278801889db13b400c44ef89de0062275c4eb003113ce27980188333066400c419d833a00620c1c1830031061e0c380188313062400c44b5896a006224cc4990031066e0cd801888db11b400c446b88d60062238c47100311386270801889d313a400c44e589ca0062204c4090031138e2718018880b101400c44038806006226fc4df0031136e26d8018897712ec00c44bd897a006225bc4b7003112e625c801889bb137400c43ff87fe006224dc49b0031195e32b8018831f063c00c41938326006226cc4d90031197632e801889cf139c00c465b8cb600620cac19500311d064e5889c8d870054009800b0d691ab61c0851e8c6b02cc5b2450d857a1e821f5c48b0c8a2cd21c9c3e707d20f8c2f8863112790df627a8392861f0fa41f283e309ea14a41b58b7482d322c4317816885e709bc40342e784f2295a165c3e507d2143210bc2e5042d06d617284770302227c353830f06a1068e361837c830b09cc07bc6591235006600c87ef101e0afc15d82b50f52217441582ef01ee1a9c139818501ba0c5c4cf8abe81ef217440782ef034625ec0cb8931104a0d4449d865f167a0a9c07b81dd0369068e00c885d101e234c17787ef178a25ac46d862d0bb2068c16582910376070c3a0893b01b20d2c085844318810b2e00c880f10ee0bbc06380c901821d040d381dd035624c44bc8231069e024c1518a4d021d068e42e880f05de2f1446d88d903461f3416589fb134e30d416e88428597203c17782910376070c17382aa83470bbc4ec80c7034621b41558c2301b20faa00cc80f00321f3435687a90ef60adc15e882b10ba06f417a8a3f05e609ac4528201059618d42d989168ef71ab43d48019056e0af4415885d03a60bca356c0190f9a249c407425f84da097c04442e781b21d0200cc01905ce234a1fbc93103ae28244b940198ef6231c44883f7101e217400c8bff037a2acc1368aec85cf1dec46388d911220fdc3c482e7044a235a173c8910ef61e2446388d907ee0b9c35648bb92ce00fa448c77b07ee203c46c88c7173a09ac17781bd1176234c4b6889100822f942a683b911ad25b646c853d0a0e2ee446b862d0c5e246c46d477b8f5225b43d483f7026a203c46c82bd10ba06f41778a550022234c3bd80210e8202ac59e88dd11b623ee2ed85270d291dee46c880f0f520af442e82ef037a04d40088a5507ee263c4ad852303b6176c2f68b3d0d5b236c34ac62f0bdd17b60ed81d704d602ac15180cd069e21a40138b93046208645be43f7826a0fdc55688ba87ef17b440781bd088625bc1fb882b173a09ac1778a5512b6032406081c711761d0434a81d10356075402088d3126208c44bc84f5069e0d5c0878029012e0be432f80cf073e1dec1bc884305021ab21fbc96f088631d447d80e107ee30824f9c0951761276e13582ef06a11e2629185270a7a1e2444843f185de06f40088bc912610bce4078b3914a90b2e179889f028e0b2a0a8c15107e205324e8c0531565231e2ed85dd0bbe231c41589cf81c223724e6c54f17c9018e0318088938f06e40ea854b175923c60ea88f09377077c59649b98a4614b40ed88d517a62092008c0090022033414849b583aa080a28ec1970a39246e48d8351032e1dba4d9c2e30be5269e46388d90c5e17c44d347698ed219e24d6c1970509269e05988bb11f6269a4d5c6c5104a0aa24d3c49514d91e2602c8788934b076c533882511a926763178ab093271214312427f848a09fa4c1c96b12ff0614134468b87021a2a4b8c4850c4525be02c8695117525b615b882a92d7215c1a883151261259e46a80531049258e412835485cf0c64173496186920ab448f495f869e0b3c08f891e92930374044494786a609040b1809f0111085e23b85f3030a1a9a06ac21701a92026008821104a620222e6c2b71061087e188808901020d3a0d4c8490b9a087a002c00503511a7e002869e81ff001407f4477800a11da0f4c00503d1)) (q (ReplayFast.packedGroup 6 0xac43ca832b1409048615e80c702e901de06382bd0196030c39c825303760c7c3d982f5046608ec500820d0426052436f8121098101ce22c86450bb601cc18c80770bdd01ce165807302d10b2e22c86450bb607a62a885ee80e7116432280730772176c2f7852711bd01ce17182f105de0b5c039840d0916116432285db17362a1c3a187470a46149c37387050f9e2bfc0f487aa82d3196413c835080e701cc419807500ef149c41640758c8a176c625407380ea01cc2ed8459150e270c475407580e6176c32c89db150e205a039c5230a5a149c46482a703a6305c4998adf04ee237c57a8099040e0704394404980e601d403b83a907560eb444e80490bb605a422c85e30a4e21e20e6c189011105a602485db07ca0f9c44e8169114211245bb83ad00e601dc1d483ab00ea0dd437a41698092176c0e684b9116a05a43a986cf00920eb4039807707520eac03a85db059507360e68889075a01cc03b83a9075601d444e80490bb611741878878839b07344118373056221521b9c1cd104611ac02485db06fa0eb41d583a900ee01d403981fb056a1f9c1b9876f116a05a43a983758d9e0b2e165887886e70df44ed8806839f11ac02c819b021e0d5406f891e839b11ac1be8acb039a1f9c0e787a1057a21540fd82f3915220945d141fb880a067400c41f58372074c5028c23104a247c02b81fe839f038461089890d6907361d683ab075201dc03a807310f201242ed837d05961c5c3a88169100e22d415d885502c30bbc4924049913a22c44538049115a190c3f785370e461cac377870502c226640fa83eb0b8a1dec407836b03f622220b0c89d075a0eac1d4807700ea01cc221844908ba160c4448381086e0eb4039807700ea0ea41d5889d0892160c22c88a7009222b429b88b10ad21dec25c8393116901261be889d075a0eac1d4807700ea01cc02484430892116422e858311120e042a484030a060e945ec83d707b213ac27985b70b8212ec3684049914e22741f283e3039a222429e836b07221b2c3a58049116a17640b4404987c6229c0e688890a7a22741b583e507221b2c37781f502c201241e783ff090a073a0fac89d07ce22842ee8886839f0df425c84bf0f7e1b0a0e6c16106fa227445883e707d20ff420183eb0dfe1bbc3a5874111fe307c38e87a911690586453889d116205841b981cd03ea2224286853f0fce0bcc45a862f0be205a40e78755073a1c141f542f386fa0bcc2c941f5839a0dcc453837d113a22c41f283e30a7a0dac1c88a030d96191c31786ef0e96215445a81f5090a25443f341cd86e6229c1be889d07ca0f8c2e285d90e8222d444484850a7a0dac0e68b0886e70124453837d113a0f941f185230a92152c44487e706d60e441e786cb0d9a1bbc3a586d503ea17142e385d90ef62c2420d88b50aca120c24284ef0b7a1fa431441f59162227450182bf11fe05a432387a1056a22d442a867b10450586024837d116222741d683ab075201dc03a807307ca0f8c1b283cf03ea148c2a4888906e60dd41c883d707b200b436586cd100e1bbc3a586d502c21d6c24a841b0846171c05c88ff02d21e8445a846d082f12e427543cf91622274245864507d61c0436a8a7308460b5c54741f586ca0df40fa837317b2105c1e785bf0a0211c43d082bd10aa09cc403450186fa22741f383e5074a0e0445085dd081a2ddc37886f30daa1d4420d8169090622d427584f3096e1fa42c886c2879f227445884850aba0f3a20bc37d113a22c42db87f30aee0f3e45a86c30c5e17c40e784b503f70e04235843683eb229c1be889d11620f5c1ec85b70b8212142c588b50c5e17c42ec81cf1406222423585008093229c1be889d11620f9c1f481af082e22240fa88ad00921524017837718060f5c1e787f30b6e170445a858b0c5e17c42ec86110eaa1c142c081cf07d631041c0846b0fce07ec31e458186fa227422184590a0313cc47e84ea83eb22c444e86430fde15a429b87250e16243c4df850114f210642c04049914e06bc20b8889113a22c428187410a1a14fc3f381f508060fac37f86ef0e9623fc0b48381009222d20fac8a7035e105c44485030e82143429f87e70a920df444e83e70ec2221c379875102d222d42c981f511d11d8645381af082e222428187410a1a14fc3f383810c2e1e8415b88f310451d062a483ad07560ea403b807500e617642ee88b50b060e043b045038a9222741d683ab075201dc03a80730892116428185828a1b178c201850c8bc72974458450d8a920df4458889d07ce0e7444386f30ea217bc0b48647116a2154242859304d20c7425e8628873b0e04235839c8a070e0423584030739105e458889d07ca0f8c22e853d06d60e4436686d50e16284c2828503082e171420d85ff14050df61d683ab075201dc03a807310f222742f184590e82195c45683ad00e601dc03a83a9075611242c184b90f9a215422e88890a1a11843d084430c5a14dc1be838105622b2441147418f9a21543a088b48f9b0eb4039807707520eac03a862d113a178c22c865d115a1174444850d0cb622d40b487530dae1fbc43c45e38c5a0eb41d583a900ee01d403987d10f9a178c42147cd8fa21f3444488b1113a0fac37f86ef0e9623fc0b488b510ba215415e82b10f42208c50580e108de187c21d485d8fa2227445883eb0dfe) (ReplayFast.packedGroup 6 0xaec3f58583057a209c55987a487b7138c0c286c114b90c3e2a5830e87b306f4187c7eb061e0ad441343d791820edc089800f029a16e42e083d507a72abc11b414d918209bc139814c860322f429e8c61111a09bc51341618d8217ba089c113118504be17789b0822704bc42c82ef022605843d2888b12620c6c1308350845705b44134161822604bc42c82b702c2209a089c8bd022623040978859001e20fc1e082dd0f920854413816d05de0c040c6822b06ad0f0646285d905de003c41f85f70a4a1d8c39e86b107821e943c683d3104e0a0418182b5058a1fac10481bd13b609ac5d38ab512f10f4e17781690336065c26682848783231432182b7057e115452288270fd622e41dacbc10f0d04be0978113117a0ed41db83dd07a6230429b82b1104e098c22183c111720ecc36084168767110c4fd8c211416093406080c90e9a0ecc0ef85530c450f06221845514be0aec3d284f30fd6066455943b5822623043258217117a1dc42ae82b1104e188c31281710f46098c22183b3117213142ee845513421e9444686110332101425084f28767110c25c86c113f6308406080c90e9a074c62e42638562209c3258abd0576265415e87eb1172273c3d24217876a0f042ba41138226209c10b88c502c221640898827042e231445e8c5d0c8e16440de826f057a1e941ec80410a9616a444685db097e268445c4217801e098c09a830f0fd6085c1acc26f037a0bbc1b9885713b60044412831513e50c3e15d82bf10b21e94177837284c71f2410a8217815a216210ac2f5061d044e08982b50fd5044e08988c504de160a089c59102260adc3d2803710b2066c5a941b587022a32089c00f107e044c3e4892702db0adc3d241138c5e0c0c2ef8281026a0b74523849f07b61cf4089874b15221294240400f801e216410b87a5001e21640b682b7104d05b618682e908ee0d4433286a6801f003c097414d82621faa007c00f0c4e0c4c19183b280db098c2de400f801e05340368c1d076505360978858801f05b417488c3001e0b3a024c189033a0222007c16d001e231418688270bca0c4404581710d4e0be425282e910de17c423b89b3029a06d40b988bd0f4a131c3198a610f9211e43a78755091e243c382894f0c06018426984650ad215b4024416d88fe05b410a84c7025e2164353814c842b01b431e412f918a02b615e803680db188417482cf02da2b6c30d835910b201b40e1874d015e19aa036c2e9059e11fc16682150ee205b4107808900d22b6c056812f0e9a01b4441864107ae2aea056c2e9059e02b4148466b8552199e15888268c830ba40368b5907ba1d340e1823a86b30ba435383588c7b189460e8827062626c2308c2bb057a178e3f589270f49164e20183a489c71dbc32e827309c60d522c8c5730ae21dc2271c2730cba0624044858f011a12dc2718a9d0b7a15cc3b8458b8812110c00c84f3097212dc45c84a108aa114c03487a5103e22322c1c2b1056e21643d282ef01ed160612480888aef153c3c443d993a2081a129c5c10c3a16ea113c1990031054613385be829b0b9423b8351033a0c42036c25305da220c0a8814d00da1d340e189d700d6047c2bb8581047608c41ec820f044e026404445818fd23004481457785da1dc43b98ac10fd208c20a6c253029a054c0918c668a1b115445c4151824e0542098c2bb10b104962ee850d11a2066407086aa810b04c404282bf0f66238c09282bb10ce066c2868c410c5a2b3c52183728a1b1774468846d0a1904960988085057e1ecc2218125118a11244688c3d0adf03840cd810f02ff01544128a0a824b226c22e88c4810b1914042812508b22312098c2b51069049662088e2810b0afc3d985db0bba286446880e10576219c1428813010a03240238108810b17744688a1901c2176c4628a0b062e2e24042889b116e27ec2e1864503d6200c06080b1024a04c451f81c502fe238a092c8850f1604945e5841111c5143650c89fb01c230845ed80c11005140e5a988188a031b1c39040498092199a260c0490cd500d6024803482f701240bd425d80920972208c04908210fae024856e875f01241d743e980921b4a1f3c0490db10f96024868287c7012433f4079809201e2019c04900650f3e15582a9062a069e0d381e4875b0ffc27943ab8c6e2ee21d4c2b70fb50e760ce8824872717645dc437d810621ea1bac9cb0ffd0dce4c18856842710141cf412184a6245c1a78317104a019c11882130aea0ed41ee8120861f228c0b4c35306ae0c5c3534077818e01dc5c841218266053a03bc0c700ee1e641e580c301961cd442f88650242190c2308abd05ea048429b88650c86167412981bb03aa2b640d6820d10d617642ee85df10ce216c40e88dd184624cc12f89e90982019c04c8575076a0f744fe412184a62194230895910c604840b488670c5e1764553889505970adc40e416985ea06ec5708bab120e094c47885db150a2a1c25b82b7103a305c0e98c230c4608042d484c082432194090886711e2195c2ed8a85150d04860dd860d056e20740e9869c80ef031c1e582bd0f6201dc2b280c7057a032c061873904a61e5c05981750bee0b6c15e831f0f66191c30287430dce1c3443e81d3140a251461187a30c821eac4f48bc300ae1e7a03bc0c7057a032c0618739063e1ecc03b812104be))))) (q (q (q (ReplayFast.packedGroup 6 0x1084213435984e2019411d42b98c8a20aa004c3c7001102be29388dc8013063c00487b310ce02bc17888c5114a22cc47788e30c5a21342fb8a1d147e02cc58e80c3128a07d450281d305e6226c1a4834b03fe0dac0498a21057219740908818815f219c4778359031e0c3446a82e3001227e41f682a703ae26bc5ef80af180e1c9c10c802705210d6643387d7109a2f2c1e9818f07aa23b432e835910310f562fb881900121ecc52a88c511c602cc24a84610ad21d8c2e38a3287a700243d983d30c922314471845b16ba171c3b143d391da063c00487b308ce0f4c44d83d511a20f5c0ed854b1436301c5d643d7905e14cc52e43d5913619142ee89a111c50f4e00487b308ce063c4d2882f14ba149c47143c780120f1a0c7c83500120adc3d940b78cba2d4a012c459157900261e988c507aa226c02c83db0886112422c88d1016e18b423b854f08ca100c1d28381031e002401784170049063e6018377076e1db205bc8ef07aa226c47183fd118a0f5444d805907b6110c22c818f0fae125405b88510c16213416b82df10ce206452a804104d6172c40482170d0902de46283db089223441ea889b08860f5c22c805907a6238c39e8743121a1c3405b80c10b96301c20b88350562219c0cd810f01be247c5f281ff0a9a071c0e884f50a22022427f8379080a2d521edc3d51136238c1ed847108de234423c899507e10f6e1e983d70bde0f6c23b44798c8a23ba0c7c0c7031d11de56788ee88cb153c20183a6882f1654070865f0d550ff62b483f191da0f6e020881887af016429188e30a4e14dc47683d107a60f5c0ea85cb176604441ecc65f01110f5e471853711da149c291805904060814603826701822eca1e8c1d9135102de02c846f021a038441a82b107a2219a00ec45d0a7a0dac27f8bc30a0a13dc2e884f9003a02dc20d8671090e124c1f343d5918a238c29e83d3177218b41ea886711de2b3c322819b0a050f561e988e30a7a23145dc864711dd0f4e2ed85dd1432076c4fd88d087a3295440c43c1818203644d543b383260222125c5330495073623581cc831f063c088430f896e25c20e6c403097207ec04681cd00310c0613d82f684c7153c13c897c849712e43298bba801f003c405408186a20d4c040891e846f0b8c1898112844f0be41a28343021e0444067828b177e0a8201ec6c1089e00f210ac31d0ede247c0ce835682db20940ce80048263045c08c84c082270d441a98189123d00f650588b8801f230c01e800f022604c41778215095a0d641b98b290fd504c60988858829b06f40ed854b04de0802098c647022600f42b2814d111a0aec3f584ad0c220af4098414d829a3174089803d0aca003c0de84ad04de153c49a82330b72080404181ab15b905360a688c105ea191c089803d0aca0aec15e87eb02da1e92098c1310f49053659f803c8227209c158885905de00f42b282b5022504be317861282271fac0de89db04d609641ab403d8226003c41f88c30bee00f442c82db0c8e181439e874b025e191c46082b1104e003c41f82bb057a1fac3d281bd029a2af431f8443118a2acc13680530d7e07fc63a874d01922534086824b05461892097c8c3007a21643238113025e1fac30882bd05621e94413816d80822234098c131006e2312098c26f02622acc2ed85330bde118c0cc858a82631214423412f826200f601e88c302260bbc09788c1046e1fac0b6862f118a0614594416d825e230413982ef06ae089c089803d025e230411b827305de230c007883f0bee1f2416e86050e7a1d0c358870d06a20be412c81c318c205b404a806e84b308ec1198095060108de13982ef037a295411d8b53004e02540a3806e825f230c177800f107e04bc13586a70fd60ad4413821502d21f245f488bd05ba0f02097c8c305de003c41f835106ae04bc16e87c9044f08540c6822a825f0be4089812f1186190c177800f107e17dc302873d0e861ac4386816d012a1dbc1e088bc82db08ec11b81af041222f42e982c4807b230c007883f0bee044c1db803d0c8604bc11383f307aa05b43e482dd0b4e095412c885905de244411b824906a1096641f85f70c86181439e874b04aa096415887eb104e06f40a682350c7e27fc15e88c503fe27443d2416d84c60bd411383d107aa0854413816d018e283a113c2270f920c3c41382b5056e178a187c2270f920854131c61110b1089e089803d11860edc007883f026a0b74113885905de098c3f582b5104e0c3c0b488bd0d4e2fa41e0430f876e0d4418a8b0d10490c060b2858084c70bbc0de89db04d608cc1ab824907e20872113c00f107e230c2fb803d0c860b74302873d0e9604bc2ce83b70562209c15d87eb029a2af431f82bd118a1e941d98ab3117201a41368a7d14be06620a6c1bd03b6308c49f854d117a22341318453148a22e44fd87a4825f14dc45e403d9186044c460803d05ea0bbc3e4885907a604bc2918300825f230c17788590c8e2304089812f029a209c2e0830f0bb60aec2f787eb057a110c2a787a5006e22f444688c51342118c55988b90972089a1e9c3f307fa0ffc1c58463111900f646083b71186044c00783d70a4605341e985bd07fa0f541ff888d0476244411b864508c600f41248993166223121e9c523076e003c461811307a601a41ec8233061e176c47c83db10b2) (q (ReplayFast.packedGroup 6 0x226217ec1f901fe099400282b3055a043c22182a90686081c29185e70d2a238217bc1f901fe099400282b305ce0ab4087844305520d0c10385230bce231434a88c283f30a6413280ff00a607e44b142a580b211c4087429d85660ab407f8265000a0b5c17382a505fa01640878443053a0d5413c88ed11820574475429d8bce20941a182f718720a744e242fd884a0ab413282fd104a014c239810e85fb0ab414c826501fe27d41aa89e503f211cc5da42ad8532075c07f82fc853303fc13280050532247c1a182ac85fb037415189f501110a9613282e701fe0acc152829906aa2094151805305fa043a152c0ff04ca001417382b3123e0d0c06e82a503f22ed417ec4430a5a167414e85e70bdd099613283f685cf03fc559831913e903fe15985db01fe0d340eb835b0c5a0efc17e80dd01f2247c1038523145e03fc1a681d706b60bf407c80dd123e081c291808901b20acc1df8425070e074c1e4888d0e9a00b41cf8405089e0b9a1e4c5db0c5a266a17ec0ff069a075c49882fd021d0efe1df80ff069a075c1ad893103a60acc1e4810f176a0364070891f01120e1c447873317ca00b429188b9073e101422c82e68793016402982f3111d0efe15985db01fe0d340eb89310c5a14cc1df810f00a60bcc1c643bf856614cc2ed862d01c20e365dc88b886b724c428e894902150d364b081ff05fb014c41286c88203129461340ff81fe110c31682b30bb604041a682fd069d0d3613b83490d910bf6576882482030d3417e8207020204144d542fd8a460bf4159430b95022302184c49515dd0bf622182e78c5a25da159c1db10e60acc4b381fe856721cc45d81db050a01f446a83c1037207044fd831905650b8631b88e285670efc2cc86fc853b193c31c88ec853307fc1fb805312c50a562ed85dd03b627ec466421d8332061c044421b8332101400c417b83aa1ab209cc0f5026f0adc3c740f58faa0ac415a87bd0f6a03d406480c10e5e06e43e484490c5e1f3c1e9899504f21f4a07ac7bd14aa1eda068c4711585023e076803680ff0f9c35982e080f3086c185830305fa0be4254844f0c7218342ef813700f203d41ed840d056e0a5414e83ed164e1bc437786ff0bde023c03f87b0811f1b542f8848b0cfa023c2688697056501fe432884b0faa063403f408181a21ef203cc21b06060bf417c84a9089e18e4306829d00f212341f68b2702721bbc432884b0dfe0b8c04084d1099605cc1f8407984360a7409b83090616177c46184a9089e18e42f8848f00f21bfc38086ef0e96243c2168c1f0c0617bc2ac859f0a160d6c280858480f3123c254844f0c72023c26780790dde1d2c2168c1f13a600e203cc5f10e7a17bc30185a107920fe436d877500f104de2278639026e08740bd8139891e17c4254840d02ba2f9c37186ff0271087609b821b06060bf417c84a9089e18e42ef886510960b8c0bd848d07ae23ac14e83ed164e0fc43778173162105ee31c85df134222f209bc5df026e1f543e7853d043a1f2209bc17b04360a641c682e70c1e0c0c17e80f505f20ff41f8818d04360c2418582fd0952113c31c82b70eae1e943d8840d026d0ff615a83ed0fd505ee10d8299071a0b9c307821b05fa21943b58309061612a4227863902f621621c6c29904360c0c17e80f505f212a422786390c1a177c3aa86f70e0a17bc15a829d164e10b41c684d502e61fac1f88663001d0fc613c834e85cf086c18182fd01ea0be425485df183e219442587d5059e047c13488ab056e1ec214cc21b06060a64424860d09960a6410d82fd10c60c0c07a82f901021f8a14cc5df07ad03d614c82e301e90a66592883684cb0994498417b881a03bc09bc15d17ce122c37186ff1472023c268813702f501fe03f834f04f2132a047c08f09a1086e14c821b089e18e42ef85ef0a4e22f214cc44f0c72177c2f7821b0a4e0a642f888e08533103410d84a90c72177c4de874f0eaa1bdc59389d50532142433e421b856a0adc10d85f10bfa1fdc3d889eb1095086e10d83db081a177c254844f0c7226f45f3874f0eaa1b8c37f86f70bde2c9c4ea82990cfa0b9c206844d0d760aca173c48b1132268447042b3883a106c26784fb078a0aca10dc3db081a177c158844f0c720fb410d885f05ce21921f6c40d056a113c31c85df0fe21fdc173c5f109162f9c371873d08360b9c2f7421b87b610342ef82b7089e18e42f7821b0f561ec42f8848b17ce1b8c39e841b05cf13f4301421b8a9a0f6c22786390c1a016410d82e70de61d44298853b132a2382173c4a90c1a2c9c4ea80cf06f2147c3ac81d903aa24c408480c101920efa10dc05907b612a422786390bbe09e42cb82e7139a24c40e3828f0212033c593821b0b920a821edc5df056a0adc31c860d0f4a003c3f588bd09962684446804110150f5e22786390d79023e04784ce87ab19740cd835482db09e40b6865d06a10876224869482db19740b640118f6a0f5c52a83d50faa1f24008821d018202ac3c78b3d08c21a543eb401185de29540de801103a6262407c80dd086908761778a55037a1cbc064826b0042009c43481ff0462075c2f6855f135e08721ebc5d90bb61f5c18c88d487ab1f3c0de89b90a4e05343e943d38bbe0adc2f7878f0a4614f45f287c2844308843dc43c783b630d204bc09701260e8205dc0bb06de) (ReplayFast.packedGroup 6 0x1ff42ec85fd000a0d0c1a38b3b08e6205c42885ef0e7a1d2c3098579098220544dc85450fb1130629185bf080e027440282070a8e1f62002c0af04ba0c6440c8317062a128400280af0632206441281970f26130440a82bf099a1f62260c5d91246205a002c0af04ba0c5418b8319103212842ec84c1000a02bc12e8315062e0c6440c84a10bb2132c40884cd18821f62266c0af063220642ec8317126a11a62348804898302bc12e831910321764260865d102e13164918814898302bc12e8315062e0c6440c84a10bb200161ab800504d21f6425fcb231029128631686370c722054024848784d20d5a12ec25d090e109e609829087af251c1a8433982c6022217fc18904d1091e33c889f048e30d212ec817090e0a44153881107ae09743db80cb0e3228140ef87d90bb6310212ec817090e0f5c40882910166202c24a82ff103217642f88427101a1034566825d05ba1e4c19c87fc884f02bc40b8487052202cc408880b05fe20642ec813507ae0a9c5058ad30f261da43fe8b470ec60afc21381a484bb202c5ae87fd04ba17ba17fc3d7101602bc492865b0cb220542b4853703f217bc40685c30b8e19ec17f879287af02bc316862f07ad121e0578817090e1e4c07f8a0b0fb220342ee84930c5e190c3228819102a127e1ea8ba904d1124e2f7853f1021121e24388d508ed121e057881707722054243827908ed121e057881710160ee440a8487103211dc240c29300e61202243c5db015e205c17187fd10162cec31782bf0bde2d743ec85230a6610341038805101a015c1794481982e0f4a234c0af01fe1e4c23484810bdd115605780ff0f2611cc18c88190bb2203422a85ef08fe2014240c53d102111fe2918825071a30e4293895488f31e4c23bc2bf0fb111ce057831908b72064226c62f102d0e360ed854d071910b632e857684bb02bc29f852708590246048825c886b247c1e4442d878e1f62210c44910190ff60e38af103b50fe62ee864713410fde0ef85490d5905ee2a6817a815f202c0578420879711c415640af87f20f2c3ff83fd015e11c41fb85dd051e205c5e888110c8e036462083bc815f205c15d87d9077a023c4aa80d9015e297a1fec3f907961ffc15e8037102e20644088647175210b404783fc885b17744ca8c41084f205449a87d887f311641fc44218ffe0ff440287ff13961ffc40b86470796023c2ee88191566014c5dc89a10a4614cc4aa85ea87fb0aec3ec43f788e2203404783f687f30f2c3ff844308921174406808f100a0fde50589fb02920ab21f6c44908ba1e4c406856f10090f6e0bc865487af249440c4085810a23ba1e4c65b07910f4e32e83c980920d521e0cb6b0a490efe0bb868d0f8d0e3618b8825123e2992116c26f0cba05b411685c0853b153c14e42b38886113c159435f805a04421adc26f1399000e1438002869b14dc408430b91d212142a483830a410bde2368c208593022424e81990426043c1bc835e855b0a8c1268089093a0ab20a4c0ed006e2ea451440718332014c052811100e205242794265880a0992161c63b13410a7602c84710b250a663268b330cd9040e16185cf0591023e04780e1020611bc14c837f11b90a6604780e108820bf414e80ff0532003c30f86628533023c081846f01c20a6408688dc85330a6404789cb01c2110446e80090bb6092a081c08f142e0c2c04782f701c23084081898918ea0d8a185c08f0192308217bc29d011e0384087805900a627ec0eb81db05ee022217ec29d011e038423689fb03ae076c15986ab01120a9417bc17106fe2b22159c053055b0664087429d9416023a14cc08f01c2262407f88dd082630842ed844308da11bc0548a5d10c9023e14c8523011e23342a5854f111e176c1c680ff10b6191c467408f901a0a740ed808f077627445598c2315ce27a4399429d8b3a0a64291808f0bb60e1402c8ba913d230ec467808f156622e4543819901a10a660478ab300a62034136898c811f03fc42d808f11a1043605485db05320364060889907760aa405881d702d60224029810c853303fc4298299112e0ab444d86510152176c14e85ee855b03fc42989cb11190a76221829d111e232c25c845911190a76224888c853320e414c829d01921c1c0e98a52853b03fc42980a90bb603b44468037113200243238ab3021a03844cd888e821b0434084844314ba066214cc0ff10a603b40298ab3006e226a07fc3c101fd0996204838481ff24b407f41f9889e193c4ca407180e213ca0aec15d11c103fe14c82ad04ca07e4087844305660a7417b80ff0d3e2a0444b40ff853a0acc14c80ff04ca0ab40fc810f08862a0446642f7853a0acc2ed829901fe14cc17b88cd0c6e0e3217bc2b3053a0a6413282ad03f2043c221846d061618e4173c5330bb62ee214ec2b30bb60a6407f8265055a07e408782e711a223b4236852d05390a6607f8265055a07e408782e7056609e41038523105e0a64468846d053b231454388ee85330acc1738265055a07e40878279040e148c41784430c320acc1738265055a07e408780ff04f2081c291882f088611b434a88ce81ff099415681f9021202cc14c81c705ce0acc14e82a505ee03fc44d841f11c503fe17b81f901fe099400282b305320ab4084810f08860a7415282a90686081c29185e70166071c17e841f0d2a))) (q (q (ReplayFast.packedGroup 6 0x18e2f7873d0dde025a015c811066a003405980050ff618b4322862f0c86206440a8959012208dc3fe82810bee018c05c8793033600ac06880ae80c71edc59d891c80572064408800d016600143fd819b01ee0f540688b3b0ede20140d28495081214745a7846d0aca20342e0840d053e152a006c0050ff6177c006802b00c619142458bc70de217bc15b82b10f26025e3ff852303d600143fd85df102214dc29e8527102a25644028059139a0f441de89310182035c0848089019e036c2038159101a00a4538809681230b5c32d823702261ff43b782dd16d21eda046c5a50122168a031c063102a190c00287fb0bbe0d342f7406380c620641ba8063103217c4317802b001a00143fd85df100209e432e808d06aa0d5c17c82d705c62cec4ef840b06121ff424a873d0e861d3c140833f05aa28cc2f786b10dce15e4206852313ba0c1421185bf0ab612cc20186f9100a0d9c1f4408d800a07143fd4063800a1fec0468063038b066c07dc2b70f25018e015808d04f2018c406840d0cae00341aa835706260b5c59d8c110ff9023600280710ff5018e00287fb00c601c615887fe80c7195c25c802b000a1fec13c808d00920adc1aa87930ede11b42048070805700143fd8023856a1f62006c00d0ad22042006c00d0ace2042006c0630c5e205401587930aca00143fd85df10020ad415887d90ffe2564006865d033610b44d98357100a1ff416b8b3b081621443a185ef0dce14f401183ea801b00143fd80630c5e00ac3c985df1002003400287fb00f220342f8862f0bbe1b8c3a585ef0a46204429e8527100a11bc3c040af8a7a2012031c81500561e4c00287fb1032018c32280af0dce1d0c15a82b10fb21ffc4ac865901ee26cc16b866d0ff902be0318645000a1fec2ef8801001b00340118c4507d613f42f740639032205432b802b0f26159400287fb056a0ac43ec87ff12b208dc0cd842d06aa1ff43b782810bee10242e08071102206942a5846d0dd62032015c005056e1fea011c4910799001601584730046201412e8005015e151c29e8062815f03ec40c85d9004620145dc880a805703ec40c85d90046201440580af00561e4c07f87d90a8e2ee407d845a805703ec40c802b089a008c12e880b015e2cec17187fd102e06945a3402b81f620642ec802b0046201440580af01ba20542a183aa81f700ac057831904ba205c07d8793038a090426240fb815e0c6459e802b0cb60a9c1eb8b3b1016205c24a825d000a02e407d895508ed03ee011880504ba00140d7880b06d6108c15f86e90fb2242c07d81da84830c6424f402b8046201440580af0056206418c82a7167a205c12083d71022196401d8814848302bc01588190632205c12087930046201440582e316761ff422f82bf102a1f6413c848111a909060118805005620640578319038a02bc07f87d90a8e2eec3228816838b1774505880c80c725543ec402b805618e42ec802308d100ae31c85d90481008e05781c50f2603fc3ec8023101a018c408853f005509063ec825d0925079629a85ee838b008c40681c500c60974002847711aa2554293802b94be205a011c1c504ba001456f8b490e3200ac011824103ca1e4a120c46f1455079615f81c515be09741de8004838b018c12e8005015e0c5418b81c50482028c3c982bf0fb20ef41c681b903ca286a051c931014509060578319103218e42ec830d0ffa0be412e880d15f61d3c487828b0bde0d0c22a87930fb20dcc2a28814838b018c0578319103218e42ec825d038a115424987d8838b02bc1a583191032018c31c85d9062e0c5412e80a308f211fc2f740a3893a1652031c25d015e028c3c9828f06322064031865d04822052031c0af051e0c6440c8825080a0c54024806308d6028c3c9825d03f613cc23d81c5150220541318476838b071405741e5815e0c6440c8825062a097454081e506022052147c06315be028c3c9825d000a0afc1de406381461e4c031828f06860b5c378880b101a103412e8005015e0cd459d82ff05c61b9c40b87fd0e8612542fb8b5d133a182431686431032159440a8b3d165a100c5a480cf0fe62c9c252808d079225640f2428f901a0a3c1a1c45508ed0a3e05780dd102a0a3c3218816851f09744ca881080c72034051879304ba00141a1828f00c50d0e36a82ff901602bc59d8ad7102d0a2e40580af061a1ff459d847310a2205a031c0a3015e018c18a831700920a2c40a865d090d0a2e057831910321e4c12e8241950207161c6847680c71b544068793015e037440a81c5103218dc03141c5901602bc32d881706a62b5c0ca87b681bb19741a982ff06a1018e40b890f0daa20343c9880b015e2b5c3db8195069e09543db85f10b3a097400280af102215a45728b49054e180c46a81c50482120c1be80628147097405780ff08e215bc0cd87d9101a177406e828b0146197425f42c9881a11c403e80550592245408840a3833611c42b7835306ae0c6418b88250146086c22384f2851702bc316835306320c5418b84a11031037605784710ade20342ee819b04ba00141a180dd00aa0a2c08840dd8c5a097400280af104a0d5414588170216190c06e826910290d0e05780ff0fb20974002828b022217bc02a85350509097640580af0886118422c83ec800b202c057825d05f20c6418688251032) (ReplayFast.packedGroup 6 0xc0422c88eb0aa22972180c295048e044a178c3010bb6230414a883105e20c1c4758a870263196c0984307852a03fc3d7846105fd0c0642488c1052a20c407f87af11be076c46a8b2d071a225c1b5846102421f4c4758263168d04c618c8c170262189a17fc2630bdd0bc64f8855105930e3446a4295909204843e9886305b20b243298179015a230447584f111da0af424684590bee291c4a187af05621d2425288310d72189c14a85ef05f228d412a834085ab06f400242c990c6212416480ad11d90b2609087d311d62fd446f88c1057a21443d7873d0e861bbc37382b11062023c14a8ba9182e2acc22489a1043a0b2444b412185aa1ebc09082bd10c5048617f82d50f5e0bc409084cb114a1732090c19505e20cd416a87af000a256452a81bd145a030c09085cc85ff0b543d782bd10c60bfc18c85cc85ff0bfc16a87af057a218c1788959069d0bfe16a87af05fe218c44f8c170b990bfe16a82bd0f5d019e033800485cb037c15242d5924e001214fc0db02150a3e1bf843c85172bdc5fb420f841e001213fc0c114a909de0ff820100b20e12118c231000906fe0df800484eb207404787de84e717e45a042378336196c11b426b833608da131cacf11d509760cd80b7816e0012123c2ef0009085615a87908227196c10a8112848700140b48189033a1a9c0fbc82506a1070e18f8798833f21f43cc4175874e11ac1c3413f83b615345e940e58ae60012025c7b10bb617643d9804b0f5e12142ee87a70b861e9402d879f08ba04fc3cc8319054e19640fb82a91252039425283d702e619142458c28827f176c02587af0bb21ecc3bb817482572a9400240e58cae12e4314405b8a921d9a025c5dd0f4e17643d9804b0f3e016c25c87b10f4a00ec3d5405b8f62016c3d285d90f660c8c3cb83190f320b6c025879f0b8a170c3d5837106d604fa02dc5d90f6618ac2ed88d50f2217743d385d90f66161c07282bb0f3222a400285dd0f4e2b7c2ed85d90f6626ec39c88d502560bbc0e188750522016c0cf40e58bb21ecc2ed858711aa1e440728b850f32012411bc88b0009039632d8b208097176c072824303c217643d985dd0f4e04ac123804b0f0608dc073404b83c20e04235843f0546039c315804b080a144c1d242478bb6039412181e10bb21ecc2ee87a7025612e42618089046f012c0cfc64f0b8e170c3d887a50d821eac24585690c061d0c373870d1472106c53b80b306ca00140d7819e81cb17743d385db0bb21ecc11b82470e72039459e8b90848f17743d385db0bb21ecc11b89bb1721090e2ec87b3165a17743d385db046e2e42120c1c3000908de1c081db02f6153407a823f14362f4c6178738825704ac3d785370f5504ae2ee87a70bb604ac1c0879f0a7a1eaa095c5d90f66176c47287ab0a7e1e4206ac12b01aa022210fc5db1309063e201818e80db01b4002417d87ca1a640be420588f600620fdc5f10c6605dc2548451179d073600a800b00260d8a0e2c2bd0f5506ce15e87a6834b11141d8418f843a00620c1c281060627720acc48b0c0504fe3818742826312f421a412d84e60012094c2e5000903de1f181b30cd103d63d182a681a30e9402283a301420d7a057c2750009025e172830680e30d4c1ab8ab502de090c04440118f9e1f5459d81eb00e21ee4008800480e304dc3e485df0a6e0b0454380710123295400240718bbe190c29b80c101921cbc0dc807117721f0a038c19b05260164152807100f6037c3ae87cb0cb603d40c74071923e0d5c0ff834f0cb6288a031c26b000900ae098813e8047060c1d9400d848e0c344af4005800a201440b802b1015001640588170122001423780ae800b0344405881700c61ffc04b800d08c21e4c0cd80f705ae00143fd80710f6e0b743fe85f306a60c4413b802280e3018c3ff809700e103460688817012e202a068c0630ffe00143fd865b0cba205c40c881501a204a42a68022825300143fd82b510221f6403187ff000a1fec15b80710f261edc0cd8059021e036c06f83bd123e202c0ff84950bf5034603187ff000a1fec15a87d9056e1e4c0cd805901a20a9406080df077a041e48f820681f7076452b40f79016018c3ff88170056003404b8805088611842248793101a066c07b88190cb6073425c81fb0ede073c1aa827f0c5103de03187ff1016205c04b800d08c21e4c0cd8449101a110c0158805000a1fec07b88150cba100c2798019096a098c01140f780c61ffc4058817012e0034230879303361124406802b100a00143fd82b50fb2016406882a50182032406f83bd0e32247c0ff81c703aa0f0440840d78bbe2eea057c00501f61fea04bc45900190246210800c80e3202c0ca80050ff600342308793018e03440114063800a0ac43fd402b88ba003600287fb004600143fd8071000a1fec2ef8811005626640158811066a00143fd881512b2018c3db8b3b001a2e9c07d400d8f6e003405980050ff6177c32e8659103201e4406882b100a175c07d4063866a256440a81eb001a02cc00287fb01721e4c048881900c60b8c4d982910cba0ef403c812d101a036c36280b10622087c09483f1059a165c26383c311ce2a6c083820480c7003405c879300560cd400287fb0bbe1ff403188508123003405c8793092a0cd44ac8815005600143fd85df0cb203dc4d982d71736)) (q (ReplayFast.packedGroup 6 0x4c401f81c10f7a0aec3da808f03f21f3a0e0c1a30f7207042ec85dd0fae19ec3e541c1807e068c3dc80ff0f6a15140988459044a1f520d1c1310faa00fc2ef894b0f9d04c60d187d702621ee415882b70f7a08dc3c7413183461f5c0e0878f057a0afc3de81310f6907060d187d70faa00fc11b87bd05761ed417e84490bba1d8c3e741a38faa00fc32189cb0bb21ef428387c303461ee43e785370a3617bc3c78443089215bc3e541a3807e0ad4008c0110f6904e62a6805902f618c4480403f807e1ef415e878f00e61f4c0d187b513961f5c579854b03b6244c559403f80e61f4c0d187b50a961f5413c803f0fae121432c85bf13260c643b787b90812101c2ef8a870f8614f43e7403f83461ed43e98073007e1ee409c87cb03ca1e3c0e0819b08da271c026872f01820a7a026c0c9009a04420e0c1a30f6a07943c7803f0f7204e43e580730bb21f543e982790a96271c3e78a870a7a1f0c02c89cd0c6211bc0e0890083cb0d9c01fc1a30f6a1f4c13c80730a9603fc0ed89a5182a1f0c01f820100ba08fc11685d90faa18bc41587ce83471f4c3ea807305760afc15a87bd0f1e1ee4142827d032e2bd43eb862f0bb2091c1b987cf062219720c2c19b04c504de0e4857680e71f5409b845900e61ef43238184826f04dc3e581a30a4e1f3a0d1c0730f7a11243238976826f01cc3de86470bb604dc55b87c2826f01cc3de82bd0f1e1094579808f0292282c1e589fa80e7068c09b87d500e617c431785db16761f3c2938a87033602dc3e989770886112422e87cb0f8615bc3dc82b50f6a09b403182d504ee0be40e384c9083219ba0d1c78f08c21f54039862f030b176c33b87ce826f091c3ea81370fa615a43e741378f9e04dc3c784610faa23ec03941378aca1f54039862f0bb61f3c2938301025a04dc060872f0376088c1068931189602da09bc30101220a443da81bb0e5e0fbc1b1407380e61e3c3eb813708b21f543228b3b030a2af40d140738fae04dc22c87d50c8a176c15b807303ca1ed209bc65b026e1ee418c8b2d167a091c1eb4137846e04da1b3c2b70f710d8e15a87b886bf04b41a885b305050d6e4d682628237046c34783e2823b14a427a841f171e04720aec15d11c50d660478828869b0af43cf422f8fd216f20d3c22f034e089a00ac0170fe9002e00a800a868f00b435743438a4e14dc0a68070867f073c1238836863f091c3ef431188b231020adc15b0895000615e800084ff0b543f84013825a0d42005c01300160af439c41c5838a217a08ec36b023901de42880770f79001613f8004845b08b4002430786b60012182c359000905360a6800484b3096400243018f1a001217fc8090009097e12f800482d305a40024185830a001217ac9db00090bc639f800485df211c0024097812e0012176c9e900090ba634e800485831a4c00240418082001214bc71b00090a5656d8004851f2b9c002428395460012138cb53000909be43a800484db21c4002426b8d4e0012131c83d000909864c780048477256c002406580ca0012106c20d000908a61148004846b0984002406b80d60012108c211000908ce4888004844f08d4002406980d20012111c2330009086611d800483d315c400241b7836e00120ddc1bb000907261378004837b09c400241a985da0012092c2f5000903561868c35135e0b8c1eb40719182005c3fa80710f5e068c06a844308ba112444b88cd024a0ad44184125802e282c2b789fb10c605241e540d583461ebc47580d50c5a2b3c5fa826b10c5035606a8863002e1fd415a883111be31042ec85dd024a19ec46641a391d6035443184590f5e005c3fa8ae311be191452f82b51882233441885d90cf623b206ac01718d101c600b82bf0fe9005e00b87af057a005c3d7807101aa218c1e385cc802f005c03841218646235206ac1c90f5e176c09087d310fe1e1447588df0aa2230427a849501aa20c4158886303d206a447682630be2180c39e8743121a1b9c38684ff003a17bc20a836f0892248414b8283034506a60e487af01aa20c41588071058206a410c40d583921ebc46085510bb603fc047886308922fd42f74017800a0ba40de878d01aa0a4410b80c11012005a10cc00501ab01c417481bd0f1a0a4406080170422202434282d304da03520f4c0710aca0cd4171800512b209fc3c68685002d073e1748004839303b40388121057a0adc4318831019b0b5418682e30522109c06689af185a27e4013821917bd060e342800481a727dc4c3407185e2088c069829500e20bc42ef88c1012203040648a5b002e075410189f1112e001422e82ef02260bfa069c29500e2212417885df118204843e988eb0c8a21443a182b70f5e230432284590bde1b9c069811781660242069c1210fa615044ab88cd06ca185c4f8407185e2177c460830111da01c422c863903d101c6038830710920bc418088ed060617f414085df118204843e9862d11d60b74428873d0d521ac43a58183058e0c1411e833f0c2a0adc2ad8117023212cc37d86f90d0e1a840698b150392082a038c2f104460c1c466830105e20a4c0388551039d01c62368295033601c4152828e839f11b414a884905e20a042ef88c102421f4c475826305fe214422e873d112e1aa402c8227039d0c1e17883010bbe2304224855105fd0c0617885df1182) (ReplayFast.packedGroup 6 0x17642ee85df0012232433d882c80370c341538adf059a06ac3948241060a0d7c15f87f0801b02843d581ad02e60a4c0d2860d117a1dfc0ae88c9057e1fc4179801b108a003406683c68037022c230848b0be2181c3a186e7016a1d1c38285d90e7a1d2c0aa86b1003600040c883f105f2129c01985d5022e1072019c23d02360b1a00dc5f108c2122c30387470e0a176439e874b02aa1d0c37387490cea1ac415f8b47180a02e40bb85d5007204f40a0823d006a006c01941ad848e02820d2c62f11c1068612380630461062e10882d28307062c17f8063042e060a0c5c211012e079c0d6417f8dde1bcc37f8751034905e6238817882a7054c000417980aa066408841738cba215c1ce80dc82bf0ad441641498476018c4ff823081fb0cec43240f9858a0b1c105811902fd03d6230850c817b0a9c15481e10671029e10e846d125d0286056885e813f149c29a87f0813b11b404dc4bb13dd020627a852906d62c22039c34d10a5013e04087de808b0adc3c84037803e0c7a019c033077d00c633d815e803f1fac19a8b91008a14ac4e58009003e1f742bf832304b5007e19a8b91008a00c401b87ed081a17743f887f70c8e110c15e875f0fc20b6c2fb83f90fca11c424587c50cda0a642f78743003e13ec3408289050e02f201bc7f1066a2e4429587f70c8e00c422182bd08da11bc07087eb006e122c3f2836b001226dc41587dd0b8e0b6c14c40458062110c295833517220114236846f01c21fac24687e5139600244db87dd05b21fc41b5804f0b8e0282027c653105501163f5804f0fda011403985270fe101ce2ee8a4d006101164e580090bba011401884430bde148c3f880730a31011e373841b152a17ba022c031088614ac19a8b91057a0ac43af8379008a1fb41c383830bba0e24238865302f21fac4e5848d00122184045809b0fba011c3fb409b86f226dc2b080cf0a2e128c53786ef1101011e16f848d081a05e42fb885105322b341ae873d0e921d1c25586ef0d721c1425184d7019e029c1e282a90d120be437083e516360d02022c031088614ac19a8b910ebe1f8423689fb08de282c21787eb0ca605e424687e506fe145417c89cb0a2e002453787dd05b21fdc42887490e861d1c373870d0d721c141a083db09ae095400a83f304a6159400e87f0807312341848acd0e02171c26b85ef071e108a018c52b066a2e440a4803107de00e402380b3018e03243f580010e3e272c004809d00fa01143f68a0b01c20c8c08787dd02e6087416c865308b210ec24684a509a21c0418487f6808b1fc40188425070e0cd45c880470fd61124295814907de032438f89cb0012027405980390bb6149c04d87e5008a103c203839f068e0ddc2f7862d0ca606641d6409d8112077407a409b88920682027c6470fed011e018852b066a2e443f8852718421fb42ed87f70fd6191c4cd40398062176c29583351722052401c80470fca013c1bf8ac90fd6272c1258008809f1fb419a8b910a56052401c80470fca00c43fb86471475011e027849d03ba1c7a01cc52b054e00e401887f10a4e0cd45c8852b055603f415389fb0fda176c3f2855508a60b0c00480f5013a026c2f78bed0c5a00542df86210ca6006201cc52b066a2e440a4804f093a1c7c1de8bc8806314ac19a8b910292011c0188039093a07841dd82a70e3e09442cd839b0a4100e60188047071214ac19a8b9118ea1c7c45b81df019e038415387ed05f2177404f80b3018e1fac0008449081a272c00488610616158404580150fba194416c842b0c3a188410d8179091a1c4c17d84ab0dc61bb437786b909460d0412b8038813f14ac19a8b91006231d438f88b701c21fb42ee81df054e011c08887f1077a1fdc1748bc90b1a087400a844f0ec500c615e80f90a560cd45c880c918421fb4023804f022221840cc818b012a113c000809f0ac21f7416c803106ca1fac206848d01430a643fb4031800e0ef4018409f866a2e44064852b17a20a8c19a8b910192011c02781110a5621840c5800118421fb40cc844f0ca6028404f85dd0fe21fdc3f5849505be17bc291853700e60e9c00a85bb0c560d942b284a5173e1c0449b40478a560cd45c88149057a1f9402381c118ea07940648c210fda1fc42ee80f910c206643298a030fd5079638f88b703be038415387ed0706177429088f704a20f620e0c52b02221adc08780c90e3e03843f581df0706272c47b8008808f14ac19a8b91057a011c43080f9806e0022023c52b066a2e440a4807d008e026c07c8bd1184203641c1871f03be1eb4153852111ee155c19785a9030503e606080f9116e1c7a0d1c30f001105fe1d786a282bf05fc20b408d82be02320cac46f027104c6412834e810b0874088810b00a62522004c009010a1fe2090c195000101ce2938537090a005201fc2dd1209004612781fe80031f2403980010f7600443de89cb05760ac43eb87b502421ee2008c0110f1e00043dd803f0faa01cc1ad87b90bbe0ad43da81a3038204c40dc82030a0e1f0a0e0c0010f7600443c7807306b61ee415a80050f69068e00087bb00221e3c039835b0f720ad43da81d5000a04c603980010f7600443c7835b0f720ad417183310ad5004600087bb00e60af415f82b70f7a1ed41e387b880031f5401f86430262068c3c78001057e00420d1c1a30f72)))) (q (q (ReplayFast.packedGroup 6 0xdc0b9411b8a9e02444fb823a82330ad40224107839a1462074c565188d039642f85690c8614f401d845d06d617bc4ca8abd0b8a171c2ef885b05d62074388870d0ce61d0c61b899701660b5c17b829117222d8c0ed8a1a819b019c0a7408d8afa1cf43a2890d0e961b5c0e58b0f011a2782057c0cd04220bfc09382d280db032c0618734808708dc131402f8c5a190c317864510c604f4036827b04c608340f385db005e0dfc02183f3081202240b784410101010e09e802f10a61174317864310c618b4036827b03ce08342bc864500861e6410e801909de11b4241885b081a0dec42f821f06d62e32021c62f0c86218c316806d04f6079c017837f040608341318645015e216c220816f0112010c0c980e509de0a7c4834043811603b4317864310c618b4036827b03ce00bc4298533027a11742ed826305f215e4322884f092a02e442f836b09ea108c37186e90d62243434d890b0a1e262c27f81c7035e1594300856d0ace2e440aa8a5312b207040218093106e0e5411383fb04121b74081811907d102be076802f10a618bc32188630c5a01b413d81e7041a15e4131813d0c8a10941bd847500320594044885f03262c2c10f402f8c5e190c431862d00da09ec0f38203041a098c09e86450806063c3cc8461020e0224057890701ca12545c881a500ae1594017885b070e103429c836510be149c27a883a805f153c201846b087613ac1d386af000e00bc49a80e881cb064c14d84ee815f18b4317864500da098c321886304f6079c106818f0f32041c05780e50fbd041e11b82ca81cb153c201808904ce07bc02b810702e902be32188630c5e18b4036827b041a19140c78b8680db190c43186450c5e18b408d806d120e0ffc09a80af0a92079c07285b6815f04d4322864310c618bc08d806d120e0ffc12b862d015e096c0a587df025608e4214412b8256241a057c62d0c8a190c431862f04ae046c0368907026a00e41c3820d011207bc3ef82b5103a079405785a90b6201a40d382a6815f18b4322864310c618bc08d806d015e241a0f7c2670a9e041c29c41358c8a190c431862f023601b448383ff027a00e442d840d0892095c252862d10a604d4345837b0de21bd40f7870b0d9e1f7c133822f0af2087c42f422f856616f209ac6450c5e00e41c1811b00da241c12b864310c618b40f3852104b60934095c12b011101b609e86450c5e00e412b864310c618b4101825b045e09244298383026a1df41268089081201b209ac2030072216c206844904ae129434586f10e1607bc3ef8267056616f4270813485671594396885e83df0dec22485dd03de217a124c62f0c5a190c43182030c8a095c201806c845f190c431862f0406191412b862d09b601b20a5c267066d01b60f4806c826b080c2b1825b04920224204822f09e501be09a806e8003052c000414f829e00020c9c19300010a7e24d800085371264000418183020002033c067000101ae0358000818b031400040cb819600020a3c147000106460c88000831b063400040bf817e0002061c0c30001031e0638000824f049c000411f823e0002091c12300010a6630684ca851f183419742878c1a0cca141c60d0cc109f63068456801318ac004427b8c460022131c6270011096e312800884b318a40044257897a002212ac65b0011094e192800884970c9c004423f863a002211ec31b001108e61948008846f0cac004422d8626002210dc319001108362c780088407162400441e7890a00220f2c62100110706191800881a31964004405580aa03420dfc0ff079d063e238818e807b116401e412f8be204ba0dbc5d90a35068616a81a0835b11c42b741ab88e2086a0d4c7e904b1069613d8a0682f7091c180415d802e08e20aac2bd0595007e15d801e827b02d442c4139903a04e415a87de8273216416b812502720adc3cc4125824a000209cc62f0bb212545588a030e7a214c3a58059027a216c237813908b2252c52e88630a46149c1e8817b0c62104c5b18bb30f8104e6237862f0082218c0aa854d02f6185c09c841316fe076405341558be20a6c1e0413d80b218bc2ec8079081a11242388a830ec60d9423288628103219442d885f10a61034054844906d60dec040839113421b342ff8b8a8047008c000411b896e002208bc64711c1044e15383d70551041e1ff8c0881bf1e7400440cd8352000205acc5d117a0af43d280ad001202d406f811300e2033433385db011e041c3a681bf060e26844464113917a0af43d280b501be02b400483350b3a0ac441381070e9a003c06484f1156605e41c28282820f06dc0e986bf1846097a06fc5270bb602b400480cd0562209c04780d915660acc2f740cd8c8e230a05ac2bd0f4a02b4004866703b62acc1dd807b00a60a3c176874c8137195c004407596be181201cc4b9001100a604880870052030439488bd037223840198a8713e215444da402991be03fc416811300120b8445e85e511c217c401c8087012202cc06080c70e5200040dc84950c0e1d0c37385410a0e2324449846f0052026c02c8106807303fc18082d5000a272439482dd108a00d60c182f080531534291805908de03fc19a8091018203240638729117a06e401a8953021e037c48f81ff03a20f0c0448405014a00a421884ed12120f7c2ba8247044500d603a88e08067) (q (ReplayFast.packedGroup 6 0x17dc03f409384a2092c0444033861a04a41368c2d009100a600384ea80370d5c1a9823f04d5003600688e0802709a4219400d917a028442f800d0f5600cc00d801311be190c22c85ef15c600a200dc01311be190c050885f001a1eac01988bd0a0e024c449882d003606b454485ee812700343d580130142217c15a80298fe2091c01440018336209418680930002054c14d84e71589004e050885f001a1eac12e809f0142217c05487f100262114186815e802702d405487f1013e0be4009862f0be2028442f800d0f5600cc523813101a902d605487f1013e004c31780a110be00343d5803316760634063829102f606ec39480f1105a0c5c1f780b501a504c639e874b137a2324018815e81ab02a43f880130c5e028442f800d0f5600cc069c89313822eea054c0a110be00343d5803302f6001402087291126271c23180a914b9027e050885f048e00343d580a110be03541ea8013069e065c069882d01fe282c04f88c881a700343d580a110be03541a780d301e30ad43f840d38142217c0bd8931000a024416a804101a61ca206ac0a1025a217a04fc00d0f56028442f807914be20b404f82848027028442f800d0f56034406a8173048e004a06ac19704e10036050885f01aa18b415b882d001a197412a85d9117a11842f7801b8142217c2a88ae313e20b243f8400d856e20b406a80a110be119c0b6818105320594148800d01e20a44096801b0432051c0338130803717642d585b30d2a020404f859a801b05b40c08165117a122c15b882d01aa0a64076800d052202cc050885f0c5a05dc16e815b108a232404b801b1151060615b882d0142217c10d80d501a2237c233862d057e1fc455e88d482db0afc13f416982e60d3a06ac0a110be091c06a41658142091c42f40d58142217c06a816d0227086c08940d582ca119c050885f0bb20adc416816901aa21140c082dd14ba07ec29182bf11921fc4179809904c106060b48181032209ac0fb41658142217c0b2818902d205b20c4c0a110be012418a816d856e20b2037c3e100dd05961a88353046a0122095c19d16cd045e11c82a6816b0eec35b81e10939028608b8335016a071405088df18b6007c020814d05ce224a050cc5b11c204ac19a80a1046e071405a801f0b3a023c12f85dd089228d4112412b866a071447080b51416232422483b911aa007a083c253020d04262ee85df011e20ca07dc46d04ae14ba062c0c7052102fe123840080d7204c45b8c0d02d203ec27380bf0e7601ac0628152817f204c05f810902a6024c14240fb82162f6c07d410583d6041400f85ef10ca0ad431686371066047610d82470225046e2ec85dd0436282c4674107841e0b32012c64f0049041629b88e081f702fc39d408581f624c2040c1b90dc901ce2e285c7001e0dac41d4019807209ea005ca4508ba1e7a003c3dd0256001c00585a90b5616bc2d682d50402081c12780fd026a087400c80c7020a081454f4019801616a42d7812b07ba0b54100824f000e16ac2d680fd026a08744e68c510522029c0928aa9153e11ec00c8443010a079c05485ef0c8e00ba005c0730256046c16a800b0cba16d404d89cd0239002e08d825d023604ac1ee81e905aa041c4e68073000e020408e825908f6002a08ec5e1027a272c429853302c9041e0e4812a810304ac0e4816d00e6046c09582d5139a0dfc08380070b7e08041f984db08121394126808902de042c21c80b30bd204f404082b1123220a408e882c82db07a4039800702560f74291854f0bb605b4005847b04f5041e08d80730256137c0cd81070a46153c2ed816d04f5046e003812b026a197413c80b7009213a42df811b049a0bd20bac12116760d5a0b9c23f047a02220b6c13d015a059442941518a9e100c32e8950826b05540cf4107830e13a40a8407383d201ca042c155038617642218471027a0284056814b176e214a039c12b0a960f74039812b0392152c0038173040207640ea808501fb012405b408582aa0284056879910ca04e4209829080e7026c0d1810680172c041588906800f04ac0b98007039203aa003c12b0bb6002c042800701fa05cc2b281c50a4e06240e4813d026a15e42d485ab0402075c1fe827d0e2a1c2c131872d046e24d40394135827a05d40b680ad0269062629385db0aba05d40a7813c82eb026c13d416d93021a5413d400b810a001c1ee847b001503ae2a581db0401001e095816d010a05cc0038345016d001e13c865d06aa0f4c0ce818903ae25a449a81ff00ba001c17980ea801707a4005890682e70b54095414f8296272c2f7813588c21e62042c12b05aa05cc09a812b01fe120c09e814d011e11242ee842501fe0e1c14e80a9021a0dec0b2809b0472053c04284a50c6905ce09a812b011e177421280ff09b2139c238813d070622fc054810d05aa053c0b2c14b1771053e11c82370112099c02982070b5209ea09ac12b026a23540478425070e0a7408684530152177407f813d0bde18b4131814b93962f3209ac12b11aa023c2128387053a043422980a90bba03fc1ee847b03d20a5c5bd8906825704ac12e801f02560f743ef842903d2217c483853f08f604f409a814b0bde17642ed809b0345052e0178864826b110c2248a9910b504ae0958037823200dc5c8412b82322e443ca8127848e05ca01bc2bf0fb6) (ReplayFast.packedGroup 6 0x6202bc04b001201c406882b500ad012e00180250c8a0024006801d000e00540398c4b0bb6177c110804b007a014a039c7a501be1faa00ecb3b01a204b400e40658fd620fc116826c804b009415f800d004a14fc00480030f62230c22c80650c5a0ad4419811b0bdd01963d888c308b2091c08e8013106623ac2ef8104804b002400187f7118601943d8806901a223ac15b8833004a00f2034c2d500c6091c17a8357045a05cc0d48095013206842af814880cb000c00488c308b204240328063048e0bd4034835680db15345f24069832e05ca032c62d01a2001c2f74057866a2cec089814280a7191462581f90bbe1fb43ed804f8436282a026c0130f21010e41380d7111900be02188b908de01642a6802f0221010e0648195117100f610d88d480731fac07f8826805f2ecc48f8084803b0d441ab819102e5004e009835112fe0d4a00cc221043600f2009c23f002605ca00bc00901fe209c17c822d06960d2441f810f04ee0a0406781c70541002600c82bd001200743d881090032000c329800d005e005c020882b113100be09e8003003a1ec4004801908b2042432980299332003200ec0190012000c006801d002e04f416a81c9005200bc09a879f126a153c11b8081040e0aa402880e2805f010448c810d029900a615882d5091607243268a030bb6279c07586e70f2a1d0c16880de803b0064001864d0012003429b801d026a008e0258160803f012c3ca401d81be04f415885370ad2297c1ac808f08b200ec1c58bed12320fcc1c080590a9a11bc1d2401990ca003400180090032000c0068009027a007400f834302a9007e00b84670c8a05544bb814c803b119c322800d01ca214c15b8077157a20743c3885a80331e6409e81eb00da21943228019002e006e0208a0310a5006622c81eb00da19144cc4009801203b45c8400988fa007c0044011811212740524009827a000c006804f0fbe21943cc8011001220da008c53f08b21914427876b0bee214416e87430bde104437385c70bba214c51c885b016603842378bd0801307040e7829512760c0439a4007801a14dc0ae40038012000c003825502e6091c0954009800e000c12a82f4800f001c004800304aa04741d44009857e001e004800304aa001c08e8794800f001c001400980060854003c24704aa066c00d4003800e04f415e807f001a010c00187b10c8e04d40258009002e0b54050802f0f82280c1a640098006001c09e82bd001a01fc02181350b3a0b54050802f04be022400481250046019c16082190462032c06182170abe1ce45a580af053e04cc0664009857a1ec402585690a6e191c16f84951332182c221800b0e7a1d0c02b813f121a1c340ff84f509fe071c1b2851106f2084a001c00d00fe001c0218003084a023c627400380861094047803908da2a6c09e86470032026c00b85370ad2037c16f84950c161d0c373870d03fa0ac43b28939003a208400185db0099000e212808f007211b454d80df05be191c2b484950c161d0c15886e70e1a14dc0fe8765003a208449c87450dae07ac2f7804d09ea278c27f836f082a002440d8b6100ea0a24001400980b21094047803908da2a6c49c80090022073c10e80a706020274276814503161cda00cc647084a023c2368039027a006400b81c90052037c24a89190a7a117450185db00e6159404f4029880600a42bb40198c8e04f429b85690032117406f849500e6280a00cc425011e0ac4410803903560064212808f00d1010e09e80430c5a026c00b8053027606ca029c8f50276023a021c13d057a010c3d881b301e20af443e4043827a039c07d8117002e0724017821d00860224029840914fa1adc17680650e75045e0478651027503ee04780f18892177432380e9868617ba021c2570085039e6288aa90c8e280c073801700822462073c537016a294206fc2d501a7049406240a1846e2b4a004c03907e610142d1857901be0022008c2530012091400840938a6e02d200cc0390032024c131404d80b211c42a6819507021d9c103804d01f61b42034c0390032098c1288975065a05bc1524007800e2192017c1d7022d001e03f800d05aa01a4431809b014204d40178853080604dc49a800704ae08dc154816309dd00be0a685db005e04f2050c06910c601fc4ac800d027a0b540f589cd10a601b4017c02f140501b62ee85df04e901a6006807f027a01b40f5859d01ca15a429b8643016a214c42d80b90f32023c13a85df0bde034c02c846b00720b54006820703fe02842a682650786066453e817909da01a454f8217051a088a05cc6430a6e15a424a80b908c217bc2e185c71322180a06ac85b03d6023c13a81ab0bbe17bc05080d384be061c17240a180b20b5424a820703fe15341e184f500de0b5c19f860b0bee0a043a1892b0e1a105427f406f8602088c037823080ef190c4ca406d827a01fc00682d5024a0a4406280b300da04d40e9802f054e0aac5818c2300ee08e4073825f05da1d0c03380570dce1c3410c80e910a5027e0f382ee80ef01b403b80af106d01fe04f82bb08522e44050807f10c9028601c846d014101fe006813d10b6112403f40b58892177411240a985ba20da050c9fb1842282c5648413046e077c156837e813f007c3ef407f8bba00bc6204061921e182c487870b1702180c030836d0bea))) (q (q (ReplayFast.packedGroup 6 0x2f0401b8315061a0d2401781b5153e0edc1ee83df046500de137819d017900be186834b06c100b60118025165d008e00d8247004a00ec24a8041005a1e440178063000618bc2f882470bb2003429b8569016a180c3d3873d0e96008c17c834f0092067404b879706060bcc3ca40238be227842a68022805b010401d801b048e009400680b9002a00b401b40418076000c31780250bb20034020804394061e7a020c03b000618bc00d85d9001a0adc05c8015024e280c410403b80360094001800d0f620adc0db8015024e20ca017c015005b037407e825102a100ae00681b70005009600d80030bb200340cd825d048e05ec03880070c6e009401685f1092a02d42b485ef0c060ad4221845d0e7a1d243a1874b0cea1b9c38680bb03fa06c4018803b005e1de44148185050a210403e807b037a05e420282dd069e02cc00882f9067a017c139802a8077000c006866f03da2ff2018c003001a208444780e105ee2f0445b8a58805b0094001801b04ba01c431b80070bb200345dc8899056a20cc018813b119d0096001801b04ba01c431b80070336176400680ad004217c424a80b50ad217bc301844308ba1cf43a58025005a1d7c3f6802f09ea02340d687da805f091c0cd80030702027421b826b094a31241a7402d848e000c03182d504da055c036402582f6091c0cd80030fca223c00280ff05aa09b438382f913c202741788bc9050d0086123825d0336000c01087f70122018c16a826d12ba2f240128899054a01b40b78183050d0096001825d00e218dc0038392804303fc3fb401b80061764056800d027a006c0a5803b001a009427a813d000602b4016801b0852219424a814b0a7e176423682f701c227ec20981c703ba0874501810f10a6127401784bb00422b2455883791491009609e8003015a00b400d8429029600342ec80250077216c2248c40803700b409e80030bb202b400687df00760054432862f003500ee016813d001a000c056859d0c6e14dc43282830be2125407285690126214c301808f10b6035439e8139094a1d2c1808b0f032900be50589fb06420f2a016c003015a219409e800303861764056800d005a1f7c09a8343029d00b609e80030c5e11842ec8c410019009e15f8b1e80430b7c0544017802a00243f5800300721764006804105722232004c003007200542ec803b0012005c3c880450fb6010c5438003004203bc3f64021801a000c2ec863910561f94123845907020084017804680430e041fb8549048e04b41de871f052200840168027074208642d6805a808f2b7c61382f90e6100be00185f1001a1d3c3aa86d5121e1c140ac84fd188a02cc0798291172a04041de40178012005401d812d0072122c22c80030be218e42ec800d048e20ac3f280170fb600c43f6840d095205fc15789d5019e0de415482f9062a0c5c4128a61093a101c0238750802f002400180790fda0a4c01d8247002a04b401c846f008615243188381077a015406986ad03c601ba004c0030c721764006882b000602b401c803b002e00542ec800d001200bc4108343150d00be096848b000618e42a7804b00862694123809105aa09844e3814301662eb4028873702ee0764055815b005e20a2025c54f025a1e5416a8261010230e449a8051010622bc39c400980120adc3cf4009802a0adc2a7800300f204b43d3824701220b541308021175a010c00481d9015600ba021c0030bb2010c0064017807600e400180150c7217640068041105603fc00185d9001a20841238079002e010e2938a868077000c00a80ad0fbe000c056803b038618e42ec800d056e20741a18160807b15e4097403b800618e42ec801b001900e600180ad0fee000c31c85d9001a20ac4ac8015007221943d888990a9e091c04882d504c2008461c82b71066020441284270e7500e60208898805f1f041cc816702e20d3a012c2f713f6077c20940238be2184c2bc8766803f125c1b48b730c11007632e827902e9006600185d90f4a31843f5888d14be0ad445c8031104d005e4e38017010e223c38380db0b2e1b140588931011205ac1f840178192030438381950e65004e06387a480131e444e387388007004c15f801300120094001800d002e006400a80b908ce19143f582b7104e00f42ed89988033034408e80690751005e0018009004a004c2338645048e003400e8007002a15a400b8467056e2af4110803d0fd5005e24580388027002400680250006191400c80170026007c62086c1002714fc2478645048e004c0388569005e00e44cc82b50bba008a01cc6451896170c2e386030e861b9c386841d134629da017c459089e0ad4011c8b9009e209a009c0d10025005e01280030c8a00340048023000e005400b802f1332007e2ef801e805f191401780390bbe2662017c6450076312c02985db0bbe018c16a80ff00da208200bc0030d82000c22c80090046006401286450096291c39e86a90012091c001845902f600e42ef8293089e110c00380250c8a003c02187eb00b200bc03182d5000a08ec00b834f0e9a0744498404b848e019441f81071261008e12380d100d2013200cc003004a1914004800d009614fc02b85690032019c29f8645056a008c1104067848e031c069818d035e285403381530906180c3878a7680cf019c11481688033012c0018009056a) (ReplayFast.packedGroup 5 0x3453d8008800b00040018633001a17641884001800a002c09e8b3b0242001c15f82b50f4a003c413801302f6034c0dd874d1276000435b400780160014039800b027a1fac031800502422cec1ab865d000e230c00185d9056e209c04880c301961d340fa8a450d29002e0028003015a00440f5800b002a10a406980c70376090439a80d912760eec1f780b102d60784091828e802b002c3488010801700440028b3b02420ad4110801500160c341a7826b023e0b3a00ac011000a2cec15a822104861974038800d057e00542b480030be218b429f85d901a606bc00d87090e7a14145a68c4080370034008800516760ad411082430cba01c415f80150a7e18b400185d91772031c0bd85f1121a006c1428179016a00c200dc003001a2fdc0f88ae4801700440028b3b056a0884121865d00e2003415f80150ad2000c2f8862d024214fc2ec80ad06c21e6c24184dd09ce180c03086950e7a1d3c0058ad5178210fc137838105460be401e8520802b1ec406380d3017e03640df806a8023001400185d9001a02b400887df01be070c23088650c5e03a409a4011800a048400880b70029004600180110c5e001409081250bb2003429b801b01be031c06283bd17721f94238810b01b602d43f6401b80060044317800502421764006801b00561e4404880c301961ce40fa804280371674092800304420adc08c806301220b541a780c301960be439c802d17921e5c143807b02de05c400d823b040201742a6839715aa2a0200dc003001a071c14581d480230014001800d00421ec43fb801d036e01c2002c00d000a14fc011886f0eea006c00185d9015a003c123862d0cba230c46084ad0be20afc15a87a5104e066c0c2883f05ba00fc39e87490e861ac4486874b0cea1c3458c81b1004e0a14045807d00f606f41a782f9152200bc012801f111a028c0bc8405117202cc00884b100be05f40a0401f803e0fd40f985a6804b00bc00181bd069e0be41398a9101162c6416e85f1001a009407c84af051203dc51e402f85ba125c2448024804f000c006857d17fa07b45f5402580062c6404581bd069e0be4139857b07ce0454352820b0205001601188c30fd6006c001800f048e0b5432e88c1004a1e940cd800501fe021c136874d1792009c016828702de027415288b908a62232016c2d5048e00d2013c0030bb21d8c00640258046230c00d800f0cba12b446080030c5e17c43f585d9001a0adc4138033107e00fc3b1873d148a0ed407a402380360094011802d00e2049c013402d805a1254001862f0be20034011853f0036091c01285d90ad2180c34a80270e7a110c0058ad50486)) (q (ReplayFast.packedGroup 2 0x1c0048827000a04f407f80ed118600040018005027a176400682b9003100260038005001e000c00082990b3a0ad400b4007800a000436087a5000e000c2ec800d11860afc3f583430d29001e11580058002000c00680050bb218e422c8007188200e2003c00108b2000c31c85d90051001600280030002) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292555 : (runProg 6 (evenMask 217) (s2292555,get4 s2292555 0) p2292555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h22 h28 h58 h60 h90 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292555 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4003 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1018 u92 92),Z2053,Z3173⟩,⟨⟨(R u71 Z327 71),Z4096,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1248 57),(R (R Z2325 u105 105) u125 125),Z3385⟩,⟨Z581,Z1563,(R Z2563 u58 58),Z3759⟩,⟨Z787,Z1799,Z2815,(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1108,(R Z2142 u58 58),Z3257⟩,⟨⟨(R u71 Z369 71),Z4116,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1367,(R (R Z2380 u106 106) u126 126),Z3519⟩,⟨Z629,Z1591,(R (R Z2646 u113 113) u123 123),Z3824⟩,⟨(R u1 Z814 1),Z1867,Z2871,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),(R (R Z2222 u105 105) u123 123),Z3274⟩,⟨⟨(R u90 Z469 90),(R Z4136 u106 106),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1447,Z2424,Z3642⟩,⟨Z678,Z1630,Z2663,Z3875⟩,⟨(R u90 Z904 90),(R u101 Z1901 101),Z2911,Z3967⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4074,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1210,(R u60 Z2239 60),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z529,(R (R Z4156 u114 114) u126 126),Z529,Z529⟩,(R (R Z1521 u22 22) u26 26),Z2466,Z3692⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3900⟩,⟨Z961,(R u101 Z1941 101),(R u57 Z3010 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4007 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2057,(R Z3183 u58 58)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4103,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1254 57),Z2339,Z3427⟩,⟨(R Z593 u92 92),Z1571,Z2597,Z3775⟩,⟨Z794,Z1818,Z2834,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1114,Z2193,(R Z3262 u123 123)⟩,⟨⟨(R u1 Z398 1),(R Z4121 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2388,Z3572⟩,⟨Z637,Z1597,Z2650,Z3830⟩,⟨(R u65 Z843 65),(R u37 Z1873 37),Z2886,Z3953⟩⟩,⟨⟨⟨Z179,Z4061,Z179,Z179⟩,(R u71 Z1169 71),(R u60 Z2226 60),Z3278⟩,⟨⟨(R u90 Z480 90),(R Z4141 u114 114),(R u90 Z480 90),(R u90 Z480 90)⟩,Z1471,Z2434,Z3651⟩,⟨Z696,Z1641,Z2679,Z3879⟩,⟨Z932,(R u37 Z1908 37),(R u57 Z2922 57),(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z289,Z4080,Z289,Z289⟩,Z1217,(R u60 Z2243 60),Z3319⟩,⟨⟨Z540,Z4161,Z540,Z540⟩,(R u90 Z1531 90),Z2476,Z3712⟩,⟨(R u71 Z742 71),Z1724,Z2764,Z3908⟩,⟨Z969,(R u37 (R u7 Z1974 7) 37),(R u57 Z3014 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4011 u22 22) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1054,(R u57 Z2074 57),Z3232⟩,⟨⟨(R u7 Z344 7),Z4107,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2346,Z3449⟩,⟨(R Z598 u92 92),Z1582,Z2618,Z3782⟩,⟨Z798,Z1839,Z2843,Z3940⟩⟩,⟨⟨⟨Z87,Z4046,Z87,Z87⟩,Z1123,Z2203,Z3266⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4128 u126 126),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u60 (R u28 Z1401 28) 60),Z2401,Z3589⟩,⟨(R Z649 u69 69),Z1604,Z2654,Z3837⟩,⟨Z868,(R u101 Z1889 101),Z2892,(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z183,Z4066,Z183,Z183⟩,(R u71 Z1175 71),Z2230,(R u60 Z3282 60)⟩,⟨⟨Z514,Z4146,Z514,Z514⟩,(R Z1497 u125 125),Z2458,Z3661⟩,⟨Z703,(R Z1654 u92 92),(R (R Z2694 u114 114) u124 124),Z3883⟩,⟨Z944,(R u101 Z1933 101),(R u57 Z2926 57),Z3975⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4086 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,Z2267,Z3327⟩,⟨(R u28 Z552 28),(R u90 Z1538 90),Z2486,Z3718⟩,⟨(R u71 Z751 71),Z1735,Z2783,Z3919⟩,⟨(R u28 Z975 28),(R u101 (R u71 Z2000 71) 101),(R u57 Z3106 57),(R Z3993 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4016 u22 22),Z35,Z35⟩,(R Z1072 u69 69),Z2128,Z3236⟩,⟨⟨(R u71 Z365 71),(R Z4112 u126 126),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1344 28),Z2359,Z3472⟩,⟨Z609,Z1586,(R (R Z2641 u113 113) u123 123),Z3789⟩,⟨Z802,Z1853,Z2856,Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1127,(R Z2218 u105 105),(R u60 Z3270 60)⟩,⟨⟨Z453,(R Z4132 u106 106),Z453,Z453⟩,(R u28 Z1411 28),Z2414,Z3619⟩,⟨Z668,(R u28 Z1611 28),Z2659,Z3866⟩,⟨(R u90 Z892 90),(R u101 Z1895 101),Z2907,Z3963⟩⟩,⟨⟨⟨Z187,(R Z4070 u106 106),Z187,Z187⟩,Z1200,(R u60 Z2235 60),Z3299⟩,⟨⟨Z522,(R Z4151 u126 126),Z522,Z522⟩,Z1503,Z2462,Z3670⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3896⟩,⟨Z950,(R u101 Z1937 101),(R u60 (R u57 Z3000 57) 60),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4091 u114 114),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1226,Z2276,Z3351⟩,⟨Z574,Z1553,(R u57 Z2497 57),Z3752⟩,⟨Z774,Z1765,Z2806,Z3923⟩,⟨Z1002,Z2034,(R u57 Z3116 57),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4004 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1020 u92 92),Z2054,(R Z3179 u58 58)⟩,⟨⟨(R u71 Z330 71),(R Z4100 u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1250 57),Z2329,Z3386⟩,⟨Z583,Z1566,(R Z2565 u58 58),Z3760⟩,⟨Z788,Z1813,Z2824,Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1109,(R Z2143 u58 58),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4117,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1384,(R (R Z2381 u106 106) u126 126),Z3524⟩,⟨Z631,Z1592,Z2647,Z3826⟩,⟨(R u1 Z823 1),Z1868,Z2880,Z3950⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,(R u71 Z1163 71),Z2223,(R u60 Z3275 60)⟩,⟨⟨(R u90 Z472 90),(R (R Z4138 u106 106) u126 126),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1468,Z2427,Z3644⟩,⟨Z683,Z1634,(R u60 Z2664 60),Z3876⟩,⟨(R u90 Z907 90),(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),Z3968⟩⟩,⟨⟨⟨Z284,Z4075,Z284,Z284⟩,Z1212,(R u60 Z2240 60),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z531,(R Z4157 u114 114),Z531,Z531⟩,(R u90 Z1527 90),Z2470,Z3707⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),(R (R Z2748 u113 113) u125 125),(R Z3902 u22 22)⟩,⟨Z964,(R u37 (R u7 Z1962 7) 37),(R u57 Z3011 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4008 u22 22) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1046 u5 5) u22 22),Z2059,(R Z3184 u58 58)⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,(R u90 Z1331 90),Z2341,Z3433⟩,⟨(R Z595 u92 92),Z1572,Z2600,Z3776⟩,⟨Z795,Z1819,Z2837,Z3937⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1115,Z2194,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z415 65),Z4123,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2389,Z3575⟩,⟨Z641,Z1598,Z2651,Z3831⟩,⟨(R u65 Z849 65),(R u37 Z1879 37),Z2887,(R Z3954 u114 114)⟩⟩,⟨⟨⟨Z180,(R Z4063 u126 126),Z180,Z180⟩,(R u71 Z1171 71),Z2227,Z3279⟩,⟨⟨(R u90 Z483 90),Z4142,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1487,Z2435,Z3652⟩,⟨Z699,Z1642,Z2680,Z3880⟩,⟨Z935,(R u37 Z1909 37),(R u57 Z2923 57),Z3972⟩⟩,⟨⟨⟨Z290,Z4083,Z290,Z290⟩,Z1219,Z2254,Z3321⟩,⟨⟨Z541,(R Z4163 u126 126),Z541,Z541⟩,(R u90 Z1532 90),Z2482,Z3713⟩,⟨(R u71 Z745 71),Z1726,Z2765,Z3909⟩,⟨Z970,(R u101 (R u71 Z1988 71) 101),(R u60 (R u28 Z3062 28) 60),(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4012 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1056,(R u57 Z2080 57),Z3233⟩,⟨⟨(R u71 Z361 71),(R Z4108 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1341,Z2347,Z3458⟩,⟨Z599,Z1583,Z2627,Z3784⟩,⟨Z799,Z1842,Z2850,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4048 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1124,Z2205,Z3267⟩,⟨⟨Z440,(R Z4129 u126 126),Z440,Z440⟩,(R u28 Z1402 28),Z2404,Z3604⟩,⟨(R Z651 u69 69),Z1605,(R u60 Z2655 60),Z3840⟩,⟨Z880,(R u101 Z1890 101),Z2896,Z3959⟩⟩,⟨⟨⟨Z184,Z4067,Z184,Z184⟩,Z1177,(R u60 Z2231 60),(R u60 Z3283 60)⟩,⟨⟨Z515,(R Z4147 u114 114),Z515,Z515⟩,(R (R Z1498 u89 89) u125 125),Z2459,Z3663⟩,⟨Z704,(R Z1655 u92 92),(R (R Z2695 u114 114) u124 124),Z3884⟩,⟨Z945,(R u101 Z1934 101),(R u57 Z2927 57),Z3976⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4087,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1223,(R (R Z2270 u106 106) u124 124),Z3337⟩,⟨(R u28 Z558 28),Z1540,Z2487,Z3719⟩,⟨Z758,(R (R Z1759 u106 106) u114 114),Z2795,Z3920⟩,⟨(R u28 Z981 28),Z2011,(R u57 Z3110 57),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4034,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1073 u69 69),(R Z2138 u58 58),Z3245⟩,⟨⟨(R u71 Z366 71),Z4113,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1346 28),Z2370,Z3477⟩,⟨(R Z621 u5 5),Z1588,(R (R Z2642 u113 113) u123 123),Z3791⟩,⟨Z803,Z1854,Z2858,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4053,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1128,(R (R Z2219 u105 105) u123 123),(R u60 Z3271 60)⟩,⟨⟨Z458,(R Z4133 u106 106),Z458,Z458⟩,(R u60 (R u28 Z1412 28) 60),Z2415,Z3632⟩,⟨Z671,(R u28 Z1612 28),Z2660,Z3868⟩,⟨(R u90 Z895 90),(R u101 Z1896 101),Z2908,Z3964⟩⟩,⟨⟨⟨Z188,Z4071,Z188,Z188⟩,Z1202,Z2236,Z3300⟩,⟨⟨Z523,Z4152,Z523,Z523⟩,Z1504,Z2463,Z3689⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1672 1) 37),(R u37 Z2716 37),Z3897⟩,⟨Z952,(R u101 Z1938 101),(R u60 (R u57 Z3001 57) 60),Z3982⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4092 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1227,(R u101 Z2304 101),Z3380⟩,⟨Z576,Z1557,Z2544,Z3753⟩,⟨Z779,Z1773,Z2808,Z3924⟩,⟨Z1008,Z2035,(R u57 Z3117 57),(R Z4000 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4005 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1021 u92 92),Z2055,(R Z3180 u58 58)⟩,⟨⟨(R u71 Z331 71),Z4101,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1251 57),Z2335,Z3417⟩,⟨Z587,Z1568,(R Z2567 u58 58),Z3762⟩,⟨Z790,Z1814,Z2829,Z3931⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1111,Z2170,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z386,Z4119,Z386,Z386⟩,(R (R Z1388 u89 89) u92 92),Z2382,Z3525⟩,⟨Z632,Z1594,Z2648,Z3827⟩,⟨Z833,Z1869,Z2881,(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z164,(R Z4059 u114 114),Z164,Z164⟩,(R u71 Z1165 71),Z2224,(R u60 Z3276 60)⟩,⟨⟨Z477,(R Z4139 u106 106),Z477,Z477⟩,Z1469,Z2430,Z3645⟩,⟨Z685,Z1635,(R u60 Z2665 60),Z3877⟩,⟨(R Z913 u114 114),(R u37 Z1906 37),(R u57 Z2920 57),Z3969⟩⟩,⟨⟨⟨Z285,(R Z4077 u126 126),Z285,Z285⟩,Z1213,Z2241,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z535,Z4158,Z535,Z535⟩,Z1528,Z2472,Z3708⟩,⟨(R u71 Z739 71),Z1712,Z2753,Z3905⟩,⟨Z966,(R u37 (R u7 Z1971 7) 37),(R u57 Z3012 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4009 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1050,(R u57 Z2067 57),Z3211⟩,⟨⟨(R u7 Z338 7),(R Z4105 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u122 (R u90 Z1333 90) 122),Z2342,Z3437⟩,⟨(R Z596 u92 92),Z1580,Z2615,Z3778⟩,⟨Z796,Z1824,Z2839,Z3938⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4044 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1120,Z2195,Z3264⟩,⟨⟨(R u65 Z418 65),Z4124,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1392 u92 92) u123 123),Z2392,Z3577⟩,⟨Z644,Z1600,(R u60 Z2652 60),Z3833⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1880 37),Z2888,Z3955⟩⟩,⟨⟨⟨Z181,Z4064,Z181,Z181⟩,(R u71 Z1172 71),Z2228,Z3280⟩,⟨⟨(R Z488 u106 106),Z4143,(R Z488 u106 106),(R Z488 u106 106)⟩,(R (R Z1495 u89 89) u125 125),Z2440,Z3653⟩,⟨Z701,Z1647,Z2683,Z3881⟩,⟨Z938,(R u37 Z1911 37),(R u57 Z2924 57),Z3973⟩⟩,⟨⟨⟨Z293,Z4084,Z293,Z293⟩,Z1220,Z2256,Z3323⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,Z1534,Z2483,Z3715⟩,⟨(R u71 Z746 71),Z1729,Z2770,Z3910⟩,⟨(R u28 Z972 28),(R u101 (R u71 Z1997 71) 101),(R u60 (R u28 Z3072 28) 60),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4013 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1058,Z2119,Z3234⟩,⟨⟨(R u71 Z362 71),Z4109,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1342 28),Z2348,Z3469⟩,⟨Z602,Z1584,Z2630,Z3786⟩,⟨Z800,Z1844,Z2853,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1125,Z2214,Z3268⟩,⟨⟨Z444,Z4130,Z444,Z444⟩,(R u60 (R u28 Z1403 28) 60),Z2409,Z3613⟩,⟨Z652,Z1606,(R u60 Z2656 60),Z3854⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1891 101),Z2900,Z3960⟩⟩,⟨⟨⟨Z185,Z4068,Z185,Z185⟩,Z1182,(R u60 Z2233 60),Z3284⟩,⟨⟨Z519,Z4148,Z519,Z519⟩,(R (R Z1499 u89 89) u125 125),Z2460,Z3665⟩,⟨(R u7 Z713 7),(R Z1657 u92 92),(R (R Z2697 u114 114) u124 124),Z3885⟩,⟨Z947,(R u101 Z1935 101),(R u57 Z2928 57),(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4088,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1224,(R (R Z2273 u106 106) u124 124),Z3339⟩,⟨Z568,(R u90 Z1543 90),(R u57 Z2490 57),Z3721⟩,⟨Z768,(R (R Z1762 u106 106) u114 114),(R (R Z2800 u114 114) u126 126),(R Z3921 u106 106)⟩,⟨Z997,Z2023,(R u57 Z3111 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4035,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1075 u69 69),(R Z2140 u58 58),Z3246⟩,⟨⟨(R u71 Z367 71),(R Z4114 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1347 28),(R (R Z2376 u106 106) u126 126),Z3495⟩,⟨(R Z625 u5 5),Z1589,(R Z2643 u113 113),Z3816⟩,⟨Z804,Z1865,Z2859,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1145 7),(R (R Z2220 u105 105) u123 123),Z3272⟩,⟨⟨(R Z461 u26 26),(R (R Z4134 u106 106) u114 114),(R Z461 u26 26),(R Z461 u26 26)⟩,(R u60 (R u28 Z1413 28) 60),Z2418,Z3633⟩,⟨Z675,(R u28 Z1617 28),(R u60 Z2661 60),Z3873⟩,⟨(R u90 Z901 90),(R u101 Z1898 101),Z2909,Z3965⟩⟩,⟨⟨⟨Z189,Z4072,Z189,Z189⟩,(R Z1203 u22 22),(R u60 Z2237 60),Z3310⟩,⟨⟨Z525,(R Z4153 u114 114),Z525,Z525⟩,Z1510,Z2464,Z3690⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z3898⟩,⟨Z954,(R u101 Z1939 101),(R u60 (R u57 Z3002 57) 60),Z3983⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4094,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,(R u101 Z2311 101),Z3382⟩,⟨Z577,Z1560,Z2553,Z3756⟩,⟨Z783,Z1787,Z2811,Z3926⟩,⟨Z1012,Z2049,(R u57 Z3118 57),(R Z4001 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1022 u92 92),Z2056,(R Z3181 u58 58)⟩,⟨⟨(R u71 Z332 71),Z4102,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1253 57),Z2336,Z3425⟩,⟨Z590,Z1569,Z2594,Z3763⟩,⟨Z791,Z1817,Z2833,Z3932⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4041 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1112,Z2191,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z389 1),(R Z4120 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2385,Z3545⟩,⟨Z635,Z1595,(R u60 Z2649 60),Z3829⟩,⟨(R u65 Z840 65),Z1870,Z2885,Z3952⟩⟩,⟨⟨⟨Z178,Z4060,Z178,Z178⟩,(R u71 Z1167 71),Z2225,(R u60 Z3277 60)⟩,⟨⟨(R u90 Z478 90),Z4140,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1470,Z2432,Z3649⟩,⟨Z689,Z1636,(R u60 Z2667 60),Z3878⟩,⟨Z917,(R u37 Z1907 37),(R u57 Z2921 57),Z3970⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,Z1215,(R u60 Z2242 60),Z3318⟩,⟨⟨Z538,(R Z4160 u126 126),Z538,Z538⟩,Z1529,Z2473,Z3710⟩,⟨(R u71 Z740 71),Z1723,Z2758,Z3906⟩,⟨Z968,(R u37 (R u7 Z1973 7) 37),(R u57 Z3013 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4010 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,(R u57 Z2070 57),Z3226⟩,⟨⟨(R u7 Z343 7),Z4106,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u122 (R u90 Z1334 90) 122),Z2345,Z3443⟩,⟨(R Z597 u92 92),Z1581,Z2616,Z3780⟩,⟨Z797,Z1830,Z2841,Z3939⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1121,Z2201,(R u60 Z3265 60)⟩,⟨⟨(R u65 Z424 65),Z4125,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1393 u89 89) u123 123),Z2398,Z3578⟩,⟨(R Z647 u69 69),Z1603,Z2653,Z3835⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),Z2889,Z3956⟩⟩,⟨⟨⟨Z182,Z4065,Z182,Z182⟩,(R u71 Z1174 71),(R u60 Z2229 60),(R u60 Z3281 60)⟩,⟨⟨Z493,(R Z4145 u126 126),Z493,Z493⟩,(R (R Z1496 u89 89) u125 125),Z2456,Z3656⟩,⟨Z702,(R Z1653 u92 92),Z2692,Z3882⟩,⟨Z940,(R u101 Z1932 101),(R u57 Z2925 57),(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4085 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1221,Z2258,Z3325⟩,⟨⟨(R u28 Z549 28),(R Z4167 u126 126),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u90 Z1537 90),Z2485,Z3716⟩,⟨(R u71 Z748 71),Z1732,(R Z2776 u22 22),Z3916⟩,⟨Z973,(R u101 (R u71 Z1999 71) 101),(R (R u60 (R Z3073 u58 58) 60) u188 188),Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4015 u22 22) u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1060,Z2126,Z3235⟩,⟨⟨(R u71 Z364 71),Z4110,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z1343 28),Z2349,Z3470⟩,⟨Z605,Z1585,Z2639,Z3787⟩,⟨Z801,Z1852,Z2855,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1126,(R (R Z2217 u105 105) u123 123),(R u60 Z3269 60)⟩,⟨⟨Z447,Z4131,Z447,Z447⟩,(R u60 (R u28 Z1404 28) 60),Z2411,Z3615⟩,⟨Z664,(R u28 Z1607 28),(R u60 Z2658 60),Z3861⟩,⟨Z891,(R u101 Z1892 101),Z2906,(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z186,Z4069,Z186,Z186⟩,Z1191,Z2234,Z3298⟩,⟨⟨Z520,Z4149,Z520,Z520⟩,Z1500,Z2461,Z3668⟩,⟨(R u7 Z714 7),(R Z1658 u92 92),(R (R Z2699 u114 114) u124 124),Z3895⟩,⟨Z948,(R u101 Z1936 101),(R (R u57 Z2929 57) u58 58),Z3979⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4090,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1225,(R (R Z2275 u106 106) u124 124),Z3341⟩,⟨Z573,(R Z1550 u126 126),(R u57 Z2493 57),Z3722⟩,⟨Z771,(R (R Z1763 u106 106) u114 114),(R (R Z2804 u114 114) u126 126),(R Z3922 u106 106)⟩,⟨Z1000,Z2028,(R u57 Z3112 57),(R Z3997 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1106,(R Z2141 u58 58),Z3247⟩,⟨⟨(R u71 Z368 71),(R Z4115 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1349 28),(R (R Z2378 u106 106) u126 126),Z3501⟩,⟨Z628,Z1590,(R (R Z2644 u113 113) u123 123),Z3823⟩,⟨Z808,Z1866,Z2860,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4056 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1149 7),(R Z2221 u123 123),Z3273⟩,⟨⟨Z467,(R Z4135 u106 106),Z467,Z467⟩,(R u60 (R u28 Z1414 28) 60),Z2420,Z3635⟩,⟨Z677,(R u28 Z1618 28),(R u60 Z2662 60),Z3874⟩,⟨Z902,(R u101 Z1899 101),Z2910,Z3966⟩⟩,⟨⟨⟨Z247,(R Z4073 u114 114),Z247,Z247⟩,Z1209,Z2238,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z526,(R Z4154 u114 114),Z526,Z526⟩,Z1516,Z2465,Z3691⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),Z3899⟩,⟨Z958,(R u101 Z1940 101),(R u60 (R u57 Z3003 57) 60),Z3984⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4095,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1231,(R u101 Z2317 101),Z3384⟩,⟨Z579,Z1562,(R Z2562 u58 58),Z3758⟩,⟨Z785,Z1788,Z2813,(R Z3927 u114 114)⟩,⟨(R Z1017 u92 92),Z2051,Z3172,(R Z4002 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292555 ok2292555)
