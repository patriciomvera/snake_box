import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (lf 8707709974640019669132) (lf 46734814781461) (lf 69826572574827)) (node (node (lf 3422773267) (lf 98966247473176) (lf 3422773267) (lf 3422773267)) (lf 532533) (lf 8265118743802991411352) (lf 8389615723)) (node (node (lf 18143888187405) (lf 136351522422836) (lf 18143888187405) (lf 18143888187405)) (lf 69823350956087) (lf 9371954918371161129118) (lf 3227913)) (node (node (lf 11208532131) (lf 136352864600136) (lf 11208532131) (lf 11208532131)) (lf 128106595147973) (lf 66527500755017) (lf 3408201))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (lf 4362477615) (lf 103367511432038939215151126) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 139648178307096) (lf 117108525703317) (lf 117108525703317)) (lf 94905178124558541550600218) (lf 68725718605909) (lf 139104127525053)) (node (node (lf 8117414157133615890572) (lf 138550679928886) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 860289795624386718) (lf 123709890961617) (lf 3227927)) (node (node (lf 99517413499043) (lf 16644694136) (lf 99517413499043) (lf 99517413499043)) (lf 1794255) (lf 136904835899593) (lf 3490133))) (node (node (node (lf 9887797121270329483268) (lf 12214255623) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 131953275011216) (lf 66526963769431) (lf 8892402629997261095088)) (node (node (lf 819742003801809030) (lf 136349911810076) (lf 819742003801809030) (lf 819742003801809030)) (lf 68723570860077) (lf 139103053766813) (lf 140203773386943)) (node (node (lf 12819095707) (lf 548928) (lf 12819095707) (lf 12819095707)) (lf 55531042054213) (lf 57731139018789) (lf 3522857)) (node (node (lf 401447) (lf 131955757547606) (lf 401447) (lf 401447)) (lf 13758931085) (lf 68726792478821) (lf 3473761))) (node (node (node (lf 1695919) (lf 15033171975) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 119311441764505) (lf 8523800663)) (node (node (lf 972861642219094152) (lf 136350985551916) (lf 972861642219094152) (lf 972861642219094152)) (lf 103916399599773) (lf 69825498701915) (lf 1157564759124345056)) (node (node (lf 53330676293657) (lf 14362001475) (lf 53330676293657) (lf 53330676293657)) (lf 963883583378350214) (lf 13208364209916567142438) (lf 3277119)) (node (node (lf 102815948431523) (lf 136354877866086) (lf 102815948431523) (lf 102815948431523)) (lf 62128917192777) (lf 130307900350637) (lf 3359083)))) (node (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (lf 7449468971) (lf 12544200348022960848916) (lf 69826438324327)) (node (node (lf 29139004465171) (lf 10201096216) (lf 29139004465171) (lf 29139004465171)) (lf 991285) (lf 6376087635) (lf 8523833435)) (node (node (lf 51131384602653) (lf 12214337590) (lf 51131384602653) (lf 51131384602653)) (lf 69823216705583) (lf 53332555800657) (lf 3326221)) (node (node (lf 1368227) (lf 14228774996) (lf 1368227) (lf 1368227)) (lf 128107132035209) (lf 62129454227529) (lf 3162443))) (node (node (node (lf 4899086345) (lf 3441023) (lf 4899086345) (lf 4899086345)) (lf 3288702993) (lf 122610110881943) (lf 62129856946257)) (node (node (lf 116560313385109) (lf 102265050841116) (lf 116560313385109) (lf 116560313385109)) (lf 855787295844155546) (lf 53332555767837) (lf 1153060608667254972)) (node (node (lf 6375612447) (lf 109963645616186) (lf 6375612447) (lf 6375612447)) (lf 4362592305) (lf 9445746397716005191840) (lf 3522841)) (node (node (lf 125355869642914) (lf 17047347326) (lf 125355869642914) (lf 125355869642914)) (lf 5436448837) (lf 1117020816129425608) (lf 3424599))) (node (node (node (lf 647185) (lf 524295) (lf 647185) (lf 647185)) (lf 3959840803) (lf 53332287332425) (lf 1007735)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (lf 68723839311925) (lf 139103322218701) (lf 1153061708313116862)) (node (node (lf 14966841503) (lf 14227767360) (lf 14966841503) (lf 14966841503)) (lf 97926090784102505085681668) (lf 1603338648727093284) (lf 3457325)) (node (node (lf 401417) (lf 125359358771296) (lf 401417) (lf 401417)) (lf 663631) (lf 62129722662989) (lf 3375461))) (node (node (node (lf 5435957261) (lf 15435874311) (lf 5435957261) (lf 5435957261)) (lf 104465886920854) (lf 119311441666201) (lf 7986667575)) (node (node (lf 32437539397651) (lf 102266661453876) (lf 32437539397651) (lf 32437539397651)) (lf 139100905971885) (lf 69825498701855) (lf 3227907)) (node (node (lf 123705863954589) (lf 16107044931) (lf 123705863954589) (lf 123705863954589)) (lf 44535120453701) (lf 15638257831) (lf 3408193)) (node (node (lf 59926403964941) (lf 138554572243056) (lf 59926403964941) (lf 59926403964941)) (lf 101553310987325458780586000) (lf 132507057823917) (lf 3244399)))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 990910679573102740) (lf 110621361578709332567638062)) (node (node (lf 46730922074117) (lf 116558433779736) (lf 46730922074117) (lf 46730922074117)) (lf 8120705049) (lf 14967087323) (lf 2072701)) (node (node (lf 85837127663781805736230924) (lf 13893025846) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 96114251522628260181950494) (lf 12986944728738600517664) (lf 3260687)) (node (node (lf 6778298403) (lf 15034081376) (lf 6778298403) (lf 6778298403)) (lf 8560262142083443753096) (lf 7047258185) (lf 3342667))) (node (node (node (lf 109960827576454) (lf 10200743943) (lf 109960827576454) (lf 109960827576454)) (lf 7583834161) (lf 118761685827734) (lf 13577312605488242360368)) (node (node (lf 47830836387863) (lf 10469629980) (lf 47830836387863) (lf 47830836387863)) (lf 35738222026805) (lf 68725718556749) (lf 69826975227967)) (node (node (lf 4228112407) (lf 117660227125306) (lf 4228112407) (lf 4228112407)) (lf 4362477601) (lf 1892581) (lf 3375389)) (node (node (lf 6912663591) (lf 126458065109076) (lf 6912663591) (lf 6912663591)) (lf 6241755205) (lf 16040960235) (lf 3359067))) (node (node (node (lf 1187975) (lf 13422878792) (lf 1187975) (lf 1187975)) (lf 4094074901) (lf 48933972287513) (lf 1007667)) (node (node (lf 84628054144109948558278664) (lf 109962706092076) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 33538661785629) (lf 121510330736797) (lf 141304359002337)) (node (node (lf 53328528793625) (lf 15435874368) (lf 53328528793625) (lf 53328528793625)) (lf 125358017413317) (lf 15638241477) (lf 3473717)) (node (node (lf 32438747504683) (lf 138553498501216) (lf 32438747504683) (lf 32438747504683)) (lf 1712335) (lf 62129722466349) (lf 3506533))) (node (node (node (lf 9731940489) (lf 16643981319) (lf 9731940489) (lf 9731940489)) (lf 104465886920854) (lf 123709622493337) (lf 141303956185305)) (node (node (lf 10404369013426501148690) (lf 12080242740) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1135011022429913260) (lf 105785658223678075989245982) (lf 3326211)) (node (node (lf 123705863938193) (lf 13422420040) (lf 123705863938193) (lf 123705863938193)) (lf 44535120453641) (lf 1908841) (lf 3522881)) (node (node (lf 90673421238057828838834188) (lf 139654889193596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 123709085524113) (lf 139104127590605) (lf 3375473)))) (node (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (lf 16040452263) (lf 990910679573102740) (lf 140203907735783)) (node (node (lf 46732801122309) (lf 126454038577176) (lf 46732801122309) (lf 46732801122309)) (lf 67624193450011) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 103914654638229) (lf 125356540198966) (lf 103914654638229) (lf 103914654638229)) (lf 140200551866543) (lf 123710025212121) (lf 3490067)) (node (node (lf 6778429477) (lf 15436734566) (lf 6778429477) (lf 6778429477)) (lf 12175328519692063703106) (lf 136905372803303) (lf 3375445))) (node (node (node (lf 24740957888517) (lf 11543085063) (lf 24740957888517) (lf 24740957888517)) (lf 132503030833297) (lf 48934106603593) (lf 132507192074449)) (node (node (lf 100615985504407) (lf 123155772080156) (lf 100615985504407) (lf 100615985504407)) (lf 33539064504365) (lf 139103322218715) (lf 14093884496544902398014)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 680003) (lf 1892515) (lf 3440927)) (node (node (lf 1035923583015338118) (lf 139652204838996) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7315496973) (lf 1941613) (lf 3318163))) (node (node (node (lf 1302663) (lf 14227767303) (lf 1302663) (lf 1302663)) (lf 12617949348) (lf 66526963769369) (lf 8121147495)) (node (node (lf 119307280507017) (lf 123156845821996) (lf 119307280507017) (lf 119307280507017)) (lf 95507501207548606221221916) (lf 9298167940976811278492) (lf 141304224751857)) (node (node (lf 35736342732817) (lf 17046683712) (lf 35736342732817) (lf 35736342732817)) (lf 98530627489893313900199942) (lf 1062977070777794724) (lf 3473719)) (node (node (lf 58827831894059) (lf 136354743648356) (lf 58827831894059) (lf 58827831894059)) (lf 1712209) (lf 132507057873125) (lf 3424615))) (node (node (node (lf 14027071633) (lf 17046683655) (lf 14027071633) (lf 14027071633)) (lf 8120705079) (lf 136904298930377) (lf 16712007896)) (node (node (lf 119857371906203) (lf 123157382692916) (lf 119857371906203) (lf 119857371906203)) (lf 35738356244535) (lf 123710025162911) (lf 3482023)) (node (node (lf 1008894837687255184) (lf 123158724870216) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 99135754527527676485877828) (lf 7047274597) (lf 3211591)) (node (lf 6936768500368374268044) (lf 5704933395) (lf 8855504637150434525356) (lf 3482023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 12544200349672429731908) (lf 69826572574823)) (node (node (lf 82814444134824463330082835) (lf 100065759117336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4362510361) (lf 1794139) (lf 8389615707)) (node (node (lf 33537319477269) (lf 138550545711156) (lf 33537319477269) (lf 33537319477269)) (lf 69823350956079) (lf 9371950412022486253726) (lf 3178765)) (node (node (lf 11476967587) (lf 138551887888456) (lf 11476967587) (lf 11476967587)) (lf 110514274869385) (lf 8121032807) (lf 3424585))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 7583703087) (lf 103367511405016791359471638) (lf 8855513644349823500462)) (node (node (lf 117110136316053) (lf 94568469331996) (lf 117110136316053) (lf 117110136316053)) (lf 94905178115550791936065562) (lf 51133398294557) (lf 140754468831452)) (node (node (lf 2214846491) (lf 139650191573046) (lf 2214846491) (lf 2214846491)) (lf 1144019321196232862) (lf 141302345375905) (lf 3277079)) (node (node (lf 125905692565667) (lf 16912449615) (lf 125905692565667) (lf 125905692565667)) (lf 1925327) (lf 136905372803273) (lf 3539285))) (node (node (node (lf 95118293082253) (lf 12214919222) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 53332287348761) (lf 9445818464107209818288)) (node (node (lf 963857191877664902) (lf 138548935098396) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723570860061) (lf 123709890928845) (lf 140754603065566)) (node (node (lf 14966579355) (lf 13422362688) (lf 14966579355) (lf 14966579355)) (lf 55530236715013) (lf 1603340847951945796) (lf 3195179)) (node (node (lf 7046832167) (lf 136353804124246) (lf 7046832167) (lf 7046832167)) (lf 15906611405) (lf 59930565189677) (lf 3490145))) (node (node (node (lf 927837191354318982) (lf 15033491552) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228309015) (lf 136904298930391) (lf 8523800631)) (node (node (lf 972865490711134344) (lf 138550008840236) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100906021037) (lf 53332690034719) (lf 3162371)) (node (node (lf 53330676293649) (lf 15033172035) (lf 53330676293649) (lf 53330676293649)) (lf 1035941177416278150) (lf 13208400238713586106406) (lf 3326271)) (node (node (lf 1053937981860438178) (lf 138553901154406) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 53331750363153) (lf 139104127639725) (lf 3457387)))) (node (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (lf 7449468967) (lf 12544200349672429617172) (lf 61030076833839)) (node (node (lf 46731190509587) (lf 109961363914776) (lf 46731190509587) (lf 46731190509587)) (lf 8120606745) (lf 6376087579) (lf 8523833403)) (node (node (lf 51129237020685) (lf 12214362166) (lf 51129237020685) (lf 51129237020685)) (lf 69823216705567) (lf 53332555735073) (lf 3162383)) (node (node (lf 1400995) (lf 14362001487) (lf 1400995) (lf 1400995)) (lf 8560262142083443769540) (lf 7584161893) (lf 3195211))) (node (node (node (lf 4899151881) (lf 3473791) (lf 4899151881) (lf 4899151881)) (lf 7583703085) (lf 122060287959238) (lf 13577312605488510992464)) (node (node (lf 116560313417877) (lf 10469507100) (lf 116560313417877) (lf 116560313417877)) (lf 103366643761306) (lf 68725987057741) (lf 139104060407996)) (node (node (lf 2080595991) (lf 12482895930) (lf 2080595991) (lf 2080595991)) (lf 4362592289) (lf 9445746397716005126304) (lf 3195163)) (node (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (lf 6241787981) (lf 7449976939) (lf 3473751))) (node (node (node (lf 647199) (lf 1105984) (lf 647199) (lf 647199)) (lf 3959840787) (lf 66526963769429) (lf 974931)) (node (node (lf 1677910037) (lf 102266124582956) (lf 1677910037) (lf 1677910037)) (lf 35738221912093) (lf 123709890863261) (lf 140203706269886)) (node (node (lf 1318945) (lf 14362001472) (lf 1318945) (lf 1318945)) (lf 97926681115943859833552900) (lf 1603340847750348836) (lf 3522861)) (node (node (lf 860209) (lf 126458870415456) (lf 860209) (lf 860209)) (lf 647239) (lf 62129722662957) (lf 3391845))) (node (node (node (lf 5435957257) (lf 15436144742) (lf 5435957257) (lf 5435957257)) (lf 12752183462) (lf 136903762043033) (lf 2039929)) (node (node (lf 50031738724379) (lf 12080119860) (lf 50031738724379) (lf 50031738724379)) (lf 139100905971869) (lf 69825364451415) (lf 3252619)) (node (node (lf 123705863954585) (lf 16643981379) (lf 123705863954585) (lf 123705863954585)) (lf 40136939708425) (lf 128108608413863) (lf 3440961)) (node (node (lf 26941055082509) (lf 139654083887216) (lf 26941055082509) (lf 26941055082509)) (lf 101553901283135817486237712) (lf 139104396091597) (lf 3285391)))) (node (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (lf 16040468655) (lf 120960776315028) (lf 110621361574202983892762670)) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (lf 991257) (lf 14832853147) (lf 1711436586065690716)) (node (node (lf 103914654638235) (lf 116560447045686) (lf 103914654638235) (lf 103914654638235)) (lf 105015911309487) (lf 12986944728738600452128) (lf 3293455)) (node (node (lf 55528357404707) (lf 15301640271) (lf 55528357404707) (lf 55528357404707)) (lf 647245) (lf 7584161865) (lf 3178833))) (node (node (node (lf 109961364447366) (lf 10201653272) (lf 109961364447366) (lf 109961364447366)) (lf 7583703057) (lf 122060220711062) (lf 13577312604388730732592)) (node (node (lf 47832447049751) (lf 13892812828) (lf 47832447049751) (lf 47832447049751)) (lf 35738222026797) (lf 51132995575837) (lf 69826438225983)) (node (node (lf 6375596055) (lf 123157785346106) (lf 6375596055) (lf 6375596055)) (lf 11806208975238779502624) (lf 1925349) (lf 3391773)) (node (node (lf 100617059360931) (lf 131955623329876) (lf 100617059360931) (lf 100617059360931)) (lf 7315497029) (lf 1941739) (lf 3391835))) (node (node (node (lf 1302673) (lf 1695751) (lf 1302673) (lf 1302673)) (lf 11363464594523139899412) (lf 66526426865689) (lf 679987)) (node (node (lf 84122774184073) (lf 13892943916) (lf 84122774184073) (lf 84122774184073)) (lf 68723570810925) (lf 139103053717661) (lf 141304358969585)) (node (node (lf 53330676293663) (lf 16107044928) (lf 53330676293663) (lf 53330676293663)) (lf 125358554316997) (lf 15638241445) (lf 3506485)) (node (node (lf 32438613270563) (lf 139653010145376) (lf 32438613270563) (lf 32438613270563)) (lf 1695943) (lf 68726792429645) (lf 3539301))) (node (node (node (lf 10805715081) (lf 16644104312) (lf 10805715081) (lf 10805715081)) (lf 450613) (lf 136903762026697) (lf 140754200363224)) (node (node (lf 102815008792731) (lf 13893009460) (lf 102815008792731) (lf 102815008792731)) (lf 1135011022429847708) (lf 123710025195735) (lf 3350935)) (node (node (lf 123705863905425) (lf 13893173320) (lf 123705863905425) (lf 123705863905425)) (lf 48933703852101) (lf 62129454243941) (lf 3547567)) (node (lf 90673421238059478307602444) (lf 132506252353681) (lf 130307497500845) (lf 3408241)))) (node (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 1761367) (lf 140203907735727)) (node (node (lf 83417800140907063963435012) (lf 131951596797976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 94902964506261946789871642) (lf 53332555817045) (lf 1711436585126035516)) (node (node (lf 121508719763613) (lf 126456051843126) (lf 121508719763613) (lf 121508719763613)) (lf 140200551866527) (lf 123710025212113) (lf 3227925)) (node (node (lf 6778298373) (lf 16107044943) (lf 6778298373) (lf 6778298373)) (lf 1695949) (lf 136904835915977) (lf 3391829))) (node (node (node (lf 42333143932933) (lf 11543830572) (lf 42333143932933) (lf 42333143932933)) (lf 97318457409680) (lf 66526426882133) (lf 132507192074417)) (node (node (lf 118208171548823) (lf 125354795368476) (lf 118208171548823) (lf 118208171548823)) (lf 33539064504349) (lf 123709890977949) (lf 14093884496544365527102)) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (lf 1613893) (lf 1925283) (lf 3178785)) (node (node (lf 3288653861) (lf 123159664394326) (lf 3288653861) (lf 3288653861)) (lf 14832771277) (lf 62129722712165) (lf 3375457))) (node (node (node (lf 1433735) (lf 14228185172) (lf 1433735) (lf 1433735)) (lf 12617949332) (lf 123709622509781) (lf 8121147479)) (node (node (lf 720660063086346376) (lf 125355869110316) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916399665325) (lf 9298154428528259072156) (lf 141304224751841)) (node (node (lf 53328528777233) (lf 13422362691) (lf 53328528777233) (lf 53328528777233)) (lf 98531217785703672605851654) (lf 1892455) (lf 3359035)) (node (node (lf 10994736874783114616866) (lf 138553766936676) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 53331750395977) (lf 139104396091627) (lf 3457383))) (node (node (node (lf 7674638256168252833928) (lf 17046757502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 450585) (lf 123709622395033) (lf 140754200363224)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 35738356244527) (lf 140202833862815) (lf 3514795)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 99135754527523827993837576) (lf 66528037642343) (lf 3227975)) (node (lf 8707709976289488486564) (lf 6107619411) (lf 9298226494919463764140) (lf 3506545))))) (node (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 12544200349672429731860) (lf 62129856897071)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (lf 8120705077) (lf 6376104027) (lf 8389615675)) (node (node (lf 51129505521685) (lf 139650057355316) (lf 51129505521685) (lf 51129505521685)) (lf 69823350956063) (lf 1843297) (lf 3195149)) (node (node (lf 1351843) (lf 139651399532616) (lf 1351843) (lf 1351843)) (lf 128106595147913) (lf 7047274569) (lf 3457353))) (node (node (node (lf 4899020805) (lf 3383707) (lf 4899020805) (lf 4899020805)) (lf 62126769446959) (lf 103367511432038939215052822) (lf 9372022478413690945710)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (lf 104466222637226) (lf 53332555767885) (lf 140754468831420)) (node (node (lf 2214846487) (lf 12482773050) (lf 2214846487) (lf 2214846487)) (lf 4362592317) (lf 9445746397716005191888) (lf 3326231)) (node (node (lf 125906229436579) (lf 16913129596) (lf 125906229436579) (lf 125906229436579)) (lf 1925339) (lf 1117024664621465828) (lf 3359063))) (node (node (node (lf 112711552966797) (lf 12482723847) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 66526426882121) (lf 9445818464106941382832)) (node (node (lf 1253401) (lf 139648446742556) (lf 1253401) (lf 1253401)) (lf 35738221977645) (lf 139103322218709) (lf 140754603065534)) (node (node (lf 12819095703) (lf 647232) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 1603340847951945764) (lf 3326251)) (node (node (lf 319497) (lf 138552827412566) (lf 319497) (lf 319497)) (lf 14832738445) (lf 68726792478765) (lf 3514795))) (node (node (node (lf 1187857) (lf 15301640199) (lf 1187857) (lf 1187857)) (lf 93696104730988573316399126) (lf 123709622509721) (lf 7986798679)) (node (node (lf 972865490711117960) (lf 139649520484396) (lf 972865490711117960) (lf 972865490711117960)) (lf 139100906021021) (lf 69825498701911) (lf 3187075)) (node (node (lf 87045020344130017658339344) (lf 15301640259) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1035945575865442438) (lf 108203214782563847118569510) (lf 3350935)) (node (node (lf 1053944579064422562) (lf 139653412798566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 62127843385361) (lf 139104396091621) (lf 3162479)))) (node (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (lf 7449600047) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 46732801122323) (lf 10201194520) (lf 46732801122323) (lf 46732801122323)) (lf 532505) (lf 6107586587) (lf 8255266875)) (node (node (lf 51131384569877) (lf 109963377180726) (lf 51131384569877) (lf 51131384569877)) (lf 96111964126363120197550110) (lf 53332287299617) (lf 3211535)) (node (node (lf 1351717) (lf 14362992726) (lf 1351717) (lf 1351717)) (lf 7969930299079227113608) (lf 66527500738633) (lf 3244363))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446957) (lf 999917878962077846) (lf 13577312605488510992432)) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (lf 104466155389082) (lf 53332555702301) (lf 2089087)) (node (node (lf 4228112411) (lf 13893058618) (lf 4228112411) (lf 4228112411)) (lf 4362575921) (lf 9445746397715736690848) (lf 3277083)) (node (node (lf 6912532515) (lf 123159530176596) (lf 6912532515) (lf 6912532515)) (lf 7315529805) (lf 7449960491) (lf 3490135))) (node (node (node (lf 647215) (lf 1105987) (lf 647215) (lf 647215)) (lf 1482805) (lf 53332287332377) (lf 974899)) (node (node (lf 1677910025) (lf 11543248940) (lf 1677910025) (lf 1677910025)) (lf 68723839311917) (lf 139103322218653) (lf 141304359002361)) (node (node (lf 35736342749213) (lf 15033172032) (lf 35736342749213) (lf 35736342749213)) (lf 117111747322053) (lf 13134568226422339960868) (lf 3375413)) (node (node (lf 10920940892388130586632) (lf 131956428636256) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 778319) (lf 68727060930637) (lf 3424613))) (node (node (node (lf 5436088337) (lf 16107044871) (lf 5436088337) (lf 5436088337)) (lf 12752183446) (lf 123709622493385) (lf 8121147497)) (node (node (lf 50031738707987) (lf 12080144436) (lf 50031738707987) (lf 50031738707987)) (lf 139100905906333) (lf 69825364418591) (lf 3260675)) (node (node (lf 88521223381137) (lf 16912449603) (lf 88521223381137) (lf 88521223381137)) (lf 48933703852103) (lf 16040911015) (lf 3473729)) (node (node (lf 59926403915789) (lf 138555109113976) (lf 59926403915789) (lf 59926403915789)) (lf 132506252353741) (lf 139104396091565) (lf 3309935)))) (node (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (lf 11745452199) (lf 118761551593620) (lf 140203907735787)) (node (node (lf 46731190509573) (lf 123155503644696) (lf 46731190509573) (lf 46731190509573)) (lf 1531963) (lf 14967070875) (lf 1711436586065690684)) (node (node (lf 103914386186389) (lf 117659958689846) (lf 103914386186389) (lf 103914386186389)) (lf 105015911309471) (lf 12986944728738332016672) (lf 3326223)) (node (node (lf 3557138469) (lf 15302516836) (lf 3557138469) (lf 3557138469)) (lf 745551) (lf 8121032777) (lf 3211601))) (node (node (node (lf 1155085) (lf 10469212167) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 1777753) (lf 132507192107241)) (node (node (lf 84022336846697872777953286) (lf 116558702215196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738222026781) (lf 68725718556701) (lf 14093884496544902529118)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (lf 565315) (lf 1876131) (lf 3440925)) (node (node (lf 127005875298467) (lf 136353669906516) (lf 127005875298467) (lf 127005875298467)) (lf 5167947789) (lf 15906726059) (lf 3490139))) (node (node (node (lf 1433745) (lf 1105999) (lf 1433745) (lf 1433745)) (lf 103915996881045) (lf 66526963769417) (lf 1666398940255895602)) (node (node (lf 119307280507029) (lf 116559775957036) (lf 119307280507029) (lf 119307280507029)) (lf 68723570810909) (lf 139103053652125) (lf 141304358969569)) (node (node (lf 35736342732825) (lf 16643981376) (lf 35736342732825) (lf 35736342732825)) (lf 1630279) (lf 130307766132933) (lf 3522869)) (node (node (lf 58826892337187) (lf 126459138850916) (lf 58826892337187) (lf 58826892337187)) (lf 1827023) (lf 68726792429613) (lf 3359079))) (node (node (node (lf 11879456905) (lf 16912449543) (lf 11879456905) (lf 11879456905)) (lf 532535) (lf 119311307448473) (lf 17181909224)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (lf 1135011022027194524) (lf 140202833862875) (lf 3416479)) (node (node (lf 1008894837821505688) (lf 116561655005256) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 44535120437257) (lf 66527500755045) (lf 3178821)) (node (lf 130304007577765) (lf 5839167571) (lf 139104127393965) (lf 3441009)))) (node (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 52232775721031) (lf 140203773485287)) (node (node (lf 83418980732527781374738436) (lf 136349643374616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 94905178124558541550665770) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 103914386137229) (lf 131953610063926) (lf 103914386137229) (lf 103914386137229)) (lf 140200551833775) (lf 123710025212065) (lf 3277077)) (node (node (lf 55528894341157) (lf 16107823216) (lf 55528894341157) (lf 55528894341157)) (lf 1794253) (lf 136905372803301) (lf 3424597))) (node (node (node (lf 42334217805837) (lf 12080021511) (lf 42334217805837) (lf 42334217805837)) (lf 131953275027628) (lf 48934106603545) (lf 141303419347177)) (node (node (lf 118209782161559) (lf 126454307012636) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860085) (lf 139103053766869) (lf 14093884494345342271550)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 46734412161093) (lf 128658297356450) (lf 3359011)) (node (node (lf 319525) (lf 125358687682646) (lf 319525) (lf 319525)) (lf 14832738501) (lf 68727060930667) (lf 3408225))) (node (node (node (lf 1433759) (lf 14362001415) (lf 1433759) (lf 1433759)) (lf 12148048020) (lf 119311441764553) (lf 8121147447)) (node (node (lf 7969714099905612644488) (lf 126455380754476) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665309) (lf 1826911) (lf 141304224686305)) (node (node (lf 53330676293661) (lf 1695811) (lf 53330676293661) (lf 53330676293661)) (lf 98531217821735768159698950) (lf 13208400242012188368966) (lf 3391803)) (node (node (lf 10994736881380318601250) (lf 139653278580836) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 62127843418185) (lf 132507057873069) (lf 3506535))) (node (node (node (lf 1543675923) (lf 85772107743256) (lf 1543675923) (lf 1543675923)) (lf 991287) (lf 136904298930329) (lf 140754200363224)) (node (node (lf 18143888236565) (lf 126455917625396) (lf 18143888236565) (lf 18143888236565)) (lf 35738356244511) (lf 140202699612375) (lf 3547567)) (node (node (lf 2886000675) (lf 126457259802696) (lf 2886000675) (lf 2886000675)) (lf 99135754527527676485877768) (lf 62129454243913) (lf 3342663)) (node (lf 8707655931444491223180) (lf 5839151123) (lf 1957999) (lf 3539313))))) (node (node (node (node (node (lf 1327238) (lf 3375481) (lf 1327238) (lf 1327238)) (lf 4228243499) (lf 12544182333624451366932) (lf 69826572574767)) (node (node (lf 46730922074131) (lf 10201071640) (lf 46730922074131) (lf 46730922074131)) (lf 434201) (lf 8255152219) (lf 8523833451)) (node (node (lf 51129505521677) (lf 102266795671606) (lf 51129505521677) (lf 51129505521677)) (lf 69823216705591) (lf 53332690051153) (lf 3244301)) (node (node (lf 11476983971) (lf 14227767375) (lf 11476983971) (lf 11476983971)) (lf 128106595131529) (lf 66528037642341) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (lf 4362477613) (lf 103367511432038389123694614) (lf 1974385)) (node (node (lf 116558702772373) (lf 100066027552796) (lf 116558702772373) (lf 116558702772373)) (lf 104466222637210) (lf 68725987057749) (lf 140754468700348)) (node (node (lf 4228128799) (lf 12482797626) (lf 4228128799) (lf 4228128799)) (lf 35738356260897) (lf 8302034753247350751392) (lf 3408153)) (node (node (lf 125906229502117) (lf 17046683727) (lf 125906229502117) (lf 125906229502117)) (lf 128657491869900) (lf 1080992019110461640) (lf 3408215))) (node (node (node (lf 112160656195725) (lf 12483354682) (lf 112160656195725) (lf 112160656195725)) (lf 3959873587) (lf 48934106505241) (lf 9445818463007429755056)) (node (node (lf 18143619768341) (lf 98967589650476) (lf 18143619768341) (lf 18143619768341)) (lf 35738221977629) (lf 123709890928797) (lf 140754602934462)) (node (node (lf 14966579351) (lf 1695808) (lf 14966579351) (lf 14966579351)) (lf 55531042021381) (lf 13134568226422339960868) (lf 3440941)) (node (node (lf 401445) (lf 139652339056726) (lf 401445) (lf 401445)) (lf 1695823) (lf 68727060930661) (lf 3539297))) (node (node (node (lf 2214731789) (lf 15301927012) (lf 2214731789) (lf 2214731789)) (lf 105015642742935) (lf 136903762043081) (lf 7986798647)) (node (node (lf 32437673631771) (lf 100067638165556) (lf 32437673631771) (lf 32437673631771)) (lf 103915996946589) (lf 53332690001951) (lf 3195139)) (node (node (lf 87046200935750735069642768) (lf 15435874371) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1646665) (lf 16040927463) (lf 3375425)) (node (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (lf 62128917192721) (lf 132507057823949) (lf 3211631)))) (node (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 120960776315076) (lf 110620845065368920025317422)) (node (node (lf 46731190542357) (lf 13892780056) (lf 46731190542357) (lf 46731190542357)) (lf 991297) (lf 104576584825608357357961242) (lf 8255135803)) (node (node (lf 85837127663781805736280084) (lf 12214460470) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 96114251527134608588390430) (lf 12986944728738600517712) (lf 3244303)) (node (node (lf 3020202019) (lf 15033172047) (lf 3020202019) (lf 3020202019)) (lf 8560262138234951729288) (lf 8121032805) (lf 3260747))) (node (node (node (lf 110511187435657) (lf 3539327) (lf 110511187435657) (lf 110511187435657)) (lf 4362477585) (lf 122060287959190) (lf 111225344864161882050265136)) (node (node (lf 47830433718291) (lf 109961632350236) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 68725987057693) (lf 69827243663455)) (node (node (lf 6375596059) (lf 116560715481146) (lf 6375596059) (lf 6375596059)) (lf 4362575905) (lf 9445746396616225063072) (lf 3326235)) (node (node (lf 6912598055) (lf 125358553464916) (lf 6912598055) (lf 6912598055)) (lf 5436448781) (lf 13355992209000642732074) (lf 3539287))) (node (node (node (lf 9961593105864873607174) (lf 13422362631) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538661834773) (lf 66526426865737) (lf 1007699)) (node (node (lf 2214797321) (lf 11543273516) (lf 2214797321) (lf 2214797321)) (lf 68723839311901) (lf 139103053717709) (lf 141304359002353)) (node (node (lf 53328528793629) (lf 15301640256) (lf 53328528793629) (lf 53328528793629)) (lf 125908377215173) (lf 15906709733) (lf 3424565)) (node (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (lf 909391) (lf 68727060930605) (lf 3457381))) (node (node (node (lf 82209907429036952849055752) (lf 16107233392) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282282134) (lf 136904298930389) (lf 1693419988264484952)) (node (node (lf 10404368998033204142098) (lf 109963242962996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 851282596235411612) (lf 105785658228184424664121374) (lf 3285391)) (node (node (lf 123705863938201) (lf 17046683715) (lf 123705863938201) (lf 123705863938201)) (lf 57729796874311) (lf 15503777959) (lf 3506497)) (node (node (lf 90673421238059478307651620) (lf 139654620758136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 132506252353737) (lf 132507057627309) (lf 3342703)))) (node (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (lf 12819226791) (lf 120960574849172) (lf 132507192090799)) (node (node (lf 46732801187861) (lf 125354526933016) (lf 46732801187861) (lf 46732801187861)) (lf 34638576115739) (lf 122060556427418) (lf 1711436586065559612)) (node (node (lf 121506572230805) (lf 123157516910646) (lf 121506572230805) (lf 121506572230805)) (lf 140200551866551) (lf 12986944727638820388896) (lf 3457297)) (node (node (lf 6778363941) (lf 15435874383) (lf 6778363941) (lf 6778363941)) (lf 876623) (lf 136904835916005) (lf 3342673))) (node (node (node (lf 24740957921293) (lf 10470088732) (lf 24740957921293) (lf 24740957921293)) (lf 132503030849709) (lf 53332287348821) (lf 132507192107217)) (node (node (lf 84023517546408279781031942) (lf 117658213859356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 68723839311931) (lf 123709890978005) (lf 14093884496544902529086)) (node (node (lf 86441664369572614550798358) (lf 126456320278586) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 581699) (lf 1925351) (lf 3522845)) (node (node (lf 127005875364007) (lf 138552693194836) (lf 127005875364007) (lf 127005875364007)) (lf 7315628109) (lf 16040943787) (lf 3211615))) (node (node (node (lf 1695889) (lf 1695879) (lf 1695889) (lf 1695889)) (lf 103366241058964) (lf 53332287234073) (lf 8523817079)) (node (node (lf 119307817394327) (lf 117659287601196) (lf 119307817394327) (lf 119307817394327)) (lf 68723570745373) (lf 8265136760400524181660) (lf 141304358904033)) (node (node (lf 53328528777241) (lf 16912449600) (lf 53328528777241) (lf 53328528777241)) (lf 56630687899719) (lf 128108474179749) (lf 3424567)) (node (node (lf 58827831877675) (lf 131956697071716) (lf 58827831877675) (lf 58827831877675)) (lf 1958095) (lf 59930162339885) (lf 3408231))) (node (node (node (lf 14026940553) (lf 16912539772) (lf 14026940553) (lf 14026940553)) (lf 4362526745) (lf 136903762026649) (lf 17181909208)) (node (node (lf 102265185861787) (lf 117659824472116) (lf 102265185861787) (lf 102265185861787)) (lf 1564735) (lf 140202833862871) (lf 3449251)) (node (node (lf 1008894837821505680) (lf 117661166649416) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 48933166948361) (lf 57731273498697) (lf 3342661)) (node (lf 130304812916909) (lf 6107603027) (lf 9298240007368016167116) (lf 3457393)))) (node (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 103367511432038939215151174) (lf 140203773485231)) (node (node (lf 99516339658901) (lf 138548666662936) (lf 99516339658901) (lf 99516339658901)) (lf 94905178124558541550665754) (lf 53332555816989) (lf 141304224522429)) (node (node (lf 121508719730837) (lf 136351656640566) (lf 121508719730837) (lf 121508719730837)) (lf 140200551833759) (lf 141302345490593) (lf 3211543)) (node (node (lf 55528894275589) (lf 16643981391) (lf 55528894275589) (lf 55528894275589)) (lf 1925325) (lf 132506789388489) (lf 3473749))) (node (node (node (lf 9887797112474236461060) (lf 12080701492) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 131953275027600) (lf 53332287348809) (lf 9445818464107210014928)) (node (node (lf 118209782210711) (lf 131951865233436) (lf 118209782210711) (lf 118209782210711)) (lf 33539064438813) (lf 121510733455517) (lf 141304358756543)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (lf 55530505183301) (lf 1876069) (lf 3408169)) (node (node (lf 2617548809) (lf 126458199326806) (lf 2617548809) (lf 2617548809)) (lf 15906480325) (lf 62129722712109) (lf 3440993))) (node (node (node (lf 1695903) (lf 14362402902) (lf 1695903) (lf 1695903)) (lf 103366241058964) (lf 136903762043093) (lf 8523800679)) (node (node (lf 972865490711134356) (lf 131952938975276) (lf 972865490711134356) (lf 972865490711134356)) (lf 139100906021045) (lf 53332690034775) (lf 141303956250849)) (node (node (lf 53328528744465) (lf 14227767363) (lf 53328528744465) (lf 53328528744465)) (lf 127008023060679) (lf 13208400242012188368934) (lf 3326269)) (node (node (lf 102816082665643) (lf 131956831289446) (lf 102816082665643) (lf 102816082665643)) (lf 62128917192781) (lf 139104127639781) (lf 3539303))) (node (node (node (lf 1812127763) (lf 94568200896536) (lf 1812127763) (lf 1812127763)) (lf 8120623129) (lf 136903761928345) (lf 8523849851)) (node (node (lf 15944730714125) (lf 131953475846196) (lf 15944730714125) (lf 15944730714125)) (lf 69823350956091) (lf 8265145767599913156766) (lf 3383707)) (node (node (lf 10699336765825203077155) (lf 131954818023496) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 99135754527527676485861384) (lf 7584161895) (lf 3375433)) (node (lf 8707709976289488486540) (lf 1744981) (lf 62129856929895) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2be2379c72507321bcc3c84b1789ca1ae24adc95b05552c2604f825a8deb1e6c37a876916120cca58ac2cd0baa1a6a589c4cd0d4d2c4617586a6961f11e433c4b0d85ee0cca585cae506a52c2617b826c960f0a144434b0587de11ec2974b0394922052580c4a70a2d29f653e87d495ff1b3433941fb83c207ea57ec31704d92bee16282c911c52be6269841295ef14ec1d34af5877a0d4a579c2e915e3068412f4aef83422a82399c8190e652bb6369867295d706240034ae98b722b9e24c86a295cb0efc1de86a295c717943514ae18dea2b7e404866e95bb0d7c2184adb8cfe175434a4ad98ea6158a56bc6850d2d2b5636c86748a47148c0bb474983e61d2434a4ad38ff22072568c4730cf12b3e053825c8f4315d42a446fb8f4219bc37d880e959b1f3c3fc879e959704ec03149fd909618ea39bc6fd0e6d1d2640e87f90e911f2e4fe87ca95931fcc563c8190f952b1641f863a95871534560c7cb0dea1fcc31947478baa1d1a55fc6f50f7a145a37bc6f70f7d2af623f8678957710ec55cc3f5080d2ade23f8aa8956b17b43524ab38a622262558c53111f91cae409872a90df21bc0034aaf90e6001a52eca5d0f352ab624c84129437286c3e54aab907e001a554c5a10cf120ee41d80068e87204c3a14aa781461052552c8330c752a8e505880895430ba412c467d88fe19f254fc6d90cf92a7636d867c953711fc23a89b49533212c003474783e6151c3a387cd901a1f3254bc847000d2a56368894c9527168433e441981461062548c9ad13721b544da4a8f88fe11a44e14a338bbe28ca546c5970ce5283e5078332951729243dd4a89828603e2543c3bd06a12a1622f8676881b10343534a83800e2a060c2825894ff06040034a7d904a1fc253dc6050bfe29e602783990e1a204c3c54a77874a136253ac33b082929ce2ce867294e3134c3534a6f85ee13743634a6d8b3a19d2535c4c5082529a62cb867494cf1dbc3e1c7c50f85299633885570829298e23b867894c3144452fc81714bb20643de4a5b94221fca52cc62d0d6a295e52487f094ab069c12c4a53855e0962507ca0f10451f6640687d894a312a40ae8510949f1a7c12d4a4d8c720972525c15d066529264128822948f1f644068828948b15a41354a43901a202a520c751100d28fe09f80c0947b13942884a3b89a61aaa3abc80d0ead28e62108a37905228d640687a8946717c41d34a318a6225f2507c8250ecd1d5637e875481b3283c06c4a2f8caa1a5c3ff8a2d904a2052515c4b50d2d28a60b98062944f1ffc32a4a23814a097a4adc1e1000d1d763be8715809e1bcc38a46ff895e144206cc0d9121a09d44a143f3810a096a06cc0d913061b0c30c897d10a225cc30d85fd0d8e0bdc18b831f128624a40318685056e1d744c0895b07e625e434b8815102e206c37f86f50dee1f543b487cd0cea16744bd828d1116288c140833311de0574457809f04b60974173818d11a217542a24a2587ea1952511c1c10abe199433b8a1f88d625da1f9c94307e6287c3a74a218df61e8250fc17308fa14b250ec43508c610141fa8976943720643b44a138ed2284640c881692b71d3c24c8a0912ea129c4bc817312b5282623b867692b70fcc295475d851e250a177c25d04f3068400340d9941e1b0c4b986150c361b1c17780d90d461a9c2f582eb05be0e9c13c890d063e14f607b849684f309841908141092d036630a897313ee22bc06c82af0d4a17b446882cb128503664b98615142225d4504897913ee22bc24c853d0bda18d42f286a111a2250c4bd82f70c3225f430a861b10a225cc13c890d062e0c7c494806301b207a450342798cea09e23a9c7c90ea320943ea453d928614f439ac275121909e613c89808a7b1a944b9861505ee186430d8851063e018c29e897b10a218ee29a80068c730694003453d92e627dc4578a0912f2250c16f892905d223445088975093225f429f80d9010a09740f4c1850a7903660ae80d9051e260206cc19700ca17f433a86770c7218ec21a80d90e6a07a42af866512ee11ac3a7c28d111507a63ea87d70dfe1bd439887990f921d7408884050a8a07a4327829c8e6b25c44ad884f035606bc0d6826f0df21cd437b879d080a0a341fa888b017a25da37cc111021e00e407480e70006013c37388130e19036621a864d0ca610143cc879d0dfe1bdc3ea87350abe04440d5828d006a09bc44580d901ae01ea177c6c7141e1b0c30c897d0c2a186c2fe897311de284c4c086750c6a167435286a312f60abc24c89f7141228440cc88af12f225d404b82ef04a609141218929062e2432177c8af11de025c0cc874d0e9e1d443a986ff0dee1be437d87d50e6a1f3c3d085450a920ecc1a382ef0abe192c2028a19886a19da177c8af055e21444b9895b109e06c40d6890d062e0c7c17789431252018c0f3815d0e0f0194375c111021e010407487070dd3000c37586e8942f15143a88a158ff21f3a509c2851285283e2b88a0f0cea26023b8c6fd0ee1284625e84cf074d283e3618619141b160c4be42ef862e0bba505c8190f35282625c84c9074d281e042825e940b000c1cc86e9100a1e32501c3a509b5280634286948de3000c37986f093ff205c4fec819101127ee4948935125e0d0420149f98306001a4fbc4c109aa0e9a4fac3df095a145a4f9c34f081d) (ReplayFast.packedGroup 6 0xe3f580028e432014390471b900a1c6a3bdc8050ef51ec64098b248dcf204c373470590261c12385c8110e151dce40887e48e831dcc3a0474b8ee61d2a3c1c80d0f051c6640c87188e1f206438747138f8a1c4a041c7c501051eb63e287ac8f0f1f143c347178ff21c5a037c7f900dd1e163fc87f68e7b1fe43ed47398ff21e122d7c8250b5d123e412848e82ff20940bf46559006195238cc8010ca916be3f085ae8e2f1f8c2d7448f8f62123a389c7b5091d1c3e3d9848e82ff1cf40bf41378e7204da041c719010501be38b806e809f1c4c027470b8e16013a376c70f009d000e37680028df30afc37c4369887e0da25eac66517a91e261e4878885f30adc17c4a1d88f228721ccc3cf07312f6e2208bda945b1b3c5164c3f8aea1512291c0790a4502d600a80b48c230f3c30843eb87920faa307c3cf0c1d184e1e7861289e30f3427844ef879a13ba1a5c33506950d2619a8348805b004c016435d80320d721adc01906b50d6600c835887d30f241f440b7802a02da312c3d70c4930f618b86ca974f1b7c5d34031803600c2061c01d0185030600e80c08373007c0dc462387ae188a280c3d50a01140e1ea850289ff0f5427f4033803600ca61dc11716a128fe00e8a3e98730f643184c37974a1a5a61ac78f116d1c46388804e9683000c5a0871e969f1adc31682230d6a18b409a8233061b2d3c18646e78dce000a619c34106f51d6e31586330c0208cc53c4239904a1d6a11bc239046e018a618c0ef0545289e4128a26985f212c0c280068f1717cc2f083a687330e64307878b10261f9a405ca49100d05e6405867f02f130b626e842a985702fc1364c2989221b1a613cb9d0d2d1f5641287d50ab9309605e842c9847007400f8268984315ec5f249ff93fe1a4a60fc19913ad15ee32c857b0cdd2cbe1708b2e983b13b42758a7898371004201473b8e76013a1b4c50f06d2107a0b2c04f02ca1cee38588110e7517de0fe83c30bed02ee05d84f9085930661ea83d10a59305e0d886030ac93056301855e982719fc34b4c0d981a24da608c6e50ee92d3e5a7804e8e231fac3884c0f8a6224da606c5311269114e22584531129302e0cc88da9813124c1534c07926624fc272893089b703ec26d440188021522602c3f508092b864358006902f2b8440b4bfb86aa2fea601c49108553006298889697ff02b42104bfd8a62253a5fdc33b071528362ca8a0c97f30c7418f806297ef02f40714be597ca253a501c39f14052fd618f8be697e70f5c1e886448cdb19b42a24bf18b0e15123cdc80b1012203440c881b0f362fbe34b864f08052fb61fa842297d717542e789d694ff09b4135801d14fd2fa61f0863297cf02e41364be58a6225420bcc1790d2d2f8e26e842e8c4b14c4299862497c3091415e825297bf0fec26f841e97bb19fc35c4bdb8cb619ba021c04302da0482371c8110dc6000a5ecc65b0b0e19ba5ebc0ad08451c06402870097ab15f41ab8bd386f2107c5e8c7a50efd1ea628886f78dee1ea25e7c9e50cce248a5e6c9c70cd2248a55fcabf102d2f2e2b187511029011e1e2804697931a145e3c4af0d2d1e463c88398978b0b6c12f4bc38cf22f0633b85a30dc12efe09d813912b209b45dec27512452eee2b88678977311742094bb787c60df2565c26f04da085c5654bb597522cdc34b4bb3857a2b5a5d8c7cf0a892ebe1fa84390682101c5d6cacd0a852eae2ff8a049753129c2024ba78b4611e433d4b33966609625d2c64f08092e8e0d5826e97430d042a14b9f85ce09625cecb3708092e6e231867697331a545cbca5b0c652e561ab856297271f3c2a14ad382ae145a3e7cad30f9d2e4622b8b728e53171c34a46fd8dfa1ca2386c70d009d2e3e1ab855c971b028c12d4b8b814a096a5c4c59b0ce52e1e0228200970b11e433b4b8388fe19da5c0c3eb16ff013c3c988110e152df63b8833296f719bc3e5c7cb0a892a8e551840496f302142024b7794ce145a5bac6db13a52dce1f0851696e32b34203478d8f1a0e62512cac70e7d1ffe1fa8665080e28943cc88250ffd2dbe05e843096db0d042c4854c96d711ac33c4b69812e2d9e2548b6096cb172c2a24b6188922d825b1c34115712d861a0840a96bf11ac33b4b5d87ea271a5adc47d0ced1e3e05e826c8ddf0e64377878e96b306ac2b14a2982d628a25abc59307c20df25aac0bd04dd1e261ef83e7073200fc3c488110e052d4e332860309ca18c420f87f10f4b20943d24b51892603e2188c04f06222d3e38887eb0ec12d362c385c70cde27fc34a4a2d8c2a176c31f44f389e610aa411ca2d0eb51d3641188250e992d2e29c80069693176c5a3c5eb074d2d1605e842e8dcb1b943c4839895bb02f456e4b438c06139435d4b4190261b9a11ac23507ce18ca59fc67f0d2905e6406881a82eb05d40298178967b16ac2a146bd87ea1082035c37b00d60de235dc6bd0c921aea59dc68b05390be634282f90d2e2ce65098332966f206c3cec80d0f39148e09c8522966b027c18d4b3393f20a92598c1e105492cbe0ef8063164703cc18a82a683bf077c5914b2d87ee12842044b2b839e0a92594c6030c552c9e2dc86aa964b1e2c1cc4af9814a2be2591c31305492c862dc86a2963f1b343534b1d855e096a58dc2b312790c6e175825a86330c6418d80629633078415547258142)) (q (ReplayFast.packedGroup 6 0x327c62186770cea10d42b886a705d6254c46688ab0b3a1664047894f12a2065c37985a31296250c1ab802b068232841bd46fd958e1e02379c46308ce25344a184a916c20d042d5c79f142a152205bcb2718d6327c05b88ea8773065c1dc40b7993e0d7462186770cea15c435382af05d62334455822b0b5602dc49245ab85d622ac0478c43119a19dc21a867512960fd42d5847912861bcc42f894f032e0d045b88b6c8de7326433a45ab92960fd42b88481129a168442f894f032e329c1dccacd0a8902de0478945128210d420d846308ce25344a18157095200ac1f085170f8e1f0439b86fd0f0a043c08880d10c6618c403f80e701d60ee405b85ab0de532fe17688a4997b1a2c17f8b16997723cc1d34cb98b62188a65bc26b04de32d60a280c2996724441d34b2798d60d7436c8b27195b0a344a94b2798d60d745938ca3851a2492645c26f042e06040dc4b2798d60d7464f890910ce3194475844d0d16328c4a8865f0c062c9c4a584e50d6a20b43d686bd015a09b4137821719152c9e63289510c0615fc656894f164e0ba4466822b1963065c2e58545195f2b243164b2798ca09640c68b2719220bdc135818115312c9e4138ac7164e151205fc0bf0a0210aa656cc6512a2180c2bf8867089a32344a183e11952096455082eb119a22ac11581570952323e647863099571f0c3fd4ca9834a2a62651c86718ca328c4a58cab162e0bdc654826a9957319443384e50cc2113441687ad0d7a02b41378ca9836a2a62653c44d011e12a42024ca3994e219c2268c87194600ac4a14ca7831a2a844668531194b065c4a74ca390ce321c4a183e10b2614c44a7834106fe32863c08ac70a91327e146835c993b085c0dc4c9b8d162c5a64bc085163932463458c82991b168423386788d532c5c48a435d8d520d720e2c1c506f52c86590854496ef1ad451b841e958708ac2e583e115852c3624d84a50f211aa6140888686bb2214440835d161a221c44983f50cea15c433b84351922225423c888b0d52226c2cc859d1132225c332835706822ddc2a487c90fa21e943c3841f192e0de2354c6771922225423c888b11260fd433a8435191a1aa444b8c998a9e1a8a64bc4dd07b214aa354c3410d522ddc5b687d30fa21d2c51084070806021412d82af05d20bac43f8c9390fa042c0f94c918cea15c433b85050902168c2cd85a11136226444b8c8d0d522ddc2a287d3158e1dc43f9862d0bfa180c45086a70d8a0abc17582f7149621f2586c8810cea15c433b843508c6119c44a888b1922226c2cc859d1132225c1a08b770a921f243e987d114921dc43c38a210f86221c2b88881111a20c44448c9311421a9c35182af05d20bac31a887f10fa1b14113815d1619324e34582ff0cbe1ae435b860d0c12324c64ac3e307b631ca649c4e906820dfc01480250e2231cc38e84a516c2100c28b83f902ba026a648cc8d110e19d42b8867708ce222c231889507c210d435386a305d616e443e863309520574647c7fb0f86145a646c22b188621fa5bbc18d032e2a8443f46a98b72172c35482e910fd0d7644188850db61b34443889511421a2c17f835d1126198421b84e50d7220b43d686bd015a09b4137821716ee156c645c1b90302322612c825d05d6029a5bbc883113206d43fc435d8db21b3436d8b7711320d740c68aa110fe065c6004b77910e226c11888a1112a180c2bf8c8310561e14318862d07c216e444584670cf2168444b85cb10fe0ba4355435d910e1b6444d82310db6225444c8c8711160f84224835d010a096c15782eb10fa12a40ae8b7706650d7636d88950d9a1b6444c8c871116226c2c9841b114222344448531112e0d041ae87d10a910d761a0844907c21e1c510837916c21524203835d093612943e4864b0ef2292435b86010f612c5e3308b16990f119c642c59b0cf1320e32f86030d6d32060d087f898ff1bb43bd835a98c3168c6304c7d8cce06c42bc856298f71e0c3fa4c7988ce2a4a63bc59118eb0d042a44c7389c213a453c4c718a622782637c53913c131b62c5854498d709d413d888698d3074c0bf4229845200dc0f94c6787f21012632c6cd12b1318e2e58b6c98c3119c339460f809e1fb43074c5f900231760d0825898b7226429c87f898b32bbc3f24c5795de21ba62acaef1005314e57787ea98a3166c4bb4c4f87be29e2619c591186531361aa842c98971b64624c5990ce91ed629c87b4988f2bbc54b4c4595de2aba621c2e90d4d3106015845716ad2d9617b86c6964b221c43bc27b1211219e36d894c90c7065c2a2485f8b96253a42dc22b0c65215e13a8855851a220a426c19716c920de1168632906720cc45182b3115120ce15a82cb1195209636c88198b3219ca409c4af02ba043a112c2250b7a29e2154c317055903ce07983150551204618b82a48927124c155480d83fe17741d3480583c22a62401c863000d200643b80068ff320cc00347f79086001a3f5c85b000d1f9642f80068fc720dc00347e190ce001a3edc87b000d1f1642880068f73215400347b58042001a3d9c84d000d0d961e9836486c30f4c1b0436387a60d8a3b2c857000d0d761e5835c86b70f2c1ad435987960d621aec33706b90d6e19b835a86b30cdc1ac47638eca1d8a3afc7650ebd1d163b287448e5f1d9439747098eca1c22027c7b9009d) (ReplayFast.packedGroup 6 0x24c41f083f5050223a435282af05d20bac46588a90b9616fc2e884a902ba24d428b85970f761f1c3df87c1126e1e943b887830f0a19941ab83330c622d5c2118bdf083e0834014813314f128ce5058404823719d449282311baa24cc08d88cb1946221433b8a0908fe11ac4978929126232ac1f088a90c660bb464c87f3146612646f3411b924a08c46ea8933170624a41f08b530c661fcc5638df7126a165c49b8dd31baa24cc492823107c218cc3fa87830fe21e9433b8a09086a11ac4978931195619941ab88a917da2d5c51980ad00461a8c08f811b01b52e0e492828d170622125a9c9250462375449983e10c661fc43f987a5158e37dc49a85970bbe374c49b83e10c4e19dc504843508d624bc49883f50cca0d5c5a9841f127e137436186c7063a188a6fbc19716da37d6497828d141222126f9c54f0d4929f653e855c9be31e9c3d58ac70e721cf42a4837b037e158a6f7c55d0fba1f643d68829083e37b63278d889bd71f345d04a338d4e130451986a49bd306642a44de79416375a6f2ca0b0f4d378e36d86769bc3150c6efcacd0805377636d8dce9bb7178c1d345b38b6617e26eacdd51249376609e85029bab1b6c6ea4dd787ea0ffc494843913f5375633b847d1ba70a344424dd188fa19ca6e7c46f0ced32ae25483e1089205746554dcd834a09626e5c7ad0fb9372636686c4993b09bc64e826c9957145c65586329b8f096c6e2c69f0ced370e36686769b831ce43e04a87950e104a6dfc7511b7b364c3614a33925a28ca6ddc475082936e64838685124136de16482b711d1365615b8d949b6b038c070816d01551db63c2876c973b023c25a8b9d1aa9284e11685cf0666284c34a4cdb99b60ac44814db3924a0b0c6a282c1115636c66bb88cc9b5f117c2154779842e086436246e78c960fd41fc85630dce1de41ac4dad850232ea6d5c3410b222d84566854c9b5308540c381e2975f197c1ab84e50aba14543e187dc95730d04228866506ae2ebc55c87990f3e1d4439c855d0c520de26d3ccaf0a85369619d838c8e0b043c088812d00821c14386475d8abe15740d7875c9757158c2ae81ad17551d763ae83589917322c1364da38142104a6d0c351081d367e2e188629b3b0d3c20a461f8c3e1b126cdcb3f1b33296c3164d9785ee334a6cac2af05920b3447488cb1a9f353c12c4d938bfa15726c8c2e71b1f09640d087ea9b1b36042ea8d8b942a207434a4d898cc2139435a4d878d2a296c3154d85834e2e7a6c1c4490816333419e8a7899d31124253869710361f343ce8815068216445b08d7f1afa100c2e985c10ca6192c1fc84010f2233a40cd86f09b0317544314d7f868216442a14d7d87ee12846ae86969af7173c1158b98961f16845874ab9887a2ae26bcc7390f3d35de1738d709aeb09ec14689089ae710f46024a7b8c6618b41f383df14f535c612c8d6f83422a626b6c8ef0b3623f26b5c085080d35a612c8d67834221ba6b2c44d1751358e50886969ac303ac0944d5f8b06356a6aec81b0f3a100a6adc5310a6a2b826acc5c71a95355e56288fa824b049409985109aab1a141618a2a9aa718543614d51831a1522456c835115a29e2618c65307f230c26a7c1a1152d35363a1870c9a9724d429a8a969a932b1c6a3c347033615226a2c2b7057a23aa6a1c3f7080535064fe894e9a7f22fc17388de9a7b22e417388d89a7714d43ed4d3980560df269bc4b10b9a1a4a69ac1a7034a20ea699c3c9079a143a698c339066a100a697c79307d134b61e483cf0c5534ae0c685449a53264c4b2886514f1349e2ff855c9a4b1f9c3094b7f96fe0fa2691c9a5074d348626e86b8968f26241d345e58bca2d1a68fcc9f0bd6254a68ec5ed0bea34722f2c5e50be234764ce83a6968f275c4ca8b469a37196c35e4d1989ba1b0a68bc22b04622332686c1990a8934260c88544816f02dc6848d0c9a2b03ec0534d138ff234460c0826a9a1f092c1fc87189a1b0a3c4434d0b85d621f2684c293016d341e24d85109a0b0bac4554a95952a2562681c3c9079e18c2680c3ab0752102a67fc2e905d6228a67ec7910de209245134cfb87920f3428a4cf987be12942874cf7880a0ec42034cf58752145a679c18104dd0426084840499e30ce419a840699df25643678952891f0fdc242840482530fdc24d84e1091d049e09381290d7133b61e783cd0d6933ae1248ce899931a2c2748cc899d306442008a2699cf1a2c18486070d6d33966678549068a1ec2671c82b0e7a1572670c2ff1921067e0cf8548816f02dc66fccdf113d289651281cc991f055c25483e1191d337e146895699bb11e46424cdb855e0acc12c8cd991c6335e0d0880099ab06044004cd3835609aa660c59317d102de05b8cc099a3180c32f86b4999f16ec2a24ccd87ee126c2024ccb8c0216ec3164cc986161ae2663c58b10c53306660895494b315fc3018a5898df2abc2bc8c6e998b19844e14cc3868a29e211fc05d00a608fa660c28d1139295e52b862c994314e45574c6b8a6a2aba05bc0b706bb0d744484c1198220d221aec28d129102de635835d050e02da381c1f303de00fc0eb86e50e05327e4a383a6981706546054c9985da1a9a593c2ed0d5502fe05f84308de70c0c18286ec816f31ac1ae8b27016e1bcc621c28d11d52dc62bc854490bf1b943c946f386ba))) (q (q (ReplayFast.packedGroup 6 0x2140a58d4f00460dac06d80ad17da19946074d4f87c2303c603c57d06ae0df25d5c93107ea24cc253893f180e19fc3308697102a206c40f87a50f3a211e3e183690805121e49988470cf2121c05e8bab1a9e24e42d18dfe9a9f121c08d86271c3a1b825d5c5711755121e33c85711266121c49b8bab8b32166c2cb8939125224d41f08baa97ab1a4c52f850e9757046c49e85c7124a36541188bd50c65121e498811b127a388c70c89390cf215c4499811b127a37e4327867f0d021a0c4928bab1252168449a85c7090e2f563f98ac7142215146c0869b0332232c25788e911520b9c6a74bab924a199433c85710022046c49e8845124e24ac1b383e106ae2f544978bab094e0de41be833d046200a46fb860514f2054c27385131ab31bdc20f4bd586ae0f8449f86650cf215c4008811b127a24b44238845124e24ac6ac8dd5093212ac257879111520284208833b17aa381c26e84e70bfa1814365871500ca2fe26eacdd50d35356608d8d59127937e649c86650cf215c44998011023624f4712892907c20d5c4928e27125e388434b881b103e1e0c3e183790a2e0cec0ae8df90829389e25383f50d2e375640a881b103e1e943c187c308460df428b80ad00463752712c571023624f449285a1126a171c34a8a5b090d388e49886791266004408d893d108a249c49586d30b461674492893f180e24a449a8d950cfe33a44978e210cfe1a5c40a881f14921f0c58b832b0a21388624c84af082637e605088a88023211c21a801112721b7c4998e210cf2168c4948363087e37e44984e21886a387e2cc8678982b15cc32f86708a1315cc60a4011802224cc4928ca3110a10d433c83b11252142449784391c2b24c405e8431108e0d8c2b5826e8a1324940088933086a19e41d88929023624f436a893f1946221428485c70b9e24d44658e151823028c0d3825c8a1315c408d893d1b2a142449a8597126e1dae118850a8a13046c49e8d95167e206c3e685710cfe08c45cc83730a850ec608d893d19ba168449b89350b8e1daa008c627023624f44928d951946221421a89271256141437086790ae2142470e8931087e24a42d0859b126a24dc2e384870fe62b1c50885430a8a1a5434d83b100221a043418c109c3b02f470dc42f0d7e09b2284c571023624f46ca84a7089224a42d0859b126a24dc2e382310d36206c40e87cd0f0a150c11a862d068a18142844da1873a12446d04e199b2a2492709c5a30cf127fe4ff866e9c23097412d818d055e1514707c7cf0d3537fe1b184309bcf282433a859d13f50c4627284e7062137560a580e2970b028c12e476b846215c46ca8b850daa24fc285c6031b35121e118862d0c0a18cc11a83df0a121f243e687a5090d1426422892b0a8636042a288cb031a00440cc88e904ba09646ca808505ce22a40ae84af0d3620843b887370e0a0cca243c6330cca2114493892b0ed6206c6ca869b0d2a141c24385090a16193c2108a7b02620cca5d5c11b127a24bc25383f512520d5c3328571108a249c495877f0f021e943a88a0b17da2f7c5d4840300fa0cf40078baa996306d4138463d8d4e18f43554c479b9610925d7c3e10a290306218842b028e0302338c6030ab9046e4928de71baa249408d86cd0db224e470789371c2215c46238929175e211c1b18671086202f46e94c479c2215c408d86d912721b3449f8e0f126e180c49285a1126a08c414088e9188e32c44654baf926224fc32f89331bfe10fc5d74e1182361b3470789370db224e44928dd50cf238444948e191c26241a5d7c32b175d38662be893f0cbe09dc180888508d637fa709ce0f126e046c36c89390d9a375433c8e11125215f449f865f124a386413582f71c2637fa70cc11b0db224e42be86cd127e197c30189251baa24cc0d58231051a326444287f108d61d4449883570ac92ebe2be893307c224fc3018baf126138467088924947309ac13782f7015a28e435d4e1786ca119c1b14e0f924a383c494859b0cf2384623f8dd29c1f24947078531126a38444658c471c2b0a044744e1182361b6449c85891c21384e2358dd29c23046c36c8939124a08b46ea893307c21b342e586330fea1fec3e18e111bd624ba708c435126611dc22f8885180e058428a4e0f82361b6449c89251baa24cc33c85710b2e24d41468281110a23a462388cb032e2b0c19d8341125e028c6e384109c1b028c2094e0b94ba100a701c6871c0538261fa841e9c0f0de42ae87510efd38166e083789c071a2453c4e01951614526ffc93f0c0624cc4988b4306ae338a6fec4bd082537e621a845716de2212323c7510c8d313e1f38c4e8c8f334c2af45ed8bda189617486a48237249408d8dd28427191c31f82130c492dc60cc8b708237046c49c8df9125237ee2d1867c9bf3046c49c8df9189224da6fccdf9141224ba6fcc11b127237e453689349bf30d042bb853f1baa24cc2248367023624e433a867708d624c4332835707ea37c420f84dd180e1b0c2fe86350aba1a8c3a884990f32375a6f8c5771be137de53e86308237249408d8de784ea241a64cc3e10b2618c2606c3e10b7d2e0e2e5862c96af2b1c4314b5388e62e222e8c3c30d4d16fe22485168237046c2c5857f1819046e49282311baa24cc42289271256046c2dc8ca3110a19d433b8a09086a11fc235892f1252) (ReplayFast.packedGroup 6 0x3b960ce85cb1d0d36863a88a491cf2365c5a140bf9b5e368405f4ee38afa180c6f74ee1811e2d9a76fc5770ac516be0eb85ae9dbb0e7c1a84edb9d8e001a1f1c3e302c6145a76cc3e30a291bde37b84249cab15dc5ca43b79caa0eda76bc2e717153b56137814504d53b4e0a4843297df0d045f74ed1862e1b12758c2af05ba3ac232ac4230f5a1952767c2af11d622ac129819d05da2332766c7ad0fa13b2e2fe8d189d83115c1f08ec097df2e4c34c4a7d94fa18aa55fc4af02ba2afa198c3e108920cc2580ca0b14222fba198c4a7172e1a6c198881f0f862c02764c4dd1b5e224a758ceb10d29387620a84130676126470e4a87950e1052763c01d003e09ba762c2c311553b0e29a894e9d83055c2578abe84ef248413b8956827f04fc1544d4b8aee0d043ce87cd1a962d8275fc5c71b163a225acc75116b13af62e78b3e9d77197c30185c70ae638f431682f70fe209ac3a881ab1cf1296e52d86929d731c644138d889d6f197c181860d0d6d3ad659b8ba89d67057425488449c7b19fc2e38e3c9d631a140084eaf8b8e366a756cd9111a93aae16e825a9d530abc16f8011197a0bfc5074ea790363a963e6854a9d47274436c89cc9d430cac5304e9f859a2b6a741c4371d053a764f486cd13d53a6e4db86d9136528e61fa8a389bdb238c36688e4947319942728ded0c0606ac51c4e99929208b446a4e978b8e3a243e887cd1442206c72b4e398b8e38e47444ded8c06198473c8ded0fb202b4414826d05ee2d0a74ac9530db2255a749c9590da6254a748c6df12a53a3e3e78e889d1b219c4e84e8b8d9a19d25ffc4dd17fd3a262e38e878ae61512422c8450a21098e33084e50f4a292435e8263162d3a1632f85089d07096412e82af010a2ed2740c4a91c6539fe2e788c89cfb0b9c12b4e7b902a1d4473c4ded89ca180c73c87dd0fb21eb44148ded08410996123830704c939e62b9855e887b39e421e89ad088626aa21ec44d087a26ea73cc891112a10dc4494e7786720cd42044e7585be24ec17f8954827f04fc061478d814211d420841d98f1a07643764e73836a09ba738c03101c539be2b583629cdb129c34b4e6b850239a614388869ccf0a04732c2731211398e14089429ae712d46b94e61895e298216ac2d5058e255a5e3c67f178d22ce45983a69cbf382c2874e5d8cfe19842e3858914ae18043038695076220541ee83e51492307435c4def86ae198421f84e51bdd2d264d08b489cb70afc14f4e5987ae0f543614e57974a1a4a511c2e71445395634085c10d29394e1f0850e9bab37542a44e51817a118421847758b9606742a246e397622b6a1a4c6e30eea0d22727c35f08d22dba726c2050406157a725c1990a99392626a85eb0d550d2e22e842a801300241a54e47901239165638d809c87193c34c4abf957e1a6a720c45f0cf138fe22f84129c7b15cc7144e3b8b8e2cfa49ac8cb0baa24d271cc7cf167d13be3db84ee9c6f06345294e358e321f5a719c6b915161442718c45f018138be2e08191140938b61ab8bec94af295c35b4da78b8e369a715c63318f60dfa714cc830c06295a576c5a315d9389e05084109c4b1b4c33a46fd8a861bf41bc4e238d062f7c49c86969c430d042538e1d97261a6a70cc5c71741385624e86830d2d37fe25585cd0d350ede34b8695076e12743c64df58fae379e50584029ab3165c33c40118022241c13a892497a711f45e94a738dbe29ca5e9c6d50ced2f461a08bd297572f44212493994221e9a498cd590a1d24a627384df14f1046e39e879e802324940088df5023624f46ca8011127229b449a86750b3224dc2d189290cee10d42b88341051a2214235847d126224cc1fa83570cca129c6f38df117561e6420f87511b7b13746de4d4b8a92328e04289fb831a097249cc93913f6328c44249fb802219dc21a811b127a282423f846b08fa24bc494893112660fd44fd8d4a9bf308ac5cb4d0d8b8e34325d6c0c304d92e5e5cb869a93f70d042c483670b8e14fc1ff84a7175a27ea6ebc303060a29e26eac33b082d35e62bf86050c61338e2de86810d2932c6303860114f12ed61fa84a7176929865308696981f297c34b4b2987c215f459440118022249254bc1570dfd00460088dd29467286c199492b810a0972493cd7906fd211651987bc8763171c2c48b9886d7162c68642258f9e2e82008c2250dbe11f449289390cf20ec470a8225124a1b7c49c847d0cf20ec44948571023624f436a893f0cfe36540088845124e24ac330836b126e0d5c30182311b3616f424385cd0e42307467186b48e4300a41f28c0718f618c2243c603060606bc6418a470ac90dae11286d5127e198449286df127211f433c83b1125215c408d893d0cfe36540088845124e24ac2cb89350b8e08c459f8d9b17322054303860107ca0f743d28a49183a2f7417b830514f20fec21080ad19622a5a112c925023624f4499848708ee24bc253846b126211fc49480c500222114493892b1b2a2eac369893907c20dac32486810d061c8440d87bf0d36143c28b85c70b9a139c0b189350f221c541128c0f0afa0d5c3028df68e4324a41fa84a704c2249c495879d146a375c5d48403067a1e343908531126e0d5c20f842309ce353e03e80b486d724a41f083f5094e1a5c40a881b103e1e943c1879d0f86375c5d484030a2e)) (q (ReplayFast.packedGroup 6 0x2c4c51c8d1d03ca0c8c135863d831206e20f2c2df0c7a07941554d1d87420e8c1cd8dad128d28e64888275128d191629f83a307362b542fd41f7933a0e8468e8a3903ee35f42dc864495b30d5c56c8ba08c8b1914479855b0a7e30661d181e904b1191660c8b710f9a206c79641f7874228e42dc81f70c8a30664d486d31cb11916157895d10a60f4c1e883d507ae19fc7a489910dbe19142b885990b4626644b9865f1ec623cc16d892d128e0bfc59f88151042206c52487710f9a3adc5ee86b71742150c3048989067e36bc237898d183230740a5822f845e0cca7b1c67f1b162dc27a4c2af07420e8c1cd8b3f102a206c52487cd1e92251c6d682db125a32f44c6828d16d6223a7a4c3d307aa16642d1899912e62dc45d088f313120b6c6d7892d128e32f44c64e6f87420e8c1ea839b07ae1a1433f8e6f187a26a2796cb3f0592251a6bec999195f14e43b24b138d9e396257bcac7086a2b7a0f2cc3b04b5062e03083a303ca062c0f141e583ca07843b24ac19cb226a20f2c0610746062c0f241ff8db62c4a0fcc1ab16a907d62c483e11581068e2e58ee50ae632ba07ac539008903ce7968e86808b0b8400281e1008a2bdc7b380f303463d2407a41a3846e17bc0ff40f585c201140f08f67102207d407a81a318ba07e260fc28f13dd1e2e14789e083f30b840fc878b0b7207fc10f8c1f129e25444ac8e3d12a5307e6be85c7050223ea0fcc2e1031a307c0fc821f1ec63d923c5c3bf0f153d9e1708c5d170d2bde07a8af69ecb253c0cc88ea9afb0a046be88fe9ec73d8c14088fb1c7a24127b1c9d5033223f27b0c58b03360d1c79c4f5f810a395a7aec2c902613d6e0da826a9e7b082c10281cc978b198447b4b879cce23ac13a88e683eb0b840f0804503ea3cf25a0c47d0a4d07d607a8b41170e07d44ab828112062f1404f8f469e930bdc5984d2f8ea2292460a8cd106aa30b25a0c1e1008a0b847a4408d813202345a08d4e8dcb1b946974f598c063aba60fcc1f11fd3d5e14089009eab0a3c7a9c28911d51e2e3c588ff0502254a3c5c78b11fa3d4614089508f171e2c774c959050224123c5c67f190638a44138231158e3a244a7420187220e342cd83648347068c3c58200822f3ba423b81169e9f08c447f480d83c20b8415282ab0282011400280f5046e20327a6c3e107613d2e11889cc9e9306141004ee994463ba27a3c28d113d3d1614688a09e8719fc58b4ee99cd63ba44404f41922e3cfe13a894c9e7b06140fc404581ea01126edc94d12a6250c4ac8ee312a12e1e2fa8dda808b011457b480d83fe17bc4064a238342288a354c6a9122d0efe1df89d50afe275a1dfc5790b16277a08bc53503c20b8454383bf081e045c15543bf83c20b841a883bf030a2e1a79dcf3b0b16164c4bd4f3b93ae16444bf4f398b8e153279bc6cd0ba317443524f358c921a52799c9590daa2532798c9230daa245a797c9ef139e1b5c4f34b1980522eda53bc39f14ed03d617080f51631319e23989f2810f021c6334f2d8c0632ba795c34106b53ca6253844b13fd3c9e253840a8e9317540cb8748842716741094f25923233a44864f23948619ba106c6b9041a1ad2790c9191e3f06943fb47ed9e362322027c04f0fd92fbe2ea8bee9caf282c5088e569e3b060c3fb4f1b83421fda78cc0a5082d3aae257815d09ca10fc7194e77896a0fd421c8c269a473b1c5a54c31813e3aaa568c5a315a11cee2f385d91a45059e39d816695871e1c1bc4a398bde17746914a13869e36ea3bdc4bd0d451b9e21b8a3886730ce4373472184661c821b4c3f718610d6e0cb8ac284830b345094131894e19fc34b88151492362421b87a507ea1984272841f10361e74201881f0f860da458b820d0d7a04c41e780150a22143c03686ed0ef60d6c1d4870b0f26180c1f5423d847a01541204cfd866a33f25a7cced169d1d6e696875a9b0739dc6c14a7b9a0629ea767cd051d9d121e32f84868e43164c3904c318c9e30c2647c451191d2b0e2c98ac29e1719947854c95879a3252131c43704c538862bb8e2086230f341884cb1879e32c2627c3c9189d24a61e6892894b3197c52c4c1d879a30725bbc66116ed31ce1e68c729e2f19943ea4abf859e2afa5dac43717693c562bf8d0c86930cd41a44ab98afa2ae2456c8b111592b2e7638aca977f01cc5df4bc985862f226bcc2231af135f61738d689ac31a0c6be468f8d1e3582634c24918d1204e1678812974315dc5d042658cc609926d9cd951b6504a634481289a3710ec68d4cdb856e336a789ce9112993c4604f87f89a3b178c68e4e6f925a0e9a70bc9a1074d007e00f8e6e8043008470b436580420d921b1c02106c524ee008893a9e1b0fdc1fc86f11e193c3e0c381b89e1b1df43c883591a4d2ad636c8ab482370fd41ab84390682158c08d84069e1710e41ab83f50aee0d042a487c90fa21e943c38a2108460dec20380ad004602140704f098b3a27aa6f3cde70f013c1e63286a6977f2efc0bb4f0587c215f41bc4f038b3a2772780c0231c553bfe3e786989dfb06843ed434385be1a9a0cfc343033d3bee4778ee311ed3be62bb85449def10d422b843f113a2dbc4e14ef599422782779c341080d3bc62a8840e9ddf177c3524eed89322d82775c01d004210c21b0c02106c1249e49384029dd3310c773c0c51cd5) (ReplayFast.packedGroup 6 0x254c298894f14c6252433a86790d9a11fc75589569f0f3e1c21b844912ed3e1e4d5843f12e93d460178f509f0b00bc0314f5182da03926cccd990d2932661188c98928f3d444a34f838c960d042248402928f251c5e7cbcf0cbe198c48d499592b2198c4844947932a198c4a34bcd979a198c33089149f03228433188829ea33d447bfc28112a915ae5aa856b16dd3df64a8853915313dce7b98e4090331b7c40c4f7b914219844494f7988d602f45aa867b0ad610c27bbc9590cc2252a709cf711b5a11ac05e84311c260d8a7bac02f1b693d467ba8f510cbe3dda7bacf751cd53a364a48e8d1d2a250c4a78f2b11993dd67bc8f75158311ac05e8679158210c27bcc6611eef0a044ac4f758502252a7b9ce51158315ac5aa404380863b1c5604dad9b5a197c33089be9ee3228432f88988beb17d426a86aa9a8b09347b88d45059224927b8cf7112ad3db67b682c7056222a27b8c2b112793dbe4a482c9136d3db649282bb11553dae36786a69ed3133c1d34f67869a0e9a2cac5950b1e25ea7b2c3eb0a1d17c626785f10d453d8e0da8cb69eb33b1c31d4d1f92a6176c68f492d899e24b27a4c77903713cb635385e309822d1a755c9a5128536b66d689e49cdf06ac17b82689b5b19944e34b759b5a2dd44f84dad8d9a1b544e84d9d93721b344db4d7d89820e9a68ec6651355331e2678c9e995f252c3328950983322dc33288bc97f319944e04bf38cca26ea5d8c9bd0cca27525abc8d70cca237259bc665138927de20785f506a1015e02b89f681eb015c07a404580ae0112406c05710190e9e02b83a6965f015c5fc431980ae0c6211bc057046d2b2e02b8aca9453015c5144ac180ae2cba031c05700c5299602b80f5000d26a602b80f5153126963258649094e23ca4ccc9090cce25424cac5390fb5264657d895705a623324c6c66b127636cc15889568b6b0b5446182c911550ae6157866b12b2319479b86a70d4a263464f85e30b6a233440882b91275263661484c1062e22ac15d893a931312f42678e1692e716244aec5c71b0d251e29c87f681830d7c060492d8a6e327a488c5cb198d234e0da8aae916714c44de43ab8a220eac28a47738ee61e4a447c44f0cdd214e36d8b9a8ecb11f46f1473b8afa0d5c78b47058b8e161c79445e58b8e38821ebc22d12b90f562398d9c878f0d5c20f43a385ce2c221d0c3450a850e6e2e78694821b06c42844103821a040c288405780ae251a0fbc0fb01f10426081810880af015c39d405f8b8e2ec459f40579a3a179402b83a107460e6c4a3823103ee0abc657899900be269417586db0d9a0b7c4598991135224b40ae82ff03cb283c648405f80ae32bc4cc857f03ee0abc4a382310bca0e841d183d507360f5c1e3899500be0b7416d88b311a6173c146888f00c2262425a869b103a1e1431686030eca26a2030c0a314c6299412e405f925a0f1c4ca89470bca018402f870513221b540f247058d0a0f1c4ca8057195e26642bf81f7055e251c38288d31af60f844b985a1157a0a3444747058d0a0f1c4ca81f7055e015c4a3823107420e8c1cd82e7034e22cc0ae8bc904ea2084488877104ba0a34199888f05ee028c1368989017a3a0c4c643c780ae32bc4cc857f03ee0abc4a382310bca214c1e383a107460e6c2e38f5913521b544c88ac1125a1a146c68ebf0d2a2e64469818d0336208440e83e707be0b9c3b887370f0a22cc31684af02ba1814199892b0e092b061ea83d70ecb30f45f941f78eca09640fb8a39830a06a24cec6030afe08ac4aec5cf1b3517964ce85e516b626422f2c5e5147123ce1a085c7080618fe59b86928bcb19dc2f2898d08d626722f2cac10cee19d402b863f12e611cc2d0859b0bca262231fc63f11e625744cec88f051a251a4aec0571dc62664298899507c2139433b843507420e8c1cd8a0913120fd41a08e5f0952129c4598b35134918fe14089468bcb2654373899880af015c4a343d187ea0f421e9c34107ea13941ab83d19be2107a11dc0ad0849062e2728a6080af35f44ca85e5133a257442983c707420e8c1ea839b07ae18fc2d18dad12e60a3413a888f1222015c4d28e6f07a626a43698bd3187a28244c88db319d2262202bc5e503162674030805707a20f5c36c86430c4a08ea1e9c3a307420e6c4ce85e50c7e36b413a8911051a223c6be89950b32168c4b985711cde396446983d31b660b3c5ab43d39cde266432f85e51afa26544ce895d10a60f4c1e383a107460f541cd8f2d0dbe264467489891b5e30644c682db05ce24b445982ff1d553cb673785e51afa26544ae8853078e28245ad898919d2264272cc2cd1b1918fe2f2899d07ae0f440c5863f0da626a436f89910db2269433f828d111e19e4531843508d626244c684a702621984272832f064a38ca6bec3a107460e6c4a38dad00ae062c4ce83d107ae17942ce864100c218fc11d89470da6017c0d3825905b6079619181e517e709d44884b57986222ca589c2df04b51d9662e87649343058c38a473b851e2682322cb571011062e0c585e593420a3c4a341f79b9a1d920c5c99d07420e8c0c589950bca17a439d859d11a6018402b894704760b345f986df0da626444d48679051a223c531846b131204c44c641e58a62018413585350371062e0c5899d00c2017c1d1839b0a7e07dc2fd86450b32)))) (q (q (q (ReplayFast.packedGroup 6 0x11a47f48a0d055e05e433747a99fc2348c21a8fe70cd611ac23f84770f523f6c7f689751362139415785851bde0d5c304860d1b2e26dc33f8e811fea22d2740c95f10b2261c3358c311b2224ec7f888d49b2f2cd417488b511aa05741138ea88f5311fc33584351d02365c2728fc71fca04c44f1898311860d5c0ae84a90f523efa7e3cc31161224ec1578cbd026220b44f189830f5a0d5c7df4d979d0211fc2358435138a21744c58961137e25dc7f5867f094e16141578c1319d2205440f89bd0ea229243e18eb71fde22dc0ae86ff0a2e32543048fc71b2e157a7f7c46b013e09740d287e481b709b4137821701b53a0623f866b086a2cd47f1893b0d160bfc7f784e5197a20b43d68fbf1f9a05747404fef8cd63f8c49d82ff0d162cd423f846b086a3f9442e8961137e25dc45b815d095238cc7f582e911ae089c19987670ede29243e18eb70d6e145c3048c949fd711ac12d825901aa33cc3f24fe79fc2348c21a8fe71fde3fac272828f13c227b454d89b50cfe260405185851bde0d5c12d86090c1a0abc7f98fdd1feb05747304ff3855e21c44b5899f05ba0b9c49d88e11fe30bfc65e8227105e209c416877114221e1c3d6833316322f7c0a98a790956304a7f5cfe71fd53fbe59a8feb051e26d47ee80a302ba3ee412d4fed84b6096405180d519e61faa7f5c28f138611844da4fe79fc23f9c7f5828f13da3ece09882cf1f6623027f5cfe71fc2348c21a828f133e21c44f089ed13862a3c33f84a7017a26047f4826f04da0abc10b82f7182606e440a881b103e0604524879d0f863adc5ee86b707c609742748609010a360a7f4c0bd04de09b410b81b9030209627f3cfe11a4610d459a828f118205742548fe709ca0fd47dc825b010a3aca7f3cb35118205744f0887112d6267c21a89c3151e3f9405e89811fc609bc136893b042e0bdc345832303723edc0bd8aef010a238411383330ece1da43b78a490e661f0c75b83e30df13f8e16f825b04b203547f14fe5855e096c12c80d519153f8e13781811db53f866918435018a3d547f088eb12aa25144248959129a2544235847f08ee252c4a1894909ca0fd46ed83571dc6161420f87a70f4a28d46f487bb1052253c53686d91d2a19fc09884a705aa3f527f0cfe1050223e26bec5db1af93f867aa8d23086a0a04480890511fa11ac23f847711ee23bc77d88f509ca0fd41ab88ff083e1e9451a87bb10523f7c53686d912060c9e09884a7064d3f7e47a88fb1be30d046f84e238cfe13946098a611c46207c0a981630f8629e41ed850e9fbb230423b88b49fb7270c23b89aa9fb30a941358fd7842a3c3a7eac20d0a22143c093806d02c90c9e5ee83270a213f4e3888fd18e4602d27e7c533193d3f3645e8fcb86ae22ba7c2c01b1f093b4e76983229f93163c3374fa982ba3ea27d0c2af04ad036e04f826d1f42036a7e3c6b70d7619fc27289c4812f12a404b8c049f8b1f0c5b94fc38a722aaa76cc15b1db13f060a681590dd90eae28883ab09361ec27dfc4e51c1131fe1e58c7e9eeb12f47ba4de986822b1c6f44afb95f6240c16688c69f7b0d045638a0b18362d827ddc1530a2136de6db8d4512053ee61578e7505d20b7c470893b044e283c65e48d3817a234a7dbc053027600c406d4fb58cfe0b3c6744fb3813e2c727d0cc311f420c8a7d8c25d1f5f06945574fad89ca3eae0ae867f1f5312bc1678a6082030abc1a082df05d2004446c82ff0b96318c3e987d10ee21d2c510833303e604042034e0b87ea057425483411c162dca629cc53136d28de12d82e905be004417f8fa9015a28dc46b89c11e5626f251bc4e5193628dc35e4fa984b60ba412e826f1f4f06d40d44fa58f9e15327d1cf9f10f225bc4d38985137227744f8868519d13e7e3458f9f09ca32f4413882d14221eb435e89b711aa3a7c4d74fa180a600c27cfc85d131625844bb89ab138a33a44de4f9d8cfe39da7cdc8f91f330a044a64f9780ca018a423c3f5104e20b450587ad108d035e06b8f929f2b19fc7304f9382da2b2a7c8c6790cee166437044bf897e134465d4f8f9b9a2bbc44b8f2b10fd3e364dc866113553e2e4c2866112ed3e264628661116d3dfe3ed86610fc9331666289ee978b02645e289049dd73bac31d4099851202623dac7b51ca13dd62678537074d3b9e7ad8aae91a7234c137456f817a10c42b7826e9d5727c433189209cdb27c432f89e2803f02f4218801f16a9389e2e38d8a8bcf179c2ec8e16813302647334e1b8da61b544e64d0d81422a1a4d2c6491cd90766324864d053e0a7407480eb01ce1ba40ec49478c96150c56684088ad7134c71340999efe251c04c8bd31cd502664a380990ad609347358c77134a0d8a63bc46b16dd26964d280bd08d63b1c1368f75165d2dae02a8176934b02f42358e1b141115ae1408cae8573224c33288988133026415c8e6b08d615aa15cc09916d639aa04cc9471dce192475585710b2e16642cd8281110e25344a5894f12a6250c21f83e10132255c4d28d0d0b8e25243e6847710363cd434985b50932368a04cc1991282251477388870d5a192c32686cd057228244a4834118ee1f4c3e887550e961e1c510825306fe2da42018099039200a445584990936129435186a70b720bb417288cd0e060042755c947050238944a6894b1dce221c5318949086e) (ReplayFast.packedGroup 6 0x2f0606b803b07a62d147bc8e1f0dc10f4e06b803b0cf2035c01d8b4517820f4a6cbc2311d750f4e06b803b168a348468d8f870b3a0a0447e88f511f623bc1e988f69a4319e45b78bc106c5346e37086769a1f1a2c6904b4581ae00ec6918b44998f26ac4e089bd12ee3cac46b4b458cee1b6433c828111fa23d447f8cc711ee2d1450d4cc78cee1b6447f88fd0cf22f6c5b7801106aa0d8c67085a1105623ec39e8c14983f1b9c45d4b458dce168447d4aa391ae234477188de94eb3e4c06f47a1897a331a2cfcfd509ba13941d5cb45129500ee1d5803b1ef90eae147803b1de9062e4748cbd11ed05e616d88e2807700ec05acf23129900ee01d89550b0602d4142894b1eaa1104042809f014622ac4a484a907ea2a8c33740b5807625542c18941128a035c1308179124a0e0c4a580b5088225247aa825d031a32a44a78fc910122b1c53a87a0816b139434580c5089619bc4038809101e1e9452487c31992346c6c480ad0c12343c06f80b502960eac38f4179807625542c180d70706252c0c58b1304b630c44ab82af02f222aa0c5c03b01bb3d4c4aa403b8076062c14780dd01463d5a06ec93b0ab6035c06e89c3197a209c5088f5704b609742cf89ed183e23841738bc91181307e74f8b279f5e27622cfcb351f720574460418b8076062c0518513851e3d5a142c0bd039709bc7638aea831700ec2ad80d707060d9414789c309ca072c4f68f5704b630c415782db118223840ae84af03163bdc4c082850cfe205440d881f14921f343e18cd10a26279c1ec859f13b2284e2bc8d808b3f0d3c2cf838a831712bc33f818a850b3a7c50989d883970a3c5898f56807700ec593828f136a24ec0e589c309ca10dc65e882d0f862944460809f1ead072e14780bd155e0624137403b964e021406b8d97051e26d44f6803b050a270c48084e5086e0fd404f8c1e8077129c33f887310e225ac2ad80bd086209bc1368c9d06c606ac0d982f7062a05ec1b380631f0a0194071814b02da23041678bc7102a208440d875114921dc439b879d17ba0ccc0888109039600ec1da83390811365e59380850ab6035c5ed828f138626d4272843707ea3d5c59a8c1f9d6623025edc0bd08623b1c64e826f04da0d8c0d98181062a018c7c28db516d70b7c12c4b2781ae2c9c1c18285051e24044da89ed1f66270a142c285136a27b47ae89c2964f035c140828f12022cd41c1825b1182270c0ae8fb88a030a3c4804383817a01ce07080df00e62b2a09ec4d3164d037605e843106c610bc209841509220e0c280813d01b92d6629983a68fab180c3ea4817902e1a5a03ec3fd00fa108a338c57d0ce10c9e272832694373bec47f4a0d82762dac19142b1856a0ac445246af94921aba43dc575102d1ea673a89ec8e472f7419281308d5f1e943a8841f0c9e1ae473785628c730bdc3c741098d6e3adc3048c7281fb1abc2af40d79a4610d47f080d713a6279407e846b08fe11dc4e3898513720fd42c283570c7227c42538109010a03545d4826f16b21e62084c10913c918e623b89b912b22cd4462815d09522cd446289590cd63f8c49d82b508ee26e423589c707ea11fc43d84350c72021406a8405000e09b43d18aef05ee1dc44728227066518e64c281098b0a21ec12e818d1fd218e44ee40fd81ae036e60f895881af348c21a80c501ae2514424894d12a2036c4aa846b08fe11dc4a58943129213946ed83f506ae3b8c20f87a70f4a28d450587bb105237c44a78a6d1d2a19fc25380fd0261036e69180d712a225347f084350b06036c4a4846108ea028c4a5894304b609741578109124a0b7416f88ab12ae05e6257812982f22f6a084c5831bde183427283571b2e21244a28261018a33240848fc91952253a084c807101e1e943c3841f084a2c641fe8fd281b7348c06b89510b06253442489451fc210d4062866f100e20244078a49141628443e180db12ae19fc2538a0d0d2e252c27283f501fb14440848fd481b710d44a885830cde203c3e188091416201c52487a5109225044a28261018a2cd445584a901b6252c27283f51a3614442878405080604946a7815b01fa0ea438f872302521ec438886870419036e05e84691fc609bc1368363042e3b4a06bcfe10f523f1c235847f08ee26ec4bc89ad1fca286c15789d10cfe035c12e8085013e39dc45c40d78f52286c4e8867f1fc23f1c7f282af1a46272c23589bb08fe25e41ab8477135a10d47f784b5117234f406b80db015a2fb43d38a1115b63fb27f7c18d07ea272c1ab85850d2e3fa440a89c90f4a06945f680ad1939286e3d48fe11f8e3f9417488d9044e19ac7f1893b166a22e43488d23139611ac4dd847f12f2161423b89ad086a3fbc25184b31436097404280d5100609bc0d5811b1fe314d44e44a1b93960d5c2c2818d143620b43d68bed015a322a50dc2b505fe1a2c4308963131e338475b86b90d6e273475184ed0c1229b453c89c902b20d041998a1b0a913fbe7e3866b1fc23f8c49d86910f5211ac4dd8477135a0fd469189cb08fe25e42c284351fde021406a840504de1e640d58a49023633844e489cd1d4629b27f7c9790b0a09740c68fe91fdb27240d288029fd30d047f3cddf0a913f9612c825b01aa33cc4014fc78f523c8e14789ce9d030adc1678933186222e26cbcf23105128367f08d23086a)) (q (ReplayFast.packedGroup 6 0x26b208bcf0b194639da080c01f129a00ec06b86910cee19e4751809d166a059445c89ad008a24cc08b8d590b3615bc4e4897913760fd421c810118aa2362080c341166a22e4118819718c604043e8825b144235aa08bc2b505fe1a2c118857110c2263c4e5860319c238a4417882b0ee21cf43c283330c6205640a683ad022e0d9c2d083e913921e4c73c81af0e15045e4e5860312f20d8c5b78b8f137502767cd801f8076035c00f86790cee02747c886e10c4e16742d1836316de067c08b423b84da09ac05681ab0561067e0518a86822f19dc08b8e95129225444a78943129619fc741818d1e15045e7c3819f0476139408b8fab136e278c4ed898309520a146a587be822f22d445e88bb115e3f346f88116847727144bb89ab131621744b089bd1f6a22da0cfcf87013e2c2461882af05ce00447cf80ad14e9027601d80d7003e19dc33c8691166a1b640b28045013a3a544558949095208ec2cd85a1033e25444a786e7129508ee4a1832708920f846ac856f129e252c1a084e507ea397a0b2c0a31b8e104a04ec03b01ae007c33b86d9166a1a4433c804500221a2c17f81650b3616840cf809d09ca2c5c417882d0ee21f0c11d815d056a0ccc14282311d350a1621b8a50847722d445e8c1f117d067e33c80bd16de09b41c28a0d01c5059601d80d7003e011400882ff0d1619dc36c8b350d22067c6ac856f1f0e08ec2728b17104e20b450587c302ca3e1c59a88b5117622bc1fa8a37068235aa11dcc59198d067e17f868b06c62dbc7c3809d09ca2c5c41687ad0f86045c0b2c15d14a2145474d813d87c225d208bc8b51f9a3efa04ec2ff137e270445b8ce10462057415a8a0e808b3b6c16f8a80803f00ec06b8117128a250442488eb003e255c33f80451412298c37085710b3216745688951129e0d8c4a181991ca2252c272843f06ae059409e8925131a02744558bc9102a062e3d2823b0d5d027612283ff0cfe031407d80a1031620bc4138755158e284438c8be1033e0edc1fe871b0139062e21f84e5155a19fc5d98a5f1fa904f6531859912a215c44ab8ad112860d8c728894b1bde183421f84e511d6212c424894504c20a5409e88ab0b6a2f1c7ca881502b6053c524830d17b905964ab88cd1322363209ec80d000d011608b801f11d600ec06b8949008a35644a7813d190a250a09ec19912ae129c33f8849128225140628591089233a47de82d50f7a209c2cf4045822e007c4ab8949094e19fc4758849128a00ec06b80c51a42252c2728131086e36cc2da899105aa011464e80ad0d7a1e9451a87bb10523f5200fc11711d600ec06b86910cee19e474a801f050a252c27281651ab2166c4a78943033210fc0c58925048a04f44558f6d07a620bc41687550f86094c7298105175d0f4e64d82f7148a19e209ec943129e134c2b5833b06b623344fb813c83170a144a586790b36250c21f8d59129e066427285710d2219dc74a87251156062c34e89f7119a0b44267418b915606641e984cf05c6062a267c3e1119a345c2e586330ffa1fec3a587c303e6394c0838bae87a70abc0c5c6ab097a24b20b2c11701ae00ec00f82851296139433c85710cee1b643488e9511d6254419385a1129e06640b289250d160914668882f104e1d545638e871dca15242dc88cd0676105409e80851eda094a0b2c9510332256c3e48e871dca15242dc88cd06760b8c7ec86ab062a20141558c3b0829007e01d80d70cf215c434881170cee3a544758849128a03144a4818b124a1a2c12283d31ab2166c4a78943068211241f08de9003e1e043de882712960dfc6648ce709ca00a45d7850f095205921e9c0d70cee1b643488e950cf2254430183270b42253c1e9894b07ea3ae21e9c0bd16de0d5460a87d910522f8c668432786c6376c5b7894a8317045c47589490076035c33c85710d2219dc74a884b031635642cd894f12863a342248de907c21ef400f894b14ca139445584a90a1d062e4a486770db21a4474a867912a22f6c4a58ddb0dce16844a741178076035c1938a0914c6062c37085990b3a2b441b18e5114c615c414088fd107a23b4478890311ee23ec477867f09ca10fc6f783571cb2182430688c71f52229405081171b6e2ab47114117822e2aaa158ce55087e0d5c623418b81ae00ec193828514121b6453185710562156c6ac828111ee35b47a788ff11f6139421f83e107a6062c416882b0f861e145d7863302ba16e42e588a5027a231a1e9ca090db223fc2ad8a631ada0f8414288f7087e356447d85710e4a22940ae8baf0f821e1431985b90b96231c17186ab097a133c29b8cba8563282436c8a63050223f447b8f4f11fe286c27285a111f60f4c008818b0d160bfc4178a590ee216e42e588c7027a22941588a4a87a7298c50486d911fa286c2d088fb11fe180c7a788f70ae20f4c452815d107e256c3b387f1066618b417b85cb1fb20b8c463495b8c06368241fca090db223f450d83d3114a298c47f86031e9e23dc41f8571055e0b2c7ec88c705ee0c545a1882b0f0a18b42dc86ab16a2256a1e9cec701420b945918f511fb20c4c031432781ae00ec1e98b45064e23d44db8f6f190a19fc6ac89af12ea297470f89b294bb08c47a643279782035c01d83d3168a32146ac8f87050223ec477890311ee0d0425384e507ea211c2018a5d064d) (ReplayFast.packedGroup 6 0x26a46a24265812e03f62cf81250eb1025e2cf86910b7e2524425803112120494499890711d602cc04b84e5129619dc33c81410ae2249407e89511ab2321c7468aef153103f626e81b10c0603f46488265105602b439e842d06aa1592059ce950ced025e25480311212256c4a58437016619e42cd8097128502ce21b8627095221244a089511bb62d0c416882b0f5a1f0c39e86bd0a220434059815b129e1684412495b909619e40a089250d161ae4416882b0f861cf44ad89430b3632344a8810d129d256e2248e52926716fc455890711d63414584469d89520574719864f0d3924b62c483411bce0de2493ccb11c061ada483c0311ccd20961fa8cf90a1e0f644128827105a282c3d6840317f63efa412c6bb0d721a2465845bf84ea16fa38ecc5711bd16fe38e859f024a00c4420890b121e244c41284e109d2139448a85bf124219fc16786770cf22f0c370859d1e4916fe254884302ba399c47386770db22474118814100220ad406b868b1216210419987670ede29243e18c910d6e339c48d8601190e313c2df890c82830b7c54140f9828203e2412c031024a2094490867f1f52112438d48259cce239c41282f701ae211e16f82a51e3a0962412c4a902ba211c48d88251ab2247433c89190b36243422483e1068238cc3278e5e908f211c48e86d90ced211e421815d0462180c35d882f0ee20ccc165836f119120fe12c81a10fc51d663138d1a8eaf143c2018fbf07b22fea07ec75710521d6439e81b10afe03f4641471d84ea1c72406c59b15791e4e17582ed118d1c8e04f80de8e3b167c09280311082242c4878913114e2e1c33c8677166a24845e186e10cfe24342ce891918623654674471b97862432197c67f065e0c94750432f8cfe2f747198827065e358a38ccc4d0ac507ee0d081fa8e1712f47b446f583623952092c031024a11dc2b546e784ea229a1b7caef000d04960928263929a00c40c5c275122d049613184350062062c48489491156167c235847f1296250c73288eb012f1b9c27284a9109225044a283b7108e025c4ab8c9b162e1aec3cc87a30f3a24943d287410f7e0b7c7df86bd0a1e3b6412c812507b60dbc1b8818d1e7a380a373c2f7060e2494306895702621abe15782d704b21aae6b788cc8c1b0b7c12c82a503062a6204bc3b712ae0fd427284a9108e326c4928097080a1834475469d8d163acc008860d810a2c4a0c5c263086a00c42cf866b08d611fc0c5860d04ea24847d689148c1b10d44538fdd118622dc4578301076d062e23f846b086a09d45c38913114e245448684e5050a1eec3de87a51492282c7df8cbd06ae004448d82df0a62096c0c5891882a7054c4d0426384c611dc2cf431b85d62e2a131c0311e8203ec21a8031018a167c235847f1cce18344a28849121225244a5894311d6139404f831b12ae19fc2538263108e1eec7ea460d8062167c23f846b086a2e1c13a809f1226245448684e50636248425388470e45167e018856b8a46242413e89548a4709d4147891e81370d045058fbd16c2100c0c8819b07f2000c38e809a899f1a9435385b90932377c72543b9868a30720b3c06d02cd0ede27284a7108e3d0a12fc8cd1ade097a186c1a1155d0b561e7860e81c3236c1a088d081b7069457040d786020bfc48340318062007c4ac80d7076e028c14789ef141201840b28bc3150d00c600f89b901b6274c06b80e1004600c46ac82d513ba0edc33c8f910ade15c42cc859b166a271c4f58985118a0fd41f083410952249a018c0e1003e035c4e989591372036c5dd83b70cf20ee4462815d09520f4c5b789c7086e0fd40188bc30b46168402289eb127e08c415a830d010a034c37a8404861b08c44ee825d04b60ba447281a90b960604431826b0fa60bdc5be4031803e274c4dc80d701b603841db867907a62dbc4e3843707722314254895902ba2efc4f28bbb130a0c34056826d01be09bc04281ab042e00c408d805313ba0c8c2ce80451a350f4e1c28362877319e44f2809f166a09741c18bc31a3606344e389850b3a3c2c4ee40e181ae007c4e989591372036c0708d5913ba0b541db86791f2215bc2cc859b166a271c4f589851c16231216ac9d3086e11244e38add1309038606b801f13a626e406d83b705aa0f4c4e38437003e26e406b80db13a60edc16a83d3138e0fd446284a90cf22eec07080850fb6133c4c28bc30b46168457789eb13ba23942e583b90809133e00f89b901ae274c4ac80db076e0b54070808507a6271c46284a902ba19dc33c89e517760c34056826d04de038c50681ab008a046c78186e087a702f45b7826d01c60d8c50680451785038600f89d3118a12a44ac815d01b6035c33b867913ca2eec12e80e101ca0e0c0c680ad0a46271c1fa830d130a168410089dd06763f9a16ac01f01b6035c4e98959076e19dc33c809f166a0b5461883a301c227c43708bc3127e36cc056859d1f0e3e8a1dbc01f1dd10c9e1ec8200861b0d5c5f687a51be21eec4ee8b731e1219e216ac0bd1f26038a06dc01f01b50ac62838378831702145b14117888210dc4da41018d7a040201dc58106ae00ea080c42506ae25d204eca410cdd00ee337818b100d007e06b803b003e253408089d10cfe027433c8f91178615c468d89cb12f20d8c2ce8b6f139226ec72c88d91d020e8c45c8117033e))) (q (q (ReplayFast.packedGroup 6 0x299408481d50d5a00c40f5818d07fe32241cc41eb83d609e408481d5031a1ab401883ff051a071c44f825915420abc175887f10fa05d40cb815d095202dc44b8ea906661a7c35088930ede19dc63c87c3086a084c44541eb821207540c686ad006207aa13cc10903aa1ab4018827905fe06341cc8b6b1ba50e6644f829113d90da61468a4e84f30bfc13c8010865f0ffc0534279831a07ae12c82df1e8d0426356895b14ea0a3408484a703aa1ab4018889d08a60cbc27481ea83eb282c1578a07081507ae4468831094e19fc0c68a4104ba304c04288151042206c52487370f3a290c205866f067615c42a088970a6a156478885310b7221f444c8abf02ba04442c0857b1d6e34040348b8082130a34253869103aa063435680311062222452081311826224c40f8a830f86222c22483e3065e13840f580111256129c6098815149219fc17f86b709c2112440f87c307c6206c3ce82391752102c329833d1676263408482090b5a0e620f5c4a71482304c40f87c303ea206c3ce88210e6e1dc44468831031a0a5412e8259010a0b6c16e8ba910fe21f41fc815d102603c4088872d03d61c44181833283ab1ab401883ff087a07547a3421f85ce09e412c41d58d5a0ffc52e895b087a29d4018828d148204c44498a83094e19fc5208697103e1f0c445844903ea0cbc1f188210ee22054524888d111220c413a8ce91106225c0ea86b70bfa1714008821f02ba21f46c2887f0c8202141b48eb7156519067638a4c86d31c343958449094e1a5c40d879d102a08e46138d8303ae0da210fc4490666303428b821f044e226c1ec887f0b3a17a432045c5953e21fc113833302ba21f416e825b1b9a3c420eac2751106222433f8a411062223467488970892129c34b881f0f860f8c410874b0cd60bdc19482ff06560c0c379826b1276145c53b8c9510fa2a7c43f85c503e607bc01c81d50dd2022c1fc8c26953f0b6c52a4a8388ce2f0a540c8db0a6a20ea53bc2dd04b609640c08f1094830b3c43e82cd1b2a2c74520887e94eb00c4532c28d110129761468031149f0a3c44e4a4181ea3c424fcc3411d4e1a4a3afc2df054a096476389f88a970cd42a589648d3b1d7c3c8443d851a00c44ad8881051e2274527889504ea220c34e8435087a112433b867911161b642b88c8d190e226c44b8899046203cc2e5887f05d2290234ec031051e22744ad8881149e021452388950d22297415782eb05d20b7c0ba887d10fe02dc0ae869d044e1a8434f84e5066619dc44987690ede119c50587c311162d9c44b84a90427145c60683d90426226a52ec03112b6220413a8883051e22745278a41814e241e12c88951e22241c6e681810342226c44b8cb710fe345c7c785cb0b16222c0798a40949f2c4c008868b148e225441888890d22096c15782eb05d205d443e887f016e057425482271b8e0ccc75484350ece1dbc449869d14921f0c233851711160f841f183db11360424625889894970b7c15281830ff1291e17b830105fe220c008826b05be09640c087f8948b320443f4a41990e226251bc42d0b69283e38a8c730f2e3d924fbc94306822ff24c6c6b7131a1ae24d0c4a507be145a4c6c4e91961256e0188e6a9267194412949078db2392435388379afa1a92412cefd04b11d6677e86af813e39f2306c2cf163a027c46240318062025c491827512b1059623b81648b7f1a7c209459f832e3fa22abc4b51171136623b87248557172c71442638b12172c1f0883683eb13a47dd412594ce0cca059c5cb045a07d4631409784c604942cf80b31f22025a132c5c70b161a4c3e78e4a812f16fc0598957012e167c0188909024a25440d8890711d6028c2098415077a155c4a785790c1a252c1328f4305562f0c4a1426592ae19fc17b8307124a30c426c8c09055e0b6c132460d81461834357455781460d3e654825c855720ac39e875684cb363446640b3812e167c2df812504ca252c48388eb014602cc6ac8a63021b166c54340b3806224241558925060e028c20a869112a20d3c4a780b31686291c086434f84ba0d3c2ab8a9f1bb51d5e2c28b948e37139421f8e528e1f0fec387409b81362332357ce3f082a3e445e183bd06c61abc26c46a9902a1a5a2dfc5bf012e167c092803104ea2e1c05186a9114e1d5c48a827509ca2484257832f087e1c6a3abce3f082a3e445e18a77077a0d8c65986af892236ba354c031124219fc618860d01ae1aa44138a110d5e0e8c46446af81463a7c48c8f1f04b918365428bc300c234322dfc59f012e00c41328275170e2454155801101ae2cd465e88a7105e057415a87710666089c11888c9123a0ede1748ab48557028c58940f9854a03e415542658b3e025c0928031170e040e0518677149e38fa07ec8e3056e232a04bc5bf0062242404b8307124a25244248941128a167c092810312ae19fc07e8953120e23ac61888ab178619e44a1859d129e1abc67440fd81fa040e2df80311212025c183892505ee18345c3409b96622a6204bc5bf1292167c092809712ae129c13289530136252c272843707ea3d0c1db8827105a250c50587ad0f86168c3ab409b8b7e09944a98949012e255c33f8849128225142cf8125006203147338bc31f2219e44a183630ae216744a78ce9185a11242538bdd104e20b4505809b0f86040c5b0442d9322) (ReplayFast.packedGroup 6 0x206c3ce88150806309c1a280850116096c67e82db0021138675d85c7065a1daa055c0ab149d0dde2988e19112d02ae055802c8657128434b40ab80260424055889f0db62e6c1958899196e227c36d85690ce90cae0848de308f2222c36d8b9b1126156c1bb889b065629b4056889704da09bc10b81ab0372046c0c0892a86ef042436d8b9b1126378c23c888b06ae156c33a8571086a189c2d3837704de02b45f687ab07631cf417a43778c060d5c2ad81ab0426159405687d904da20a410b8c910372221416f8dcc8157223444488310026042433f8a410156226466e888b054a226c118859306ee118c6ac88970b8e0d041d88eaf167e0f941ee8607102a208440d8a490ee21e743e6833316da049c0c68927087b09740428b2c86ef226c445888d111220c44498e5d18010a9636f8c488157290433f8ec700260424055826f015a0cac44d8231190615fc30182a51b36209c44285cf1422355443f821f10f90cae36f8ba7173619dc536888b112610d444b8357060737c45f642a5948208c471e857f112e1dac54f85cf10fd02ae33f81ab01561f2440a86970d2a12d443e821f10fe173c509889b112e1b7c53640ab8ea22924641889b0dbe2e9c5cd8a6d1116224c72a8896802702ac00982a500590bd61ab8670854b0a94289411b8aee046a152c10908fa378c08ac281120502ae00983010156399c47340d78c0615cc75740ab8026035c28980ab05fe004417b828115563d6c7ec40ab85fe004417b826d017202f4056826b18460c9419482f5015606ac084847d0cfe0a0415288f7118e03941708a29114a06dc25a88fd0d2e20543a8811511f629cc33c88ff0ae21684301821311dd045675d8e5511fe2e9c47740ab87fe045405542f585ee09b405c80bd015a09ac084847d0d22079c17a816f022a0394152c1ab021211f41ff828111ee2aac0da81b311fa3e1447784390b0a0d5c1098bed0c063f7c0bcca7311fd045617f801105ee09ac08a82811556061c15640d7802600b6735888080270c0417b8013005a035c4238920805b004c17f82f7021200b40bc8559065615041478aaf03060a920bcc8851496227a016c01302f20ca417f82f7021200b4181825906570a3c3d44303802209b423e825905be09ac5ad8679015a02f40d586df0ae2271440089e91eb6278c301821313062c3c0f689da842710e41ab8bed1b9615920f6c1970b9603ca016c88516d6227a009c179087a004c06b867f064a0cac18081091862229c25a86971042206c3a587cd005a09740c6830101ae15ac61888a708fa243c420832506520c1418182ff16b619e436f8571123a173c3b58d9b045207bc48d86010e1a165c3a18711123100b633f830101ae30c445384b50d2e208439b890b121e2104042810f022200b43fb4013887a05e4084801305ee19fc192832905fe0a3c49d8259031a07b47d789d915b61754410874b165607ba0f6c47d0425004e21e817903da004a12acadb0baa1f3c61f41ed84aa19fc192832905fe0bdc084828f12760b740f68376891b15e4431437784d6060455741ed9846079c136826b16b602b405e86df03da1a5c34a84b50b9e22fa0f6c47d0cf215c40c081ab031a205441087a50e82073401180e5145206dc0d48b0f0f8a1f9457084391c59004e21e869102f2079c00982f3006f027c12e401382f20b74009803681030fd421d8404806f0c94195828f1182097433f84b50d2e208439b899f10e225ac0428aaf0222043c016c17b007200dc37986e907f202045174013887a05e4084847d04ba2d6c33c80850dbe15c4009832505ee1f8c45f8f5b0b9e1dac45e4013821210f423e86790ae22d6c36f82f704d606ac13680bd0cfe05e4192832906560c1418182ff0a0a12d434b88151042206c52487370e821e746768111021e00e401e803709c22c3c6ac8013039a07b433f802d1cee28c43b5897e805b27043b589be80270c1418182ff00261bcc38687010e5600b4246840506ee1022270c4b50d2e206c3e688210e821d2c5f584e110ca275c4de87151af639dc3cb83e889c3065c6cf8d09039a07bc0ee80131a9910f621e830111060bdc689443d864a19fc17f888507fe05e421e82dd10fa12d434b881b0f9a1e74410874b0e6e04242708a4e891b12341fc80f089c312d44468831064a0ca4195830506060bfc12e8085022200dc386874309c2225c0cb85d503de171433c85711b3e1c4668481dc8b8b35fc50e44e1961e222c7ce889308c619e46ac8a730ae2226444d85cf0ed510f617f88850602220c17b827984b609ac53b80a682f30bfc17b810904f213842e2843d02f224f417488ca82f30b7c0bc45c5860224844648aef0fed10f621e82590ab311f41358de319a9138644f8a47149d09e618082ff04f2114c27080d705b62322270c2ff09c21506147893a89c30c9417b810905b60b7445184e1051e2382270c67f184609b413584e104ba060441d44e1817a235c1fa80b908fa12d434b881b0f3a02140698e77081220ec468833b036608041f8806288a7221416d887e84f319fc192830105fe0bdc0848279087b09641478399861a238213cc01104b2291423e87ed0427096c04f8259010a09b433c826b017a0a940c087e5042a1f8c73b8f0f0b361f12084c6ad021200c40f5c28d1129075623385a307210426356895b0062)) (q (ReplayFast.packedGroup 6 0x2482203c27512390ec613a8914838b09d44414159845a2e0a079c75117463b7a055c0f301560a047e140ab81e602ac08ac28111f902ae0798513021202ac23e8de3022a004c0ac81c50cf2168473188ee838b144c14088fb11de157c5d388fe82b303cc2898109015611f40ac86790ae229cc1b3836316de004c0e2438599060ec441541c58cfe0a0441e88ed11ee23fc1fa843906ae180c0a68721090e2ddc2e685bd183905661b38513021211f433c86770dbe169a079c013015603cc0e2810902b20a3c6918384877311f46ac438593c22c3c4be4159802602ac0798159051e07140848385194211f466e8de313050e164f0876513c505661478158865b24e42114159802602ac07981c50212056423280bd1d8e09bc13682171452038c10788d31ce633743e2420f817a09b4137821708ca27844be86791f0a0e1427c8c2482b3004c05580f3038a348c33f810913c221a44cb896713aa26fc4be847d0cf22e9c2b889df0462171c52b86010c0e056412e8b1d031a1a545cc88151042206c52487710f9a2f74199854d09d613b40368cc282b30fd44b388690cfe021404f88bd059e12d427088151042206c52487710f3a2f740ac83b9081107161478109038a083c638847d1bc635644f1420f838a042419689e113b227b44698c4511c2065c1138b3511820b2c2c8834113860fd421c820f0a910cb623e8de31a46278a107c7d30fa21dc45108333080e041420141c5841e31c433f8367021211f46ac8363038a26fc1c18c25013e137445e8bdd160613820e2c10908fa356433f81c505eb036c12e41c5810a027c0e288bc841f19fc17a89e113b20d042c88337041e234c4e1420f87ea10e4107832c866f3a7c2ea81971f490bd6084836708fa19e45ad86df1a46169a107c4b51aba13820e3c3410b8e362c79c41c5859e39da079c0ab0026042407981c7038a0a3c107422f89660d14201420f93da26046358c4511c2089c59a88c1059611ec2ad86ad0b8a15e40cb81ed13ce1b741f7820f09ba0cdc35c8827158e218c2dc86a505be0bd405e822e85eb0d9417a43378dba1a2c49d82df0d4e1a9425c8b48841f1b7443985250a5a132425c8a291c2e2d2430b8643041e084413542f587de1b7423d86ad09ba1ae441788270ee21d04563833302962c142a484b90676140c1c680b90292008c13481ab0399071614781c701e602ac00989ed18d60712117c26f04da13e455781b30645071662288e110e616142ad836706c604242e28341032e15243e487d10ea229243c381c51e16270c0a08c251a1e24ea0e2c43508ca270c1ab81c51ca9071e00980ab01e6071c1478c6a838f17142bc85c50cfe15a419b867f02122054410881b0ea229243b887cd17ba1adc75b84dd0c120a3c509898111c211ec20e89c305ea0a3c438896b059e071c0ac85d3183905660ac822e838f0a3c438896b09ba150c2a28345037a071c2b1833306aa05646128c1d138515a62e2867f021215a419bc4e11d3e0cda2e2c28f13b115a62ad836706c6205440d875114921f345218bdd111e13744ec83410a9206f472a89c308ca30922afc5730b8e05322acc2cd1d7913861678a2a866f0a3c196c8e105eb0e8c460414d8cfe1dac1968e2881e70424055847d0cf215c45ad86df1bc6156c00980f3066e27a44ed860304622c3c4c1836305ea1a2c0088c31153e230c471814d059613820a6c6bb105a20ac3d6873d038205342af44e18d121a1c3278603134625b4084847d04c2137461289c508720d5c27687d50aba37dc3b387990fba0f641ee83330f5a1ec40a584230e3e2d046a7849917490bd6084847d1bc6320c415873d05ea2dbc4e24337802602ac079810916b61b7c2ad867f066e275c587897f06c6156445f82cf096a1384354455996b61b7c04f825d0a83069443744e18cfe2d6c36f847d0f4a29245ee84dd184a270421c835709c22fb40b98509815a2b2a270c43906ae2fb4056872301be22fc0428e76866f19fc00980ab01e6042423e86790ae214143018c83105e209c415877114221cf43c28d37046238a468186310b7a173c27083370a120abc1678a53161234d445d45098d2e0ccc250806d0dc90cde19b855c89c304245ad86df08fa19e42ad83670b4e19fc641882b0f0a180c084847d0cf215c471486310b9e0f642708d3514a5138641687ad104e284441787710cfe042423e86ad0d2e0ccc24c84b502962d0426e81c109c20e0c5aa80bd09f2027c13688a3042e2a7c19144e1916e0e8c46b41c187ea10e41e340f3821211f433c857116b61b7c6f1855b0a0a14fc2d38367038221d44b689a313d208c40f688e30746230c62f82af09c203cc284814d83f22712079c2310c063b1c2708509035606f40d7826b1daa03cc2dd85c9029a324435d8011183a0c4c7cb414d905e20ac3b88785066618c40a6815916fd138630187df0ea21f643b887f110520ccc31686311996320c0ac85c907d21a2442f41c1821211f433c8b5b0dbe15c433f84e11cb2237c1d188bf059e12d434b88150ea229245ee84dd0382270420ecb55017a06ac38c41c18cfe04245ad86df08fa19e42b884e11cb2237c1d188bf059e12d434b881514921adc304881b0f9a351c75b8bdd10421dc43a88969133621b41fa84eb0a8210742b181bd0382151419985d302b230722a0c4b50d2e) (q (ReplayFast.packedGroup 6 0xbfe69189b085df1f3463641e598b6071e33f824d00261ab432f81e50062071c30389b50146097411288e1164e09e62bc8e58844b028c186825c838f07941268013044a09e412e81a5034e21bc0e3883a84f3093400981e5044a0bbc13c82ff04623aec2b442ef83ca09340098ec7044a2934126801303ca089476382cf0ab60efc13c82ff0c0608c475782ef11b50bfe46f8d6704b909e62ad867f038e0ec2112c0a30fd626cc1188ebb0a6a26ba0f2c67f049a004c448889d03ca21f40528b8b05ce21fc0e3889b15a2222c2c28e590771071e113857f038d0796520855b03ca2b4444583630b0a083c44a84af0cbe19fc3fc8535112e396434b8225102a0bfc5248bdd162e3b22112c87f08a63172107c6df1b9d07962ad8691154a07920e3c6030cbe19fc2e7862d14ae1fc417b8646803316042ba897a802f006400b856280271ab4009865f0cc6071c107889c838f004c33186610cbe011435681c7044a0cc46258e12838f004c32f80450d5a09e444088ff178a071c47e42798026198c330865f0c92011435682250662384c2cc82a50cf210d413c8abd1fd611ac7c582af1376258442e898b138a33a445942798c96192444f889504f2290425389a5184e206c042879d1f060ee632088968663226c4e08ac113bd0c962e985428483238416d839904b108967c0891f179e2f3448e81c788d6387a091c9c5017a227a05dc5c70d51011614680130cae198c330865f0d5a071c05d8123008a083e66289e111a6247a022c099008a239c47e8ac1178901161188765008a24ec1078bcf179a245c643890d03fe2cd4373420f92761d9459a820f044a02f4235878f0cf210c42b78a0d066108964df89bb03fe31441924045808a1ac2091c01301761ab47bd8657113a214c44a8279013222043318883038e08c4091893b03fe21f4175825904b6063448341ff856a059e254815d0666299c606412385be2dac589818d024607fc4834123865e2c4a05dc1230026195c33186610cbe1ab40b386490c4e02ec4908bcf0a462f3419b8c8712323cec48685c7044a19c205dc6270482348c05d437788d60e0a19bca6907721b8205dcdad0f1e02f45aa846b042e19dc33c83230dc204ec05d833187a6038a0b3c2310132192c32481671206144c47388fd178a1e3c05e846b062a0c4c7398d59070623ec04287110b8e162c45282cf096a309c5cc894707b20cec1b988ef06be0ca67c2838c82cf19240b38921179e148c5e68c3108d6321c45386791ab2243427085711232206c2e38dea82cf059c120ccc5043f234c4f041679862083c0b385710b2619e42358324841f3e2456088bc82cf348c763864b0c92189c7368dad07ae12d4270878f017a2d54235881b0626327433b83830f3a0604370808504b228a4202840905b6038c46e820f06e635ea091c1c70026195c33180990c921934356889f110620c47b8889d110209e47638a41065203ec19b8011043e21fc2ac8241102a08e414f8b3b024607442e785931af60cc40b34329865221f219bc2dd04b2096c0c68f110212373444b43298b26138440d87cd06ed071e00986570cc6026435682f705fe24ec0e38329066e2e1c358c84302810cde3af8336865322745238880838f004c32b82f70cc6198435681c70ae2164c1948278866f1e3c5e24329864a1e3c2918abd12190c964e18abd12ed09e67b88f7b113a321c44541c78026195c17f83250d620ca417b866301321ab41ff8279066e24845c38bcf0a462f3442081c708d63e4219bc6610cbe1ab43c7826b137e06d47bf42799276227c4418881066e114c13c471387ee1c4a3b5c3f50ed507b611581ec8f9f11247de47a98aee3fa2395c6650e551c8e21b87228f2f34cc507476b8c963c323abc5911bd11cd6332875682cf0f240b342138cca084a080c665020105160a28fb68e5715dc56c44878afe121a391c6611f7d1bd633486f48237199408d45f585da17d20e0c66503811c8600c8c7e8e3f199472a41fb85b607ea38cc4551ded02ee23280ba8e23027c55547018b920e82379c8e1188a2402372c4531101157e2af88dc887b0b3c16682af14822c2421e40f387ea0d0435c80f3010a1f2435dcd5104b91ae61fa8b630f3203ce1ab87a517ae03ca354c3410d1316242a1468788722d8a338c5c71b2a1a5230bc1810fc107fe17581fe8c0f1b7c5ad404385c2010a19ac3350a8515a646d88bb05ce09640d087e0887b20fc451430591f630c445d427984f222020e3c47d0602242c17f8011060a19fc61883b90cf2337445389190ae2243427085c71d5e2e640e3834110360f941ee818d0f3a10f4658455f917a0b9c6e68ae087af0b3c6ca8c3111790ec61df8e5913ad07b62bf81ec866f0b341eb41e5913e226c44c8d97112d053617f82b503c9004e1468012821316240e340ab8216100a009c0ab0ad6042400980ab038a11f46f18819077213ac203841d19ba19e439a857104ea0d045c3833711923c6c1a085c7170e294c5c98b3e802702ac00981c5170e15ac084847d0966053439a8ba7080e378c33c841d0b420e162af84ea829b042423e84b3070a0ec45cd8de30cf21b7c20e8571080e19fc0a685cf1906209c50884e10dce027c12d82e70a9b09d446444eb84ea24621c2c10908fa2d6c6f186df083a101c33f8384896709d448d441d84ea) (ReplayFast.packedGroup 6 0x1c4468080c500420146423895480431f3419d894b02ae11343de86ff09ba12d428b83d90e4e1f5c0478849128a250401080ad01a2008c1ba8943190e32340ea8951077e253c4a9876b0b8e3422010c94b085e10cc23389f7004100765058a11186d006e4b08bd3161209640c681850306001c3f18803003a006c028805900b612a40bb80e3086a11ac23f87e510a20fd43d487e1034e078a0c2c2591022061413a87f692c309640c287ea92b70c5c7ec494789ca109249ec5d513f10e161c28cb6927323346258a6912a6253c43983411bbe318a49ac0131e89177e0748348838f11dc6e1401f8d5a23ac04c8289170e39ac4aa81c7003d12f635386a50ba212f42ef8c9e92673afc50b8932924f0e741d285f89237117c2074911873a0e942fd4907959a1a1a433c8670d4923f6018809911d523b62c88d8091cf004c466475f8b120574254875f1819234e23a84129167253c4ab88cd124a17545004873929e065c466486384fa242242fcec7000e02940c2825c81fb03f44ab88cd05822492429c6970d361a1449a484d8d0a09e2423c28f0526221a41fc31713e220f60098956907729a47a4483782e600c2416c6cb0daa13fa027c3cf009e18422fac2ed0bea3cb435247b58b8e3872180c4fd06021ed2415c685127520a62578b729033171c4d747ed831232da1f5c5c71d810dc61b883ea8fb30f645cc47d58daa373a3e7c4dd1aa51ed627e842e8ebf1f3c3de40c188ce03023a4c6750cee168c24047358baa3882390c77f06f51c4e3698c488e23023c6b9432184da09bc18e81b903022b3a09dc13b0641135617586cf09aa20dc7b54271862e1b1c5ff82708dcf15fc42646e38b46389235bcec7062e0b745994607862e181a1c2c38503711ace18b826a8d632bac65b46a98bd60e9a2dec5bd055118f61f3851689ab17ac26a86a284e318f413846718fea18ba31ec7790c79063e0c781ad18d1198e254810e8c9b06ac08d464780ca1c82307c3cd0c1d19063438de5038116de4c585b68c1f0f2c704898a8c0f09b436384290ced180615386c70b7b125454445b792c2217453c45ad8b6e36a22c0c68309421c4a195c683065515be676867f134515a621385491c5e150a07ec0fd0ab30b3458d44878a760e9a218c28f0025109e2508d42881b060465b43dd888628f21ebcac712210ee60c28ae087631b646304385996e017410b8bac85c30e1445282e1118d0e1616e82db11450db616f840d16250cde6ac8362866309ec45341e38a66078a180ca3f092d0bfe25083f7184d0bd60d58734855715fc2c9897c844b02644ad41e587920f2c0e2c5151b820df20bcc2dd1715004e1468012817f117c05f8f9106c502fe22f80be821b12141fd841e80cf175437140439dce2782009c01300ce144a001c0031fa1004e033810d0026010c1408ab10d5a071401881790eca240a0bcc6ad038a00c40b281790cfe156c35681c5006223b441e8603046209d42bf88e7161e0d8c4778e5111ee0d5c243855d0c0619fc3a887d90fe220a4316863119a216f42e683e51839010e033810d0086004a0e3c6df1411010e14088fb0d5a0714018804312061b6c50441c58d5a197c3318bc511fa3dcc4734043970e1a44356860714c63d3c47f85711d7623f46b68f73178a23dc0e28db315f60b3c45280a1098e010a0e2c5c70cfe23c4476883d1d5e1a545cc8e5d0c021acc40a83dd07ca0bdc3d28dd707f609b4056842706da1082009c28100ce004c47a416588d611f45e28030821b019c081c2811101019e08180670a45040e086816508ee019c35681c5038e025c5e681031d55071e3b2841c838b04340b2847700ce1ab434881c5012e3e445e741c5821a0594051869100ce1ab410781c5038e0cdc17a41c7814609d423b83b112350716086816500ce07140e384070cfe09d4118857f1c52304473f41c780ce0e1420341c581462c74180891d04ba08c406b8f2082cb09340098067028309d4489410d838a019e12680130d5a019c0a0810d136a27b405186f304b609745898e7512761a2c0b289e1038e234c6628a6b0061071e356846108e2331404b4165844e028c356865f006211c42628dfd1f5e27642bc82ab13ce1b745a486a2821b0504033824d00261ab40e3810d0eca025c0b289b115823e32086c24d0026019c0a081c7136e278c0518a0914c611dc030810c838f1ab432f80310c0e2d6c3b289b713d2028c030825d13b6335c0f688e28283093400980671122227444f8c5b0282226c36c814d950a32dc0c487f88283377444a8ec70462071c57c887d02ba05340a08884838f117c23988931dc6222a033c24d00261a440e381e505fe189c19889b5087a028c12e89e10d5a089446989c3198a3ebc4708227031a27844cf88710cfe27647d385d515b61d24135881510420bdc52487710e961adc5ee833303de08242d684ed00ce183a198c6ad0c0e025c3308e1306623e4217fc1e5038e1a4412680130d5a0bfc04b86e10cc20ee44da89e10f6a33121dcc677066311ac7ed42ff83ca071c348824d00261ab417f8331136a028c7d8433196b60cdc03089b085ff07940e3867f049a004c17f89e7136a08944ec88e10b16396217fc47d087a0bfc051833107622752198c47d01460cc41d8ccdd150d0cc6051825d031a19fc4ef830d8b8e1a54177c2ef1035)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c13d890904ba322c056822308de0c0c4a44223841e250c33a81e312a2016c443894b04f62424054825d191632bc4a9859d129e25341118d11047609ac0dc84dd09ca086436489588447016c65a413789ce039c2128a35026d078e4a986750b3a253c107895111d6078c4a58e6b06ae066404c84350b0a11dc23e8949129a0fd41a08df10eae1ea420f8781056106164a985a3174e19f433d84731cd60614475420f9892254a0fcc949094e016c443894308920d042c880a90a921ea43e8864f14423b84455825b1aee0abc5f788cc83c723ac1438b5f110d03c64a985a308ce007c33940a98152250c4a985a303c502a6042801f12a602a44a68a6d129e083c0fc8949068219d42b882231cd623ac05380fb01e1088e1a0805b08d623ac4a581990b561a1a107c01f0ced07e600f8a8508ee221c43b8cb703b3062454c4185803e254c02d874881e335dc43981850a92255c3e88d0514423bb435340a983f2253c054805b11d611f400f8a0903b22522054c0f1129207e44a78085003e254c0548b9b12960754152820e815303c4054420f996e19344a841f992a616740f1c01f0ce9076600f895303320a1c4438dd116be16644a58f0b12a1075602d8b24830b2334253859d0b46253c43989430baa36aa060c0011155007e74889530da60614443801f10ed02fe5118a98803f3a444a986d3030a221c74a8f131d26007c06081d5115600044a48157095e19fc36c89fd15a2250c22b8a6109ca02fa0eac9531d22007c36981851aee0762060c6d91b66030447589a90b69007e0f1801f01830abc0dd401f803e0304484401f83c63a444a986d3030a221c00f88cd1d263c4c36c8e9503aa05e456888ab095e055c4fe8185110e253c56d881f0f860f7405fc0bf129507560f18e9112a61b4c0c28887003e23347898e9512920754000818385ba22aa060c1e31d22254c369801f119a3a4c74a867f1e2609844fe894f15b6206c0fc88ab02f225240c1894b0da606143e688cd129e175442489451282123467489510182250a0fccadb103e1f0c40d87cd102a1d441308185110e0004257815712920f744a58e3106aa31f44a8835f11da250a0f1ce9112a61b4c0c281d99cd623aa0c2c05b11f9007e0c289530db203f44668e9303aa06ec00f41d59d263a5433f89530da63c4c74886d912920894253818311d6252c12c8a83031a250c49e8a991b9a253a0ddcc2f04b106164a986d905e60bc407e88cd1d263c4c74a81bb12922b444fe80a51286253c12e85d515b6063440d87cd1df225442cc8e41030a252a0ddc9530db20bc407e88cd1d263a5433f86d31e263a4425381830376252c40d8a830f3a250c4fe894f16c2328c49e41bb92a61b6407e89fd11650616272805b110e115c40d881f0f9a1f0c54b88ab1aee23b446641839e2604c4749412f8b8e3842068cb930d25016e02d8949025e0344078c20f12a503460688183129d03460978bd312b203c44ab867f01a2016c4a484771822356446689510b9e08ac2bf86031b31060e078895701a2016c4a484770146171c53185711c3904be02d8949014611dc078895701a204bc5048a630ae201844a786ad0f6a3a4a078c05b1292028c0e38765025d025e6e68a9880b727f402d407f8466088c53c405b909225144a0894f01e20d9c40689510af2060c4ab80d1030a253425380970dc6254c2e3807f102a206c11c87510f9a36047b08e890a863424466818d068a016c357876b124a22ac34281bb145e091c125825d12121bc4042877d176a0d644a581f90ac506ee4258849128a25044cc8caf0f1e0bdc597806503b1025e4ac865f012d0616068880d12a22f4c5d3895912a6197c71c80d70c0638ec0dd8e7a830703c4406895108fe370c4ac865f0eca00c2078c94f128603c40c181850eca255a0c2c94f128603c40c18bd312b2034433f8b5b1d2227ec084418392860d044a68449025e1ab40c18957094e06144a881d508d6252c1fa84030f3a206c03f85c70e26254a0eac0d1068221244a289410cee3a4c1ad8ce9119a1a1402d8924830b03440c2894b08d619dc2f28e92830b129c22483f513f61ea20c1c12f1b8611ac4a583f50d9a250c4a68449166a096c12e88ab05d2063425487a912722542097c0311eee0ddc4ca40f1929e021404f88ab153203c44a68b6709521e643cf879d0ea21ce450a881b025e255c57781830d5a00c432f8f77132a25440da8b54830723342248341109225044ac8c651d16370c2b8846b12960fd449c8951195e046c5d083570c82170c2eb855d00d6082c494412f8892034403f8bc70b8e25644a98e931c4a19dc2b8859908d62544657894b01e61bd448440f1813e22ac4a7834117a611f44ac876512ae034425a86770cf23a442b88c130b8e2e4a03fc0d1167e01fc4ac8bd3129901fe03f80d1855e034402d892505862c24455407f8d2a1a6c34284af00fe2492068c8cd0d220b5c07e807f986222aa02dc2db1ae101662e7804185ae1a6a010c6810b821a4a000c157089a12d40478945128200743d387270f7a145c37f80210f461e7439b881b0cc604446aa8bc706561a6c34b812f00d20ebc324864f0d021e443d887090e5e1e543db80f109e2000403f804101a2108c2e783708043023c22684b50816055c5d2869710421cdc088800d003a1ef428b881b194e) (ReplayFast.packedGroup 6 0x4c5ba89d113a63e6447c89c911ba0edc46c819711da22545af81c70cee37ec745877b137626b421a897917e60d5c1fa87a91be2382424c84dd0d1213ca476c28d1299237645989cf129a004c5ba88dd141207aa46ec9c9135a22cc4e7894d051a22540098f9911f22dd433b847f12f20d044e88b5f13760fd421a89cd11ba236411685cb032e22f426887d30fa202143a58a211626100c008849905662c440f9810b117123764e88f99000a23e245ec19718c50e8656383a091670a3c4a6489988c20e0a43bc6190d8521ce2ba8822857711fc42142538576094a435c3570cca2fb47668ba086df009c5db40f99e2619da07ac1e101ea03e2002c00506dd208e0028822903300145974319800a0c6211bc005046d18ee002863a80c70014031467d88ee037a2adc8191365049e27481270a21001e002800681a3129c2c483410b8e19f432780d085a70a3454c40f18ab60b4a022c0f1008920364068044870b156c1c248698ab6256a428c55b19710c862ad83209097312402247138e260112421cb89008920ee2ad8c9c87a7156c1e9482d8ab63f62414cf750089208e5a58044902339cc02247d58ab62ec23dbcf6300891e562ad8cae8573156c15c478d8ab62d5a3c5c55b18311df62ad8dac8ef7312c02247759ee601123b2c55b1fad1d367ad8044877f156c1df47499c9e0112393cc8700891ac65a980448d5f2a3402241b7836e01120dac1b500890d7e1af80448c431884022461d8c3a011229cc5390089169e2ad85a68b2f165c02245a98ab616a22cdc59b008906e62ad81b88c47156c31146198c3201122b3c567008915b62b6804483d3156c0f445378a6e01121b2c55b06c916962ad85a486c7156c1b145998b32011234eca69008919f61a08449094e3782002c67d000a09d454c46898c6a1b0a341c5c70c5519f676388428cf72b1c3ba439b8d0a0e6a331c3a501f119063e88c6c8be7129c56b45f1836609aa2f2c15d105117862348bf685ff1a0c17f45ab8b9e37e22afcbc914be2e422aac2e300621a9a022c04512a114c60eb81ee854711842094115848a0a8a022c045022912ce0308a08808b254402284b289e71b3c35144f18d061274349439b85820e6a268c90718c50f0623986768773119c33b434f894e24f2169c6770cea11fc2d34271896a0202097c18904d5036e23080a3070501161e0804507720962022c66b01b6272c02289b10faa09c2022c0db139601145ad812e808b1b5436f89e512a201144ef412f91320a344a840db825e036c4d8412f8cd621ac09789510026279436681c7150a1ac2138c9e500262542097c95105a6278c335801313ca217c45e84af14c6282405180610ae21b4c4ea812f13bd036e335895100262794157899712ce21a41ff828d113213c44f184a701b627541a789df0da61b8c5af897d137e3e1c1a08ce907ea2c0432486850f4e09c449b434f855e19ac146889901b6275425382310b8e162c34d8b9710360f843e6897d08fe19dc1a7818d18d9036e14688990cd6004c4f284d11c4a19d44ef823101b60d3a268c4a7051a226415785710b3a16844ef897d04620f845cb85cf11ba157c16d81a7126e097404284d089e3254414688990cd6004c4f282af0d9a370c7458b3505d211fc45e88dd12fa13c42ce89df044e059c17b826b031220ea278c951051a2264335801313ca370c23589bf07ea2cd445e84a908fe25f417488dd1d1615c421a859f13a90d3e00989e513c21b344f1825d069e22f412c82af010a028c57089b109a224dc0c486b289a305745e4868510422ed43b889bf090f18e419943c18f1625421a7c09f05a70a3444c42ab853e208c34a40318db62c7c01842238b8e1a220cac95912ae19fc00f8099032a08ac16985cf0d2a39ac40e80310f0a088c4a7805f8b16017a111c01f0a622c3c5ad89510556088c4a142d99252108212bc28911d6095c4a78847013e0d3a12bc28911d6211c04f848712ae0f044a484a70cd6163c12b89250d0a1a4c794881b0ad6196c3e6894b1afe0e0c234894284af255c1e08949094e112c243858f051223ac423809f01f625144a0829505ba0b64349881b0f9a34ac12b42d98b1e192432786810d063f244048a0b158e28442018d810d360d1434e82d8890f255c24388cd0baa350225ec94b1c9e2542243c84715320a2447582e7013e2bc2219c849128a25040428ccd153205ec50243dd89a20d343c643c1851223ac335885f0ad50ebe2c6858906ef007c4aa4375813210ac27984fd00610d4e1e0835286e312bc02c43599426175477f432b9d2a2822181c71f0ea63be2178c40f069a121a158c5d703e60ed42a342a58bfa30f424a882c847718140d78564844718b4319860307c23cca107c223041e131436d86a3047612f2107c223041e1b342f884bd04761dec7e7423b8aaa1a84207420f8446165c2d0820e84472bfc1118a9d0a62083a111c5330f42319a107c94d12b2250c00f89511dc63bac4a541f9817a2bf2054c5f30bc2327a00fc01f0151078e36d86cd044906163a68d8881e3186476840a9815203c40c240a98cee250c107895112a619d42ce894f03c6088c5428463129a250c4a4834100b6221c2c280a904ba096c0c681f90a92255c3e88d0514423b82111c94303c6016c44389530cea16744a78435041e2544054894b195e)) (q (ReplayFast.packedGroup 6 0x15c42cc895d1335197604e899f11fa23c41d889a3079e0f24483888d171a203415784b31326298c56885711336171c46e86491b0d02764a683b113460e5c1ca8393009a012c02483cd013a192404c86590cb6197447885b7121e217c45686bb12e21d24446845908b91aee1d889a3079a115422ecfa9128902764a683cb079218ec4c9809d12e223f422a858d11e219bc4a8880f06762b0a04ec63b132602743a88869122d027647e88f1129a02744c58441079a0f243dd88b10a1d027631d8993013a23f4478896110e6254204ec9670c76264c4a6845d111a11644118575013a21a222ec33b08ba18ec4c980a30826163c4ad88690fae2b1c35d495b86be14dc6018f66916325341d889a3093212bc45880a50826256c4a248698aea21a24b0c94d086a1164553888c92a30ec44d1894d079a0f24337880f0f86143c24c84af1e3222c24a6c945129a0a3c45cc99f0daa22e2261c3ed098614924a6c97d133e251e237867691bb0ec44d183cf07960f2446e434b86be0d2a03cc52900f2149244ac4c9128d160e2318676876325f44a283b1133e160c4cd83cf0792004c11889a70c6231ec4a64583933e225436c8b5f12f10ec644a88230b0616142bf899f12e20ec44cd494d8d9a22541e583c907722d7c6e18971111a10d469c4895904625844c5866510d21d443f88895133625344a24895912a267c36c896112a2208c4c5866510d21f743d6898f130e26542d18971087e22cc504888c932b225456a899e931f0f341e584371c11258644a899f0ae2258456a899a92c315fc41148959046160c4a889451316110441188fd11e222543dd829119f622340ae896092a325444a2498d88fa19da4a8c28f133e1b6c33b847d12a125f61478944912b199444a4939879a0f2c1e4893892f325444a2496791fa23c24b1c4f71849258659a88b092b711d4148888c928f12e41d347ed9ab634a235cc6650d7100ee32f803a826f053c09b46418b8e1902388c4770fd91b8632f871086df115c1b743c78cca0f1a11dc57f047514b633089468a0b141437041778a0a05da26bc50509ad1206282848082eb14140ba44ff8a0a13fa05ac52d0169149e29380b48a5714ac05a45298a5202d2292c525016914be29780b482e705cc05a416982d202d20b5c16b016912ee25d80b4897312e405a44b7896e02d222dc45b0169119623280b488f711ec05a45218a4202d21f8c3f101690fbe1f780b48a3b147405a451b8a3602d227cc4f90169147e28f80b489f713ec05a44f589ea02d227bc4f701690fb61f680b48987130c05a44cb899602d2264c4c901691b5e36b80b4898f131c05a416f82de02d20b8c1710169133626680b48a33146405a46df8dbe02d2238c4710169131626280b488fb11f405a46dd8dba02d2368c6d10169118e23180b488df11bc05a46db8db602d236ac6d5016911b623680b4844b1b3c36e822492a30a34446494d8462340a49ec0a1082d245e29c87b891b319ac46c80b50f061efc48b447988f202d249cc3f517a124de74586750db6089248bccfb02c22512483c28d128923f6140894491f323e433c48ed879a0f2c1e4843508d611f447648f9879a0f2c1e4843508ee11ac23e898711db262c05a84a707ea24c246ec5c714f923664cf86d51173269c009894491670f2c1e4802b0b0a0df43bf88958ea221a61e583cf0ab9218674c89b290070f6c25585168a7714ec003472b85162c1a079c447180d02d605a80f31f351a2656682228c73169429c45579c8e3f2219bc46b066e31da1ddc59b0cf10dce1de83bb07210aae2be8d5a83d702e4738418b857a2802079c18b04b223b444a818b171a26b433581eb031a200c584825b1b9a317445c80851392236425a82d70baa0aac4bc880d01e638e41ac88b313a61a1448b886912750aae1a085910a8e1f443e68a211036390c204418b900614e440182af11da22540f5869101e6062c4d680a304ba06340d281a1030223744e489171c7209ac4e9831710be0bca0c5c80301e615fc31382af11da225433581eb0556069412e8085013e22e425a894d1e96062c327868512760b6c46c85cf00b22e5c40d879d0aae2e94204867906e616844bc418b929a200c0f588ed112a0aac0d2825d013e22e425a8085055e1a5c40d879d0aae19e42d0897906c639dc4dd8c770315155e21a846b180a26ea155c68906ce272440180f303d6171c2bf862702f60abc476889510c2258c4c7894d1e96155c40a8821103620743a887370f9a1e147b08e890a86284c316818d068a236469e85ff0c0a09743b582db096a021400886851e7e245c395824b01d2289c155863917e51cae3748a051f8203ac087455783d60abc2ab4689900603cc0f589c90b8e0abc4bc8ba10f9a206c2abc5570d3503ce4768895139a1a246fd8b5f12f226ec5f98585141226b421c872b122e29b407989c88e5723b444a868916be2fcc4dd89cd1bf625e40f5886112c6263c7f8843903620d5c2c286f51be21cac08d83410fae174c03e8a0b158e351c2b445579d62155a46ec1eb1392063471c88b38c4e23b444a80f104ea3cca388c67f0afe173c115860314ad1a263358f131c361a2231fc4b50c7e1c42344c01313a507ae4a681eb129a062c45989cf129a004c5ba86891f3223e433b8803034a062412e80d504dd1a2645989cf129a) (ReplayFast.packedGroup 6 0x1fec3b88a110f860e6c4db81eb163e1a942e884990bf2143c2d88d1883d7049446a892f056626e411681eb0c0305741998a6f175d04f64da812511aa26cc2e5860105be0b744db88b5051a224433b8683086a2a6c09e8abe8c0326cc38a89b5002626e409288d5045a30c400d8677101a22d4300847d12ea0b2c17b815d04c61a563b683328ab703a40758666824b252409281bd851e26d2092c12512921c0c49781bd0b7218946c886750cee22d42b885a30b3210d44ba8715136e1a143358949002626e45af8683135634747d48357179213746df8814824b06f42dc8703125e26cc31289b70ab6069c4a482b70d2a0b9c45a8275122619d433b825d0b4210d44ba812505ee09b406a8714824b08c44db866b051a2244341815d024a179234ac1bd0b7218944db8a550ab506f638689b50d2a1c0c49789490c4a19dc4db8435056e0a344488b5f0d062a6c6c889ab12ea22d455f84af07c21a6c4d98815103629b442587510f9a26bc38f81bd1df11a5662989490e0624bc15b86850df226cc34a881f0f860a3c4da8d910cee22d43a486830e291d2621a85e512ea2a6c38ac28d11211be6381892f0d0a1be438689b51b2219d433b8949116a18d421a801313721b0c26e8fa909e91c3614789488e070b6c6c746fd846e190a35ac80b0d6919ce23186728df317bc2ee8b468ddf18dc36145f588fe166c1c842c78cd6252400989b91ede1b344a48f6f058a0b1c46a85f5116916fe29a87ea83d70bac45a419f817a2b2a02cc05303d500de4c289dd006e1b7c36c86ef13e224fc30685d51862231402c84af13721a6c531881b0b321f34509403793ba261401b85050df2231402c89b9171a028c23b85be806f26144ee89eb16ea11f401b819f137100de3068059006e23140c68c3102121a1449f46f993d6141426c8f2b13711bbe15986d913e21754342869510361f3437789b914c6284c2cc46ef8baa0d0401b818d1d4900de02c80371189016616586ef13d608b42c485cb19562dd425a805910361f3445e46ef86821b7c36c8449095227c42ea869b1c42206c2cc879d0cf2100c2358b5c8ddb0694003434b89ba0d2a35dc4f70dae354a341c013136a2a444c6466988f22a4a1c9c6e9072501fe1fa843908090126024807e8ad301242b44667809228120a9c04902a51986024876a8cbb0124586464980921d72307c04919d116de0248a788adf012467e445d809233921e7c0490e050f2e02486ee879301243d843b180921e421cbc0490e290e56024870c8727012437642a380921be2095c181037100561f6852e800700540958002809b027c02682e71ae2079604f804d013b027c14687f903422e7a026c87f051a2332025c69b031a3e82024c94500920a3c4cf4049813a261c1d889a3079e19ac22e89710c92012445c84a7089234cc3dd87c114921e142b789a70da6251464c899a80932864324865d0ae211744b8809d130e0ec44d183cb079201242538d330f761efc3d287830c1e0df45af802b111901261cb839507260134025804905461984324845d03ca25c2151c65d0ae211744b88397072a0e4c026804b00920a8c2c185b68c9319742b8845d12e219ac1cb83950726013402580490c9222e433b8a1908c6262c33282a30cc31a7469446498c96192422e897111fa23c41d889a3013a261c25384491a661ef45058a110cc1197622e897111fa23c433583b1134602744c386751172129c2248d330f7a282c508865d0c92192c330c697192e2ea232ec3b11346241c47c888c88bb117455e897888bb02744c383b1134619ac22e88b9094e15c42d185a10b36266c4c988dd0b8e192452d8d2c88bb0ee44c586750ae2168c2d0859b1336264c33288dc85470ec44d1809d130e0f2c1e489390682199437e884b0b8e266a0f2c09d130e28641d889a3116622344768676813b19744b8894d072e0e541c9804d009601240f282a3131610fc22e888d013a22cc2c887ec813b0f2c4a6865d12e20a8c4c5843f013a267c22e888d0cc219d446c83c91a71198622e888d129a19744b882a3131610fc0f2809d133e0ec44d183cf07960f242b8802b11660df42cc85970f06266c4c987f50d05117632e809d133e23f447884b3079b028c23b8a86854719744b8809d133e23f4478894d08be0a8c22b888d014612cc54342a3813a267c22f865d12e223f4478894d07960f241e680a314c60a8c20a857109320cec7028d32879b223404e899f08be19744b8802b177619744b8809d133e0f2c1e4837d11b22a120f2c65d12e202744cf88fd11e225341cb83950726013402580490cc20abc5c6888d08ae117433385b708be00ac32e8971129a02744cf88fd11e22e344468457072e0e541c9804d009601241e68679171615c4456815703c9199e47e88f1171a106c334890f0f6e1ee2330c65d12e202744cf88fd11e225341cb83950726013402580490cc234a4259888d08ae356c22ec64911fa23c44a683b113460e5c1ca8393009a012c02483cd0cce243c42f845d1159198632e8971013a267c1cb83950726013402580490e92266c330865f134e1b4c3328a850b6d198632e89710e92266c04e899f0d7619823a4c6490762268c1e783c912e5198604e899f072e0e541c9804d009601243308e410b6d198604e899f0cc21c4c4d346bb8c920ec44d183cf0792))) (q (q (ReplayFast.packedGroup 6 0x6e157801b01f906fe470887f037e238c1d188d501a2234423f8460837f0e8c46a88e310fe238446f8461086a11f4235847f094e235c46883f514da236c07084030f321e7c3a887390cea16641ab871f0f5206fc61944618cee23821d1c87f0746282447043a390fe0e8c53188e0879b0a0446343a390fe23841d188db079a11dc2a88414874723842b8842f0d2223341d1831311be0f3423b87b481af19fc394881d0f0a205452487510b8e180c32f80d71652362466482330c9110be47088e71bd90c4e18988e0879b028c19188c687470abc5c68afa864f29f42ff892885b31b5416c43238502233210bc0bd08c239441b1842f0f1e2d5430f821702923e12189c6d305b3239c472413f827e2bf2133c57d06ae14c4390417787b219c20aac53513b10516376825c82370ba466b407781ca01dc29740bb88ca0e0a023c267042e018c7c28872806f016469d89dd028a26e40238985006e19d433b8b5f086a11f44e380bb031a046c12d8155015a05dc4f585990efa1f620bbc0b30ebe034467f89f082ab0634136826f042e04ac191859905b627ac05988e48237035467987da817709743ed808501aa09bc3268810806f34ec4ee89850cd625bc43c8037047e239430683a3104a231416d893b1aaa1a1440d860f0f9a1b7c05d89ea808f016469d89dd08fe203455e85a30cee046c05e878f16aa085c023806302560c8c0b9825905be141208dc47f0cee2af402c8145137234ec4ee89c702aa09b41378217008e046c03141558fb602b44e38abd0b4627ac118847f0cee34ec4ee880d0af219ac0bb825904ba0abc04f80d3118a05544728aef05b627c449d88690b8e1a1419d832717310556118857912de21e437381970b9619443e987d10f9a17fc302874b0f86206c0f9822902aa00f45ba8929050905de4e383f50efa08c42bc896f10f206340d088e50dce172c32887c90f9a17fc30287a510361fd4319815516ea10dc11a83df05b10556335860d02821a6c49d84b5186223120a2cd3b13ba19ac53180a308ee09741e6880d028a03947c283870fb6104468881a11b8e0c4c47289f1109a24ea0a2cd3b1412028c44c825d079a2b444f58231138e2e341578a630ae227740a5811b0fb634440d082f711ca0ccc3b48e4516ea27c459a8176823705cc41b86650b32203428281551309016602980b917ea0a3c00989ef159601644dc80a30cf901665fa828f002627bc69d89dd1daa06ac02980b9159609b402e8047130a01640a2846b010a1f6c4e3811b1021011e0d5847f101a2af433b80e30372168c01189eb046222344728aef0a0a011a446c5790dce065c51246518b963a1c5648158891f33dc24783c909dd0a86254843707ea05742f982a1176a3ea440f800f0116137c3e18cf50ccd0a866ae85f285370a6c32882a090e705cc07148698ae6171c3428e270a85202e1318ac91dc91fb623e86d50ced1fae2328962822f19ac08b8bd884a7129c74b4245848a094a3ecc35717da3b343e7c57718e91ee65478a1f13011ec6337880b19351ebe4d989af116a26dc2e384af0d351e4624884fe8ef312d400e43b387660eb41bc476d898e368a18cc17302d6018a09dc6c30d8e206418c821b02751dae0b983f101691d661f8852e8e93086c428446d88da1b661f7852e82f32244442817910f9095e12b88aa8307060c492406d80da14422fbc2df124901b6036850e89c31154337423f93e205545ba416187ea0d5c49641558db227ac632815502c224143ae8f2b13722e347a2416182aa241463283670a7e0ba4472828d006e22820aac28118c90276335893502aa052c23e87db104a19dc33c81a1055e0b6c1738b750dbe097449f88c5013a27ac04280a30d0a08c44dc84e110361e7402380e302c202f45de41618ae2271c73b83f5130a102455b859b067627741b2838d0b8e1f62023c47d0cee209416d82e70fb6068412e80a30dbe2bbc33c80d304ea248c136881104de085c3b2832300a601640a4823f156e0e242938a03008e17da0aac16102ba22843ac88c4813b126404e88c502aa12d445089b908fa383204ec2e7013a1d223aec82511c91d2657887da8e1b059433b470388aa163440b445b88b6104a37ccf330ced18a61ab8341100e202440787a50ea22b1c3c381c117da1c7c2ae8ba100d60de4099820b167a18a4027468387e23692020c4a90081187e2f080bd106e2b2a025c04b0a89100636e86a28327282c563840308160fdc1fc80950802064c33345f9898a1a8a2dfc281129114c63018f1682e305c4031435d89822c42181c59d1c4904062df8100842313d443b41bd8422187a0a0c2c1140104f612c86a5024b176c0f44101929204040de403b888a139401d410192920504335813d1292004c4dc835d0dc625d44d7884b1c4a15c45af89ab024a23540cb8101136e0b342ea8d8d06061a140d586b3125d0406335813d1292004c4dc835d0dc625d44258b5f1a3a26ac33b812511aa089c4d788591fc62cd449788b5106604043bc81eb831206e2080c84b06ae38942b8867708fa10d437181970c4e09bc13580ad01aa0bdc40c813704ba019408087af0f561d2c39e871f0aba06bc02785c30a61040613780ad02021f3c0f4413d92921c544d7870d027a24bc4da8013137226cc09288d50cee10d423e8a9b12ea098c1f087fd0fe6) (ReplayFast.packedGroup 6 0x20c4088800d0dd502fe0f080bf0021078616d800703c2124c07a40bf9a82255c00f84990c4e141402d88871282212427781e7017e22ac161815707d6250c59282c30b8e162c342869310361f3468488210e6e09741898085000e04bc75f81110a8620640cd83b50e0d09de13b889e89df068400344d98cd6128c44f887d1116004c342815d11421a5c369889b1f8a207a251c05b110d0f8e32b887b15b50c1e18c80b4848f091c1838b3a85c319ac10082e08557129c34942a9981e143a100cc4311020804277423f845a173c1558b968403310c440820101421b34481823f11fe1b540688d568477137c273866506ae15f41f0823b193235e42ff892907c6370458c423b8afa1fc43fa87510f06349c11d40a19886220410088eb047e23fc25180a1086a0aa423b847d11ee23d41fa8d5b11f603441a089031e5603841f084d90806397c3cf84dd0f0a1b0c2fe8c9889b312642548cbf0d4d028635780a08947310c44084d9047e23fc6218881040215f44758435055211dc23e88f711ea128c7a7849b097f1fc425f8ae917d10806477847f0401128e6218881094613be47a847709b32b1405044a3847e23ac62188811e9e128c5af88f6897f0f843dd87f10a1e3b2c64c44a39206129c22488ff0afa0f841fa83570cca24c426e86c30bfa37da11dc3c904762c641ca449b8cca0d5c3d28751090b36f40e044119c8a1fca1c8c6f7175d0d3633283571a4e3934494834c86b7171c5f4423f91d62994369823e855311ac532423f847e29b447d423f8a7e028411f843508fe11dc23588ef11ea23dc38983f5068216441ab86650c1908fe23e80a191f608041b38b870cee19e411f835b0ae223fc2e3848501a20f8447a82a911d6169c7a7877517d223dc3f987fb087e2b1c3e18abf114a028424d84dd0722104424c84bf172e13bc18b8d9489370f8428785150932052c20880e506763c02154c2010cee08fc1ad88ff090a034447a83e10b8e241433f82a90eea23dc21f84e517aa12642578da31149121633587ed05c10eee21c83f506821a24201435b8cd61b4c170c8eb0026241211fc9030cd61b344758013047d0aa647f820106ce2ca450d8d2f0fe10a963698676840323bc1dd88ef04022aa447d420191d6299433588eb002624145c38201062e19dc36689030daa23bc57688ff0afe3d3c0fc86b315fa20b43b280b905520b841ec835b06760a946d342e1855e171c3198b970fe612bc72282e0840319ac4758013120a19dc366890311de2bb447f85c7170e15fc7a788e91b661a1414688690e522e64440833b10420f643b8835b05ee0c7418f83331f0a052c2f0820086b723bc3c7826b04da080405c835a87f71c241d843dd903209aa1adcaab03663e12036c06d041a1e5a1a6c357078e10941fd80b10b6d0c6e28b84850a290a2e24d840282f3100c1fc83f70ccd013e0bc8880802f005c76f855d041631cc308804f0fce138c1e441938bae170c505858d068234c40c941498c2a05246a9417187ee128c201416982d205c2112cd410d3e0a2447582250516161c07085cb13f60c6c54a865708262bdc2a2431b93f6161c07085cb0636250c22a8545158e20242bd8822863727ec2c380e10b962ee44a584410f960d32145c95319de1b744fd858f1baa195c56388090516252c5dc8943075e1382145cac71012195c2208fc8844b0a2447580a3108d037606e8949063608944a182eb11d60a2c17588eb09a6234c395434d97b23082112c0dd128625241128a70851702843954225869a23ac11289fd12920a2c2d98a3a869b2e2c4a4428b863625241ee834d110e0d6c14588ea86b7134c78c431b9292037418d895506b611cc4a1435b95f223aa18dce6b129213644aa40dd9292037418d88ea81bb134c06e835b127a39aa1adc0e1067639ac144895508ee282410786db06b6253a06ec24d003e037224ac4af15a5050e24a814309fd105621a841482c7058c31e44ef8c3a1b2a1c8c33b04450526362814909fd0c961fc83250ad10d4e1a9839088c33e142f041398272018a217c7291a5e20521e6c18b169d0e8e23d804681c3038414788cc864715fc60b431388e60eea16cc1b11e2a1d4c74240e1919a0a34070410d888e0d5c0868423078e0f2405884ee81c3238407082d9119a23841d188d501c210bc18988df0d22141413a88c9064623440688a80864721fc1188ab711b6162c19188d707ea10dc1e683d38b8e129c21e8e110d36021475a432388fe19e42cd8c7703f20f4c4658db30bc217cc0a58821037f1dc4243415382921e42070c8cd0a9a0e8c46a887f11c206fc23081530d3a236c33b847f01c219d42cc88df16be235c1fa88d10ae210d419184030f3e1e7450a87bf0c3e231c60585488c3f2cd445188cd0aa305746064323837e0e8c46a8461093212a435388a306461e4a0a9cb5f11ae0fd433b847f11a219d42b884350f1a0d5c2a888e502a629b446d80e10c1b37c40e084dd0d8617f4703855d0a0e37d20a9c35711be054c0e08bed09ba02b436186c715fa233468b821b05ee232c42881ff0d4a228c140879282a70f841ab88cf10721eac3d287390e7a1eec7828b190476349c19e8929119a143c28a81530cb9154646888d706ae1e34551872314da37c446d446190fe238423e81bf11ce370c47241bf91c221fc4c681bf1501)) (q (ReplayFast.packedGroup 6 0x279c4f48269051a226c21e896910da275c02080e105b624ec3428bc90c1e208440d897f0e6e1f3423f880d0af2351c10385c10ba60acc1c18085102621bc0bd855a856715e45e4881b0f9a2054342896910da27045fc8bb519d60a82103c4a71792206c3e6896910da1a14307897f101a15e46a388210e6e38446848543010a0d145da86eb1382019440c878e8083275c4a988bf02ba0984146889b13d221b40f3822717d6065c1798041052a07e4410881f13821dc43a587c3050a0ccc11481ef040e0c42134c28d113610f412c8b091ad2150445f80e110de2fac0ae82271a22010417b8b3883f706e44f381fb0fda0866656889a83f706e42d989e680972b1c7af804a83cb129c5058ac718363c9a0dcc28f12a5064e227858d06821e6c447406b83f60382010c21b0c45005e1ab843707ea129c1a0857708061e643cf879d0f4a1d4439c8a15103607040358379174200841d68016830f100c24d879882d717fc62741678146116a0a6c3ef08f61b7426280a308da14946fe816b0a05051e08088f4817f1634447834110122b1c0c9854280af211c44e80bf00ae051c3bd889a828f221c423889d017e015c0168281110219d42cb859b112e222c0a3887d10be0bac448825b1e5607920a3c847113a02fc02b8281110219d42cd888b0b2e225c33b84350ae208c421888a1005a051c448836d1052221435182b50b722fa43fe87fb0ee21f0c300414784623cac65580e10b72189205fc6cd0565015e44380bf108e2274016843111420a0444086750cee13542d1888b02060c740a38a85064210a4361863500ad051e2408711037232da081c6770cea3724363826d0c6a10a40a387910d4502fe44d8847113a00b433b86750206225c2d08887017e053424081671b921b0c18e84290a6a06e41374167908e227433b802d0cea16840a6848111220ba4445816705ee1b1c214853504d208640dc4167846200b4157828102ce342c440414d908e053444e413f8d663b4409f8219030e06e2174c847113a37cc33a4103908e227433b84350cea226c29f85a708ce11cc08188870502220415cc259081a0e12081c887112622441fa82b90afe211c0168831111224d42ce810301c21b9c28085cb09161f2430285ff050208d41ef87a51252220421082eb015a0c82081c2e9020516763f98ac705021b9c440854f85d20382280c22b1705122e2e5885a883717b4070402d805a1222200c1ed10450f462948079027500b601683d101c2221c21888a10db618941748b1f0bc622521e8c6db07a2251c44843d1910e10c445083d1111611e46e143d187a21b6c33a854f07b50f46735888107a2226c443822d08621b6c45088970682172c200889307ea10e40cb88bd09a21f4c3e8874b1442100c24c8b1f16220abc6494401910e10c445084631b850f6e1ed86a287a3030c159c8a101cf10c444340c38dba030c0738895145a146c6a940e78dba2b8c44b84010bd6176c1d384f510ee16e406180e70a4a211c44e84790ce611bc4458893112215dc14ecba109361f22073c5eb0bb60e9c27a86dd0ddd030e06186dd09e617ac2ed8635074e13d436140c38dba131444a88910d76224c061888b0872211c44e859d0b32354c44b82b906ae13741a083d08187168c2444083912a1a8a02bc6150ae2221c40c8065062e221417b88311112167444b80830836038427982b3032e126402b870b10fa224433b83410f9e10d43e487d10f5208e451086530c9e0fe414e8e5b081607440e980e7012a0e4a041c897110e0c5c442831f1062222444f8cdb0d0a39ac4408677010622442458a130f9e03840c6825905ce0c84061860f08c5122e3e6881b0be61f24231849b1125020e443881900ca251c42f808310f9106e20d8489908e227220dc887076e0a0417043db897213245ac422195de038205fc4311141020e25782cf0692226c1b4866b017e004c04188a108be1b4c449884b032208842e983db157d0646257815d032102fe21a80be8693164411883e10b8e2e5a110c591095e0574167841b0cca0d5c11085630dea06ac65b8882844313742c8883111121f7c3eb87510ee22844403802109c224a444e82210da60a965b28332849717a407041919f52144432787bb0f4a0f1a05fc66b00260a944504083910e19ac00988a101060a9444d4083910e12bc0ae82cf017e208440d881d103e1dc43e687850f861bfc2f289f51116221c1ff8831111239ac13a867906260b8444185710b4208c444b83331d12171c50982f7026a06340c8819b1c22150c53d826d04b20d24042848b091202b4372824b010502fe44384af059e1a4434d83710b8e038444b86771cd619e417080bf1de1081631982050c550c1e1f7830689d30b8428043e78d6a19ba1bec57f0c060f841f384e509d21922004c37d00120de2306c18304b517866ad85688b6727ac2c3c013003d15a64ee8013129d110e33f815709ca110c730454d8972132470b41e183c2038228bc28d112d13be146889289673b8c6ad40bf817e0784335801309270a3445080371779078605f828d1dae13bc05f81e103ce124c2598aa489271b4c2498b851135124e0088493170a227a249c493170a225a249c685056e08c424c85c70b161ca45cb882110360f7c1f387370f9a342419a854309262e1443e4493856e057412e8b85010a) (q (ReplayFast.packedGroup 6 0x2e5c316897505f605ac40641e18cd60684133893b0d0a031421e8729103a1e1440d87cd10421cdc2e3817b0182021404e8bb501a21ee433c8571066a1c0411a81e1101a08c433581a104ce24ec34280c5087a1ca440d80c1010a1f3404e84a701a22ed43dc86790ae21c042e3833510421dc404f8b9704ee20d442e815d090d09de062843d0cd60684133893b10d20d1c04e86850e5220743c285c701a203040428bb50f7219e42b88235094e208439b8771102a1d440bd809f0cc20f4c28683330dd60bdc61a41e1813a034425380c1013e021442788af1ec2057437540378cd6004c01b8922825f04bc13a84a2825f0314070c0c101ae029c10382d28183030413b825d03421f82060c0c101c2035c38a80d70cd6004c0808d9d163a26e436686d300820274756825b04ba22d4134818d095e24ec1a48685054225d2070c0c1025e078407082b708b61fda15bc1e1056e2c7404e869101c2242c420866b0026248c06b82691b72183c48689fb05410ade0f080e1056e2482070c66b01ae027412d825d04d2153c0d0893b01c209740c6825b055e19ac0098037094e17cc342881b0f9a0a84176871300820d243e242ed8f9e1f12150c80d0dc63afc02041e1851a19ac06b809d126a20c4444888300ae096c12e889f055e081c229818d0be61a1443e881b0c1e1f3444586e30082162c2e38e89199e342439382a1112504be13a80c181ae0274251894904be0abc2a782070182255a06bc09d0cd604bc17682690a9e081c49d8957003e128c4558157095e035c2af894281af035c09782ed003e153c4ab866b04d224ec34282af07aa253c394881b0f9a07840c68e890625078612e80d7825e0bcc4a18473025e0bb41798943153205ec2a78957013a081c45584af0946055c335826912760abc06b86770cf207842b882f085e704bc1768a99040e22ac251801f0a9e255c157809d07d63b0a178c0850d0a212400f83ff06ce0c4c4f9894f0b8e1ca475f88211036066c39b87cd0222043c2a183b50bbd0bb609781ba81af001410c80d704cf09a412c40d78cd624ec003812f013a101c4ab88ab04ce007c31385051092128c4ac866b0a6a15a41f5858b1286035c358412f8cd6004c097849285a715dc00342b785e6001a13bcd3504b904be0038189025e28245428cb710ad069e198887c825f208c04e86cd03c2069c051800704ee117c48d82b7025e19e435f8daf07020d8a15bc45f1c620d8c18082f084ef208c04e86cd03c2069c00381890a6a028c36982b7081e0cec3358577196e0abc134893b04ee35d444b886911350ade05180a50d9a19ac04e843508e615dc65b82af04d224ec13b8d7510fa12bc26c41a78826105c239825d1a6a3b740f4409d813a1b544a3809d0daa19dc0d384a3013a1b5408082b7040e22ac047866b04d224ec2a789570d0a0abc2318479129639dc4a141a7813a1b544c6866b056e09a449d82070a9e1b54080828d055e227c43e84b50cee19d421a846308f215c4449888b05a6061c0d38896830f0fd41a0818685a70404146889f10961a7402083bb03950ade04e86d50cee15dc23e82d30ff1072e28b894e813b0adc04e829512b2007c25181cb12ae19fc33b8db108c611bc455894b05da040215bc09d052a19ac2b48d3504ba19d433b85a108c611bc4a1894b086a027408082b7052a19ac1fa801f0946072c0268957115619fc25a8b9d11e624ec210856885db171c31f42b7813a256414ac66b0cee11f449a41cb8a9e1a9c44a82ed10cd0276335809d1276072c13481ba839719ac04e893b04d2004c3ae409d8cd60adc0e58013013a26e40518f44813b1b7c33585b303961b6c00989f10462027415b804d126a231401b84b505f23cc20e5c2b7052a1b6c4ac805b12ae167c4848db11b660cbc33f86df0cd616cc0e5846f000e14d429c81890ad210bc65b459f84c2075215bc2b70d56097215bc2b70cd6004c13a8f30856f19ac12e825b031a34d41578569056e004c01b8934856f1b7c33585b30db6255c2e3895905de38ea133c2b71d8908660d08006839724d44a44145888e099a08dc2190372279c08d8e9d13d227ac0e581450e39072e59a89e8828b254c0dc89e716be27041fa867708fe25fc7458571086a22fc25481450b3e275a0a2c1b913ce19dc13a891d028a03540e545a3963e3cdc35284d703ce1244614869d0e921b0a08dc1b913ce1ab42d940e1823603820f3c1e7124d08960f3822481bb079c06e401b83ce006a2cec6fd01c1027604e80e081eb03d4070459783ce21822bbcc5d01c115562aa80e0800b0014070454183ce2442054c0a901c113560f3885281fb079c07e445b95e203821dbc3b701c110a60f385ac88432a7c070440d83ce2642203ca2301c108f60f3823c875b079c68b436d900a0382188c1e7106508de11b80e083bf077c07042f395e60382176c5e301c10ba60f385fa85cf0bb407041a983ce06a20fec1fd01c10b8e0f382f285b7177407042b58bde0382159c2e301c109a616d80e083430684070420785ce0382020c1b913ce01042d941fb83ce28e2020c1b913ce27a40fd89b312d221b44a9828d1136101c21e8269008203ec04f8c311a7e097449d86850a82275c3078279101a25fa020c9b3037207ec4a984071eb201020d3c2950d0a0bcc73b81a7125501064a988bf02ba) (ReplayFast.packedGroup 6 0x2314091c0131155018608180d9117603041708005000622fc0308ab7115622d445784a707c2028206cc003117e030417080050b9e08ac2c5819701b23a243e987cd0e96206c0f688c5115619440a082cd04ea17f445481ef114e30f40e785bc81b3000c45f858b01820b8400285cf045619ac06c80e910fa203445788ab0026231472286d50fe62fa206cc6750b3622bc06c810390fa03a614688aa81b319dc00188bf0cd626340688fdc81af3c542538e0e81830a0445540a1859a08fa03ecd110351015e1108a98808b08a40f981ef05fa0bec1ca803d03ae0f2200dc01b081d000e3138003003d006e1a8839d07da130c6ec852e801b0b5c2214003800619ac0098f450c760032007c2bd05820014170400d801a189c13a801e801b000c313800d0b32007c01b81650cf1003633586270b0e003c00682e0801f000c02b8dfb00360114007898480af189c1408e92808b000c3358627003e004c50489b88037000c5af89c6801f161409189dc801b000c3138037003d000e33586270da6007c06c86e3008a04ac02b80a1000a19dc181843508d61c4c71280c10ae2035c3ea897b10ca25944de8357001e006c398877f0f322c6413a8919166a3f8c08188bb12760bdc0ae831109520d5c00181ab035a06bc13782a3015a025404581370725000e0f480c504ba0214003840b021e04440bd800d067a03a4001855b0546182c109401b87ea1e943a8841f17da137405686c30bfa15940d581b104de2462007c0a10cee11ac4de835707ea0014113896510ca1f5421a83ff13b6006c253812f102a206c3d287510f061e7420f8b1900fe100c273807d001e15742b1820b035a0e4a097c4a7014219dc23589bd086a001426a830502ba064424d84dd0ece0a9206bc6d300ae02840228e250ae2036433b846b01821c4c181812b0dc6189c00f80d7018207a412e800701aa062413a826f1219035e00281970f9e035c3e88a21025e2cd445b8b67010a05260f4825c825f00141ff89c500361cd2095c0450da62824369814700af189c140801e808b189c00f80450da6015c0b5889080af1b4c313801f00ae3d1c095871301b21b8c3a7812f14da1cd40e5412b85920b3400280a0808b052402280570da6212c095800510be2a1417182b8808b1b4c0a48045027f181c09f40578c4e007c0a4828d00ad05ae14181468293189c42b801e825f0014095ce6b040103861a9807a81b3036436980e10ced048e0cc80d681c30384100847d1cd50386313801f0da600144c680e1024629b44258e250cee251c0e5857108c604042ea828d053a224a091c1230da626343138f47003d048e369898d0c4e007c146802c81c31b4c4c686270e9e007a06cc47915d9035e3e787d10f0e1f243d2834106ae3c2c21c83f5038211f41bc85070f5103061d28148814f1d9404ec12b03f901361fc808b0809005e1348924800b035c00280c1009a016c053400581820134146812f000a226c1db80d701c2040414680c1009a04bc002866b1136027443e84a9126a227c16780e1111220c406b8101013a19ac33b8a6d0dc6212c21a88971116183c32786850f5224ec0c68266800b19ac00980d701c204040608085013a2d7c33b847f000a19d421a80410b3229b40b58123059e1de43de8a5109ba005c06c8984802f035c0708101013a061c3d987e50fc2199400b418781ae0384080809d094e0304042866b0342099c49d86851aaa2ed440d8d4b137905ae070866b002619d42b880d70202027446189f1138a260c4ed84a9030d04be33580d701c20404060804d013a04bc0b5867701aa11fc0028cd91306099c49d88c304ea248413682f7046207fa0b5c12f051a227c0b1c05710ad04be06b80c1009a029c06b80e102020274253812301820214167866b0cee10d43bc87bd0aa22d7c23f816b0f8a1a140d082671275048e06b80e102020274253866b051a0304042887d16be19dc3f188b7086a06841fa8a5304ce20ac61340e182460382096c8551211048e062812f02461b3401b84a2824704bc060809f018a035c04e866b025a26dc490880119b225b443a88c30aee099c25482af094624ec01b815d0da60104118812313b62adc6ad8337130615fc59b8f87138a30341f08cab06ae0fd43df89310f060ecc11d412384620574254817b10ea25b40428123086e0fd420287a30f3a1dc439b87bf0666043c4d0816305ee0a5c375874d068e0a643ff41238b1608c40bd887512da031409189c5102209b41378c7705ee06ac1aa83330ece1da43a88733158e15840878d470e0217fc2ad412d825e030404f80c5010a035c04e866b094600dc3698041025a244c420890b114e1fdc253815d059e06841188267127636e42f98bb51042207440f89150ee21cdc3c287c308d60ccc40985510cf20bf4075890d0ae22adc40689190b8e29ea096c66b0182027c062808501ae027421e8007034204b41338ab71ab60cdc49d8f870d0a05ac42c895f116a25d44d584af07c22afc15485cd047505ae253801d176a1ef44bb8551116d04b606b80c5087a030404f8085013a19ac0d0826712761a1409689af117617cc5da823102ba20840df89bc825b19ac0d0826712761a14062843d0182027c04280d7013a171c3948821103a1dc439b878503c221644af88b502ba12bc40982310b160d24199812d01d6))))) (q (q (q (ReplayFast.packedGroup 6 0x100c04a808b021607c40b2c1d302b7075c333403d8b1e21244a083d907de250c1a0844f0a8e1f4c3e8874b0f0e28841bf8025039207bc0f981d303ae00f40bc866702160fe4779413b8a5e14ac23d846509ba250c4a585450f921e940e08822827309ac13681b70271020e36e8053006e189c2188d1f0a76020a096c053006e000c08284311ea5030e218894e8167170c2a240538166014c26484f2816717ac029c05301661b741d384f509720f42029c0b300a613d435480530a3213ca029c6dd00a61484361863709e5014e36e86c70dba02cc09d805502b6053c295817302d2030c001895500a60c5c13f812c80a71b74059814f00a6189c351853d1a3d056e09d86dd01660a340168173112a14aa09dc0b3112a1b7409d852a829f12e42648c9e81671b7430a86c30bb602cc30a86bb0dba000c27d814f145a190c0de806300ea056c28c853706ca14cc2d48af50719056e2ed84f2829f176c28d84f282830b8448041239286048c4ab412b844e0eb44a941238246254a08ac25712a9041e164837701a2250a082c01312a90296052801081ff2c2c1c540f9894e1a6a075c085013e2d9c0084081810a027c04084a90021037603181b307b902a621d86b8813b18a4337408d88821ec2037c211006d00c601b866b0006004c4a980370cd6004c018806f03c60642037c0370cd6004c0628189049a1c32018c0370cd6004c4ab8037006219fc03782e10cd6004c51b812a80e305bc008406f8cd6004c02d4031806200dc335801300b60592018c66b00622adc2b44049845619fc2e782ab02822962018c0370cd6004c06e80f90cd6178401b806f01ba19ac009894f06c61a4401880370cd6004c04680490872016c4a588eb032a399c33b80710a3e3092046c0370cd6004c4a140498062023425a801102de128425884990afa00dc301867f0d2219ac00989411092016c475842d032a2e1c038894b07ea0d5c2988b770fe2205426e84ed19c6149c0248c3880e3016c475836306ea02f45aa80a901c639c43b2805500e201d404e408d86c600dc018866b0026016c046894b16de2e1a046c66b0026016c4758849128215f4301865f0cfe03141fa835716ee13b407589090a621e6440a807f0d2e093c32a808d015a05ec41d40eb87ea197c33f82431c6a0c8a06ec16b00dd024e618801080df01bc33580370026016c475808983c619da018c0370cd6004c0628189030e00c4037c0370cd620f2018c1ad0a7e069c1b38099033600dc0018a0914c61b6c2d380dd006209cc00880990cd6004c4848775129606c44928f6d0d1610fc272866b00260ddc1f08849128216440cc81070b761724044849f00de3b6428a8105029e0914658818480df022424f868b01321eec3e387c1047229243aa874119923624037824481131a2c27280990e361eec3e387bd0f8208e452487550e8233241228d8900de03ac387406f8126022434583e1076232c4024802902b601bc37881cd01fe05f408a4107887e1394335801306ee0f842c88199013204fc0df871b020e1ef20dfc66b00260ddc102884912821264256849f0aaa1d6c492814f1c02332209fc7f3020f2b1c63640dd8cd6004c1bb83e10b22066406e83ad027e172c139848b002224243fe87fb0eea1d2c3e1894b03e6139421f871b020e14520d6c19b08ee061c0d641a7833611dc0c381a7035b00dc335801312ae083c2b441a7833600dc3358013034e06b2018c4d305ce00c20d8c555035f14dc3d041ad8626250a0d3c19b030e00dc33580130656180c01b866b0026061c0cd82730a7e000c1df8199013211dc4ab89431212085c504894b0db607b40d389250aaa0acc26987a106da198a0d3c68b1b1220bc4138755158e1c942a48011067609140428dba833700dc335801312910646062818989460b820c3c0370cd6000c0c3847f08ee11ac23e897513663f6c7718822830f00dc335801302d6061c4a4876d006e19ac009805b11d61a442da8189129e171c71d881b0f9a0daa0c4c0370cd6004c4fe41878cd6004c00189b31e2628220b5c6770d22000c28241418afe180c32f8815103a1d443c2837d0c6104fe16282d101ba004209bc4c7002104be2b985c7126504ae0cc830c824708ac2e78cc082071d9413540e985ee20b201bcee9006e256206ccac71416129c0f2840303360c9201bc28f13de0364450805b04ea00da06cc28d12b103062c7855681671b442fc40a189be341a008c8ab00220a3c460406180b21e3c1d18b54802319ac09580111186370c030847d0205018600888c31b860184457847f0205018600888c31b8619ac0308fdd020501864558003117e0d9c00888c31b8610d4050857f00c208c425f828d0f4a1d4443e8b5f116e1e2c7e584848143028406082e08143004446180d9116a028446280610cea166c457869d1176000c45f8005032e040c4c685a30166341206cc0611412040a050c66b0245018600888c30cd61b34095401181b222ec6ad8003117e15fc06c88bb01820b8400285cf045619ac03080110cea19dc2d08435115e2fa41f087f3142203a443e8fdd094e395c0a080a1010a1832008c06101b222ec06082e1000a000c45f812f0fda19d433b89470b4210d423188b5115e069c45b878b07ea0d5c09f8321002202b4196839a825f018414a88aa80c319ac03086d50257) (ReplayFast.packedGroup 6 0x173c121827b12120e146e681a5055e032c01941019e66043412e40e98192025c1b184a3010a023c080809501d2090a04acd050d4e17447778095193d03a600f894307c215f400280e912ad040604b801f128615f40028c651e66255c1f080e9894e2c742d540c9812e128c4a18451000a007c4a785cb06822e8406487d30fa2252c3aa8a21020203a4779840b16ce0344329849912ae3b3c78341018946023c042801f01d203444ab8d0504b503a679985828193172c5d087d10f0e0d042be845106ae2ae40bf80c906f5025e00180970cf203a42d340979286025c2318101129504362a9867482030d5c251802b000a000c095801f0c0615f40a2853106821fc44a7862d0b72173c4ab86db07b5025e00280030256007c30189430afa128c4248f2b0092323c4a7809712ad03a60ea8005000604ac00f8603128615f4251867701d21b6c6478097842e025a074c9430afa255c2e7850b0dc20abc07480fc8197001400f80cb133a3cca065c6690946001440d879d102a1d443d2801f128611442be899d0cee118c4a5879507ea0d5c1e384231a4e04cc065819e80670ffc001823d018a007c3358941167e3ccc3348943020200ac14381411ab635d433b825904ba118c4a58795070a32dc1fa81b3006634540c18119023a047c3428699096204343bf80f307b201ec29581f900c504361ab87a50ea2349c08641c189ba01ac0e0894a8487118c035842a82ff172c0bf424183c2018a11fc2db0b3903ee07d82e2840f03ec26b417581f605d207bc0fb01ed0046103801084770b9c0084231899a0042117c4cb002108ae25d8010823b047400841198232004208fc11f002105b60b6801084430b94008421785d6004204fc09f0021044e089801084271ab428242118d5a140a01bc6cb006d082e361803684031b1c01b41ff8d8a00da0fec6c9006d07e627d803683e31b5401b41e58c3a00da0f0c31d006d074e18f8036839313f401b41c78c4200da0e1c6bf006d06fe30d8036837b185401b41b18c3200da0d6c6c1006d069e18b803683471b3c01b41a18d9a00da025ca11009502fe22780be821b1994086419f99e2123a0cec65707cd066e2b9865081e3000c078408d8cb602320b0c43902c100061468000825b1a3409640a1886e02820cac58906b506462c5848a8313162c280418788f60c1a0c2c3f7051505fe21c886a82fb11ec3b541798006179a018c7ed006105ce0e3803082df07e4018416b80062d220b4c005005d030e2ca80c281b7034c4a4409d8cd615ac7aa80db108d00664a5884906ee253c4a18019087602720aac4710831053600d81b8828f21c4001886c826b13d401b4111913a000c44d410f92d6000c4b440eb8da200da01cc10f022200e42ad40dd85ba0042069c63b01a60a3c4da843101d6051c6ce82cd006e1b5436688f501ba26bc00189b30b96123413c82750f9a1a14489881b12761adc3d740eb935e0a3c4da8003136603742b980d30b96165c4af82c7033a3b943e987cd0e96206c3fa81f3026a39ac40581a30c6625d42ff80eb025e38541b8800b0f1104d61478431136a00dc3f68e6a81bb0a3c4da8431006e04d436681471cd60a3c4da813501ba0a3c4da8431006e04d436681470d22000c4d980d3135e39ac075897504c6162433d87f2826b26dc2df8134827f172c09f8262826b0a3c4da8431006e051c36a80d3000626cc4d785970b16391414687f311220d6c406897481a70a3c06940eb88fe10c46ce867681bb11f42188dc3006d034e4da80050b7e0b8203fc6d7006d01ae27b803680cb253c0ae81cb135e12bc4eb886512ca007417f87690f7a1fcc528828111f608c4147833313b204d40028abd101a2fac2b88a7a80ab065c0e982491a1205fc0e181ee805f25542918aaf02aa019412686f313da090449d814d013e2abc00880a3136a12d40828955006e016429c8d550af22abc06e817300aa05ec05189b5010a21c440a881b0ea21e743e68d4700d606ac03f836708f600bc230833906ca1a0c204407f93020d8c03f87eb138501ae05189b5010a2d5413789c306ca034c06a83f50d0e1024341898080cb093437989ed048224ec342814d155e068452980a3136a02140328811017a2ed44e140658af2093437989ed029a027c55781a114a601ac1b3824112761a1400880a3136a12d40bd808510e225ac0828955006e01640ae85f301ba2ed440a8821103601944e187510e6e1e743e68b551a8e06ac3758339068a1022035c14d014626d44c080eb0f3a206c3cf8a15049a1bcc4f680d113ce027c0088aaf178e00dc5fa82370a722e842dc806b179224ea0b3c47b02cd0486090801082cf00bc0b980e4829b0e6412e413b98de2762096c5c30b5d042e44b858b113504064a985931285030e79d8003130216444ec409589820042041c4b70825014e0018627020a3cba028c0031de9006e00d812c807b0314423401b80360314029803700060414147805080371b7404184b915c6014c016803d08e2059c0a6801a807b00b404186dd0972014c01b8ae3018610c40808053006e000c08286dd010612e4353858f08362b8c65285f71092250415786a30b720d740088657090615ac01e813b106e067c4a5808b0876250c23d852509ba15143e487a50a121af2045c3f50682113c2a387d30fa21d2c5108abb045e)) (q (ReplayFast.packedGroup 6 0x2f7c69385fd092a194c32783fd09ba0f2c043872d0ec224946d980ef061e0a7a004c05b003e10d400e80db08de11cc4a1845f129611dc443800712ae1e541ab80210afa0f844a0884906de0e5c00787770f5a002421285c7064d0086058802080b7007406d845f129611cc4a183570f2a007c23783e108ee221c21a808901e6016c06680208113009400e80db08de117c4a5801f08e6250c77183e1086a001c4ab877f011217f439d405b803a036c22f894b08e6250c1ab801f0afa11bc1f0800712ae11dc443843506de03cc06680cf001e1f0c4014027803a036c22f894b08e6250c1ab801f0afa1e543bf87511b26007c00e80db08de11cc4a183e108ee221c0038957086a1e0c3df84950afa117c3ca894b06ae1dfc3a88d270f4a2f7c3c08a110472016c05780b1004a09847718941109202242db83b1004e057c39787450ec60714077830f09ba021c4928db30d0a0a6c14f82490736076a044c7830f7e1e0450884ab1bfe143c6d984dd010f069c01b405b803a036c22f894b08e6250c1ab801f0afa1e5423783e100b6017e302877f0f061d443fa8565040618c202dc01d01b6117c4a5847312860d5c00f846f08ee3104443402182a2139c1c8400f90920e5c3bb8025003a036c237845f1296007c23989431dc60d5c2be879507c2001c4ab8477110e10d44a087dd103e1fec3e88d270042003c49281a700b617346ff862b055e17f41538143006d016e00489291755003e342800f1bfe24a42db849d0551009600e80db08ee2c92010c57d0b8e065411184f1067e0d3449485b70f4a05443dd8bae800f001c01088ea800f001c00e80db003e0094107847308be11bc4a184b312950096003801d01b6007c001805b0db6017c1b380251dc6252c22f802b8b4e19e2012c02b1296017c012894e8057128c02d86db00be115c00f83e1129e0ebc00285cb003a036c001812b005638ac19d81af1235017e00e80db12860c4c4a78007003e07b4002405b803a036c02d83c11285016e4a7801d01b60094542894a804b128c2238005000e007406d801f004a0f8427281910ff61f0c0dd8baf02ae085a003c01d01b6000c632805b121205cc02f89430cea009454280870b4e1edc0034087803a036c542894b003e0f84443802b0d3a03cc3bf875105ea32da02fcc65003a0f0406d405b8cd6098402d81d50281016e1308e66806707743a18d24804b1b6c4a34021803a036c0b98e6a803b350400088eb003e000c4a0858b033200844438033003a016c02f895703c60aec4a183410eae11241f0878106fe009401480870fa61f443a58a2116d2061433b846b12960fd426784030476088425285cb02560f3c4924087868206642c5854880bf016c0198021110e007c068880d1285016e00e8033000223ac00f805b12ae171c06b405b8042221c29f800111d6000c0f18677126e11fc2d3401d800223ac00f82af003a016c5b88f150b72255c0f186a480b700740108887011e11fc019801f000223ac3e6881b170e016c044895680b70abc2e382ab010e36ca00ec08f0042221c23f82af006600044758199003e02444ab840d1a8a129c3208a2100b609943278403086e252c1af83750039016e00088eb011e0084443847f012235144ab805b081a0abc19d805f04e624240ef81a717ce3e12048c1e31085023e1578033000223ac0cc866b1286041c4ab81e30d4a1a9c2dc849904a236aa043c67f034e20b202fc01f000223ac0cc85c700be31b43e687f50d02193c02d859b006619043d68021110e11fc2c58099109217d41c783d906aa0d7c3158633040a252c3098233086e107c3f784e7072d017e00f800111d6066401985c705de0aaa02dc0330d220084443800304260aea019c00111d600cc0f18a37003e0004475803303c6255c0cc805f1e6501261c180e501be0d941c4838701720ca454c81e10be100ce010898d110d0086000828711d5007607a8a9880033df400084a300b600740108032803b0004251805b003a00ce15c8d74803b012463289570002128c019844d003a007c12d8259191a02140c68253129d00060248033003a001400f82af0002008463289570b9e03e440d87cd091a32344a7402187720072000c94b07ea1e5415784a300661134002801f109200844ab85cf094e03e400088151036207440f81830f4a1e743e186851aca021c2018091012a023c05084df018e1af204ac94b07ea173c07c881b0f3a129c22684030d0a0ea42bf8d7a811f15bc0eb85ff0e2d0086024803307fe000c6328217011e13741058021073e0e942d882070d45023e251808f0066055c25483f5089a2112024c4a30066113400f8603012a0abc024894b09ca04c44ab82170bee12a40ab868b0a222a2c6c44049812a00cc00f801d000a016c1ff884908ce01244ab821705be05d46e280b6812b007c0028259195207b44a740338066007423c8005003e07b4554894e8067007423c86f8803b00cc06480971286128c228800507fe000c06580e9020232a412c82af012a255c09184a7003a1fca04acca904ba016c68a80948043082c01082008203007c0018c6512ae048c2e784a71cae1fca065c05b129612044a183570946001400f800318821e0c33b87f518ca048a019c0c9012e016c1ff8f330066025468a81008067025c06483630946001402d801f12ae) (ReplayFast.packedGroup 6 0x12c21d83f50cb6211c003856b007e006423d89430682100c50588090cde035a00cc95301ae252c32d806500521494294807907de0c6400c80c6805307e409a804912860fbc01480f50631012606b894b08760fd41a084030f321e940e08f7c807f035c2c7800f01b612d44a5804b12a610ec1fa80070ad6211c024803f08f614644a180af0152328c3d4403f81ae163c00780db096a252c02589530d22014c057803f00ba250a01fc3ef007e061c0df859c80bb02a46518f0a80a707e409a851b0a3a08dc26d859d012e0f140df81b1014e09aa025c43b0cb6171c02540438586249201fc05d01a9008e5aa878f184a2a640e981b5008e0d8a007cf5501ad002e0058f55051e003c0748956801f002c7aa884700e20a3c01f895300fe008c06d813708e2003c0aa403f80160a3c7aa8847013e19ac2b580bb129601c4032858f0226008c06d84710042037c12e8445017202fc4a1402380160a3c7aa8847013e19ac2b580bb1296196c089809100c9002e06b8281051a002c077802c8017035c0898227051a01940cb82cd00160da4088888903e2251c33b858b112210d423c84631c8a222c27787f306820eec0c88d61096200fa005c11301ae0b3414084e9044e0194038809f006215ac02c80bb1386008c02980430052002c06d8471016e0552014c47b0db1002e1fa896b00ca17540cb80c313020d0421c85470e8e1f4c3e880350e961e1c51081211de6100c21380dd001612c449d83cf005201a41bf404380a601c4115822f1c2e06f40ff820b012a146428d806301ca01d404b40238062027c05d89c300e2035c4f3858b1c8a1fcc0c883d90046036c09b84710a5e149c0e180d08047279c2c58e450fe606441ec873f12d601c41668227032e010c24c84a1096200fc4c0847b01ca14bc29380230386334c0e6403f868213441f281090e8e002c34083fb007d010e4f383bb162a260440d81670f9a018c50981e10085044e08680119eaa211c00880b0821b035c14084e902d2041e00283688203196c4a5402d805a227a07cc1e103f903d60df823f0b3a0ad464f40f381ae0a3444e800505020502077c141006227b4074c0eb0462085c35340d7800e255206ac1f9030d019603288fb0502253a069c1f1141102de00a835080cb01944a74097812e14ba058c09f04b50196275828f13b2004c05880b700ca26f428b8b5f02de2d540d080fb0c2e0962032c28f13b2000c4eb8013016202dc03287690ede28443e18517006205741b889db02e6068406986770952303423f897a80cb145c14789d9016e000c4eb822d01620b2c018815d06660bdc3f0828f00262764135826d0062000c05b80b1059634440da8b8504ba03c4069808501aa068421b867913b601942d340d1814629fc12e40cf82ce018a066c46f03e219da058c0b7016207ec12e40cb885209aa064c16d00c6031e0f08138817f03940d48f8503c2344205bc0050b8902c604f81ca80db201c524880f0f86049c03640af8362082a052c1b103fd022e2e58197068205c404540998f1e271204bc049016a190c2488211035902560f081fe811f0d046f0408980d6082a02dc0030c4e016c088406f8cfe27fa02fc957129e0b5c12a4049811e0a3c02483c30b72126400d800312ae3d542b5805f04960b6c4a78c9f0b1e124425b80db012e012c32b865900fe01ba025c04b15bd017e024808f051e3d54001856b012a006c4ab83c309320b5c02f86571826206c5218089193e0ba424884b701b6025c6af866e812f10d421d83aa8113006c047828f12ae12640248f55000615ac04a82d700be304c40d87cd0b7217644a78ca50b1e151202fc3c3003601fc0448c9f0b62017c0dd40958036255c1e1822b026e027c64f80db0176176416d894b129e196c048c43b0181023e02483c30932006c00189ed00a62554082856b0a2605a416680891c2e05e42d889d903fe069c49d868506b214da044c01b0c76150202fc1ff034e03ea024c0030092211c02dc28d12a9012600184888057195c270880f0f86201c5248455033a083476c82d4804f12a405f402592a6006c4ab4021929e007c4048ac70b8e00844a785c7000e25540dd82af169a15143428ca5002d00865088ac7000e25543368e371e69007e00389550af63df200ec007007a2552007c01508da0d42003c0071ef900260d381fe800f350400f800712ae171c2b9800f11d602644248b710f921f34524881b0fea002433f82d90c060f32004c01f000e255c2e3800f11d62dc43e6881b03320074004818b124a00840d386790cee20b41358f33055e1d9434d812f055a12bc735808502260122010c00f170d007629f8009000600aa007c0050012001c4ab801d01b6007c411863b129e284c0f687cd103619dc799839b06e20092004c00712ae00244a7800f003a036c2378473000619ac0108141000a10440914025814a1832004c0091ab5003e004801d01b611cc00789428043007406d84771cd1003e1d78be48013007c00e80db08de11cc4a183e108ee221c22f894b0f2a15f41ab800f0012017c620400f803e007406d846f08e6250c1f08477110e117c4a58435019a009c603400980b6007c21a801d01b611bc239894308be252c23b8887000e255c3ca8357004200941308ee30afa0f844a080090efe1e0c11c87a50ea21cec3df8423084a))) (q (q (ReplayFast.packedGroup 6 0xc416f89530bb61a8468f80330032072401140338012035c4a58081029100c609e8952805f12a406b88870b963cac4a18bf101ae112c1ff87d1158e288440481171f92252c325846916f20e0a016c6a30f4206f40ff820b03a61e42014c1b103fe082c0e98791003b02f44088a98802f000402b800e800b221c000800f1a0a02c2000c001051a0074000c005051e005c44f8001000a0084051801b171a107412e802901f620fc03e402980ca002420e805913da000c4f480291306098c1eb87f28053028c12e8031035205b41208d10802f0014000800900ca005c016828f049a0ffc00d889d0222065c2ea813f11160c4c13c848d0d0a1f34014804e805b0014147802c802b028c00a402d802e00b400080a304ba06340028b1d04b601640048065003600bc49d80fb0d0a09e4064803101863962018c475017d00be2ea8227034e037413584af162a208440d874b0f9a07bc24681cf0ada011a016c00510ae005c002800900ca00042b5828f04ea04340018b8d032e175448e813f121a0c4c13c848d1b721f3406e802990360dc200bc021000b00040048065000e045406b8957110e12bc2c78029001e028c0dd8899055e252c220865b0182205c3428016800300bc0a5806501b60024000803100420a3c00d8227032e00cc66f887512da27b400180410b16172c7958983101a1b9c0cd87d30fa21f342fe85ff0c0a1dc43e187f5007e064411a855912760f7c19982fd0b6e0bdc05080988003036c0048065170e15ac0018001000a010442b8275032e00b2017c02f00620a3c03280db001200840868227032e00cc66f89ed00b2000c020823d0b963cac4c1880d03361b9c2fe87d30f9a1d2c3fa819107b200fc2ac81f303de00d40e7804903c208740d988008093018c7c2807a807f20fc0818046806701940178031051e04340cb82270042036c00484a70baa0b3458a8821103620743a587cd0f0a07bc246854b007e0444418805b021606240248d0901660824019403f80ca00242538b15103a1e142ea881b0f9a123401f8197059a089c410874b03de073c023893b00963bd2024c197059a175411384a7162a20843a581ef03a2075c40d87cd102a0154246881d0f0a207c2c58048809701940cb80090d0a0d3c16685d5044e129c58a88210e9607bc0e881d710361f3440a80550a96123440e8785103e000c40680410186213c024cf61046a062430987e90fce1fbc374845d072e03b42718580808f069c04382ad0f1e050a01fc5fd03620624020403181b600240328007022a035c4ab888708963d5401f8925034e00c43c78101018100fe06b858f089612d44a088490d0a3554161881b102e183c3ce864b0cb6250c5d4894b010a02f423480728063069c134809a805f036c0048065170e00a4147856b10ae006c0018197008209d4016cf2b124224342538b151d1e2032014c86301ad008e07b8496803700140b4889c8033074c615400b889e0d042c6866f032607d440440098032002400580cd06d1002e00c828f001600242388019050209d427480310036247c05180eb098a016406881e1063201dc031401b81a627b2005c019051e002a00ac21904b9002e34880090032002c14084e9021a00c4051856b04b603ec0d380d080130064005806501b60a340048015051e044200ac28d005a0a0402581071101002606d80190016019401180310ad60a3c0178059059600fc4f38f2f02760024035846500c230941b1821e801300c400d89ed096a00bc2b589c30052260423d83ef008e04d400481bd037e06c470b83191f0a0d9400a83bd07190026018801b13da15ac017800912761a141ac8ef4807f0064005802300620a3c01782cb044e15ac06d80650c4e162c11e804b13da03ac01f898100c20122025c5cb0b160b2c1138197096a39142d587f302b22c54410881b0e961f3411481ef0562367c45e86e704120fa43b98612809311ec0b480650062006c4f385cb044e016402485fd00961b9c2d283650f9a05dc07f404b88f6071c0f2831900c615343ac404988f600c404a83191f0a018c1f880e10c722aba01fc5cb032e22f43e987d10f9a1d2c51087f503e600fc4e1806b08ca022410085fd043618bc18c83d9016900fe1a083f509a210e4055402987ea10e401f40238032008614084e88033002c032800701ae163c007856b108e008c4a5801901d601fc4ab89530052036c23880a3171a0084041825d00e6111405c894303ee08640b380fb00c6069c156821504d500a625a804a8033001c2b5800b001e035c423801908e2028c5c6808304ba01cc05c81f7043200a407d84c502aa034457281e1019e0d42014c009034e032c156401980ca002c00780070ad6035c42380231296163c4a0884901b6006421d895700ae05340cb80291fc611ec4928943057e22f4566808a8053035c0a680570b96036c011894b0052082c100821b03a60c640318529016a05f424c814f07b2250c0b081e48053035c06d8023129610ec32d84dd0a8a1f243d286bd015a0764137402380d6119401140198016036c25a80d7108e001c2b58065001e163c4a583f50876012c4a980191c8a1e9c01f8943008e11ec0144047830e06fc07c403f8baa023a014c0d7129610ec32d84dd03f2012435e8943015a09b4023826e8033019406b858f0016003c06d84b51296) (ReplayFast.packedGroup 5 0x10c403280170cae008c4a08849004e250c254844b00320abc2fb868b0b1e3f24403880904721a3c5058ac7003601346a38d9f02ca01b400f824709ca063c25e89088047008c00b86910cd60a3c08a4023800210c400c8957042e06ea010c0010862009200fc00100ca12a43478d47009a199a00cc019000210c4475401b8bae0e8200cc289002f00040098376801f0d0406c40058aea19645bd40018002031442380048013015c475400580020a3406b4001800a0a3c0008017000a002400d8111001e00640518a090ad6279c02c80288033006c0888017003200040078147021e001400f82cb00120574113869101b6046c001856b00b200843c78b5503c207ac001821e8043000c00484a900ca065c4e1843707ea00841a186a3127616e40b5848300a215e42468de10f921f4c3e88345068e063c3a58a2103de01340ad40218006270c1fa8009086e12a4032819700421e442bc8023041609745b585fd010a2abc49d840502f61e643d1879f025a1cdc3a58a15056200e2014c89904ba208c01481250d4500a64c48791037a082a010c1b1014a054c105401b800a006400f82cb00120574000801700ca058c00d8173014615ac589825b00b2226449d80210d3e234c438896b0b9605740cb898106c2098c1f087190ffa1fec01687c306350086004862700ca00843c884ff03ce1a8a00dc001000a01940048019003e058c165815d032e089c06d801b034215ac01486e703361f4c3e885fd0ee21f0c19982f7006e1e3c26e8285138500b616582270ee21d2c02283328053068477a401b80120064032800501b63cac000801f02c609d431382cb02ba005c113801b0d46079c014856b00b2008427f878f043e0bdc51986e6805319dc5af802108fe13fc02c890c8037002400c8065000a036c7958001003e058c00b86270596057400d856b13020164010879109221e3c234821f040e07842d28f8506e50086113820b040217f417b86950311006e00480f10cea159c00d401f8002005c10b80050162058a00dc1ff04162d7c0a94019800a005c147801a802f0084002400f8342068c4f3400580020024032800701ae221c00b800f0ad6001406d80a3171a027412e8225129600644a98823005a04944a9401981ae11042c785cb0c8a007a002c065001200044438005002e329400780070ad6035c2c7802f19de00640148c3f0b721a8c01980d70cb2112c1ff894b0046097437d80808047008c1d281e8805333bc4a98029164100660008cef001e1f44510882300321a8c01880338f1e2d540f081ea80630ffc06b80091296020412e8023074a00ca011c207073e07a200cc00119de)) (q (ReplayFast.packedGroup 4 0x13e40098c2518260d545e5401b802a036c0008431002e3d54001866b0ad6015c4ab84b50cfe01942c78657003a252c21d8fc9102e20241578a0b04e2021412f40198f1e2d5418a83a2802f000414980e6802b00040028003108e00547aa4013859e010a006c9090706252a001c06500061004000400380060032002c01301ad000e0008003020a00f400080e7104600140008003020a019434880190aea0a3c652806700be024c07e4005800a0082006c1b9002d001600b80190046006c002806505ae00045e3881b0f9a175432b80db001a039c05181970b1e151c19d84150181003603282d700022f1c40f87c3095e195c33f870305221164006894307c62a5c1a5894a800b001401e8016800b006400d80010862008c00b865700ca036c424895701ce3294051858f000a09f4484825b113217dc4a5868b09ca1104046866f05ee0c2c1848807101209b413587a5158e02b405c81b71b3e14b4031802b0c8d001600b80650b1e006405188491282000432b827d1212096c44c85f7044a252c34584e5088200ec0ce866f000a18242dc85d715ce01b200dc0010862008c00b844b00ca006c4ab82d707c6208a00dc017007a0064000843100ca005c32b80230952112c073801f0b1e3f244048a0b158e006c0268d471b3e10cc12d401f8002) (q (ReplayFast.packedGroup 3 0x163c094894a801b00040088004801300042188956800f003400380010862000c0048956801b0a240028000800f00340008431000d0036001800d108e03ca006c00b094e000433f86910862019408a89411092035c32b844b0e0a163c7e4806f101217042e98a0b1a92003c036804d12861394219894b08d209f4006400b800210c406b800b0023000c008400b8002195c00a84310006019406d858f1eaa015c4ab867f096a002c4a5843b1f92205c40482af14160fcc138400b80ca006c00a80db000210c400b8f55000619ac2b5805712ae12d42c7865708ca02f45aa8a99035606cc0c083190016038c4a18f850032) (ReplayFast.packedGroup 1 0x18ec0008005000610c40004003800e036c42388631ea60034005800300020194051805704b6002444c82af095e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h20 h28 h58 h64 h66 h73 h84 h96 h113
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1127,Z2126,Z2808⟩,⟨⟨(R u1 Z404 1),Z3942,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u28 (R u20 Z1405 20) 28),Z2271,(R u57 Z3110 57)⟩,⟨⟨Z663,Z4031,Z663,Z663⟩,Z1560,Z2432,Z3353⟩,⟨⟨(R u65 Z840 65),Z4111,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1847,Z2655,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u20 Z1187 20),Z2193,Z2850⟩,⟨⟨Z479,Z3959,Z479,Z479⟩,Z1471,Z2335,Z3204⟩,⟨⟨Z704,Z4048,Z704,Z704⟩,(R Z1600 u96 96),Z2472,Z3425⟩,⟨⟨Z895,Z4127,Z895,Z895⟩,(R u101 Z1895 101),Z2687,Z3713⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3905,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1234 u84 84) u96 96),Z2229,Z2908⟩,⟨⟨(R Z540 u73 73),Z3977,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1509,Z2365,Z3257⟩,⟨⟨(R u71 Z745 71),(R Z4065 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1726,Z2557,Z3515⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z4143,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,(R u101 Z1938 101),Z2758,Z3761⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3925,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1341,Z2253,(R u57 Z3011 57)⟩,⟨⟨(R Z596 u92 92),Z4014,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1534,Z2385,(R Z3314 u96 96)⟩,⟨⟨Z777,Z4087,Z777,Z777⟩,(R Z1813 u97 97),(R Z2617 u49 49),Z3610⟩,⟨⟨Z1054,Z4159,Z1054,Z1054⟩,Z2028,Z2786,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1145 7),(R Z2142 u58 58),Z2817⟩,⟨⟨Z446,Z3946,Z446,Z446⟩,(R u28 (R u20 Z1409 20) 28),(R u37 Z2287 37),(R u57 Z3117 57)⟩,⟨⟨Z668,(R Z4035 u96 96),Z668,Z668⟩,Z1568,Z2446,Z3380⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4115,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1863,Z2659,Z3661⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3883,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u20 Z1194 20),Z2203,Z2862⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3964,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R Z1497 u125 125),Z2342,(R Z3208 u125 125)⟩,⟨⟨(R u7 Z714 7),Z4053,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u28 Z1611 28),Z2484,Z3439⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z4131,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,(R u37 Z1906 37),(R Z2697 u84 84),Z3719⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3909 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1253 57),Z2234,(R u57 Z2919 57)⟩,⟨⟨Z548,Z4000,Z548,Z548⟩,Z1513,Z2369,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z751 71),(R Z4070 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1734,(R (R Z2565 u49 49) u58 58),Z3531⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z4147,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R u37 (R u7 Z1962 7) 37),Z2765,Z3775⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3929,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1388 u89 89) u92 92),Z2258,(R u57 Z3015 57)⟩,⟨⟨Z605,Z4018,Z605,Z605⟩,Z1544,Z2392,Z3321⟩,⟨⟨Z788,Z4095,Z788,Z788⟩,Z1819,(R u113 Z2624 113),Z3615⟩,⟨⟨Z1086,Z4163,Z1086,Z1086⟩,Z2033,Z2792,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1163 71),(R Z2165 u105 105),Z2830⟩,⟨⟨Z455,Z3951,Z455,Z455⟩,(R u28 Z1413 28),(R u101 Z2304 101),Z3158⟩,⟨⟨Z678,Z4040,Z678,Z678⟩,Z1579,(R Z2458 u64 64),Z3386⟩,⟨⟨(R u20 Z868 20),Z4119,(R u20 Z868 20),(R u20 Z868 20)⟩,Z1870,(R u20 Z2663 20),Z3670⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3895,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u20 Z1200 20),(R (R Z2220 u105 105) u123 123),(R Z2884 u64 64)⟩,⟨⟨Z500,Z3969,Z500,Z500⟩,Z1501,Z2346,Z3229⟩,⟨⟨(R u7 Z722 7),Z4057,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u28 Z1623 28),(R u121 (R u113 Z2516 113) 121),Z3451⟩,⟨⟨(R u20 Z926 20),Z4135,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u37 Z1910 37),(R u101 Z2729 101),Z3733⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3916,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u28 Z1300 28),Z2238,(R u57 Z2925 57)⟩,⟨⟨Z568,Z4005,Z568,Z568⟩,Z1517,Z2373,Z3293⟩,⟨⟨Z765,(R Z4074 u96 96),Z765,Z765⟩,(R (R Z1761 u66 66) u97 97),(R u113 Z2570 113),Z3568⟩,⟨⟨Z1025,Z4151,Z1025,Z1025⟩,(R u101 (R u71 Z1988 71) 101),Z2769,Z3782⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3933,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1393 u89 89) u123 123),Z2262,Z3095⟩,⟨⟨(R Z625 u5 5),Z4023,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1548 u96 96),Z2408,Z3327⟩,⟨⟨Z799,Z4103,Z799,Z799⟩,Z1825,Z2647,Z3619⟩,⟨⟨Z1101,Z4167,Z1101,Z1101⟩,Z2055,Z2796,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1174 71),(R Z2169 u122 122),Z2837⟩,⟨⟨Z460,Z3955,Z460,Z460⟩,Z1463,Z2329,(R Z3183 u58 58)⟩,⟨⟨Z690,Z4044,Z690,Z690⟩,Z1594,Z2462,Z3408⟩,⟨⟨(R u20 Z879 20),Z4123,(R u20 Z879 20),(R u20 Z879 20)⟩,(R u37 (R Z1888 u5 5) 37),Z2678,Z3707⟩⟩,⟨⟨⟨Z264,Z3901,Z264,Z264⟩,Z1224,Z2225,Z2891⟩,⟨⟨Z525,Z3973,Z525,Z525⟩,Z1505,Z2358,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z736 71),Z4061,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 (R u113 Z2529 113) 121),Z3463⟩,⟨⟨(R Z966 u84 84),Z4139,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u37 Z1915 37),Z2753,Z3756⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3921,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2242,(R u57 Z3001 57)⟩,⟨⟨Z581,Z4010,Z581,Z581⟩,Z1521,Z2379,Z3301⟩,⟨⟨Z772,(R Z4078 u96 96),Z772,Z772⟩,Z1787,(R Z2593 u122 122),Z3577⟩,⟨⟨Z1038,Z4155,Z1038,Z1038⟩,Z2011,Z2780,Z3787⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3937,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1401 28),Z2266,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4027,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1554,Z2415,Z3335⟩,⟨⟨(R Z810 u96 96),Z4107,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1839,(R u20 Z2651 20),Z3644⟩,⟨Z1123,(R u57 Z2074 57),Z2802,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1135 7),(R Z2138 u58 58),Z2811⟩,⟨⟨Z410,Z3943,Z410,Z410⟩,(R u28 Z1406 28),Z2276,(R u57 Z3111 57)⟩,⟨⟨Z664,Z4032,Z664,Z664⟩,Z1562,Z2434,Z3372⟩,⟨⟨(R u65 Z843 65),Z4112,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1848,(R u20 Z2656 20),Z3654⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,(R u20 Z1189 20),Z2194,Z2855⟩,⟨⟨Z482,Z3961,Z482,Z482⟩,Z1472,Z2336,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z707 7),Z4049,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1603 u96 96),Z2481,Z3427⟩,⟨⟨Z897,Z4128,Z897,Z897⟩,(R u101 Z1896 101),Z2690,Z3715⟩⟩,⟨⟨⟨Z287,Z3906,Z287,Z287⟩,(R u57 Z1239 57),Z2230,Z2909⟩,⟨⟨(R Z541 u73 73),Z3978,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1510,Z2366,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z746 71),(R Z4067 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1728,(R (R Z2562 u49 49) u58 58),Z3519⟩,⟨⟨(R u20 Z977 20),Z4144,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u101 Z1939 101),Z2760,Z3762⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3926,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1347 28),Z2255,(R u57 Z3012 57)⟩,⟨⟨(R Z597 u92 92),Z4015,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1535,Z2386,Z3317⟩,⟨⟨Z778,Z4089,Z778,Z778⟩,(R Z1814 u97 97),(R Z2618 u49 49),Z3612⟩,⟨⟨(R Z1072 u69 69),Z4160,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2029,Z2788,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1148 7),(R Z2143 u58 58),Z2819⟩,⟨⟨Z447,Z3948,Z447,Z447⟩,(R u28 Z1410 28),(R u37 Z2291 37),(R u57 Z3118 57)⟩,⟨⟨Z670,Z4036,Z670,Z670⟩,Z1569,Z2450,Z3382⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4116,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z1865,(R u20 Z2660 20),Z3663⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3884,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u20 Z1195 20),(R (R Z2217 u105 105) u123 123),(R Z2880 u64 64)⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z3965 u96 96),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R Z1498 u89 89) u125 125),Z2343,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z716 7),Z4054,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u28 Z1612 28),Z2485,Z3443⟩,⟨⟨Z917,Z4132,Z917,Z917⟩,(R u37 Z1907 37),(R u37 Z2703 37),Z3721⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3910 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1254 57),Z2235,(R u57 Z2921 57)⟩,⟨⟨(R u28 Z549 28),Z4001,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1514,Z2370,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z758,(R Z4071 u96 96),Z758,Z758⟩,Z1737,(R (R Z2566 u49 49) u58 58),Z3534⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z4148,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R u37 (R u7 Z1971 7) 37),Z2766,Z3776⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3930,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2259,Z3052⟩,⟨⟨Z609,(R Z4019 u96 96),Z609,Z609⟩,Z1545,Z2394,Z3322⟩,⟨⟨Z791,Z4097,Z791,Z791⟩,Z1822,Z2630,Z3616⟩,⟨⟨Z1088,Z4164,Z1088,Z1088⟩,Z2034,Z2793,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1165 71),(R (R Z2166 u105 105) u122 122),Z2832⟩,⟨⟨Z457,Z3952,Z457,Z457⟩,(R u28 (R u20 Z1414 20) 28),(R u101 Z2311 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z681,Z4041,Z681,Z681⟩,Z1590,(R Z2459 u64 64),Z3388⟩,⟨⟨Z871,Z4120,Z871,Z871⟩,(R u37 Z1873 37),(R u20 Z2666 20),Z3689⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3896,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u20 Z1201 20),(R (R Z2222 u105 105) u123 123),(R Z2885 u64 64)⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,Z1502,Z2347,Z3231⟩,⟨⟨(R u7 Z723 7),Z4058,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1630 u64 64),(R u121 (R u113 Z2519 113) 121),Z3452⟩,⟨⟨Z954,Z4136,Z954,Z954⟩,(R u37 Z1911 37),(R u113 (R u101 Z2732 101) 113),Z3735⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3918,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1313 u58 58),Z2239,(R u57 Z2928 57)⟩,⟨⟨Z574,Z4007,Z574,Z574⟩,Z1518,Z2374,Z3295⟩,⟨⟨Z768,(R Z4075 u96 96),Z768,Z768⟩,(R (R Z1763 u66 66) u97 97),(R u113 Z2571 113),Z3569⟩,⟨⟨Z1028,Z4152,Z1028,Z1028⟩,(R u101 (R u71 Z1997 71) 101),Z2770,Z3783⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3934,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 (R u20 Z1396 20) 28),Z2263,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z628,Z4024,Z628,Z628⟩,(R Z1550 u96 96),Z2409,Z3328⟩,⟨⟨Z802,Z4104,Z802,Z802⟩,Z1829,Z2648,Z3620⟩,⟨Z1102,Z2057,Z2798,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),Z2170,Z2841⟩,⟨⟨Z461,Z3956,Z461,Z461⟩,Z1468,Z2330,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z694,Z4045,Z694,Z694⟩,Z1595,Z2463,Z3415⟩,⟨⟨(R u20 Z880 20),Z4124,(R u20 Z880 20),(R u20 Z880 20)⟩,(R u101 Z1889 101),Z2681,Z3708⟩⟩,⟨⟨⟨Z265,Z3902,Z265,Z265⟩,(R (R Z1229 u84 84) u96 96),Z2226,Z2892⟩,⟨⟨Z526,Z3974,Z526,Z526⟩,Z1506,Z2359,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z739 71),Z4062,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1712,(R u121 (R u113 Z2532 113) 121),Z3469⟩,⟨⟨(R u20 Z971 20),Z4140,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u101 Z1933 101),Z2754,Z3758⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3922,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2250,(R u57 Z3002 57)⟩,⟨⟨(R Z593 u92 92),Z4011,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1531,Z2380,Z3302⟩,⟨⟨Z773,Z4079,Z773,Z773⟩,Z1788,Z2594,Z3589⟩,⟨⟨(R Z1046 u5 5),Z4156,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2022,Z2781,Z3789⟩⟩,⟨⟨⟨Z386,Z3938,Z386,Z386⟩,(R u28 (R u20 Z1402 20) 28),Z2267,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z652,Z4028,Z652,Z652⟩,Z1555,Z2418,Z3337⟩,⟨⟨Z811,Z4108,Z811,Z811⟩,Z1842,Z2652,Z3645⟩,⟨Z1124,(R u57 Z2076 57),Z2804,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1139 7),(R Z2140 u58 58),Z2813⟩,⟨⟨Z440,Z3944,Z440,Z440⟩,(R u28 Z1407 28),(R u37 Z2278 37),(R u57 Z3112 57)⟩,⟨⟨Z665,Z4033,Z665,Z665⟩,Z1563,Z2435,Z3373⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4113,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1854,(R u20 Z2657 20),Z3656⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3881,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1191,Z2195,Z2858⟩,⟨⟨Z485,Z3962,Z485,Z485⟩,(R (R Z1495 u89 89) u125 125),Z2340,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z710 7),(R Z4050 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u28 Z1607 28),Z2482,Z3430⟩,⟨⟨Z899,Z4129,Z899,Z899⟩,(R u101 Z1901 101),(R Z2695 u84 84),Z3716⟩⟩,⟨⟨⟨Z293,Z3907,Z293,Z293⟩,(R u57 Z1242 57),Z2231,Z2910⟩,⟨⟨Z546,Z3979,Z546,Z546⟩,Z1511,Z2367,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z748 71),(R Z4068 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1729,(R (R Z2563 u49 49) u58 58),Z3525⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z4145,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,(R u101 Z1940 101),Z2762,Z3763⟩⟩,⟨⟨⟨Z334,Z3927,Z334,Z334⟩,Z1367,Z2256,(R u57 Z3013 57)⟩,⟨⟨(R Z598 u92 92),Z4016,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1536,Z2388,Z3318⟩,⟨⟨Z779,Z4091,Z779,Z779⟩,(R Z1817 u97 97),Z2619,Z3613⟩,⟨⟨(R Z1075 u69 69),Z4161,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2030,Z2790,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1149 7),Z2156,Z2824⟩,⟨⟨Z450,Z3949,Z450,Z450⟩,(R u28 (R u20 Z1411 20) 28),(R u37 Z2294 37),(R u57 Z3123 57)⟩,⟨⟨Z671,Z4038,Z671,Z671⟩,Z1574,Z2453,Z3384⟩,⟨⟨Z864,Z4117,Z864,Z864⟩,Z1866,Z2661,Z3665⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,Z1197,(R Z2218 u105 105),(R Z2881 u64 64)⟩,⟨⟨Z493,Z3966,Z493,Z493⟩,(R (R Z1499 u89 89) u125 125),Z2344,Z3211⟩,⟨⟨(R u7 Z719 7),Z4055,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u28 Z1617 28),Z2486,Z3446⟩,⟨⟨(R u20 Z921 20),Z4133,(R u20 Z921 20),(R u20 Z921 20)⟩,(R u37 Z1908 37),(R u37 Z2716 37),Z3722⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3913,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1288,Z2236,(R u57 Z2922 57)⟩,⟨⟨(R u28 Z554 28),(R Z4002 u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,Z1515,Z2371,Z3291⟩,⟨⟨Z761,(R Z4072 u96 96),Z761,Z761⟩,Z1749,(R Z2567 u58 58),Z3563⟩,⟨⟨(R u20 Z993 20),Z4149,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u37 (R u7 Z1973 7) 37),Z2767,Z3778⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3931,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2260,(R u28 Z3061 28)⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1546,Z2401,Z3323⟩,⟨⟨Z795,Z4099,Z795,Z795⟩,Z1823,(R u113 Z2633 113),Z3617⟩,⟨⟨Z1095,Z4165,Z1095,Z1095⟩,Z2051,Z2794,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1167 71),(R (R Z2167 u105 105) u122 122),Z2834⟩,⟨⟨Z458,Z3953,Z458,Z458⟩,Z1447,(R u101 Z2317 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z684,Z4042,Z684,Z684⟩,Z1591,(R Z2460 u64 64),Z3390⟩,⟨⟨(R u20 Z875 20),Z4121,(R u20 Z875 20),(R u20 Z875 20)⟩,(R u37 Z1879 37),(R u20 Z2667 20),Z3690⟩⟩,⟨⟨⟨Z247,Z3897,Z247,Z247⟩,Z1202,Z2223,Z2886⟩,⟨⟨Z514,Z3971,Z514,Z514⟩,Z1503,Z2348,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z725 7),Z4059,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 (R u113 Z2523 113) 121),Z3454⟩,⟨⟨Z958,Z4137,Z958,Z958⟩,(R u37 Z1912 37),(R u101 Z2736 101),Z3739⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3919,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1331,Z2240,(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨Z576,Z4008,Z576,Z576⟩,Z1519,Z2375,Z3296⟩,⟨⟨Z770,(R Z4076 u96 96),Z770,Z770⟩,Z1765,Z2579,Z3570⟩,⟨⟨Z1030,Z4153,Z1030,Z1030⟩,(R u101 (R u71 Z1999 71) 101),Z2771,Z3784⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3935,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 (R u20 Z1399 20) 28),Z2264,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z635,Z4025,Z635,Z635⟩,(R Z1552 u96 96),Z2411,Z3331⟩,⟨⟨(R Z807 u96 96),Z4105,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1831,Z2649,Z3632⟩,⟨Z1115,(R u57 Z2067 57),Z2799,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1177,Z2175,Z2843⟩,⟨⟨Z462,Z3957,Z462,Z462⟩,Z1469,Z2332,Z3198⟩,⟨⟨Z695,Z4046,Z695,Z695⟩,Z1597,Z2465,Z3417⟩,⟨⟨Z882,Z4125,Z882,Z882⟩,(R u101 Z1891 101),Z2684,Z3710⟩⟩,⟨⟨⟨Z267,Z3903,Z267,Z267⟩,(R (R Z1230 u84 84) u96 96),Z2227,Z2896⟩,⟨⟨Z529,Z3975,Z529,Z529⟩,Z1507,Z2361,(R Z3236 u64 64)⟩,⟨⟨(R u71 Z740 71),Z4063,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1723,(R u113 (R Z2537 u97 97) 113),Z3477⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z4141,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,(R u101 Z1936 101),Z2755,Z3759⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3923,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2251,(R u57 Z3003 57)⟩,⟨⟨Z594,Z4012,Z594,Z594⟩,Z1532,Z2382,Z3304⟩,⟨⟨Z774,Z4082,Z774,Z774⟩,Z1791,(R Z2615 u49 49),Z3591⟩,⟨⟨(R Z1049 u5 5),Z4157,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2023,Z2783,Z3791⟩⟩,⟨⟨⟨(R u1 Z389 1),Z3939,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 (R u20 Z1403 20) 28),Z2268,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z653,Z4029,Z653,Z653⟩,Z1556,Z2420,Z3339⟩,⟨⟨(R u1 Z823 1),Z4109,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1843,Z2653,Z3651⟩,⟨Z1125,(R u57 Z2080 57),Z2806,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3858,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u7 Z1143 7),(R Z2141 u58 58),Z2815⟩,⟨⟨Z444,(R Z3945 u96 96),Z444,Z444⟩,(R u28 (R u20 Z1408 20) 28),(R u37 Z2284 37),(R u57 Z3116 57)⟩,⟨⟨Z667,Z4034,Z667,Z667⟩,Z1566,Z2437,Z3375⟩,⟨⟨(R u65 Z849 65),Z4114,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1860,Z2658,Z3658⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,(R u20 Z1193 20),Z2196,Z2859⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3963,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R Z1496 u89 89) u125 125),Z2341,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z713 7),Z4051,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1609,Z2483,Z3433⟩,⟨⟨Z908,Z4130,Z908,Z908⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2696 u84 84),Z3718⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3908,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u57 Z1248 57),Z2232,Z2911⟩,⟨⟨Z547,Z3999,Z547,Z547⟩,Z1512,Z2368,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z749 71),(R Z4069 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1732,(R Z2564 u49 49),Z3530⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z4146,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,Z1958,Z2764,Z3764⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3928,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1384,Z2257,(R u57 Z3014 57)⟩,⟨⟨Z602,Z4017,Z602,Z602⟩,Z1543,Z2389,Z3319⟩,⟨⟨Z780,Z4093,Z780,Z780⟩,Z1818,(R u113 Z2621 113),Z3614⟩,⟨⟨Z1076,Z4162,Z1076,Z1076⟩,Z2031,Z2791,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1161 71),(R (R Z2164 u105 105) u122 122),Z2829⟩,⟨⟨Z453,Z3950,Z453,Z453⟩,(R u28 (R u20 Z1412 20) 28),Z2299,(R u57 Z3124 57)⟩,⟨⟨Z675,Z4039,Z675,Z675⟩,Z1578,(R Z2456 u64 64),Z3385⟩,⟨⟨(R u20 Z865 20),Z4118,(R u20 Z865 20),(R u20 Z865 20)⟩,Z1868,(R u20 Z2662 20),Z3666⟩⟩,⟨⟨⟨Z185,Z3886,Z185,Z185⟩,(R u20 Z1199 20),(R (R Z2219 u105 105) u123 123),Z2882⟩,⟨⟨Z497,Z3968,Z497,Z497⟩,Z1500,Z2345,Z3225⟩,⟨⟨(R u7 Z720 7),Z4056,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u28 Z1618 28),Z2487,Z3449⟩,⟨⟨(R u20 Z924 20),Z4134,(R u20 Z924 20),(R u20 Z924 20)⟩,(R u37 Z1909 37),(R Z2722 u49 49),Z3724⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3915,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1294,Z2237,(R u57 Z2924 57)⟩,⟨⟨(R u28 Z563 28),Z4003,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1516,Z2372,Z3292⟩,⟨⟨Z762,(R Z4073 u96 96),Z762,Z762⟩,Z1752,(R u113 Z2568 113),Z3566⟩,⟨⟨Z1023,Z4150,Z1023,Z1023⟩,(R u37 (R u7 Z1974 7) 37),Z2768,Z3780⟩⟩,⟨⟨⟨Z360,Z3932,Z360,Z360⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2261,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4022,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1547 u96 96),Z2406,Z3324⟩,⟨⟨Z797,Z4101,Z797,Z797⟩,Z1824,(R u113 Z2636 113),Z3618⟩,⟨⟨Z1098,Z4166,Z1098,Z1098⟩,Z2054,Z2795,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),(R (R Z2168 u105 105) u122 122),Z2836⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,Z1459,(R (R Z2325 u105 105) u125 125),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z685,Z4043,Z685,Z685⟩,Z1592,(R Z2461 u64 64),Z3395⟩,⟨⟨(R u20 Z877 20),Z4122,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u37 Z1880 37),Z2675,Z3696⟩⟩,⟨⟨⟨Z261,Z3898,Z261,Z261⟩,Z1212,Z2224,Z2888⟩,⟨⟨Z519,Z3972,Z519,Z519⟩,Z1504,Z2356,(R Z3233 u64 64)⟩,⟨⟨Z728,Z4060,Z728,Z728⟩,(R u37 (R u1 Z1672 1) 37),(R u121 (R u113 Z2525 113) 121),Z3458⟩,⟨⟨Z961,Z4138,Z961,Z961⟩,(R u37 Z1913 37),(R u101 Z2742 101),Z3752⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3920,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1335 u89 89) u92 92),Z2241,(R u57 Z3000 57)⟩,⟨⟨Z579,Z4009,Z579,Z579⟩,Z1520,Z2377,Z3298⟩,⟨⟨Z771,(R Z4077 u96 96),Z771,Z771⟩,Z1773,Z2583,Z3575⟩,⟨⟨Z1032,Z4154,Z1032,Z1032⟩,(R u101 (R u71 Z2000 71) 101),Z2772,Z3786⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3936,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1400 28),Z2265,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4026,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1553,Z2414,Z3333⟩,⟨⟨(R Z808 u96 96),Z4106,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1833,Z2650,Z3641⟩,⟨Z1117,(R u57 Z2070 57),Z2800,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2191,Z2847⟩,⟨⟨Z478,Z3958,Z478,Z478⟩,Z1470,Z2333,Z3200⟩,⟨⟨Z697,Z4047,Z697,Z697⟩,Z1598,Z2471,Z3424⟩,⟨⟨Z884,Z4126,Z884,Z884⟩,(R u101 Z1892 101),Z2685,Z3712⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3904,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1233 u84 84) u96 96),Z2228,Z2906⟩,⟨⟨Z538,Z3976,Z538,Z538⟩,Z1508,Z2362,Z3247⟩,⟨⟨(R u71 Z742 71),Z4064,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1724,Z2541,Z3509⟩,⟨⟨(R u20 Z973 20),Z4142,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u101 Z1937 101),Z2757,Z3760⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3924,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1339 u89 89) u122 122),Z2252,(R u57 Z3010 57)⟩,⟨⟨(R Z595 u92 92),Z4013,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1533,Z2383,Z3307⟩,⟨⟨Z776,Z4085,Z776,Z776⟩,Z1799,(R Z2616 u49 49),Z3604⟩,⟨⟨Z1051,Z4158,Z1051,Z1051⟩,Z2025,Z2784,Z3792⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3941,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1404 28),Z2269,(R u57 Z3106 57)⟩,⟨⟨Z657,Z4030,Z657,Z657⟩,Z1557,Z2430,Z3341⟩,⟨⟨(R Z833 u49 49),Z4110,(R Z833 u49 49),(R Z833 u49 49)⟩,Z1844,(R u20 Z2654 20),Z3652⟩,⟨Z1126,Z2117,Z2807,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
