import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2369363 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678582308) (lf 909391) (lf 17114833147)) (node (lf 1187857) (lf 106114751766673) (lf 123709622493337) (lf 3457321)) (node (lf 88520954912905) (lf 68723570860061) (lf 123710025212121) (lf 15033491552)) (node (lf 123705863954589) (lf 55530505183301) (lf 860201) (lf 109962706092076))) (node (node (node (lf 11074117765) (lf 1753295) (lf 11074117765) (lf 11074117765)) (lf 32438747504683) (lf 14295916691) (lf 141304224768237)) (node (lf 12013723795) (lf 1387141674337476644) (lf 16846119067) (lf 3391829)) (node (lf 120407060603027) (lf 106115557073053) (lf 15504023779) (lf 10201194520)) (node (lf 1335331) (lf 1468216364241534982) (lf 1941613) (lf 116560312827956))) (node (node (node (lf 84122371432581) (lf 15034138720) (lf 84122371432581) (lf 84122371432581)) (lf 130304007577771) (lf 8117540287063797563540) (lf 141304358756543)) (node (lf 117108525703317) (lf 1098981675319459988) (lf 123709890928797) (lf 3457393)) (node (lf 121506572230805) (lf 140200686117047) (lf 134706081112293) (lf 13087506460)) (node (lf 55528357404677) (lf 7969930299079227113608) (lf 1135037413527748780) (lf 15302312036))) (node (node (lf 24740957888517) (lf 16040468655) (lf 6510288981) (lf 3195139)) (node (lf 118208171548823) (lf 105016045559987) (lf 123710025195735) (lf 10469212167)) (node (lf 8117414157133615890572) (lf 141300197744801) (lf 131407143526567) (lf 13087604776)) (node (lf 125906229436549) (lf 1925315) (lf 2056419) (lf 13423345736)))) (node (node (node (node (lf 1597573) (lf 2080963) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 1958095) (lf 17114816747)) (node (lf 10805715081) (lf 12282405043) (lf 1008925627905638552) (lf 3473717)) (node (lf 972865490711134356) (lf 68723570745373) (lf 123709890961617) (lf 16912539772)) (node (lf 88521223381137) (lf 117111747322053) (lf 128108608659625) (lf 123156845821996))) (node (node (node (lf 13221798021) (lf 1884239) (lf 13221798021) (lf 13221798021)) (lf 102815948431523) (lf 8043744303020015894674) (lf 141304224522429)) (node (lf 15944596496403) (lf 11363464596172608667668) (lf 68725987057749) (lf 3244383)) (node (lf 981871590655615122) (lf 139100905971885) (lf 15504007331) (lf 123155503644696)) (node (lf 15235063971) (lf 8486466157489704943750) (lf 68726792429613) (lf 15436513332))) (node (node (node (lf 110511187370117) (lf 2080982) (lf 110511187370117) (lf 110511187370117)) (lf 97318390243469) (lf 9003002018649834291348) (lf 1153061709118554302)) (node (lf 99516339626117) (lf 104465887019174) (lf 139103053717709) (lf 3449251)) (node (lf 103914654638229) (lf 105015911309471) (lf 9003074085041039229124) (lf 116558702215196)) (node (lf 99517413499043) (lf 8560262142083443753096) (lf 1076488969238724782) (lf 12886425658))) (node (node (lf 95118293049477) (lf 12819226791) (lf 5973385241) (lf 3482023)) (node (lf 118209782210711) (lf 7010609527555859234970) (lf 140202833862815) (lf 12080021511)) (node (lf 10671579287) (lf 1153027620231151792) (lf 1071984270166999206) (lf 116559507521576)) (node (lf 100616656707747) (lf 14832771277) (lf 1859763) (lf 1753280)))) (node (node (node (node (lf 1597587) (lf 123158724870216) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 123709085556937) (lf 16846119099)) (node (lf 14027071633) (lf 12550856883) (lf 14967087323) (lf 3350935)) (node (lf 1269787) (lf 139101174472891) (lf 141302345474209) (lf 92369177608216)) (node (lf 123705863938193) (lf 117111478853765) (lf 128108541313192) (lf 17047060524))) (node (node (node (lf 1122439) (lf 2080847) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 1531272257522401300) (lf 9445872513900345000124)) (node (lf 46732801187861) (lf 103915996881045) (lf 123709890978005) (lf 3375461)) (node (lf 1286173) (lf 9298010295745849426076) (lf 59930430971973) (lf 17046896664)) (node (lf 12013887651) (lf 99135754527527676485877768) (lf 139104127590605) (lf 1573046))) (node (node (node (lf 110512261177481) (lf 17047486560) (lf 110512261177481) (lf 110512261177481)) (lf 6936768500368374268044) (lf 122609976533143) (lf 141304359002337)) (node (lf 6641530511650192507012) (lf 855784546461073558) (lf 9298167940976811344076) (lf 3391869)) (node (lf 121506572181645) (lf 7084410014100092207262) (lf 9003074083391570215076) (lf 15436316700)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 1657385143260479536) (lf 13893058618))) (node (node (lf 647199) (lf 26941189365801) (lf 5973286937) (lf 3326217)) (node (lf 84628054144109948558278664) (lf 9224218816401005428890) (lf 8265145767599913156766) (lf 1572999)) (node (lf 14966579351) (lf 1153027620096835744) (lf 1908841) (lf 15436415016)) (node (lf 127005875314855) (lf 13758931085) (lf 16980549845) (lf 16913006716)))) (node (node (node (node (lf 10000343173) (lf 17047289928) (lf 10000343173) (lf 10000343173)) (lf 1044928033423917192) (lf 1008921229322191048) (lf 208915598770236)) (node (lf 10403094675) (lf 12550824083) (lf 14967070931) (lf 3408201)) (node (lf 87421711769747) (lf 103916399599773) (lf 9445746397716005191840) (lf 102264782405656)) (node (lf 123708011454617) (lf 125908377182341) (lf 16846282987) (lf 13087703092))) (node (node (node (lf 1122313) (lf 125358553464916) (lf 1122313) (lf 1122313)) (lf 90673421238059478307651620) (lf 117112149942421) (lf 141304358985951)) (node (lf 99516339626131) (lf 1098981675319574692) (lf 121510733455517) (lf 3506533)) (node (lf 85837127663781805736230924) (lf 106115691405471) (lf 1603338648727093284) (lf 12215091228)) (node (lf 29140078370853) (lf 119311039013061) (lf 1135037413930598604) (lf 1695926))) (node (node (node (lf 7379454313395251101828) (lf 16913318012) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488437388) (lf 999917878962077846) (lf 141304291885280)) (node (lf 1237015) (lf 3825541145) (lf 9298154428528259072156) (lf 3506557)) (node (lf 8117288054694580748428) (lf 106115691421857) (lf 131407277777095) (lf 98967321215016)) (node (lf 125905424130181) (lf 1925325) (lf 2056437) (lf 15436562490))) (node (node (lf 1433745) (lf 106114751783085) (lf 123709622509769) (lf 3490073)) (node (lf 88520954929301) (lf 33539064504349) (lf 53332555800657) (lf 1695879)) (node (lf 18144022470681) (lf 1630403) (lf 7047258185) (lf 12215222316)) (node (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 16443416757) (lf 1695939))))) (node (node (node (node (node (lf 1106053) (lf 1884227) (lf 1106053) (lf 1106053)) (lf 89464347826474012186542088) (lf 1712335) (lf 16980599019)) (node (lf 9731940489) (lf 106114751733905) (lf 119311307448473) (lf 3522861)) (node (lf 119307817394325) (lf 33538661785629) (lf 123710025212113) (lf 15301927012)) (node (lf 106113677910169) (lf 55531042054213) (lf 7047028777) (lf 13892943916))) (node (node (node (lf 13221601413) (lf 15034081376) (lf 13221601413) (lf 13221601413)) (lf 58827831877675) (lf 14698602707) (lf 141304224768221)) (node (lf 12013756563) (lf 1387141674337476628) (lf 9224371956933029675162) (lf 3424597)) (node (lf 120409073885339) (lf 139101174472877) (lf 15772459235) (lf 13892780056)) (node (lf 11208532131) (lf 127008023060679) (lf 8389501029) (lf 14362771508))) (node (node (node (lf 92918464454789) (lf 15302574180) (lf 92918464454789) (lf 92918464454789)) (lf 95119232770189) (lf 9003002018649834406036) (lf 140204578824415)) (node (lf 99516071190661) (lf 105015642841239) (lf 139103322218701) (lf 3482023)) (node (lf 103914386186381) (lf 140200686117039) (lf 130307766132901) (lf 109961632350236)) (node (lf 95119098552483) (lf 8560226109437932765320) (lf 1957999) (lf 1884342))) (node (node (lf 86321394720901) (lf 11745452199) (lf 53332287332377) (lf 3227907)) (node (lf 118209782161559) (lf 105016045559979) (lf 140202833862875) (lf 10470088732)) (node (lf 10805829783) (lf 141300197728433) (lf 127008828350631) (lf 109962437656616)) (node (lf 8412490009117514285188) (lf 1925339) (lf 2056403) (lf 1572943)))) (node (node (node (node (lf 1204359) (lf 13422420040) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 1712209) (lf 17114816731)) (node (lf 11879456905) (lf 12550840499) (lf 977398781112287384) (lf 3506485)) (node (lf 972861642219094152) (lf 106115557187765) (lf 141302345474265) (lf 2080775)) (node (lf 106113677893785) (lf 125907840344261) (lf 128108608430249) (lf 125355869110316))) (node (node (node (lf 7231862348606289805445) (lf 1884367) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129204227498147) (lf 1744981) (lf 139104664395965)) (node (lf 29139004497941) (lf 103915996995749) (lf 53332555767837) (lf 3408225)) (node (lf 981886983952629915) (lf 139100905971869) (lf 15772442787) (lf 125354526933016)) (node (lf 11476983971) (lf 1646665) (lf 139104127639781) (lf 138550545711156))) (node (node (node (lf 110512261111941) (lf 125359358771296) (lf 110512261111941) (lf 110512261111941)) (lf 103915728511117) (lf 122610110882003) (lf 1153061709118423230)) (node (lf 117108525670533) (lf 104465887019158) (lf 121510330736797) (lf 3187075)) (node (lf 121506840682645) (lf 140200551866551) (lf 9003074085041039229092) (lf 14362574876)) (node (lf 125905692565667) (lf 647245) (lf 1144045712696787118) (lf 13087752250))) (node (node (lf 112711552966797) (lf 16040452263) (lf 6510288969) (lf 3514795)) (node (lf 6715326495144419672198) (lf 9224227824150620029098) (lf 140202699612375) (lf 12080701492)) (node (lf 12819095707) (lf 1153027620231151776) (lf 1044962122311188646) (lf 14362673192)) (node (lf 127004935774371) (lf 15906513101) (lf 1728691) (lf 15033958496)))) (node (node (node (node (lf 1597603) (lf 125357748158536) (lf 1597603) (lf 1597603)) (lf 792726454291169416) (lf 114912724066449) (lf 9372081034554964132026)) (node (lf 14027202705) (lf 12282388643) (lf 14832853203) (lf 3547567)) (node (lf 32437673631771) (lf 103916399665325) (lf 141302345441489) (lf 94568200896536)) (node (lf 123708011454621) (lf 125907571875973) (lf 128108407095464) (lf 12215287860))) (node (node (node (lf 1237127) (lf 2080975) (lf 1237127) (lf 1237127)) (lf 1053944579064430763) (lf 12544200349672429617172) (lf 9445872513899808129212)) (node (lf 86321931657363) (lf 134702859460757) (lf 139103322218715) (lf 3391845)) (node (lf 18143888236565) (lf 1564735) (lf 57731139018789) (lf 92369446043676)) (node (lf 8338730055520019054755) (lf 99135754527527676485861384) (lf 139104127590573) (lf 1597622))) (node (node (node (lf 110512261243017) (lf 15436906596) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486564) (lf 999917878962176198) (lf 141304359002305)) (node (lf 7822122132367603810436) (lf 31339638497305) (lf 8265136760400524181660) (lf 3416479)) (node (lf 121508719730837) (lf 9371810785588751483038) (lf 9003074085041038983332) (lf 138548935098396)) (node (lf 125905692598437) (lf 1695949) (lf 13577299093589848621104) (lf 116560715481146))) (node (node (lf 647215) (lf 26941055115281) (lf 123709622509781) (lf 3211535)) (node (lf 84628054252200188107210772) (lf 9224227823600260169882) (lf 9371954918371161129118) (lf 1597575)) (node (lf 14966841503) (lf 565315) (lf 860261) (lf 138549740404776)) (node (lf 100617059360931) (lf 15906611405) (lf 16980549813) (lf 2080960)))) (node (node (node (node (lf 11074084997) (lf 14227767375) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957384) (lf 941365585509941392) (lf 208915598639164)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 16846151899) (lf 3424585)) (node (lf 102815008792731) (lf 106115557138605) (lf 9445746397716005126304) (lf 12886147096)) (node (lf 123708011454609) (lf 7822338331541218279556) (lf 16040943787) (lf 109963242962996))) (node (node (node (lf 40134926082057) (lf 15436775508) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307602444) (lf 119311307415701) (lf 141304358985919)) (node (lf 117110136283283) (lf 1098981675319574676) (lf 139103053766813) (lf 3539301)) (node (lf 103914654638235) (lf 140200686117051) (lf 13134568226422339960868) (lf 102265050841116)) (node (lf 55528357437477) (lf 128107668906181) (lf 1135037413930598572) (lf 14228570196))) (node (node (node (lf 7379454317793767399558) (lf 2080998) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11879702699) (lf 999917328870719638) (lf 141304291885248)) (node (lf 100615582834835) (lf 1531963) (lf 9298167940976408625308) (lf 3539325)) (node (lf 8117414157133615939732) (lf 141300197744829) (lf 131407277777063) (lf 12215189544)) (node (lf 99517413499013) (lf 1794255) (lf 2007267) (lf 138550948364346))) (node (node (lf 1302663) (lf 106114751783081) (lf 123709622509721) (lf 3522841)) (node (lf 84122774184073) (lf 68723570860085) (lf 12986944728738600517712) (lf 14228185172)) (node (lf 53328528777241) (lf 1728707) (lf 7047258153) (lf 102266124582956)) (node (lf 8486285992611741450374) (lf 663631) (lf 860217) (lf 14228676692))))) (node (node (node (node (node (lf 1204357) (lf 1884355) (lf 1204357) (lf 1204357)) (lf 89464347826477860678582280) (lf 1695943) (lf 16980599003)) (node (lf 10805715085) (lf 797232803100295312) (lf 123709622395033) (lf 3375413)) (node (lf 720660063086346376) (lf 68723570810925) (lf 141302345490653) (lf 1884167)) (node (lf 123705863954585) (lf 55530236715013) (lf 7047028777) (lf 116559775957036))) (node (node (node (lf 11074183301) (lf 15301640271) (lf 11074183301) (lf 11074183301)) (lf 96218878664867) (lf 14430134419) (lf 141304224768189)) (node (lf 7748434236364146507923) (lf 1387139475112755220) (lf 1810525) (lf 3473749)) (node (lf 120409073868947) (lf 139101174472861) (lf 15369789603) (lf 116558433779736)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 7315693613) (lf 123157382692916))) (node (node (node (lf 110510650499205) (lf 1884374) (lf 110510650499205) (lf 110510650499205)) (lf 130303739125901) (lf 9002984002601856041108) (lf 140204578693311)) (node (lf 117108257235077) (lf 105015642742935) (lf 123709890863261) (lf 3506545)) (node (lf 121506572230797) (lf 140200686117023) (lf 134705812644005) (lf 10469629980)) (node (lf 99517145063587) (lf 8560262138234951729288) (lf 140203773485287) (lf 16912924796))) (node (node (lf 95117487743109) (lf 12819226795) (lf 5973385289) (lf 3416479)) (node (lf 100615985488019) (lf 138001528627387) (lf 140202833862871) (lf 11275395112)) (node (lf 12819112095) (lf 141300197630113) (lf 131407143297191) (lf 11274936360)) (node (lf 8412526040113556504708) (lf 1053962173398220994) (lf 2056371) (lf 1695936)))) (node (node (node (node (lf 1335431) (lf 116561655005256) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 6510223437) (lf 17114816699)) (node (lf 14026940553) (lf 12148170915) (lf 1008925627905540248) (lf 3522869)) (node (lf 972865490711134344) (lf 106115557187757) (lf 141302345474257) (lf 2080903)) (node (lf 123705863938201) (lf 112713432342661) (lf 128108474212521) (lf 15436447788))) (node (node (node (lf 73735) (lf 16912449615) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 1531274456747122756) (lf 9445872513900345131228)) (node (lf 46731190542357) (lf 103915996995733) (lf 68725987057693) (lf 3490145)) (node (lf 981886983818403986) (lf 9298023808194401697948) (lf 8634112179769926238370) (lf 15436283928)) (node (lf 12013854883) (lf 57729796874249) (lf 130307900350637) (lf 17047126068))) (node (node (node (lf 92919001391241) (lf 15436873824) (lf 92919001391241) (lf 92919001391241)) (lf 130304007577741) (lf 122610110881943) (lf 1153061708313116862)) (node (lf 117110136348821) (lf 100617260679318) (lf 139103053717661) (lf 3219847)) (node (lf 121506840682637) (lf 140200551833775) (lf 8707908163813707907236) (lf 123155772080156)) (node (lf 125906229436579) (lf 745551) (lf 7315726417) (lf 109963645616186))) (node (node (lf 918828892453707908) (lf 16040583343) (lf 53332287234073) (lf 3547567)) (node (lf 7895918115861830975622) (lf 9224227824150620029082) (lf 140202699612319) (lf 1491079)) (node (lf 14966579355) (lf 9445602264933595480224) (lf 1071984270166769830) (lf 123156577386536)) (node (lf 100617059377319) (lf 14832738501) (lf 1126034062429536434) (lf 15302393956)))) (node (node (node (node (lf 873787397950718084) (lf 15436677192) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957412) (lf 123709085556881) (lf 2072701)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 16846135515) (lf 3178821)) (node (lf 32437539397651) (lf 103916399665309) (lf 9445746397716005191888) (lf 98966247473176)) (node (lf 106113677861009) (lf 125908377247941) (lf 16040960235) (lf 102266661453876))) (node (node (node (lf 1368199) (lf 14363033684) (lf 1368199) (lf 1368199)) (lf 1053944579064422562) (lf 119311307530437) (lf 9335178535360133824700)) (node (lf 99516071190675) (lf 134702322458773) (lf 123709890977949) (lf 3424613)) (node (lf 51129237069845) (lf 106115691405495) (lf 1603340847951945796) (lf 94568469331996)) (node (lf 1351717) (lf 114912455614661) (lf 130307497500845) (lf 13423263816))) (node (node (node (lf 6198790635083801870468) (lf 138553766936676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707655931444491223180) (lf 999917878962176150) (lf 141304358772929)) (node (lf 7822230218758660702340) (lf 3825639465) (lf 9298167940976811344028) (lf 3441021)) (node (lf 121508719730829) (lf 9371806279240076607646) (lf 128108608643271) (lf 17046929436)) (node (lf 99517145063557) (lf 1679555) (lf 1657385142991847472) (lf 14362820666))) (node (node (lf 9961593105864873607174) (lf 3288703017) (lf 119311441764553) (lf 3408153)) (node (lf 84628054252196339615170568) (lf 1548349) (lf 9371950412022486253726) (lf 13422878792)) (node (lf 8191210140627843104918) (lf 581699) (lf 7047258185) (lf 17047027752)) (node (lf 127005875298467) (lf 14832738445) (lf 16443547861) (lf 13423370312)))) (node (node (node (node (lf 13221568645) (lf 14228774996) (lf 13221568645) (lf 13221568645)) (lf 1044931881915941000) (lf 14430150867) (lf 1711436585126035516)) (node (lf 14161191059) (lf 1482805) (lf 14967070875) (lf 3195211)) (node (lf 120407194837147) (lf 106115557138589) (lf 9445746397715736690848) (lf 13087473688)) (node (lf 8264866511433774596240) (lf 8412634141899923931268) (lf 16846250155) (lf 12080242740))) (node (node (node (lf 79790579942186610048679940) (lf 138552693194836) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318390292645) (lf 121510330671253) (lf 141304358887647)) (node (lf 86321931657349) (lf 1098977826827436180) (lf 123709890928845) (lf 3408241)) (node (lf 121506840682651) (lf 106115691372719) (lf 128108474425541) (lf 12886179868)) (node (lf 55528894308389) (lf 119310502109321) (lf 1067481769849749676) (lf 1753270))) (node (node (node (lf 1155085) (lf 17047715964) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 1777753) (lf 141304157438144)) (node (lf 118207768879251) (lf 1414164371881812010) (lf 1826911) (lf 3383707)) (node (lf 8117414157133615939724) (lf 106115691323553) (lf 128108608413863) (lf 102265856147496)) (node (lf 125906229502117) (lf 1925327) (lf 2007251) (lf 17047175226))) (node (node (lf 1433759) (lf 106114751766697) (lf 119311441666201) (lf 3522845)) (node (lf 119307280507029) (lf 33539064438813) (lf 12986944728738600517664) (lf 1753095)) (node (lf 88521357631641) (lf 1859779) (lf 57731139051561) (lf 12886310956)) (node (lf 8486322024707295297670) (lf 647239) (lf 729145) (lf 1753155))))) (node (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (lf 89464347826477860678565896) (lf 1827023) (lf 16980598971)) (node (lf 11879456909) (lf 864788446912544912) (lf 1008925627905638600) (lf 3424565)) (node (lf 7969714099905612644488) (lf 68723570810909) (lf 123710025212065) (lf 1884295)) (node (lf 123708011454623) (lf 97926090784102505085681668) (lf 128108608659657) (lf 14362705964))) (node (node (node (lf 13221666949) (lf 15302516836) (lf 13221666949) (lf 13221666949)) (lf 102816082665643) (lf 14698569875) (lf 141304224653501)) (node (lf 1220629) (lf 1387141674136010772) (lf 68725718605909) (lf 3490133)) (node (lf 837756402579759250) (lf 103915996946589) (lf 15772475619) (lf 14362542104)) (node (lf 12013838499) (lf 8486430125394151096454) (lf 8389500973) (lf 125356405981236))) (node (node (node (lf 92919001325701) (lf 16913186940) (lf 92919001325701) (lf 92919001325701)) (lf 103915728511141) (lf 9003002017000365523092) (lf 1153061709118554334)) (node (lf 117110136316053) (lf 855784546461073558) (lf 139103322218653) (lf 3252619)) (node (lf 121508719730843) (lf 105015911309487) (lf 128108474179749) (lf 13892812828)) (node (lf 125905424130211) (lf 8560262142083443769480) (lf 140203773452463) (lf 2080950))) (node (node (lf 95118293082253) (lf 16040452267) (lf 48933972287513) (lf 3449251)) (node (lf 118209782145171) (lf 105015911211163) (lf 123710025162911) (lf 11543830572)) (node (lf 14966595743) (lf 869299194305052832) (lf 1071984270166999238) (lf 13892911144)) (node (lf 1368103) (lf 14027432133) (lf 1859795) (lf 14228652116)))) (node (node (node (node (lf 1335443) (lf 14362935368) (lf 1335443) (lf 1335443)) (lf 128104447402121) (lf 6510223433) (lf 16846250171)) (node (lf 11879587985) (lf 12148170899) (lf 1008925627771322520) (lf 3359035)) (node (lf 972865490711117960) (lf 106115557187741) (lf 123709890896033) (lf 85772107743256)) (node (lf 106113677893777) (lf 125908377215173) (lf 128108541542568) (lf 138550008840236))) (node (node (node (lf 581639) (lf 16913129596) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 1531274456747122708) (lf 9445872513900345131196)) (node (lf 46732801155093) (lf 99517816152213) (lf 68725718556701) (lf 3514795)) (node (lf 981886983952621714) (lf 9298023808194401632412) (lf 1876069) (lf 138548666662936)) (node (lf 15235080355) (lf 99135754527527676485877828) (lf 139104127639725) (lf 12483739706))) (node (node (node (lf 110511187435657) (lf 138553498501216) (lf 110511187435657) (lf 110511187435657)) (lf 103915460010125) (lf 119311441649815) (lf 1148555359906676926)) (node (lf 117110136283269) (lf 104465886920854) (lf 139103053652125) (lf 3375485)) (node (lf 121508719763613) (lf 140200551833759) (lf 9003056068993060733092) (lf 125354795368476)) (node (lf 99517413531813) (lf 876623) (lf 1657385143260479568) (lf 12482895930))) (node (node (lf 647185) (lf 1450033) (lf 6510288921) (lf 3227913)) (node (lf 1253401) (lf 9224227824150619963546) (lf 140202699579551) (lf 12483354682)) (node (lf 12819095703) (lf 1153027620231053472) (lf 1071983720075411622) (lf 125355600674856)) (node (lf 127005338443943) (lf 15906480325) (lf 16980549861) (lf 1884352)))) (node (node (node (node (lf 1089541) (lf 138551887888456) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 123709085524113) (lf 208915598770268)) (node (lf 10134659219) (lf 12550824099) (lf 14832853147) (lf 3342663)) (node (lf 50031738724379) (lf 139100906021045) (lf 8302034753247350751392) (lf 12215058456)) (node (lf 123705863905425) (lf 117111747289221) (lf 15906726059) (lf 12886376500))) (node (node (node (lf 1630343) (lf 123159530176596) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 121510330785941) (lf 9445872510601273245884)) (node (lf 117108257235091) (lf 846776247694688404) (lf 139103053766869) (lf 3457381)) (node (lf 85837127663781805736280084) (lf 106115691405487) (lf 1603340847951945764) (lf 98966515908636)) (node (lf 55528357404707) (lf 110514274869385) (lf 139104127393965) (lf 1491023))) (node (node (node (lf 7379382255801213173892) (lf 17047519332) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486540) (lf 972895731106496662) (lf 141304224555201)) (node (lf 7822230220957683957892) (lf 3825639449) (lf 9298167940976811278492) (lf 3473789)) (node (lf 6936696433977169445004) (lf 106115691421873) (lf 128108608643239) (lf 94569274638376)) (node (lf 125906229469349) (lf 1794253) (lf 1657384043480219696) (lf 123157785346106))) (node (node (lf 1302673) (lf 97318524526761) (lf 119311441764505) (lf 3473689)) (node (lf 84628054252200188107194376) (lf 33539064504365) (lf 1843297) (lf 1105999)) (node (lf 1318945) (lf 1614019) (lf 7047258153) (lf 98967589650476)) (node (lf 127005875364007) (lf 15906480269) (lf 16443547829) (lf 1597519)))) (node (node (node (node (lf 10000375941) (lf 1753167) (lf 10000375941) (lf 10000375941)) (lf 1400875) (lf 14698586323) (lf 1711436585126035516)) (node (lf 10403111059) (lf 31339638464533) (lf 14698569883) (lf 3244363)) (node (lf 102814874558611) (lf 139101174472885) (lf 9445746396616225063072) (lf 109961363914776)) (node (lf 8265006124671624741008) (lf 1630279) (lf 9224444023324234498218) (lf 13893009460))) (node (node (node (lf 79791760605864921497911300) (lf 17047388244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390292621) (lf 9003002018649834406084) (lf 141304358887615)) (node (lf 99516339658901) (lf 9002857884217955877012) (lf 139103322218709) (lf 3441009)) (node (lf 86322065875085) (lf 106115691372703) (lf 125909316706469) (lf 10469531676)) (node (lf 55528894341157) (lf 8560262142083443769540) (lf 1135037413930401964) (lf 15033876576))) (node (node (lf 24740957921293) (lf 12819243183) (lf 53332287332425) (lf 3162371)) (node (lf 100615985504407) (lf 1414164371881811994) (lf 1576312102422429726) (lf 10201653272)) (node (lf 8117414155484147122316) (lf 141300197744817) (lf 131407143526599) (lf 12886278184)) (node (lf 125905692565637) (lf 1794243) (lf 2007219) (lf 1597632))) (node (node (lf 927837191354318982) (lf 97318390276241) (lf 123709622493385) (lf 3408169)) (node (lf 88520954929289) (lf 68723570860077) (lf 12986944727638820388896) (lf 1753223)) (node (lf 106113677910173) (lf 1613893) (lf 860233) (lf 13087637548)) (node (lf 1384489) (lf 778319) (lf 6980042808) (lf 1753283))))))
set_option maxRecDepth 524288 in
private def p2369363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18044f787ac93eb06d415249f38b12152a4f8c0af086127be300881908ca21244f589ed8afe17fa335c6010f5a19ac3aa49eb8c0220cc38688090c0a17942f182d505ae1dd43e387310fe6038c48682cd059607c419f807f032a0134086847b08fa13cc1d3845a8cd7180442485e510b61f1c33582d505ae1dd439881f1138919ae30085e3109227ac05886070fba0be4404883312a617842ec82a30bfe1a2c2b8866b0d4e10c41bf89ed0b6215224f6c57310ad27ae22e846908ca1cc44f288188d3f1a7c0cc848512a927a6419880905ea0be417b87550f2221ac2db863693cf195c3f949918c02202441989530c06178c2ec899093cb216c4c487c693c707a416449e1872a15424efc06b04b127762f185d9071211d421f49db84c606ac11a49d982d204ba4ebc6af0cf127561c9854e8ccf1a1c33386d50c39274e17b88988e9f14842c4874e93a326840ec82190a96153c1f7801d0735273e16682cf11660d7c0ec8214913f061444f49cd81c60b34084810d003222ca4e5c46b0bfd272616a82d90f8e1eb439889c78512271607182cc938711c42ff49c18c6e18bc301869e858314841d185870ad50ade15b85df058126fe3598536937b0bac174861102d204a24d5c4b7135526ee148833505d926e61f9859707c926de04c8497025126d60ca828306dd26ce185828b057126c60ec8218935f077c0e580149347178c4d149ad872a10fa4d5c41f088d26a618f88d0934f0c7c31849a58a420e3c2c3854e934710fc3018605072a0f924d0c5f503b20e642a7499f89ce038422a499d8bde180429085c50b5615a4324859f0a9607ac0f7833b03a608ba4cdc4e11333108c229498d81be01fa3a7c1c70a951d0e4c685710ae616042bf874f0e661d443a185210e961ce44cbc3a3132b07c42b54993818a11124c8c881132526364c8898d0e99264e1c4843e93231d543a8874b0e7213942ff845d13221c3c071845508b210741d1874908ca1d0a4c8c45d08e211a43a18749074622aa4c7c08f04c201fa4c6c98d0bfe11bc387498d8bfe1174230846b0ea21d2c39c87490e86262e20e898981c624921d4c3a90b160e924c3c2fb054e2616449861893071b2436a49818c7e172a4bfc539110a0a824bec5850bfd25ee36a89798d921a8a4b0c27d12c118ce31985d90c6d25de01980db01be005403f81e9038609dc109497592da01fc08d834905d925b6113896c92c7089c4b14973871e1522468c65311a125c61d1845a92df14942a5496d868e0baa4b5c34900fd25a60eb82bc92cf1ebc17b877892cb181c30686589223139432548b3852622ca09fc11b027e244403f4963823601fa4b0c1c30425257e06084cd0be21074221491184ee094219bc337122125763bc89470ef9256e13b807e92b30d2c1654957831606343f549558822147a4a9c6030c0a0f924a8c4cd129f0c94318494d86860d1403f494b8436068c10e4949895213fa4a3c335059525160f6807e92870a6414b80149283139422c493f864623aa49ec5210a9124ee194893983920afa49bc1dd0b66152a49ac77107461daa494c5f3039224a2499c34f059524c61f783ed0c5924be39683a30e4d24b60f88218925717cc494c3290571249e300862c924b0e8c22b492388421112490c1e90029247e2b2864e923b1b0c36b491b8bea0e3c2a749198682192248bc01506ee0de41e24915854a221429c491386e20d9c1a0865892230ce403f490f8d6e1b0c352490d83da242e19e82ce92130054483c1e905260b1a482c25f1207059403f490184f607b410d48ff8cd21a2247ec66d0cf923ee13d807e91f3175c29d88f78d7a23d636986b291e7071415c48f186760bb2477c28d057123b620f844291d718bc31b86031101236e2fa85e70a4a236c22248e985720aec05a88b691cf0e8c2b548e58be60c7c15d48e3851e02d415d48e189fe232646486a091bf09f40e7821291bb17bc2d9862e8ff71fec00a48db816e005246cc4210149235e36486b48f971f2c377801491ab19443f546cd890a0664086469d8be617e441e46738b1a075c10c43d182da04a203ac07507a219cc366869c91a70b24166816f01d92346300862e919f12fc22146ad8d5e1ab2466c4fd11971b44464c6d30d55231e20e8456918b223435e48c3851e02ec15d48c181b60b2a45fc11105bd22f615c82bb017621c245dc6070bd922e629085890ad122de0e681e1002922d60d388b3852a0052458c5e10c06181431083e5072a1522457c4c5096a0f92456c66d0d1922ae20e845291531b4c33a48a78c361b5433386870d460a84299842c914b224434548a3816e108422148a1895e186a44fc19700fd22760338258913712b427e489983720a8244bc305037e0a8244ac187033601fa449c8770da9224633586a6911f096412b81a50469223636986d09117109c2f64889800a003c0f14661827204dc03081150226000403a86610d9a19ca443c537110b1a24441c6c30d6d220625b84c907c921fe36986a08d3f12cc26183e48cc700041e886630d8e1a7a43ec4bf0c5921ee18f862e90f30f8c26c48778cce1a1a43ac6090c160f92439c191030201fa438c1c503aa0052437c1f1043521b61f0801490d712ec26783e490d32104235880e90cf11bc393486588ba11ac407883510c70e3c21f48618ae6214a42fc5730f81) (q (ReplayFast.packedGroup 6 0x226444b87bf109a1db442589cf83e20b02453c701100217fc2b888a7109a160442087bf10961db407181f1139d28f6377807e94770c1405782d70546129423480af144528e615189838d0e260c30d4a378b3608c251ac1c304520942519c229036528c6028821a932b0bec15346cb8bb6265232fc06703120582000c6cb0cbe0002517c05304351b1e1e083a9079119be363866e945b14a42f64a2b88ae116421184f28203022400c810100a928a613e8368944f022400c810100ad28961518a23914a10ba510c4ad0c35287e11882f2943b0b5c3984a1b883a11d42214a19896e128a481c2cd059609a44814a158c1e26ea506c2fb0c3522062d085a9110127d62fc82bd0bd61112224c31d056d110622085dd089119e616b81ed121a036407986790bfe1abc2b8868b13ea0852505c0bd01660052503c053078927ae254842e93d317dc50a48ff85f60a8a340c8ff0d01279e30e89a392f610ba4c8c619118a175a4a9c1e911a50ce619c811b05d124fe140827900fd247630b86b7923a1ada475c46d141923a618d82b890e3168c30c467f820620fc33f80c70e6221c445ec601020624fc41f48718c0219ec42b8103107e19a4312867f018e1cc443888090e1a17642f288bd0eea22c62bd85fe90e31c3440485e50bb20b6445e87748cff18043d689eb0c021eb43008103107e2024419895310e20e2440c86690cfe11ac4f38850910309643c848718bb21804081883f0bc620cc3018809110210fc22e867f05ae21c4398467f8c0220cc3018809020620fc44089530bfe15fc40c89dd109119ee33486210c0220cc3018809020620fc44089530e1a178c2f085d911620e544d185510ae2111c22e80250cf61eb433f8015038e1dd445bc2d50bfd19fe05b88e90e6119ee05d88b68cd31804081883f0cfe2644334867b10321eb439882d70d6711c44f6467f8c021acc42881030cfe20fa33dc6010d66214441986031012040c41f888112a6178c2ec8a0b11d60fbc33f843e8cdb19b433d493f88ba11c44c888188d67180449f88570ae618044f487ad0cd21cc42378809020620fc38686b3140e1dd4507c2d90bfd281e2f285d911791ace30086b313d3180449f88570ae61804334873105ae272623785fe927f1804334873108de20cc3018809020620fc44089530bc617842ec85b1072a152447584470aa215c415887ad11d30b5c2ff46698c0220cc3018809020620fc44089530cd2215c1ca88708cd318042ec88091066254c081883f0fe624fc3c888e91032180c440857f0c0e1f744e487ad13d206fc33489eb93d62122438c5e30bb221c421f493f8b6e24fa334c5e30bb20a8434486690d6e14e4424837f08ee10fa335c1990cd5272630088330c062024081883f1102254c2f185d9018e111c1f78a0711d5270618f8997818e0aea474c601020620fc241899090e311dc424486b819a0aea359ca070f591a7e2b985fe8cff11cc42446658bc61764332466b8bc6176424086658a3e0f9c21f41038c02040c3f946378cd21a022c7c1f10591040e30087c70cd60c7c2f285d90c02040c3ba82bb10121c3415c8871012e283a081c66b0bca176418f810305720aec012860110121c3416c89c90e61040e335831f0bca176415c860111d2215c2bd8a1b0c0221ac40c866b063e23a442b857b0b1e17942ec82bb04de07fc21588091066254c30386050c06178c1b4837102ca199431b869f01f2040c2798455109119964198809132e16dc13a87908c6f0094069800f03c616dc31b89c107ea067403c888e8b1f180450d85d90c02202441989530cd60c7c35981b511d2215c3328207007221ac40c858f143a0fbc1e18a190cfd28762ec8601101220cc4a9866b063e1acc43588190c6e0fb41e1884914330e8c42d46b387d60fa431b458f8c0206d447488570cca0804335831f0c02079c47481ff10d62064419867f0c0618042f0858f074615bc2e5826104da0da233fc6011091199633f86650d6619ac18f8601143628642d085369437195c2ff846110a1286633f86650d4219ac3008833101217942ec863713821294428846105762816053842e91d318044358819101220cc4a985e10bb216c41c585490b0e216a435c66b0c021c3440485e50bb2281442b886b0c4a285c15c88e903ae1cc416c8774942f11944f64a1583ae0ae2509c1dd057d21ae300866b140e1804404883312a6281442b85b10cd6180c2f085d90c6e2704252886b07da21443aa855103ae284c3ba40f7815a03da509c4650e1a20242f285d9057623a4053873105b203dc33a86650d4210ba474c5e50bb223a2502c5791409283620784fe939302d400a81a313922122502c60108ca0e0c3358a05036a284c50380a71419284e29c890f0861284607382cc941f0b340f8885a941b19ac2f285d90575282e3008a069413087c16e4a058cd618045028a07863e1fca502c5e50bb20ae2454c8a90d41280e071845694030e0c2ba853a93b3027c4ec49ff895627ba4fec5a50a6d27be22f83830865265e43583250c6d03de0bd803b01ed19ae30087ad101220cc301866b10d627bc3f983250c0217644048833109227ac30387dd12a6180c4cb89e90c6e16842d885b710ae1e442b989fb837e27e644382a0932f180432b885108c217fc2b885810eea178442d89970f8d27de07182ca93df) (ReplayFast.packedGroup 6 0x169c30f86d50d921ad438887270b221c5c52881f105821caa154c20f14761cc415487f2948b0fb41f483be8553083c424820f1066291440482a8948b00cc01886cc8553083c15480530d9a038c3e342a9890a066415489cd01c604240868019009e22cc1658509867e0cf403f42a9890a066425283050b4e187c36d86930d1a2914071810d0212012405388b311fe0aa416581b9066a1d72107c4a50a12083c5224a478caa139428e83e914b929164e68305148e1d6a4e6c2d50eb5199e33382a0936f06fc0dc876e8a0720542c28770841f14241078305094a27342818a490ebd140e11b842b0c2a0a7432a819906820dac13085e50596038c2818409080e1932281c2370c2a0a743ff89b084c30d0432a819906d60dbc32586490a061404274826114b6022c087810d02a6025c1988879136e035c14882f3000e08c24e6c509041e28ec18284a50e361c4432a834105aa2734325860d148a1c624e6c4e50e4d14261078a3b046e185414e8509139a299c38e871b0dbe1c8c1a08a6b0c9617943068875059213140f68331112a0daa535c50709d20dbc47dc28311f5299e5338199068226d41b7827b14d2140c2808a5a94d3193432584090bca166416481f10b91299e3f487ef08f6139407181f114cb11542f582cc9243013402388b314c60b2c16480db1241298e1a6834f00fd296620b851c939b195428585110a1e1c6a44bc0e30219143e37887df0fd21fbc0f889cc8a13083c28486550f6114261078a3b14b21c5c3d882370c2a0a743de85090a1e225c141804d136a0dc4087833b02a60cc244bc3e90a1e100c44b841b04f6014c366803301c201fa52ec875082e25343254a5994761c5c10782370f62066452c828304f6296c28086ed0f7208dc30a829d129a0dac3268a5d098a12d453185c90b32192a531c64d0b8a297e3d983e494bb0cc4306864a94b7147420384e900fe00cc018810c94b3185414e819906de0dc419d833102aa29543dc889694ab013404a49b18c1a21d42628330912f0dbc1b8833b06860d14198807f02a6225a43cc3d910f122d637887e513621fba44bc033006204122fdc5fb0a6d083e30a842b112e28ec1828237094a294c107871b0b4e187c36a86c90d6a22d43f681bf14a122d618285a70c3e1b5436486a314961d7c23087e90f62038c21687ef06fe14842c481f10a92177c166420f8c2a10ac11b8a5314c2129444b8a4b14760c1410787110b4e187c36a86c90d461ad42c887170682294439588b50b121cb2528c5730a6d22d636f8461085a0dfc2a981c703b2005445a82cb01ce1c9a381c72d139e1c7a2c8c6d50d921a8c23081b5037e0a7c39585710aa60dfc216420f8c2a10ac11b8a53094a225c2308305041e06d42c8870314b2154a4dfc291061e0bb2430c461053e186a381c3050ae20a7c2d3861e8aa7154c2ed854c8b2306fc0da846114960c142d3876f0c3e0a7c2c8885e853f1b5436486a30bfe0a7c21745918ae221842bf81f11026014c10c420f894a225c525842b041e16441a089bf0ae221842b9857f0ede1c0c413881303e2014c16789010436037c141807e937f164425283051496186c36d86d50d261b2434686b5054e029c528876f1297169c29b4591894a0c14525885f0f82169c333861f137e0a9c36a86d3014e1b2435e86b51295083e2528305112e260c30a842b09aa2984525820f0dda1d6c2d3861f0da21b5436986c90d7a1ad43e1852114aa071c0ec8015016617ec4a5420f912e185421584d5031608dc5298a610682297452a85db0bd2149429082cb059200cc07180db002a02f452d855314be083c024859094bf062c05e8a5b021e00ac24381550b1a0d9c12e81fa94b7007452d4a5d8c2a10ac53084a51496135452e82cb059200cc07180db0346297c00a4a6187aa0f7c2684a5d94ba00cc07188b314bf07643b54a5d859e00d445980bd14af006c0824a55894a1854215823714a6292c52e83d307ae0f641f685510a9a177c2ec8a5514ae0d0416580e301be13c252ec4a5060a118430a842b046e294c52584d107c60f6c305849114aa29661bf8a5894b70e4c243810e94b3169c30f86d50d921a8c2164a558aa215342ef8a5514af1d6c2c487c294ab0d04164864f04d6156c2e44a5387e616fc1f184d094a30d0430a84d50316051c26d803301c61ffc41088450b4e26c429b884289b724341678105006a07c4026882b00fd051e1a0818b01be0b3c26d8105041a051c1b3494b8c2a13540c587b30f721bb43e187bd0eb6169c29b87c10b1214844a58a4d00fe0d1407084db020a051c02983670f6a09bc527c40f0bad29360f785c70ad1252e141804d020a08744a580dd03b200524c1c9830541292e1828a4985aa291e4c1889894871b5430d489794761fac39484a514861db452482d50c2a10ac26a818b112e0c141b5830f148d292616a83050676291e3eb8a459306274a521c615112e208c3808237053a290c3df44db82ea042408284ef00a6121a26ac4db07ae1352521c341136a29040f6807f01be060c165836f06d60a44106833102a60412520c2c9059e179407180df0c9612442784897912e0b543df876d0682210442680e3147f07c416749b18b1207c429082c9059e15ac45980e3074a229e02589b0912f129418285a70c3e1b6c349868d114e11944088841060a))) (q (ReplayFast.packedGroup 6 0x129409e85a113721fcc1a58a630f92019c17d8251036a199a09ec6f10fca1f7c2528a9f0f920bec50686cf0db61b74349868f0d1a0b74150821f036a094a024c5cd085618545308a730d560c840a5827d04f20a0409e82d705aa1b94388807f0a120ce4024413d84fa04f438086e5029b1184546413d850209e413e83210c2a10ac5398a61094a01fc284817f027a053453f8049809207ee32c836a829b05fc190842b0c2a0dac32c8a850093037c16782cb0bca17ac14988b303f601a405e81050212055c024816d090e193c2b2845a827b09e41408615085629cc03f817f0a120c8453084a5052204f44ba811b0552282c53a85e10bb226e411e823f14fe13440ab83ed014e154435a88570b4615cc14f861682971aac19085cd085618540a582d7029a1b7c19c8912829b052c16a82d70d560c8430a842b14e629842e68a7106ce0da419c814d031e05fc32c8711153a01fa0a5c6ab0b9a052c01980350e1a1b4e1a082ce82971aac1908615085629cc53085cd094a052c43786d306ce0da419c814d031e05fc32c807f150a2a760f682c90bca22cc0e8825904a226e413384910c9d2a5e546876c950b2a140578a3905f61d74546c5810bfd2a1638c8a8d0e2129c630a842b064229cc1a08509031e2a124c1c34110a121be22e846114f229fc52380e312ae0d9c086804f0a111b4e1908615085629cc53084a5068214240c780670fba0bec51c8983014e06d40ab825904a2125c4dc46d1815e1ad20a5c61508560c8419a814b06cd1ad651182a48d5718542158a7314c2173425286f10fd6118453887c9141a1b4436986ab0d6a0b5c16a871b0ebe1fbc0f8886f04ee09fc03f817d01be0b344598a41817a011c082486f83e2185432e87eb0de21fcc5398a4114c229cc49084a5069a298c033818914aa102c1f484fb09a221d420c84dd07c6191c2e4858b10dd1ad63f584a505f611842158615147217fc05785710afe1fa43f7871b0d6a1f824b5c29112d529c630a842b0b9a1bc409e87f2828b08a400a413d86320a445398a610c1a0d2c17582ed12ea29d411489b9027a05040a2811f09a200541f683e914e208f4045802a94e329c412c496b928a0d1c4b54a71803629c22e6c20f0b9a1de250bc30705f61cea350c12905d9173654e85cd094a10ac14e86a114de1ec43da86ed0f721c5c0578a3905ea0c1c17d87390f5e2a6c55146a1953a1734252842b0c2a1ec419c87b508ca1a843d782fb141a1b6c349868d142e1ce40588a93952e0a9a50bca670642285c4e6827d06e1299e32a87c6942f285c3da46a18f721bb430a842b0672129414e830d14ce1ce418380b11472273413e836706e20cdc286850b009a2954087810d00ca1a82533c30d0f721bb43d988af045a183c5338a93154627341b38371066e143452a4a93861a2a4a551c7b90f6622bc3768465153e16b4550c85f0bfd2a4e13c8281066e2a4a54fc8af045a183c12b8a678632299a54ec20f153a1de21fac49702ad052e0c7814b07e92a7630a842b09aa1ec41908a730b9a1f1c3768a9d139a29bc13e833906ce25340338a5507d2106254ec5cd0f6a291c4f64a978afe0a7a523c46508c220422e6c7b10b9a2a5c53784a5148e2a440c9873895370a0413c8321032601fc19b811b05de08b411f88af02ae004400480d4953301e403b8354952f10ac30a8339148d2a562e28648948f1ef43e387b30dda1ee45234a91860e2a3e0588a389513283436d86930d1a1d0c05888fe9507129450687dc94ef0e8c22c44d987a60f6c26c4949890a0ce420b804f012a019c03286cd021e1a8604b80d68b9b083c3d88a830ef229fc53786150856298426a84a506421f1c37687bf0e2e02bc51c842f05f61a8435387af0da61abc19d86ab0db21a2c2ff8617054a15c42c0885f0b9a16840da875b0aa6252413e83ed02ee0964268815114ed2a0e10787790c2a10ac3d8833914e6298426a84a506422a245418a9104fa09e44e686ed151e2a4e03f8a0b82360bbc114823f1416055a548c7b10c2a10ac54484d506420ce41b34a8f8f7e1d6c3d78461151b160417d8a0d053e260a545c64f0b8e01fa544c61508560ce45418a89006600c4086847d0dfd2a2630a842b14e62a1e4a687c6950b19641b84a838c2a10ac26a83390502013c033809507d2134424984910f7a1f0c23e8a6c87eb13541908a7307ea04f40bf807f044e0bbe17785e505d12a0612c85a10c2d29fe23084690e5129f60de878a87eb298426a8a7707ea29ee1f984d094f3118442043f594e6298426a8a7709a20fd40ab896304ad29de24b8a7502ae01a44a14a75892a125c1764a7387a60f6c2684a71812a0fd403384d894df0b5c38b4a4788f2291a536c3a308a529ae30783e494cf01a40a2894305e1297606e845494b7019c52a454d83a614842a64a53803a153a4a2c2cb0592037c4a24a4b81b6041251dc1ed0591164619a83308673062c0cc84d485530c3c19c420f841e28ec25282a90b22216a524c57f102916462c884651031164618285a70c3e1b5436486a3085e1fcc404870d0e6221243e38819014e02c4071857f0eaa17fc0c582d5020a1dd402381f111660b32154c20f05522144252820f14961dd42528a3b0c2a10ac11b82a914a6083c42d85910b16212435ac47d0746291426884930922114a2c8ca4b060a) (q (ReplayFast.packedGroup 6 0x185410785cd00921df406b84d5025a1c4c0a380fe825b083c2e680490efa035c39a80b1060e12944e740ff894a083c2e680490efa035c07f812d0c2a10ac14e833906d60cc43c381758522038c4ae412d8f061b9c19a85090ef60a0c54482d50ead03fe06b8615085613540a380d70e6a02c418384a50856185414e80ff139e1c4a07fc33906de16441b840d7825a051c09680ff06c6129403d80d70e260b5c0578a3905f61dec1488a750f061b9c16d8757050609ec4b2807f023626fa06bc12d028e1dfc373878300f603fc096836501ae1d5c16a814d0f11035e141827b01ae01fc05980bd01be242207fc12d094a01ec3c186e701fe1c4c23480af05ae28e417a82fb0ef60a4453a81750eae051c16d417586ce05dc0c7817f0cf201fa07fc12d01fe051e32a879081ff04b403d861508560ce41b3830f0ef6054c17a87830dce1dfc07f87570cb224840a3878d09b6043c0f880e30436162c243412d894a01ec3c1812d0e2602bc16b817504c228e426c82fb0eae0a0c13d836b02fe22ba26cc12d0e2611a416b8a8c85b7129438982d7027a06f43c581b508d210ac30a84d107da0fcc2a985710bfd098603d812d0e2602bc16b836902eb129417a8a38825b01ec215861506720dbc1b5830f02a61dec3bf86e70f061854215833901ae1d5c17a829d01fe1e444d8826081ff0b542528a0d0db61a4c34682a10f12160443040d7850609ec03f80df020a011c10688b3058d01ee1a0879080931734252804900f6035c13e80ff10ea144406b80ff094a185421584d504f20a044c384d905b6142c096865502e9142e0c388ae8a0f11a4393450581d20b2a0baca1d0a0d04b606b8281061a261c1b540ff81ae0a0413c86150856136426a829d067225244c3807f01be1b4407f850b0a0a04240ba8497013204b207fc29d0856185426a80d704fa09e419c8281130e13644a4807f0da2037c53084a501fd2986274893312ef179432546d181be1b3614882ca8a1b1254248864a827b11a436840d781ae129409e850d10ea144650b8a89151e1cea286c0d70a1a185421584d5061a1442283c7310eaa02bc1838a38827b035c2868615085613542528511061a04f432a836f0a0e29a432581ed0d8f1794164451186ce14441b4450d894a0d0419a813d8e621f7416b8a8881af185421584d909aa129419c813d06ce0dbc18686550a1a142c54180d701ff1dd43ee82d51511035e1b7865506ce0bd414e842b01ae0a742158949101203fc02986cd021e038c4bb80270d8d035e0268a55021a043c03280db01ad04f614e842b0c2a0ce44a484d9027a14224a4c00b0066000c01880d7020904f619a8a170682185421584d5094a0a744a48a8301ff1b6c349868d0eaa20640588465152501ee02484a50e7a0c1c058807b139e1c6a03dc4a500921cf4183807b0ebe0b54547407b80f6173402486f10c2a10ac26c84d504ee227c287407b80f61d7c16a84a500922a4439e407b8b9a012403d86f10fbe185421584d909aa298438d813d113e065c0f68945059e22cc07f81d104252986252873d060e02c44e7c2d7147119f64d1861a8ccf1174086814181c61fa203dc0490e7a02c418384a500f61d7c16a8a3880f701ec02486f10c2a10ac26c89cf0b9901ee024873d0162185421584d909aa129414e807b0f920cb40a0871b02a204f43af82d51521054618386f102ee227c1328a0d0db61a4c33e868d0272265402e81b504a105062e6846905ae0aa209ec615009210ac26a850f0b9901ee4dc85cc80931734024813d0642054413e82790502261c03d81410812101c41986550c99050626284a50282199c43ac2d705aa1c42333c8750caa199a43aca0d0db61a4c34688ff015e1c74398872710ea24420a0c19306d6195428585050e1a050403f407b82a20a044c3807b08121f4441986550c1a192252dc0e308b101ee190819302a209e4140898708560a741b586550a161414457807b02822a6c3ee48af915e01fc1488a3d806600d4163414181be05d40a08108930f0d0438688330a1122be3e88a3c82a30c840c9815106cd199e50686db0d261a3447f80af0e6105461908193094a0ccc33382d705aa0dc4286850b14b60bec50686cf0dba1a3c16f82dd0222087c4c3806702a222bc538498782ae095c12880a70b4206d44c34a5b866a1f4437787190eba296c284466786660c840c984a50cce0bec50686cf0db61b74349868f0d1a0b7c47f8111014e02bc0ab806714c229c639186df0a1129861b8850b115f043c084803101c620842844667866a0d043ee413d8092199c09e87e50de217344578a0b85aa1d7c4e7c27f031922be3f280490de204f412f88730b9a1294457808b13721f241548a0d08ba1b6c3f486930d1a23fc05384690e36038c08349b986961fca457c6f10fca17340c6ca630fe504f602485cd027a0b5c16a871b0ebe0634287486f80a6043a287c50f08f61fa209ec049027a199a355c2910632052a333c7e50fbe22bc26287f310ea1fa4272864f0b8a1fba154c69f0bfe1fb42bf85810fde1fa43f089cf0ebd0556148814b8c1e08b4175413d80921f943ef88af0b9a1294199813d05ea0c640a781550f92283436786db0dba1a4c347868d05ba23fc150821f015e06d438d82550b5a1fb434f81bd08ba143c3af413d86661f943ef86f1096a) (ReplayFast.packedGroup 6 0x10ac14e812d08560a743d987170f7e083c0578240825b0c8414f833681af03fc1908049031a0d9c06b82610f71035e190836705aa185406b812d0a120d0419e833f00ce197c0ae80b3017a04bc1eb83e307be223c00a85b9135e09440d582550ee904b630a80d706420d9c19983710f5e04b453387be825b0bec2548461141a1b3c36a86dd0d921a3c35182df022227ac053815a81af0c841b38335066e27343d980670cbe051406b80b3017a04b20c6c0ff064206343dc836704c30d04419418d81fe0c840248615031a0dc41b38341066a0cf419f850900ce197c0ae80b3017a04bc1eb83e307be128424f888f002a22cc4c085b9135e149412881ab10b615a42a085ec84ab01344b0418d81fe0c840c68366848f13743274241836a04fa0c6c0ff00920634543423f88ba17fa0c6c141064201e403b865f06aa029c0c687bf0caa0dc20e9c6dd0d1d06362548a3905f61eba0a0c33b0f8d04fe25484610d6904b652a8a3503a60fac00a83e10b7103fe0a087b10de21f9407f808f02a204b439e82550e36136416a875f04ee04fa096c14101fe023c37887e5025a0b5c16a871b0ebe05f44ad412d81fe050437887e5025a1c6c23482a90bfe1fac43982770cf105460478904825b050407f808f0f621bc43f284db02fa1f2403f8291068e054207fc1410f621bc43f280ff025a1cf412a871b09b20b543af827704fe04fe03f80df027d04b607f81410f621bc43f287df025a0b5c16a871b0ebe09dc13f807f01be290448388b3002a0b1c059820d020904fe51f87ee825b04b43e482fb01fe05043d886f10fbe012415487eb0c821c6c23480af0bfe0a8c2b886870d161b2435786d50d4e186421885a106fe14c43f685530492091c4d7815d01320582096c1410f621bc43f2812d05ae0b5438d875f04fe25aa096c7df0f6203fc35587e500920c643788141047e057409183e50236047c0b082910856185414e818d01aa009c09687eb04c2024c1fc824105d6183432d813e84c30a4403f815184ba0b2209fc0930a36147c27a844d059504b602483190fbe1f9437880ff028208fc0b0829d02ba047c215818d01aa009c0a8871b0f621aac09183e5052212a4285813d12ea04b409f418d8fca1bc40a0804906321f7c07f823f02c2142c17340ff82821ec437887e501fe1cf4257818d0f92282c544418d81fe050412f87b10de21f941a4807f09b209fc16a875e81ff1ec40c687eb01fe0b5c16a85910e35092e29281b281ff06343f5836502821ec437887e500921fcc53180ff04fe1c6c122c75f043f11a454640ff8de21f9407f8a62831b0d943e4814104be1bc43f28049095211841548a0d05aa1b543af86c904fe1a8c03f816b13d6029c0ac824b02b5050610f81410e360b5c23487b10de21f9412a873d031a0aa42ff87eb0ae221cc3f987e90fde13940fb85c70c9e17842b4418d82821c6c12a873d043e0b5c3d886f10fca0aa43f581910319087e0a0871b05ae02bc23487b10de21f943ef804908560a7412a873d043e01ac3e482fb11fe17fc343868b0ae21b2435787e90fde1b54353861913e216841bf85310fda154c2908549135e177c121c0e7059501ae14883190d56083c0a8806b04860f9409182e8841f0984122820e84ab0b5c0578307095e28e210fc33302821c6c16b80af08d21ec437887e5009210ac14e832d0f920bec47f85ff0d0a1a1c34586dd0d921abc3f9868f0daa1a9c53182dd0c3227c4033821f0b4214c42c082550fda074c3af432d868e0d2418c807f053f019c06b815182c20574012811f01a905060a087c90f621bc43f28615053a0ce426d82d50ebe0a7c23087eb12ae1fa444f873d065a038c0f684af01620544167429f85aa1d7c14f86f10fca06240be807f03da143c3f480e3059d143e37887e50319136e15489570e690ce63d8833905aa1d7c26d84650cce014c3f044db867205043e487b10a1e0a7e39e84af0162283436d86930d1a26540da84db053d143e19c82d50ebe1ec4287853289b715c416a875f09b60852299c33905aa1d7c0a087c90f621bc43f287df0fd612a450686db0daa1a4c364868d0d461dec29980a70fe61fa449080e3020914ce25482fb0fbe265421988610a6622d43f6477b8fd612a450686d50d921a8c36786dd0d1e0bec3d886f10fca012419982df022227ac053815900ce063239ac73d095e2a2219cc2a90fd61ec419c86418fe61fa43f780e308f6139422a84590bd6178c2e6c91f05a10ce60a082a90fd61ec437887e50092063407fc07900ee0d4c2e6845d08ca0ce43f0864101fd19e62c0875e8b9b17fc2c085918a1e1d7a154c7b108c20aa20a0c7b1052226e40a082ca8a2312bc547450b8c1a1fca26dc1f10fdd136639e84d5895e2a421b2c9b90f6104fe04983f8825b048c18c86f10fca1f7c120812d0fda06f43af827f027d091618c806b0489083e18c820f02c205741288123023e165c06a83e500320fac04a42618632094c4ef8259045208b4034801507ca250c08f861105d908fe18c806b047e01a4130433988ba119428f84170fc10b9e18c80b3017a00544a182db84520baa0a2c31900ce197c12b80b3017a0512122c069048a09864a182ef05d6048c535420f863205744b18250828f08ac0d9412d8b6a16b41f240ff882e145a06bc31902ba0b9c12840498856)))) (q (q (ReplayFast.packedGroup 6 0x83e2c0820e93a30b644e7420f841e1cbc16c883d139f11a42ff49bf85120d04164495d905e004c00480110cfd083e107895d0b021c9416c8669107e1f9c2ff87bb08de0d0441b8911106926ae18f87e6933b0b644e4495d92ba20fa348c81d0d21257632987e6841f26744ae87190e6226ac10785810bfe0b544dc8714841f117453f820f0a0d26e618f871a9357040c39886330c6216842f785f30e561c542bd81bd10ea221c38a86330e461b7c4e982a50e26029c058871b0b6e16bc3878161013226aa4d8c6030c0a1fe2346c68d0ef926be271851a9357019c4a6836c934b17cc4c78630933b257439886530e35265605c80c90cf1263e18f832b0e7908ee0dd823a93030a2415d48d591aa25d6329865710a1235646a87f292db0dec1be85ec92d70b645464965863e0ca43be49639062194c3f1420584ea08124aec2d9043d09363b3824c92b7076c15b424d8012004c0088640823b0c8c49d40d5864a1cca04cc24d127e05840ae8099023a002406a438b8716161c2a4494988f2114a4a1c6030b5618d2348c0090d2124ee1b8836b067e24fa3fcc7e50ff11f7e00487de925306e453e487f815a12ac43f80f68d3323d434c487f8cea21fc4f7492193b2057248fc5b10b56201e3cf8806921306ec29b490581b203d247cc2c9059a05bc478c09701d9236e3dc8a5e9187076c49548b58d5a1b12459c463015a12ac21748af85120ae2432c5670ad609ac174486384ea169420788f890c30e0c29c48238a9a1afa404c1a90bd909ce139805f0475201e0098011001219aa3fcc01300220024338468d8c62181431985b70b5e1f943fc80130d19201605782a29003169450047ff851a072415c47fb851e02e415d47f98c6218cc30186050b6e00223fbc16102ba02e409747f58bce114a3efc0130022197a348c0130d211ece13a85d68f33153c2a583ef07351dfe03b82848ef717142b34761909615ec3b647418bb2178c22146d18b8a149c2cf430d866a0c341b386d1127d1cd613e83668e3b16e412c414b8532052c0084701904611bc39146ff8e6211bc42846fb802a11bc33c46f990ce210237bc73108e2206237ac80f08e21c9a379c6eb0e5211c440846eb88de11ac38f46e78bea148c2f646e385320a5c1ef46dd8bea218a364c1230c22137a361c3f307de111a360c85b03ea196a35ac29106961abe30682ea8d4f183447846a38bea1542177c33700fe046c1774125892e1844092829705e11a6e2ec85e308891a4e2ef85eb088d049630883df024a0a641784125824a0f7a348c0110ccd1a3e1bb84468d1b004433846878b122672296c3190a591a1623589ec8a231614288468388fa279200ac701002919fe38486828cf31b7c33f46738dda19e2338c6f10ce519ae37586708ccf1bec3fd46658dfe19aa330c7070ccd197e37186648cb71c3433046418dca197a2e5c6e70cb5172637a864089b3181426c43a9880a0ea220dc5f308350f9637c83e487fb1bdc2e44379806e0de2133c40504cd0986202826086eb1be42e5402f87fa0dd401743e58de60f92009c01307c9002600483e4802300441f2401590020052341c807002919fe38e80148cf31ecc00a46738fbe0052338c799002919ae3ff80148ccf201400a46658e820052330c8090029197e3b080148cb71dfc00a46418fea00522e5c7f9002917263fb801487bf0f7c00a437986f200521bdc37b00290f561ea801486ef0ddc00a437d86fa00522c8c6910ce1154e34986828a9b1b2434d45418d861b02299c2fd0cc114c600489d08a5b0a444ba40f788be03da288c2d91385143e1be88da89eb118443244f3897a19aa278c4bd0cc9137e19a89be89b716242a644d9883e28621d4c379075110a6148896c88370a3449d43a180a619ca1c3c3ff09bd00fe1b98386805b00b401f403d805a00f2017c02f074106361a5818c883310244c744038bea26921fcc5f113550f861468928874f17e4461439b86ee0e6a02cc03100b10156018805480af00c402b405b8062016a1d2c40308350e76201841881db00cc07640eb806603aa1b2c4090b9107e601a81f883fb00d40fe435594f220d21a4c40709e50ce61bd8428865b0ddc1ce42e98812172a173c37d0a590aa620384f084cf0de41d2426186f20e9a0a2c267146d0506300867e820300c451340ff80620402035c0ff00d605040a285fd142e098425780b10cf90a7e4d18a0c84c3051416a82d70e1e1ce439987550e8e1d041a089210ea207c410982c903a222ca120c3410caa0dba11ac655041f139428c4145942e14443a1414181fe0c341b3812d866a0502088c3a30acd035e1d18a0680d703fc024842b053a0c8406b806b05ae29bc1b38723025a0512035c0d701fe04440358409080e101439184690bfe20cc2b883410c9e20ac2f08566831b1834327406b8222035c07f8321009210ac14e806b06ce0516190833d067e1424033815d02c2026406a812f000e00941f1818c80d7044406b80ff06420124215829d066a01ac1488011001203540b0806712ea183440441118f72035c07f83210092051410787170f5e02bc17d88ff0f8e1a1432a86dd06da1a3c199894d05be019c088815c841f035c07f8321009210ac14e812d06cd051606b80ff0092051453f87170f7e1ebc05784a905f628920c6c23504a1010e0218212828b) (q (ReplayFast.packedGroup 6 0x2b4e10a808b04312afe25688cc94230c1c3f847df852a28422eac52103b2071c1bc856a8a730e0c2ba85d50d7a23d429c47478e8e1f7a503cabf09f5241e2c583a30ad923be3ee83010ea909a6132826903651f463058a068f9b17dc0e688ee8d2b0bf416f420d80260832163c01100120342106c01100120f9414d896c807f08343eb803f0f921a543d782c70e3211bc34f47cb850609ec284807f0ddf037c16746d381c611dc4634695807e1f2416b87af0e320b1e3ec87d50fba07c407186d2848312b418382d7015628e2106c03f0f921a5416b87af0e320664163820d04821f72163c47b0fa908363e886ef050609ec284807f01be2b744838109008e08343e5809b058d1a563e487cd0cae1a523e6c7db0ae613543ec8ad30fa51a563ea87af0fba19a450c403f8f9a1d72000c0010d2a00fa3e6c2d50af61f32570c5c70686192256fc3a314e52b7606f810c95b7043c0b1810a90fb17c443e4ad98a4215262f7854895af063c0bf807e95ab148416089df022125061a0836b06d225dc20c47cd8bfe1f6422e87d50f5e1f7456987d308ca11a423087cd0e321f5c1d180e312812b4e3ee87af0faa17fc22e841d15a61f5c272845308aa0e8c07187cd13861c62569c45d08de272c38c898b0f9925ce2fa89729047208c2eb4ad182e203aa567c4e508a611642f1842501d605bc32546998d3214d24bbc16302ce25da561c18f02fe142456142d387060b4a466c8cd0c352b3600c80250431226e0bd889a959702bc5124ac98c2e232c27d4ac7863622ba4bbc97705952b1614981f505a12b0e49f83689583115c2298171012e03aa515c45908ae28ac2f581730a0923260e7892a89fb12ac45988c909f92afe464842c957b107421f48f791ee14d255dc39f00720ec255cc5270bd900760628445003a042a55bc39113252ad620785830ba92ace2d285d09563181425b8630955f063c556c28306e12aae29a8aa9921e10b2169c0af05a52a9e18f89e8954b0a344a94a9b857a27d4147828d15352a8e290856a953f075c15b4a9d8906111254dc39906ed2a4e05684af13461cfa0d5c26303550b6e14b82da95230a6408f82ec835706ac1184a8f839e0a2c18982b89517009406949478522251a169c2d3037a24524cfc5eb133d2a2621f8a8788862a16013832c950712c427185188d371a6c1f68740931b142416482cb03ee263253ec289059929e6149829506ed29d62fa838f14e2153a539c4e5115529c62ed85e7088929ae2f1845294cf23142e84a0b941616a444186d70c31298630c88c50b9d297e2d181bd146f186444982a0942f117c254861b0daa25e41c1842c941716a448449df84d607e24e8c3830afa14d24cac5a704ea264204cc31b013124ee15d82b7051e0a340ee892f83c2172a283c7510192141a492c739019219ca0bcc0e7084a2492089c11302f204da44ec65513bd1b7e46b85348bfb118c4f5405d8b020172213c427051e17b2283c7510172198202ec05d0bf90d8e140889c80bb017449783630e4902661b583710502253202ec09900ba24bc36f87250e461c6c49d845d08ca29fc283851f0a321c7c273841700fe1c5c1448509059209741b7493b8e4a265439186df13a2169c389831b1275274639186df0c321b544bc88d70e5a1c5c3988727051227941a0850505920c741b782cb03ea07dc38780e70cf201fc25780870116279c21680a706fe282c01549958e461b7c17a82ff0e2624ee49d8716925f27444978a0f08ba11bc41b8835046a20fa497c9d10fcd228606480b90ccd1cfe18088a08dc31b8439f807491d3139450b405d80ba17f63e989d10e31145e29481f50ad1017604c8a370e4a01741b1c71510ea145a02ec71b0e2e0a244ca805d0b46169c1adc72b0e2608ee2fb81dd11d1017638b82890c321b6c36a855312f217f41b1835b063a0c6c3878713095e09d44c8805d14fe1954398405d881609d439186df0e5a0b2c164842d0e621c9c0fa80e701d207dc1bf86550cf201fc394840f0e3e24bc02283c3012a161c02e823b0e5517f630c86d511ae25e428b85fd05121cc439386550682297c39482cb13d6039c0538679056e282e0da81e10a6e1caa4cac2f50e2e0a2417f871306021c3c36f8723141626543988a5f86820b240fa872c93df27bc1b345178e461b7c2ff845d08ca29fc283871f0e621c5c396892f09ca114c28b84590bc6105c0748a631515290617d87969417282c0b04a3785b227443f385ff08de20fc32a88369417019c2848a0a946b11c44064a2786ce141449f4a1d86820b2a505c44904920d9a372c3fb07fe13ea310c28f0ce5083e29085870a95026610787110ee61b9404c82d70eb21d7c3ad85f3063e0a2415c8621134e18cc30186050ae609342d8876e8c4317cc18f8981004a0a242bf85730ec61dbc3b88943039a1484320809d0bda1814310838b04990266107875d0ee61b9450585730ede17bc3af87110ed21dd408180990c621a2c19288910e6622cc3b5875b0eda28661a08910942f11e428c4a07884617b2372c7110ee6282c37282d70eb21d7c33489a68dcb281c3b440998ece1da438886e50206269c3ac880505ea0bdc17c86330eae1ccc2db85af01320dc24d3c5f3134d282e3b9875f0ca61dd2503c9cf0e2127be44e850893cb0d041b549df89ca146a4e9c5250aa1) (ReplayFast.packedGroup 6 0xb543cf87b905120b6439182bb0bba2dae5b58820880b10142038b6d0f71284e2fb8a1296f7101c2048833031a1ee257ac5a70c3120be4178af50c0220ca5b5c405080e2daa57ac7e5105e2bd44194b798be626025bbc405080e296a5bac1cd03c22dce210837a96e3030c15b4b6f8706168c216897b92f6185a435c5f910d52d7e14482bc8e032d7c3804b6d870a20822a3c4470886151c01483bb06592dae071845a96d3073c15b4b67880a10242f0856e96cb03342fc8b02951717cc18f88af151626025afc405080e11745af4b638bf226025b0c0bf16052d6e203840916b52d7e52d882096b70d043264b57905607c43dc4af58ca62bd2557c5f311e527fe1878aaf066e27fa500ca010aea235c35f840f0b9d0d76252861706ba1b52582c7690af620e235ac297063208a45828b570fe61ad43d84b5787ea0cd43e34b4f85aa1e5a593c6f30bfd2c1618c82db0c1a2c14003800f0d812c1614b831905b6183416487c6946707ac51949e1839616d44f04afd8b5a16d40094a998722032c22249af8c5e0fcc31840d58eda1dcc25580d4924b0a2c15d485f896e132446d47f7815e10ba357c581138516ee2c0835d91ae14da12fc13104be1eec1d385f9019a2d6c15d828b0c421ebc0ed81e1005207543bc87c10d261d6c2bb84cd0f8a0bfc505425f8f8e097c2f987c50bee1f0442f85a30b760d743df45bb8952118430b86d512f2235c4f58537014e06d4224435d8be61f142fb87c10b461bb43dc81930caa2c9c1b580990666253419d83450ef216ec04380930f5e1fdc17f8b4f0c321b3c3e181d314121b4212fc1310ff62d6c1ae82bb124a069412f87c707eb0cec357425f82621fec1ae82bb124a1f343e08b050eb6097c0c983f50f7d097e09887fb16b60d7415d8b050eb6032457e8779124a1f343e08b61034a0dc41b5825f050a01dc049808715320fd43df84630b761fdc5a786d10f851fde4d787f688c7131c081863087eb02fc38b857708c62d5c2ff435d82621fec5ad862103b61de40ea875b03c21f04010828b055e1bb43dc8b610f8e2c9c5b1835d16be0fd40b04b638bca19241b5817f08312d863d78b6105fe1f1432987c696c315dc3e3865314161f125afc35d068a04bc0ab4b5d87060e025adc2b705720a344924b5987321a4a218c38308ca10c25abc2d505b21e4c05f871696ab073415f4621851a18825a9c2d90eb52d462d4838316312d3e25a84c511b52cde26584b911b52bf605c81c90ce5018e0c7806302c12976272842514b91a5e59582c9036609941a945918b221a5a519c2970a52070c5194af38c1e165c17949038cd217c425b862c919f0134082419180f206421c0c1bb0701218e00689028b83107446745bb8b760f642e04191806e06421c0c58310c50dce1b9838095870c845614aa58bf22bf2470c46711c12a6e0058af280030dcc0004903801e2a923a2c5f515351b863a286e0914f2c544814531914e14c24c4c47d131117562c485d48cc700343314a21860228824bbc34f12ed2b562c38ad48d0f194c34348e784fe239a467c5f1119d24ee2fb893a871714841c5436386420d8a360c6c10f8d288e16c8b36933f11ec4cf49438bde250a450c0cd11411b4630486d08ef7149c3bd43a9806e0ea2130c03704c121e6419800910f11a0634082a0816302c42558a23054d2d360618b4b83aa0af25a4c08900b12d1e0468054968b0e3c2224b438b5e18ba5a0c4b1097a004a43cc8330026004432d419186ca098420b851d0a2a064443c49ef864227ba59fc1f115452bc61418af080870a0c0214b3d870610c259dc33512030a4416448e783a2010a177c58b03e20e8c177856b050609ec48042ef83e2162c17788e6914f163445342ef8bd207c42c582ee967327fc5578508954716245514b3785ae1d6259ac5ab0c5d24062f48b3280af24040f6827b00ae006c10a48d3962a234a133c03704cd015e03c805712012cce284850500fd2cc6569805704312cbe14881ed068e0b22514c32314512cb616b879293ff0da41b5827b15ad07f60038019159a009c10e854f04ba14840fe48e182f612ac4708953815a27fa487c90f1401198e0078952870b1094073845a87030e041c2866296570b340b782c8965318341a58648964f0dc41b4834315ad2c9614a80ec88db11b42078b1296471d2c19087869643108458f85eb05792c7e0e281d506f52c7632782c508b52c6e222844306fe129458cc5350d6e187a58bc44508860fb41964b15806600d41664b1382f612b427f88cb0c3d0a1e10a8ad3050d2c460f6834d05912c3e10a801b0435254e149895296030a4c4f14afb83e20b32577caef0f560bdc3c74aef85f60bfc3bb4a15813e2bba177cafb0592086c028850882d30a4419a830f05960b240f681e9160209f4141807f05de05a450a8230961b231430b4b0b83b20872584c1c503aa196a479c28d11e52c1e05684af13cd2c1639c87fb05720aec0e2892496070c744c04b01861e2b5c1b34aff87460f1257ec443087e02ec1bb4afb806200d410d4af9866a0da2579c2950a122bca57bc327056d2bce579807e95eb1024203864695e703941654af180a20872577c16901d92bb606084830881233e23988ce95d7138c305864a95d30a4c0fa82cc95cf01640864ae5821200640864ae385260de2169c57d05a5))) (q (q (ReplayFast.packedGroup 6 0x1a2444888830fee101429b84a50c661e42231c4bf0be210742398700840f03bc14e82070caa118c0578469124e17942ec86010c1a182430587c510b2211c38487db12ba0d04272864d0b8e21cc49e889d094a131451282f90ea524f620a83eb07ce01fc49e80e90ab60b42493c655129e0e4e32a85ef0726249c50c84e51222191c1a0834506761f0c29085c511b612cc21187d1094629ee0518126943319543de88450682246457585c507b9249e2f784c3124d118e23185d90bc61804304860b107a211c4ae8b5b08e612f421f44638caa118c4a7c7c51432211a231c65508c60344488862386821eea231c655106a1ef457f887d068216ac57583dd8012004400986648727131c4a742078e1a1f1c42d884910ba148432b867b0bde0f7441f84630eaa0e4c40c8585007629ec31187910372081a53dc67b05ea0c0c46e87908727216c29088490f8e11e42c382c1074605e443286c10b560e4a1eec4bf083a11cc2f683dd1579118e192846294db12bc1838a24915309043a146338b420c8c319476180220024009801481ef22cc45480f68df712ac17c8a248d03087c4a480ef14da1bec2f285d90c021834304860b0d0220dc41a883b0f7620f4348846f04820d043a48a3d0bfe25f4582880d05820e2c0fb8a7b128a0172340ca6d0df618043b089b70d022db453686fb0c021d844db8681109e21542378a458af622da4dbc9b710b11a0653686fb0c161d8430085e301de2b5c42086810de625f440846818b0e1a0423a83a3148a135a3b0cb6714da1bec3068b4115ae212c3b087d7037a2dae17d82a10d12220c40e4b4196ce29b437d860116811bee37d8ad7106d26de42682410ea11bee4db8b6b0df62db656b874d10962b461838a5e8df72dac4db8a6d129203bc56b87bf10961d841a0881d0b46297c30988d705ea0bec18280a70daa1f5c3c486af0c2e17fc54886b51022129422e8ad10df52dae4db80ef16ce2b5c426874d060e160445b8a370de52d9e0778ad7109a210454c86f315192d6e1cc839516af0f94598c01100260dda4dbca6d166226dc5a0c84f10aa2ce62bd89c8936f25242f8895115ae1d344258761015606f415286891106101429b85a1136d2cce008801300121982598ca6d16622b5c4274b3192922b5c3298aff0bea213442087bf0a4210741a089190bda192c2e28295052613ac004801495ff17d426489278b62249a56fc5c512312546329895094db03bc37f8a8c92b314942f6494992b21d7a49ac76b126a25224accaff0fe62a3422e846908e21fbc3f487e715be1f822e0c29112b1034632880d0829311e453640d18be21804272841d08e612fc2e084550f3e18c428c809702920342469c1f511a52bfe3f58afd8ebe2b5e2378a8c95a30e442204ac38c1a2b0a54cc41d0bea0e3c2c3847507460f141df8a99168d172600985c895870a442f64a398d02111425280a7147128de2c38521080625cc0da85a1146d1d1e2548746953700cc01b845694f31dcc53c8816950b250448c4a7990aa0b4c41e4409806600d416743d3906e102441b83d31095298e2e185a114c1119e191877887a7119c1e94191806e139448886470322229a515c4c90ff126de427878906462342494c9b712521d5a417cad108a5188e191882e8b3b16740d94141820605043118741107d27fe260841d0d010dd61ba89fe85df0dd417748fb86ea23ea513c37515f928461ba8b4093df0dd44f747cb86ea1f2a163c375058d08361ba820c82d30dd40b449f986ea2a6a4f8c375166526361ba8b3892f70dd4561494d86ea28aa4a2c37515ad02661ba8098927f0dd44c6491586ea289a08ec375023900261ba800880230dd4008490986ea24fa009c37500250c361ba830c8a130dd4284415186ea0542453c37514c522961ba894c913f0dd44a2489586ea229a443c375113d21ce1ba88948a5b0dd4296433786ea0cda03fc37500fd20ce1ba8872905f18bc46e85a110ae06f42bb89f8905712a45b7482780960e3457f48218f220c1442e481d837a168c29b48058eb61f043dd87e5815e184a3dcc7f1060a1df21e4c045071a104c1e4415594221cf20a5c37502aa052c004896c8d97162c1d186ca8ecf16243b3479f887e009c2214783887e110c4988a848ecf14842ea853116611d1e4bd85fc81270234049821a8e47126c2f64701887e110c053837f12291b7617d8a5e8d0311d436e42f783720bdc103c275040d184e0de85770b46221c1524409914a2012203c5770a6d0e4e1c98ad8880b16942bb8908840f1a0410343dd8886009c53c43d3870627c21bac8330fca0dd4203840916ae20ac3dc8b6707a50f6e13e806a86eb1d9c3dc8b7b0fca10141ba882f0c2a16041ed83dd0c262d6c32a87010bfd10163f28407081220cc1e9c3410c9d0dd61ba85dd16d50dd641783d307ba0b543cf82d90e462db4063840501860dd43dc82890fca18543a38827039a08ec29285bf0a9615441cd83bb16ee20823a3c82f05aa1e7c3dc82890fca16043a382b9158e0bd450587828e8f20bc1e983db07ba0b543cf82d90e462db405f8747018e207425785a30c2e2dfc36a4b6d85aa1e7c3dc8289105e1f942028b6d05ea0c6c3c185a70c321b5446b8b6b0bba0af40da8b8114a2209a5c0c1e1039a0dd25bfc1b516fb235c5284b6b8f720b645b5872296db) (ReplayFast.packedGroup 6 0x11bc1208859108a02844db81690fb20bec37f88151492272a0b4c169006a2cea120c5f501420d0458088450ca618044a88a2915fe192c3a8878d09d602ac0bd830305461a2c4eb80f301b20b2c2f482950cc20e640ec80090b561542113c363014203bc37c82270f7e1b743798240844f1be41b180a101de11bc12088051541032e37682f505f60c1441387af0ef2032c13e81d100d209441168227166e25140b04805900a27b43da482785ea0bec18287af0ef2183419d8a33152219ca120c0a101de07c436e87df04821fda409c5f105ea0c0c318862f0ef216bc42f47f78c2617fa3c1c1f106820b3c01980e911f60b242f285df16021b7420e865312a228a420a864b06de0674275844d01121e0c10984c900120792371c5e903e215ac58780d08d0f10742c485210bea268440987c50dda194c30089510d0e2bfc2f688db09d6136437187f6902707c41a084f10591201636e85f5083a11d41d1838f158211123fbc64b02d629ea37cc7e506c6028407787bd0df207c41a082c90bbe17942f586af0d3e210a3f2c36301421fac3f787e90f6211bc36e856c8ec315e42ff47098c121b9a37fc5f5083a11d41c78a388dbb07c420e84750d9605e41d1858b120e2a6c229856b0ef613ac32185e90a5225b441380088adb27b43f042178bae173c29b826f0b8606d42b68abb042d1abe2c48521134213c42f6468189921d82309c57f0ae6204a278c1f101a22a8a220c1ed00fd0d8e3e387f30142216c424870d05de206407786ff13d90b1e34f8856848317d43b34207899212dc43c40d5884a17b2068c29515c502864a480a10eea1dac3ad834101a2195427289110bc624d4359876281a302843b6846f01a21da410380d480c7032c265806281a302843b680d104821ccc237877512921d6c1a080af027e12a42fe81b5144a25e417a82fb060a1b543ae87570c2e183414884df023610a42d08a3d06c601fa103c0a10ee21dac3b680d104821ccc0778a9901421d8c3b6846f13d90346050876d08de034406ac69f0edd034605089490eea1d6c3b887730ca610543b583410c02192c275824d0eda11bc2f78aff135e1da417a80d5159502864a4868101a202841038655058e012422083410f7a1f0c3dd84e50962118e23186090b8a191a220c0490caa2bac22084e51222183430484630d5e20e2231c4bd08e62844004801106f222aa220c46310690b1e4a48681040e195405080d1058e0d041a187bd0dda1394439851908e62012163c9490d02081c32a80a101a203bc163844109ca244432685e50c1a13c430980af0d5f1b743e9461381de252434080d10142081c16386550882139432689110bca183430984f190a61f042e38a3d10f9110642187e510690b1e32a8aeb01de0a7423184e512221074239864d0c1208d454d87410326110416344638caa2bac3de8845108610541ee861301561d2c0c984f10d5e203a220c5e309ca195423982d30e12171c43944158c122b7a103c0a101a21a044a48857082a081c26087550156184a103c57b037a1f1c103833516d61f7220ac0a110ae03443f2883e840f212442d8473040e10544cd83a301de1bdc458441590f221242398613014e110435783891031081e2bd81bd0c261f1c05380ab08821d541bf820712fd028606886811292118c32a80a10c12182c3fb864506820d141a187bd0dda236c03f887305a610543dd80490a351fde23180a10c1618242f185d90bca0344340894901de0a7448287f700922274348883b0f7628f432a84e50c9a171c439893d0b02147422e88b6913b12f4260847316b60b1c22247f792921a042318655120a139432680a10c16182430685e30bb2179406880ef124e253c057846914da1fdc2e3889d147a25523fbc4e50caa1d443ec819311fe23a43458261102a275c3fb4955924e1954272864d0b8e21f24a7c9270caa1394326883b0f761a442e38a3d127a21cc28d492788e62d6c55e490588c60284305860901a21a041ee892700922412493c0d108c60284306860b0c12178c2ec89490d0203bc4938835015e11a4536874b03260172493cb5b087e208622e8a8c8143252434084630caa0344077829d10420124493891106820282493ca19120b12f441a489d8dda21f6439805c904325243408463043e03bc14e882106821ef4050c7bb083a0282410c6551222192c32487bd108a286441a84e90b8e0e542c085f5047e10fc31985eb147a21ca3fbc03b120a116a384c4530a2a104413040a188e6139422a8a9b0bea19544888341068a0cec1a180eb10e6028411a8a830dce12f41064633897a147c21f84150bd628f403f44f1897a11fc4aa446381a21a042c081490b0213c4231875489e3216c0778307146e1bdc2ff4463909227fc2888818840f185417d88210d561f720a4c9cf107d03463408949040e118c32a80d10f8a21644238709068213944888aeb0c9a178c30485c712ba21cc169814914f10b4e23984f081a31954077829d0c0218cc27280d112220d041a283430f821eec37682d310e601fc3da841708f21472319c6010caa210c50c81bd0af6130c3fb8835015e0a943448883080a14dc31987868fef180432a85f112a221f4318874b0b420bd40558537110a0a8a3edc3a3159d118e4a48681040e217442b8657037a15ec4248463107e02bc23482a50d16)) (q (ReplayFast.packedGroup 6 0x1f82079c2d500b20bdc07987e90f621394071845514ee10743f087e70297161423285fe820f1824305801281e70bdc16a8059035a1fa43d887eb0fda038c2bd81bd02961fc407982a112fe21dc1bf86d50c36272c25284a9095a1f843f38aed0e7903ce3d882f50fca055407987b906960a4435a8a3d113e041c338414b835a1fb40de857b0fd61ec43f482f705aa01640a5897f06fe05d417cc7e705b711842ff41758c02107436985f1088a031405b837901a228b20a5c1ad0fda06f42bd82f705aa01640a587e70fd611840d68a450fd9052e17a86010fd21ec4071841d0be2257c54d84550e021cf417c84eb09920c0c1a5829102ea0b6c0a541ad8a1a1fa43f5805905ee1ec401a87e105aa11844be41898bde14841d18ad50b0e0b043bd81ad03461f4410785b1002500d607183a3131205e42c382c114ee1dec211803503ee07d4277837b00fe0f2400441078a5a02f40208189020d143617b80590fd21ec43f3841d0df617d429080e30da6115406885ed0c1218e4322850d158a227237dc5f5124d0bde050871a80b302843e387310e1a212407180590fe60b1e43081f712150166050873110921f1c071870d0fe601643ba81f10f9628fc3ef82cd0a120a4c02688cf058e196a02cc0a10e62212402c847d10320a9622e82038b0a22da02cc7c701421cc43f9884901c61c3408680590eea28fc026850880b3028439887c70fe621240718ae5021224d441f80a7021a00e438682d50df624f402c88570af606f415286890c6e220c101813f03ce2064485855e80b31f1c050873110921fcc0718ae502120b5437d893d03fe043438688a900b2022c05087310f8e21240718ae5021224d441f810d0072251c3ee870d05ee1e4432b806b10b924f619f899f0a09195e32b811c85ef160416a82f6926b21243e380e30da602dc06886c105991bee05380a10e6221243e380e3128e1f74428894d0746034440c82cd08d61b0405b80b3107e1bec3aa436d83e20db455180d10599249e1cc89928f9707c43e540af8c1602ba286c5f5088a110c2868b5a923b182454a4885910a1012483c4ef00fd24160f887cb043523a62908589149a1fd2454c5210b0e0b04088804f04d601fa228c56f08a2193a44fc60d1521077e1cc81df0d45227605b8378910f10b4217837f014e295c2a74861832a060c03f482b810e0562413c7c10f6a117c3dd481d923a2072402c0e3128d1fde00886788feb042408780e1009a01fa368c18900fd08b611686d08fb7180427282270966130c2e2820c8dff17942f182cb0c8a11522b6c1f10ada01fc2f486dd8b8e09020c8c0e308f6139422c8455083a178c0c846b3910e2962345c60b16b517f60fa856a8afb01fc45385048adb2c54453889e88bf117c4154559809e15622afc04f00fd15660c4810e89fb299c30c43a98706117c216436d808e07c416782cd0dc62b340a8810486cb162429842c7804a084a09fc57d10c1028616b80a0815f13ac32540a1814202bc09f82c70caa0db442287c309ca0d04325864d0bca18241b2436d827e02bc1638655014203bc1b684e506c60ea435987b487a70c1c39c436d8caa0db43de42c7827e0284077870d0f8e216c42482ef0dee0b1c02bc1f10fbe0bbc2c487670baa015c56985df13e10d965888364875311e43ed436d83e20d041b182cf059213a4592436383e20d04363864a827f04fc3f742278c021944323413f8f6202bc05081f10fe6089c3f387e908d2139409f856c854711a451a42278fe6028411385f50fd21fb436e87e108e21a7a120c56f075215a2113c7f3015e02843f484e508e61b7445587e108e20a8c2e285590abe089c12042a383e222e41204227883a11cc272845501ce22ac4d086af06f2182c5088926827f11e42c583a30fea15aa079c29d0dfd02be0508363044e0a8c079883b0f862134057846906822c0409f836d144a12a425588590ea20c940bb436d86822c0409f82f502ee21644db82fb02d21f620bbc6530c022a1209fc00b00061982079c2a3044e0d8c05080ef01e621043df883703e20d0423482cf05921f7c44e80330bbe0bbc408876707a503ce151822706c611bc09f80f30f7602bc51284a5095212ac3e287390ca6180419286310bde2a82079c13f08de0a8c1138363014203bc0f88341059e0b2401985df052a03cc0bb80af144a12a43fb884682ef20d4402869f0ece20e2079c0a103e20d8c151834105921794167803301b204fc237865315c2192c5428171064a23ec03f836f02ee022410981b505421d0c34580ab13ae03ca09fc46f0546089c1b180a105ea22743dd80af06da1f14454813f095217f41828827036a25e43bc80690daa09f4540436d844e02841b182a308de22743dd82f50ca618041b6833b12ce2374550436d8c02194c57086ed0f7a11bc32584dd09de23ec03f836d031e05dc27e8738913b0bd407781f106822cec16782c90066177c2f28295150a194c3ea87f785de1d9c3fb47d5908e0bec3ea487d907a0bec3e942a385461faa402c2c10d3e20e2151c2a30fdd1f9614e86010c1a1bfe3f88a410f911be60058003001a19c2151c2a30f611bce25d84cf11b50a8e3f482a30de50be63e482f90e791bce237856c854702840f882c108de090634f87ec844f089c426846f04821a7c4294241844e0d8c3f287c3109a) (ReplayFast.packedGroup 6 0x168c2078477083a020430c8a6113221b5436b85c304de153446b85410a6a29441bf81b5037e1de404580b10aae1554538821301f6115a058c0b1019615bc55d82128197107423b86ed03de157443084570fea03740628672816307ac4b08abb0add022e23b86ed042e08740f581ef008e218433980b70fe9020606583d28073016402b80a10e2e02bc3ad80170f8a018c37685890a422934430808b0f7e1ef401787b508d6103c2bf80810f7612a401c408b85f6022c19d87ae80731624290802f0f6a1bb430d867d0daa029c2a6897911d210b41bf80390ace170c53085a10b4e136c3bc4039873e113c1d880390209022e17a83050e6a1de2040c05700b21ef40508717015e1d6c01787b50afe1efc20780630dda16242908a4d10c2005c3e28477083a1bec2fa87f5018202dc39c8673060e07ac3a78a631171018e3d880578102005c02c80a1011607c40588341059e102416480e300ae0bbc2f485e50e521cbc395871f0c26018c2d1840f14c2170c22840b1811607c4040801705ee038c3ef82cd0bbe17ac14981ad131200743f587f10fda1f8422f87e68117020400b80af00b2028438887730eda038c3af8341100a0b2c56282cf08121d742f485df0bca17ac14a82c705f6262400e86410ec61da4207846b0952117c30d876f0daa1b644bc86ad110e13ec2ad82468103005c057805901421c9c423876b03e21fa41a08b3b147e2c0420482c90faa036c06f856d0f9617a40d68665032a010c3718241108600842b885c30b4629542058a60802f005c02c87bd01421c5c057875b005e1ed43df840f0afe11ac37686010c2a1ec43298ae110c200f419983450676229447d87af009a0dc417a8323064a1de439c80810f8216940df85370d621aec35c81d3115a1ab416f82a7026a04cc27f4081815e1d6c050871700b21ef401787b508d61624343821d0f7606d4058403d936a241c325402f88fa0e8c029858b01ae1dec1e383e711b613ac4cc401780b21804057803d002e194c1a0891902ee2b842e18409064621841b7826f0f960a14045876b0eda038c1658ac5059e043408285e90bbe0a5418186410ab611f401380250ed21d8c2a7840f0ede24a429c4017807a02bc02c80a10fd2038c079815503e21f7c16685df0bd60a4c4c481ad003a184c3f387eb0ce21f843f684610006005c1c188a70102239c3be840f0b4a1a64017401d81c611dc369801d06f106b62ef85e903e20d942784155815e1d7a079c03d0fd2038c0578a3f0ebd00d623e8034807b016430080af01420a7439387290e221c6c32983411232170c2048a2900ae0bbc389872b0f061c7c2d281bf14021c92017c3af076600bc2c8803c815f05540d680f300b202bc32a80a10f7a1c5c3e284e508f6066411a80490f762a0c2314155835a03cc02c80af0caa02841a08aeb03720554071891108f61bfa0aac0f300b20d0405080af035a195457581b903320dac0aa841505aa211c1ee8a5f108606f441a84d51646169c4c28898837b066432a834115d6105424084f316b617d4570864b09d218ca0dcc655082a0d040ff87270e5e05d427289110c9a179430685c7147a21cc1698725009201720d6c0f300b202bc32a80a1035a1ef438b84e508f60664113851d0a3217141f484b311b506b607980af00b218041c9865505aa02841a089110e4e210c0cc8177037a102432b82f5054222143c3415588120bd40d6836b01c60b1a057c0af05aa05540dc87bf0f8a08b41aa87bb054a297c3e0435585aa0532152c22d05aa28dc152422d8f7a03cc02c82f505f60c1c18287af0e721de419d86b50316227c3398581017a01a40b084a500921eec23b841d166e1bec11687c10b4220720dcc15501e601641a0840906aa038c16582c70bd60c0c4c4858108520b540dc44298b020b5440689cb106d0d5616a858108520d542ff442985aa02bc423842914be210c2c08a3710d217fa214c15501e602bc02c8341081206b407182cb0bd6262440282c7060621f452383c985aa2a32181c0e308ee1b4c57280d08373291c2ff41ad908e1f5418383050e961e1c0c5830c82ab028402c80f30e2e02bc397806305aa160452f872b02aa1c940c4ca7f0bfd055651b8b2680c70d0417a82fb060e0c1438c870f0e26183414886c909be1ad4355889f085228f40ba811b0cf214b44a2890900d6018c39240af81e60b5402c8155035a02bc0dc87bf03121f042bd81bd05421a2444185370bfe168423087bb0be2234420284668313016416a81ff03120a963da846b12f9080619188dc8373016407986530c020b541a080e312320b2c16785eb0aca208450140af835a055402c860101e6194c16a80a10e2e1ca405789190646170c3898581037209d444c86890c6e220c2a08201080a2ad40f3872b05821c7a0d6c15500b203cc329860105aa0bd405781770f7e06b43e0857b054a0b6c3dd42a588ee257c4098738835b0bd42f788dd0c5e18c42d587790de60c0c39c4177868210240bb40af82aa016407986530c020b540508717068210540578175135e17c42f787250e5629fc45841758012004c3fb415580b203cc329860115c20b540ff80a10f7a1c9c42083410b02192c2048a8510c20bd4191836f0f0e0a1444c80770d120aa44418491093210142ff88430bde13d2079c7e901e6028438d847d054a))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc1dc821b03e2082410580950286236416282e684370b3410d8a15105505661c48289162a03342fc82bd001e1f940d183bb069e229c166841d086a15640764023819a0a242fc82bd00520aec193832b062a0bd40a78b6500460cb41eb83e702b204ec379468b888e1c2434585ec8fef07341bd46f38fe21df43f6875f099715ec50544b98fe21df417f87c8829f053c24dc41d16ca1fa20a7c4cb09722d9414485f9029d12361448b4a829f1fe40a787ee8777041c404419f880607340f0837882fb1d7c16c871a829f182455c413b819a2d9414485f913022c4437982bd065604ec0a7817d10660bec0ea81c50886111c0c888d901ca039c0cf848d011e02241dd821b058a07c410582e78cba29a2105c2a909360f8c1734159851205640b089d9064e0b2c1668b15114e068c0f18209041602523f2c1a3034e0b223cfc289059102ae055879e8fb70e9c2b8450d8b5a14323eac7b90f35090e14a82428f73168c236479f941a224c47f478388e629ca3bdc0c90172196a3a7c88f00ce01fa386c8590be61ea2380c8530bee1ea237fc0170f251bf614481cf05711bce1448b148da724c42d88ad885cf0b9c2f6468787ca00443434075903e01d21e8c49d07a11b462fb80c90d93078415f40758ffa1bf403a41ab8b3606aa35dc28913ed1ace30383170c6900de1c785f50b1a075c2a78a750bc2149401b408d8f3e10fc1c48b5680ab0e3c1e283bf011a015400d801914e91ac62f385290d41129e253867c8d5f17e415e4015819e02ec00a46ab811a0e92350c79f15491a66145831510d504fe0da8883027d119e1c7858d1236119c53a469780520dda29ec43f0a7a17b2347c053008e2c5a344c0c303c20af2343c009002625b217bc1c705ed16ee2d185ba806317e401846818bea1aba09ec2d70279035e2c580d68abf0a2c2af46138bea184a0a0c60102810bde14982f68caf0a4c34b40598bf2016226fc5f909bd19162048914899f17d426740cb8bd2032a00ec41d00390db62c4836c83fb17e401b41d983b207f202ec1ff00b9070e00681c280730a4c01c40d788fa035a072c29501c9157e2fb855e88a31484228463389062ada1a3c5f3068d18ae23a898a84bf0c7412f4621832a233a309c52513c113ce27b84f28acb17dc2b243b1897e0ec2031c29100c505060a086688bfb0c7c55743f186362da2011c3f10045173614486208b9316043884033806603a403f4119802200242e440e581ca04640524441836a11022c8c3e30c1e1a82183c1d7060d15c62b881cf038a07542e545718eae076c0e486408adb0a244604565839a25ba2afc31303ba0ae22aec42501ce11522aac40f11c1153614582ea8a730a24464452d8b6e1fe2291c2d70e351436291854a89eb16dc31a44f388de29fc39244f1817e2bda032c0650055137e06388e3056e0aec2f5828d06062adc32d44db8f9a196c26ac0c303c20ada267c38f08062dd42224467818a143a231c28f016a0af2228c58904590bee2fc8b208063031c01882fb0842016615e81d700b1113e5438abc8883029c15b41b991e6238c33381b916e110a60e281d50ce502be05782b6882b0bac20a82f084ab0a5c12a441582d604a21e9c0c312b50f2614c888a876707340f08660876312dc34043938be6161c29089368047008c19643658ad6159c0d189de86ab150c3174347851622ea183c1e1039a1902181cb1700521112018c053008e00c406385f9057a07140eb8b73162d0bee06385f902160af45a68033038a2c7c1bb844485ef07a458085250d2e0b8c0d942df816a036c08542d383e216242ea892c85a3014c1c7858d07890a9e291859e854b12dc51542a181c60a7e08581090112225212ac6070be217b2123c5f5168908d62f580d1140508b62f7854e8387070c109827704fe01fa113c1ed0425085e0e281d5002906f60e281d50ce106e60e281d50ccd06461bd868e82fb05f4368415588121104167413583c2073400a41338bf2265a07dc4cf10f103ce018855e8197176c2948b4b06f902c605a80c30ce102be0ed801481430d2422d408b9256076c0e48981010302d4333406383ee0d1c16840598bf20af40ea8b1680af180c55c40498a5217f201ec01b00520f0a01cc00f11a500de05d80cf12d900be3d680178142005c422885b0e5a1f0c0718039109a139423d845904c200dc0c88655005d00de27280e308f611542f18459006e1944113891104da1acc4534039802e21143e180a10e5a038c42d802f0682201416584090fb2177c2f285eb052a0a4c330801d1076118401c890d007a011c4308653020a216405384a9053d00e600b87c301421cb442280e3005e216c1a082cb0bbe17ac14a8293003a20ec23083c90ee100be3f7801781420a7402c80af002e00e43de87170eb61bb4272847b005e297402b8655033208d428e83e9074a01e414189b50fea0dc419d80630f7601243e2862b0fb5018e0a984bf018a0cc433981eb04a9015e3d88039802e016401c81f100ae139403180e308f62992031c059002e00e402b84e505ee19541b140578072005c02c80a10e4e1fa41a08655147e26d420480df0ad900e600b80af00b20284388876b01c6139423d845908aa17ac2f185cd06821d7a00bc05700b21ef40508717015e1d6c01787b500721f042bc80630f7e11ac00b87c5104e) (q (ReplayFast.packedGroup 6 0xdb61b680068483090400346cb8d96001a368ca77000d1a9e3b3800685df0bbc00346a592e2001a336c989000d198655180068bab175400345c795c2001a088c111000d171643280068b172b540034589927e001a0bcc179000d0e2e1c58006841f083c00345178a2e001a201c403000d0b06160800683ef07dc00341ef83de001a0f5c1eb000d07d60fa800687470e8c003455b8ab6001a2c3c5c7000d15be2e280068a5314a400341f183e2001a2b5c589000d15a62c580068acf161c00345638ade001a2b0c569000d155e2b580068a4f159c00345218ac6001a284c561000d141e2ab80068a07149c00344ff8a42001a204c28b06161a9a006c5f310f5002e2f989a880071bb4006800300161be432d8341081113c6188854706d60a0c19b43f58c020d04329864a87db0cd414882ea87cf1b6430b43bb86462d0a1dcc4a90c350876029821c876b11f444b43b386e20dac1408336800f001c00b87a8875b194c48c424f852e0cd44f141e5849e00840f24359808e2c2a159c41d08ee110a12dc5a70f6508f617f8af484370a2c1fa4007800e1f0a0d7c90f12a5068606782b6812b16ec36a4029847a096c1184007908a13c43968029107611a40d08243012a13c439681af0ee20b6414e80070e0200a441d84690d3d06be3f781a104861e7c14e80070e1a17dc2f985d905121c1c58081ed0cc2086c15985070192007c0d782618596141447d8b01048626ec4de8591025208c41eb871c84371fbc14e80070e1a112415b8751061606be0d787d8834306843f740078fde0684014883b000e0a2415e84f10e5a11a412180958fca19840ea877105b20eca003c7ef000e1f6419a89b3048600943f28660800f13c43968029107611a43f780070a0e0254457831f152621620d7c029107613c439684691525025600387ef004a19840d08242800f13c401487ef001e001c0698131063a06bc1f3402989e21cb43f782890bf200a423a881504361f6404a8859063e0e9c15d80cf0cc223cc2888770843717e43f78289066a26cc18582430fca0aec0678660812b00a4239884d0fde2d943a884ad09e21cb40bd8475102a098422e841d0bf20c0451088cd0db61b6426e866d0d5a0e1422d84ff01b202544e5885b05b20d043b88b010cc2033c2464095902a15e428183ad10a603c405382208053025401480cf017619843f785f905120ae40d7c7e503430d0442d409580521fbc2fc830b063e0c6c15887d910b21e3404a8abd10b6033c05d86610342029c3f78b650ea210742fc84f10e5a0a2441488030e0a0d043cf8b01035e1dc42f683b907e612f4351884d10a606ec10d40958fde0c7c42c82f516ca1d44278872d012a0e241308815115611c426e885b0f0621340bd8abe812b00a406780bb0cc210742fc87ef0512216c1a083b90f3e06bc2f64029883a1fbc5b285f905121c1c4c082bd088a110c18d802907da01b404a80e70d2e0eec42d40958596231c284835706b209841da83b7012915d623b80c7054113c63f7860710b512e605a8a4a876722c41d9885287cf0adc15c828d0a0d0ee6305860916650ea62d185750a690c5600b87970d4a1fb41d4828b06290ea600b87970d4a1fb42fb84f1017e0f9c36887e70fe21f243d883b9051212e415e81cd03c219c406d84a90c2e1b3c0e987e9059610941d446a5802e1e5c27880bf07ce1fc436887e70952185c36a87b111ae0a243f489d1054211f43f044f18da21f9c0ff817d02990f9e3f883e70b4e1df21d4c0a5066622fa09fc4a907521a9409f84f087cf005c3cb82370fe2168c3f685f707cd1b4600b87970fe6008c3d846b3883a1fa2345c0530b16086230ec52113e5037621280dd08ad181e1a086ba8ab312b41714553868223022a3c37106d2065419b453395ca2b9a233c28f01760162168c39107122cc20e3c4670b1a0b444d081c706f114b600b87a28a17142c3be43e587ca004c004801106ee0dec21f43e78efa0c9c49d80c907cd10ce25786170db202b444884328a1716bc29643158bee0c5436883e689371cf418082b4886f0a3449c4435862a1cf21f3c7fb0f9a19c21dec5a709f90ee60ee84f085c7169c184861e856b12bc459897914850abe446861a84e710742f6828d0d410886144896884170b8c132822e835304940a7c0170f2d049601281b5056a0ac415780bb019a082c338873d039a07240d281a9044210dc092814f099212dc3fc86030bd9053e3be814f0f91049637881250a161052110c20b004a02ec33881c9056a0ac415781cd034a1df43f680cd04421f2413987f10d66181c20a82fd87ae0f8c2de42738b4a1cf418482730c310b9e3038630844306d4063820b019a1cf401280bb0ce207340e482b5056208843f6875f0aee1c6c0be85ff117a11bc46a863084e71d7c138c6d50473235c20242218efa053e17e87ed0fe21d7c2dd86d5029d086e0bd84ad05fa16a430e86db11fa154c1398533044209c411c420b817606f2104c1e9038505662fc87db115d053e3f687f10efa16a430c41438fda1df40dd875e827707bc36e4023819a17e40a780230936111a072c1e10fed008e1448b15019a17e415e814f0046073429f869708421a2a011c0cd051217e415e802905760c9c1958b15029e2d94011838902b2078c34b8b1102760bec07284430a8e01fc23a8483077a) (ReplayFast.packedGroup 6 0x1f8c0fd883087f71474416840107f6168c2b985ce86c70d8c267c3cf079a0f2c039807100de147c418444f883a113a1b1c363103d0efe2b381f3105e0e3c20184cf078a0efc0eb81e1018e2d1a328c56709fe25ca1b1c473115619443f180170f3a11cc1d1880b10620d8c4e186590e410d8e3f180170f3a11cc32c872105b21d941b187b68cb30664063850f002a043c25e86aa8cab0e8c38646518afe0e8c40540918a1e0244280451f898e01d228ec0170f3a14743db88310c021f8c4b187fc8a3b0c7c3f1451b898e191a28cc3b10c610f9e2d183e682c705940b140dd88fa037227bc195102502360f9808c890f13dc243448f89ee123a244c4f70911067627b819c89af13dc26b44d389ee134a268c4f709a1145627b865c873b13dc1ce434989ee0d22154c4f70551005628e80148a27146c00a450f8a320052280c515002913a628f8014832f065c00a419b833600520c0c181002906160c28014830f061c00a44e189c2005225ac4b5002912ce2598014896312c400a419983320052239c473002911ee23d801488f311e400a4485890a0052273c5130029105e20b801489cb139c00a44e389d20052265c4e30029131e2728014897b12f400a44c5898a0052261c4c30029104620880148983130400a44bf898e0052240c501002911fe2408014876312fc00a438b8ca200520fdc6550029064e0c9801483e711fc00a41898bde16c41c5408d8bc6180c302808c823f0e8c2ab40f989521b92057c38f0906143a00ac0af023e1fac00b87a5063617e441580170f4a02bc2fc87eb023e0c6c00a81c9115e1efa057c85109961efc3f5886b0eda160441b80f9051228740c487eb023e205405740f990d61db408f83b10c2a0b6416a87290f4a1fac3df8289063602bc3c1818301be0cfc49981fa815f1fac08f831b05120ec430a8913032a200c4c383690ada196450e879f01f207cc057427f84fe09dc03f4789812e1c1a366c27d06360da20acc237063605620b1c1630d991d3619a82910b1d17ee1d18ac08997005c3d243758512038c383423f83ea26fa09ac28d038a0af208fc0170f4a1e241d885a710da06d409a81d71096047c429821796fa1b5208fc0170f4a21b409a8217051e047c41b88330f1104d63c483b10eda04d4184874d06ea1faa09ac3b1002e1e94420872910da1e2428888110b020b64434811f106e00542fc84cb109604d41c78421047e11121bac0170f4a047c41b8b650f7d047e43683b1002e1e943c488410e5211a43f585fb05fe0c243eb874d023e25ac3b6411f8762185410b8375023e102432c45fb90821ca400b87a508d221b42fd869f1096075c54b45fb90da06d41d880170f4a1e242d388410e520b643b681d71096186436a88d70bf521b6420872910da0b643b6886b8f7e1fac43589830b1d21b64358841002e1e943df886d0b0215fc2b9876d1022212c0f887070bee088459582c111e121b6420872910da273c41b486d90d621a400b87a50bf2005415e486b802e1e9414487be90d3005c3d288510f7e07d44df87ea90cb07d40d9486185b222c2420c8410f7d216e2c689d490b317e417d844290a718641d8484190821faa427c1950b11210642780e31081213e00b87a5051228744284621851218844c382ca8dbb15a402986dc909b1794165484589fe17b2299c0df0a6520ee2578b5090670ec417a830910d61d32417c19f0176133a400c1bb100120ae4c087be81bb0e8c06e46c981861b22344c2890d1120a623b82a087631fac3df80170f4a213c18f817710a102362f883b10119071e24181c6904f14a414985ec866f0cdc17645478622151a410c5ef16692076396864a902b037c3c1425d86d609740b1808f00fd204e1418a54882b003c11486b5082920262f889c089e310742f64003800613c21d9c00307650986001826081cb000c0724273800609ca168c00305a11a5e0018696838f000c0e345478006151a1edc00307b51d3e001874e806f000c01b46b180061ac2350c0030d41133e00184ce85f7000c17d419180060642065c00301951be600186f88afb000c2be4803800621823fac0030fe90b1e00182c68ffb000c54246dd80061b721b6c00306d907f600181fc86eb000c1ba42ef80060bba3fbc00311f51fbe00189ee8fb7000c58f47d9800627c23e5c00313191f0e001897a8f67000c4a047a98006251204cc0030131162600185888e8b000c3a2478d800625b208ec00302391e0e001890886ef000c1bb437d80060df21efc00307bd1dc600189168ecf000c436437b80060dea1eac00307a90c36001830c80d7000c0354151800605423a8c003114d1cb600188a48833000c20c433780060cda287c0030a1d01fe001807e8e3b08d40718ae48e1b11d4229470984ea1742050ca0301c611ec050413b905e115a003c13b000d187630e80068d171a2c003419f833e001a369c6d3000d1ac635880068e0f2bec003458f8b1e001a382cb3f000d133e267800688a3114400340cb8196001a169c2d3000d0d961b2800687270e4c003462b8c56001a031c063000d1c06574800680af015c00346f98f96001a01cc039000d00d601a80068de722e400341ad835a001a371c6e3000d1bc651f8006858f0b1c00346ed923a001a1b1c363000d1a0634080068093012400340d781ae001a36ec905000d))) (q (q (ReplayFast.packedGroup 6 0x14ca10cc2190015094e2df8595079e1eea10cc253101a075c2fb84ff0ad6153c1328219076e1982132c1f10f75094e2fb81d709fe15ac2a783ab0f32009c11087ba8093002c27f85f700de1174024839f106a0e8c406848f0afe103c129876903ae15ac30e854f0f3216841bf8359075e09bc41142538bee1e143f3851f0fa6029441e831f03731f3413240a585fe2652024c00b00921da4052848904a6121a052c00b0bee01243b481d70c3a13fc2b5854f07de1c1403786610a4e07bc2ca85c50b7e1a4430a867b084613ac3e8834708b6192c298816f06a206e4247404980161f9c3dd85f70512029424484870b121a242b38195009e012425c8666814b0a242fb83130b121a2430389c501c601dc0fa8667016a10941c2834901490c4e2c0845d141e1c92132c5f711c6135433342578bee0c7458187cd1141094e27f85f703ae216c345846303d6199a0b1c2ff0c31025628783e90029022e261862c80171eec00587d301161f9c19a8af906d6058c20c8b29107d022e00587d306161f9a005c00b107201bc3c2808b0fce0c7c41e823d012a1b520cec2890b1d02560ce87ba811702543f3400b9072022c3f3800b012b188c41f400b80de1e1412987690376002c04a823c80171a7441e883f0cd2002c1c5859512321eea129c36906d6061c3fb419d851208e42c7876881171f9c045808f907e1eec30388348117022c3a487e7107e1eec4f2834109421ea2045c1310fce20fc3dd89e5068225dc1b4808f033901be04585a100de20f434e83290aa5087e2fb81dd041d022e04587e682cb0964129808502c9022e18d808b0f061eec0e48977107d022e2be883d06360c4c3e9836906e2087c199808b0afa20f418d83130fa6186436781d304ae0214396883e84af282412b416582ca09922bec329011617cc2a9c6690c5d022e037883d0d3a16dc2d786910c0a0ca431884b30b6620e43dd8573107a14e43b4808b0a671c942798a0e81170a2441e83290d3a022a037c06f0bee07743dd8ac70fcd14c62fb85e9051e0a3442d866680df20e43f383130fa601bc0da81cf0ed216ec36a8871043f0c043a4821f0f7501be41f87e700de1eea1ebc3a30b250ece1eb83e30b71087e193821e86271f9c3dd833506260ecc1b481630f0514be0c3819b00fd133e2d185bb0daa185a1c5c601071618c44d784ce837320f434e831f03710e8627f81d70bee15ac1d085310f31147e145830b11c61b243e6866684cb099403f451d898e192a270c4b309861fe2267c4b30d21127e41a85c3022104fe00b813f0f5a21240cb828901c622520b9c0770a650486090849f0e621fcc0cc813f802e1eb4424847b099d04360718199021a1c74027898713ed048624f8731002e1f1c3d688490512038c3f98589058e048406180410209048642480170f5a1f1c07182c7099e11dc41f828913ee0cfc402817310321c044e281ff0d82109405a80a506920e1429081210256126422485f703c604fc42b4121824203e447785f7142e215a1a4c49d0691133e3e38289138a038c1508ae5016a1b020b9c7c701c611f434186d1084605cc1a444a183ee1e7a24fc2d9151a04de234883f026e11bc07786f7077e00ba09bc46908de117407780170f8e1eb437b883f1092215c2fc841d07461c3427081370d4209cc3588abd03ea0b442cc8562826f168c2fc84a50c2e1b542dd8239036a1e4456387f281530454054813689330c743fd4409851217b2200c4dd07ff107432a43fb863e0ada139c6b104e50dce06d8a7c806b00d41b943d18e0a07c43ef8266879f07c437943cd8afe1d8a1e5c19b130d0d8e18f88ae86af01f43bf422b954e1f9a112c0170eb104be35a87ef06ce0cfc4c3806704a208ac2dc83d707e604ba10fc7c303930dac1b8833f0f0501d605c80c9017e1df4193871b0ce201d43af87cd0fda05f40a5412f825e05720a5c577139d051e24c872281f3127c25085ec80eb1df419380b9019219c403a80f90f9a1fb207cc3270a5e1ad414681c90a5207ac0a381b3044a1fcc3f487b10e0e2cac2be827f04121d3c03380890b720f5c1f9892080eb1df405c80c907c219c2039c41703360052038c289038a07a45808b2b130e1fdc028821280df2b1c18d85d90ff900d61b1881b0a3a20b401a882502960fec2d185730d7a1b1400b888d0d5a1e74037881f01f2186426784010f6e0bd41c182890572202c2ee821e80df0d8c40d83cf079a0f2c039807100de1174234846500ea1c8440583a306ae296c3db435786c6206c23084ce843f0e8c23c8452829700d441281b50a3a20b41fd85a30ae61af447a8536806b00d4405821f06ae1d941b1814b10350d5e01a80170f3a17dc1b184ff0ad6075c3cc854f004e08843db421f8f6e1f8c00b879d042a1d9416c8721106208fc1e84215851215ac0eb89e90b1e07c41ab8214806b00d43b287e3079e0f341e5807300e201bc03a82ef0f6d00d601a872105b20d8c10f881a806b00d440f43fd8bee075c23143d185aa1e743f185f70512154c34483fc806b20c401a87b686c70d8c28e882d079e0f341e5807300e201bc1ff80170f3a20c403a87b7083a008c37084ad0a3e202c23a83a30cda05e4386872107a211bc0bd88cd0fc60c0420487ce8a3f0a243f1860706821c842c785110ec9100628e882d0b4623dc1fd436386c6) (ReplayFast.packedGroup 6 0x8f438a42ad82fa17fa085c1091692042a092c38b0fda053c31386250c5217c418a80bb019e049415686710aca274c21d84390a790c562f887b10512092c22383150a7e0af218ac5f10812092e14485e7083a108420f80e50aa22d6c1c783990ece099c0fa831504950e7e14787668717189431480170f2e0e7c3d885f111aa0a2403d838b0fc21acc22385ed06fe0e043af87070196039c3f4439f802e1e5c31280c70176033c33885730e3617c41c8817d0f6207f441343918bfe11bc46a438b94361fa21c2ca6f165a1c521bac60310410db600387ba86c707bc109407b80f61de21b0c5f303fe0fec15d828f0ae108562f085030c5e26bc2de4003842a000a1afc1ef145d0d4623c84c70a3a01cc39643498bf20e44067844482db12740b682a884cb14bc28784e909c60992195c41d08e6110a194c1d708050c562cd856284bb149414b85ec826f0c7c5bc410d8cf60ca203dc10d00f503ce07983b4821b04dc3be845d08d21184086421784ba0da203dc0170eee01ec1448351069225ac3ab41378efa005c3bb878506561e2c09b81b5062a2d8c17a831f0f1e168c10b8618862b01ec00b87770f0a0ac43f28314826f0d243ab8785002e1ddc2fc877d04562d7c3c780c7019e02ec38985cb05b21a7c11f813686570d243ab8785002e1ddc1af8781071e0d84195840286c316042fc84210176111422e8483141e1c4a1afc3490eae01ec00b8777051214441a8c71313ee1e1a1a4c0170eee0a242c7807b80f61df216fc1f10ad20b7a0d6c1f1035a0b221a3c97505a50cfe3fb8312866711cc55e432d81da285403e8a1e83fb107421085f905121f6c15e80c70cc607f2195c1cd125d097e2b4825e81071494041410d88ca1c4c3c3810d0f010ca62f78844862b0e9c06785ca8243048442e431383f614bc1b742e98a5616742f642df867e261c3fb8a30858703e4251429f8b8613f213bc5b10b560042120c2890812051c2258338844f099c2b14211851211ec15041c585120a7a068c1c501a107960f887de838b001c1ba814e832f0a24383412b8b8204aa068c0070fd102862fc8b5e810309dc11340798bf21232027c33f0ddd013624882a8800f07c437c80070426011c026858905120a5414980170cd5001e37c8007009a08443718588800f07c40038079009e0a242c78081038a07544e283410141013e027858f068200ba050c76706fa0ba4120404f800e065403b85eb052a0a4c02780e30de204141a0802501a20f7c050404f85260a542f48007032a01e40f88241009e0d0416182e9020a00943b3404f8bd207c4120829505261a5c003819500f2013c37c86dd0de226d41b381e514aa065c08780250ece0f54174839d03f5065e07e84e7090e0e741f48692800f16244c385e905121bc406f80e300fe001c0174185832e061403f42dd88420dea169c5f10a31099620b807e84c30e94280425f8a5207ac08f42578be218c2129c0c307f5093e242886e847b1c9438c86990e1d088e18a873c84330c2c21a421584f6200a0f9c4ff0a95074e0298483021d068605d80cf07a905a614487550682163a09dc793025f097c39c41178b5227ea06ac28f01a9045647183d30ffe196a07dc5eb051e04ea04fc4bb01f5020e2c6891a80e317e4002800f01761a8422381f3065900d63e3828904321fcc01a8b6504a60c7441f85f30bee1f2c0b4885d10ae1f7404f84490ef602e43318071160207a408a881906be0d8410983830af2020c44086df0daa04bc12b409f8fe61f1c01a825302d21f742fb88570be621740da81cf0f2216a410b8162806b1fcc3e3811710ba00d4185809f0bb226cc4c08947012e2c2204fc7c705120cd418589e9043226ec12782c903da251c50a809f1612196c130801f056d045e3f987c7051208642f981a1063e2a2c3c48980806b1fcc3aa87dd11de00d208ac98714761f6201ac2650f2208f436a88d70d9e074c2d387c705121c2c10a858f10ae0ccc2b98a51036e212434a82dd0a6a0bbc08b8115044600d440c42658f8e0a2410c873103fe056411d83f1107e215c05384af08d2168c4f341a1863e17e41d388f31612068432d425782c61e42129c31d093223cc584877b089108ae2f9836284331f1c0f889c71091020605a80db0c4101be2f883b10c59013e1b680db05a5002e005804f04ae1f9a027c06f101a013c392800b0f7614443b482150fcd013e41a804f001611ec3dd85f705121a244e282a103ea0202037c00b09fe17dc037856704321da40eb85310c3a153c1f7822b04a508660378785001617dc10c85a10b4e20f433d82de8433002c3a48219107a062433d804f0bee099425986910b560b7e4d5862e84cb002c33d89a70fcd0866005806f0f0a0c2410c86bd111a186210cc58104ea17442e184ff0ace044441a404f801613fc2fb806f0f0a08643b482750b02013c41e85a704ca20342b382df0e92156436b8541093e174216fc7e70016095e12b87ba84cb169c2c08275081e175c35e888d0ab214443a487e70e4a2d843dd404f809e002c27f85f70cf626ac31889af0d22124c20487ba809f002c2fb83d907c6013c41e867b0b5618b4317832b09a5013e10c87690b0201bc3c282750092002c2fb85a704ca1f9c28f87d3014a0bfc20787bb09fa203414485890d12170c2b3804f0a2e0b7c33342658b02)) (q (ReplayFast.packedGroup 6 0x2c415d441b851e02ec20d43f18be20fc2246c3770a9d1226049833f0aa10eee30183ba882f12f43fc40758e7e01d439e4237882e152a100c3ef07e610fa03dc20100f5051611b8144865b08dc19642fd846e0bf2092c2370249085611b82148103020403d444b846e2bba224c4f500f5045608a807a83bf077c03d416582ca01ea1abc23706ad0f4e1e9807a882b105403d427f84fe01ea0e4c1c900f505660ac807a888b1b3403d43bb877601ea1c9c39300f5082e11b820a888708dc4444209841201ea21bc43700f5050e11b814288771bf403d44398a1a01ea0d5c237035510d62af807a885b14e403d41c3838601ea20dca1300f5105e513807a8827184c03d43f5919201ea143c237050d0f9e547807a847708ec03d43db8e6a01ea1e3c78300f50c36186807a80d701ac03d43c5883601ea1e1c8df00f5019e033807a8493092403d427984f201ea036c23700d90f0611b85be872f16b403d438d846e16f2034c06900f508a6114807a84fb09f403d41e3846e078a142c237050908c611b8230846708dc119435b8b6a01ea12cc25900f50cbe11b832e866308dc198433f8b6601ea0e8c1d100f5076e0ed807a839f073c03d4281850201ea190c32100f50c6618c807a864f0c9c03d431b863601ea16fc1fb098e11e41d18a6b06a1098e0fd834116220cfc534425187b601ea120c4c110b1080633d8200830701f40c187f48007000c2a3423d84a201ea0eec377088906e63d880d10ebd06361db871482ef06e447187cd02560e641bb40af8bea179c31980ae82eb002c3d0412b8bea031c4fa80e5088903fe1468b54814b008c38b409984ea2aca01ec06513720264334873100ca17cc3178631007a165438d89190e2d02664ba871a80cb005c38a404585be06b201ec4b3098605d2011c7270e62005c38a80270e3e00f402284dd098e11ac20780650e5e026439280230bf210743878ac3095a1c6427d88cb1441026620780170e2a12a422f8a0715921cac1bf85a10b4e17dc2a8809383ba01ea032c731002e1c5438d831f02ed0116398804506821c6a024c5f909e101163988049031a193c32687190bb21804022872f002e1c54144858f0e22009c38f87270e6210d42078515014a08fc03d82430cf2076c5634049802e1c54144858f0e22009c38f87270e6210d42e185870092103c38d83f50fb21cbc04986bd111a019403d85a7014a156430b84a90479019639380170e2a090c398823f0cf20a242c78711086a0c6c0ed8645056e22bc07f80648127173c12d85a306b5012639885870b86005c38a8435008a192c300872f0e3614bc3d9809906260bd403d826f077901160fd871a807b005c38a87270e6200f404985e70bc214842848b1c807b005c38a873101261cc439384eb09de131c2f38027002e1c541448521007a0df40738457091e008c05d812b11b100f639387310a0613ac0ba80270e3e131c207846b09ba13fc39585e70bb601141cb803c808b07c438880270e3e11ac27f872b0bb6005c38a8289086a1c9421d8b5d0e5e230c03d403d802e1c540678447094a132427d872f0d5a0f9a013c7270e620e8c21c826303ee009c2f085e70a061424283803d09de13ac03f8009008a0e341e1403d8d4a0b1432740278872098c0fb80170e2a1cc4393803d0e2210d4024802704820f042ee86a50066011403243c18e4e009c1ff87310872098c024824109e61c9400b8715086a0eb4395843b0e5e0fd438d424183ee0e8c23c86d1058a00cc3278045082e156c1e34027809210e413181f7000a005c38a87310e4e00f43888289086a131c277807f008a0194278872509e60904013872f08761cac1d6c1e10ace2752013c0170e2a10e41d68027026e1c6a1d6c439008a098c398872707460f142ad83ac80cb005c38a85f30bf217dc397872509e61cac25485a30c2e1b544bc88d713d610b42028537014e0dfc03d81b500c9012621c826303ee005c38a87310e4e0e8c21a85d90bc61804304860b0e5e00241c684430222159c3958449098e13bc31c807f008a104c1e0845d08ea10ec0244449802e1c5439383a3086a0ffc229872508ba10ec23c44438c12182c004838d0bc607dc1d1855b0c861a9401980450787104c1e143ad875a1c6a21dc4a90b46185c36a897911ae27ac29b80a7036a2d7a21cc7270876117400b87150e6200f41448435087219e407385ff143a05f221cc0170e2a10e4398443b802e1c54398872702f219e421cc23f0e35098e00b87150e62024e4df871a807b0e8c14481f104be15a413180930fbe2b4c01e8678886b1c9c2b985c90afe1c0c39543e187c201ea041c41d08420b7413385d5010510962fc82b903520aea1f8c3b10c690f5e28185950ac60f5c2b0429b8c0616542cd862f0bbe0baa04dc09b0535087e10f807a8397072c03d437980260024008837880e707ec30584cb00e50df6294837c87d3169c12d88c50c3d0f8e1ea83df09a10b8e2c082e3118a0f3a1ecc309160d0f3e2d385d0876f11c43cd84690f421e8c23787970f5a07ec1a886090c16201c25e89dc823b047403d43b587a207c435343af8952185a19fc4e3067d098e3a882c880e701cc40e422f8d0a203a0a2c145045e098c2b04323864601ea0b4c7390e860e940b48736874b0b5c38780070e710e2e0bb8035005d0c5623988aa847b) (ReplayFast.packedGroup 6 0x41c018408d8bca10942ec808d0692070c3a0869b057a090425881cf0ff2183c19741c38bca10942ec85e1035202ec33881e916020ba40d9826905ca08cc03f8051038500de239841d0642179421285d90bc2016423381a9019e19c40f48b0105d209a4172822706a601fc25e84c70c760242018c0310a461e5c3d8803708ce0884067842505ee19c2018c0af00620a9a19dc1ff0f622d3c2ba817c854f2d3c0dc42278bc617643fc8495151106860d086c281e313fc1df822681bb16ac15340af815e037205bc0b701e10cd62658026864303a42728454863317c42648448842f0a243cf821705950c4e4ba8605134d0c361f783c085bf0c640b442d5898e009a168c0170f4e009c42186070f810abe235820283ab075415b423d863609f411e416182c205a213fc525039a246a132cb6502d1098e063847f0e89098606781e2848f12ec0b441db8bf2107c3028408803f076c18f83610032007c115c3c304fa276c11e417980de16c42d5817880e31f840388026843717d425e89ac81570244130407383ee1582038c47108de11740fd8071098e01cc15180ab043612c425e8118843707ec048850f0e5a14bc2c3864c815718242b7851a80e711bc03884c7043607ec234845d048e01cc2ec85e30c021824229807d094a0de425e84c5107a05d43e9816905ae02aa03ec50108220f9434840718a5a09fc115846f03f601c4258826280e308ac2fc80ef0dea086c23781fb08ba099403e82d5071e0e24157860b0996107c47684a300e2033409342af85aa03bc37a822b055e0b4216ac45d08de07ec07786f504ca08ac2fc843f0bc6171a157c46f03f61bb213fc3410f79086e23781fb0c1a0cec28e822b043614b2131c4bd0dda0f7210dc30b0bf2086c49280bb019e199210dc30b043617e40d289b2848f07ec1a8423f831a1a7a115c4691069088e0c2847b0fe9082e3488465023105e61d8847f0be20f920a4c5df0bd2006c529413984fe074411e411384461d7a085c0cd02d1017e33d8354805b0bd402f875f063e0c6c3b9802d0ec6009c3b5875b0b4e098c303846d0e2100b63af810b005a1da43ad811306921dac0bc8641047e009a089c41d0ed5042e0168769021611cc3b5410b805a1da402f875f063e1dcc185875d02161c44256817b04161b64356876b08ea23ac3b1410b88ee1daa078c0db0215018620e8475048d017e0b4831d0ebd00b617a875f063e0c6c18e830b0ee605a43ae822b0ed6009c0a482df02920eac01380ad08d212bc0bd83b9055e129c46686db0cea23f408981390eb60e1c02f80610512287435480d90cde00b40784149815a11a40a48763004e1dac3ad8263898e07ec1a089bf0c9a09ac2e1831304de169c2bf84fc84571c44103c75f038f009c3b586070eb5068e0da89fd0ae10526255867c82831a3426184b31362142c317413f92ae05a209bc8b509f50306060816882430c840b440dd8bea0e3c0e380b708422a72041c47d01b900be382856b03e213fc34089a10105009e013802e822b13040b4410395ba09fa07fc2750b4e098a04fc40f07d100d62fb80fe804f0b543f98035004e17dc18f88e309b500d601a87750e620b642c0809f0fe627244ba409f8e621fcc01a87750b020b64013867b063e269c1ba82070291009e01a877510ae15ec013881905aa17cc3f9831f0242040c09b81150e620b641c883bb0c6226bc04f887902d221fc259413790ae009c40c812107061fcc16a80350eea04dc1c08974826f00d43ba885703760b540908103004e206423283830fe60c7c2f9857b0c6218bc25285a1155214ea090c2d5107e048439881410f8d04860138819006a14443ba4027806a1dd409088570fe600d43ba831f026e1cc416c8026826f04dc19a883e826f1f1c215813f10ae0c343f980350eea0a24090822b026e009422181e301a6068c4e28848827f215c01a87750f8e048409f8026866b120c26f430d8fe60b542f981150e6200d43ba82d90af61f1c115813707c2076c32d80bb0291045618d811485ab00d409087748327064c0b442638b06293a0a0c5f1051227043f940278af61f1c013883f0bfe048422e80170be205043d68849051209cc20e8057040d04fe16c82d50fe61cc43d680bf026d009e2bd87c70bfe1184234813f004e1bda105c3010c3505a60b48742836306c410541c188e615720cac28d12b104ae1c785f50906031c491812a82d31cf40ca8749067a1cdc0b4873305b21c3c39c80c7051220a43a5416982d21cf20dbc31f068d000629b8535038206dc00041958e7a126c38782630e760e9439b873906160a2c19a8b3b128e16242b681f703ea037c4de81950b2208c4186449b84c61cec3a182d90e7a1ccc3a6873884c71d0c24f875304c61354387849b05b212e226ac73d0e720e9439b84d50ea9098e39c87550e860e9439b828909ce1c3c16c873d04c61cca273c7550e7a0e9439b84d58c0e1d2a06ec56900a6097c06e877089a3030c023810e893f127c1d2898f0e6d0e961d2873c893f1cf426885f3093d13463a5873d02d21ccc39c874305aa0b6439b870f1302238c07180c30e02197a25cc1690e65027627f867b04562604204809d01c9127e39b83a58e860cf616a83a50e650476191811d10060cf413c8368880f168c43886b7080d12761868291109d12664b285f307c2)))) (q (q (ReplayFast.packedGroup 6 0x9a40cec7e909860c520a0c0510e3504fe1148a1508a9028601882d1014204fc46a87f10ae6039c08a81170f2e17e4085832b0fd104fe05081150f621fa416a847303020d24066c32106a102861c480a10fcd02ee1a3850481431fc4081871b08d21ec4018845303ca1f8403e82d70f2e1fa416a84790aba06f42b481f1033a0d24143407d8d3e0b42019c59500f900c601887f111aa05040a7403188a600cc0a785f9039e04fc3d880790142033405d803106fa102209fc03305a2040c09f871a835302ec338413f8ae60ffa081c19708a501d60f682ea80670b4422987e7006607fc028806b83721c6a028c5a3095e02b423489a30c2d00ce3f3845305a201ac0e78327056e110c053832f0f620a340f482c9059a23e45958075069200cc10486d500a225e421887e080d706a43f384530f2e1ec4291813f03ca1f84035848500a6040a0d4c7e708a60b440f285730fc2053c12789cf0e3501d6197807503521f22127c13f017e093a229c4530ebd0a8e1518036801312f40044453829e12ec3d8817d05e712e43f4422984e608a4174845305e512e6144847b0971130e1a684e0828317cc4b2814089770b4425d871b02961f9c2bd83ff8fd20b541ff84c1806e17fa25fc3010f9112ee3f4814f08f61ec414484b9938a0a840fa80b0807b00f4397438984d223541c489a5029d08a61398228835309cc0d444b5862607ec00381870a5e07b448682c90d8e0a541da82d501d9129e1748900830b0c840c244a383f6064c189849586de1fdc1a783550bca163a14bc37106d60d141e341a9852e06a2244c12d06a50a8e1d182a287970f241aa42d185a2005c3d343bd866a0ed20e4c1c90796120a168c7ed05a2215418f82e509110b463f683bd05a21caa1dec7ed077a12540fd449f8626067224dc18f06cd0cde19b811b00fd119e1e48366877b1f043f68313077a06743b7429f853e0d421dec7ed092a119c18d82f50b021fb4189879f03ee14bc209826f09360d442e183bc89370b5442144958fda11bc3e08313033a25ac3b744898f82085e189821689070da41b582790a5d119e23387c088e3066c55644678fda085c18987ec85070a0c1e443fb819e0fea22dc2fd0721115617482ca85d70d241644219843209cc17483ab05d6114e0d582c882df11ec0b7444f86260d4a224c0d10f89110e05f82b685ff1f1417f87ae887f0b541aa429985320a5c33541f389fe07cc1e0834d054e149c18a8266882b162414483e4850b0d4c1b783210509104e18981fb06dd10461ee83e5802e1eaa1eec3130d76211a1c1c2f300ee04a21afc35f100505be16a80148023178c17182a700220de416a845308b611ec1a8816f0ff20c4c075437b902e215441e857908ca0e0c555431585aa0d82151c2d50629077615184650e3d0026258847f018e17e4004801300220dec0ee43d783260c741b843c9868a0d0c03f43c386f2099c2498454877317dc27f8408876b0c4c1aa43ad96a61c5a1d4c9cd0f250bc62f88ab0857b062c1b8419783fe06e2073c0170fd21e5c3d8841d0bf20a2419d875f032e01e40738671037a209c01882bc83cb1fb42d1845f08ca0e0c17880170fd20ea43cb87b10d72235c44886d5167a186405382f504220adc0be81e503790bc63f684650ec10b9e2f882e682bb019c0ae40558e36117401b84690ace1f9c3f483a300a90b7e06082b284530ba41a941a985be08a40d4812305e10eae13982e9004d0a9628182a484031074100844e80af015c15243a5804a078c3388097032d0cbe06480b90ce10ad618482b48303143c048818100fd04c6098832e872304c426943318262135a0b4c1310661034e09880d280db04c40364129826204a2093c131024d055e0ab816882bb05740b4415f82be05a20adc15b02d10c9e1938168830306040b44389897e05a21c3c4b502d105fe0bf816880cf019c0b4406980d205a205ec0bd02d10326064816882a7054c0b4418f831e05a20c5c18b02d10e062668168861f0c3c0b44325864a05a218ec31d02d102ce0598168817302e40b440bf817e05a2091c12302d1046e08d8168804f193c01343618c8e009a1aac64b004d0d4e324802686a31934013434f89c6009a0fdc1fb004d0d362b78026869713b40134345868a009a1a1c343004d0d261a68026868f0d3c013434189d6009a19ec4ef004d0c862c3802686270d0401343058c7e009a17bc63d004d0ba61a5802685cb194c01342e38c16009a153c609004d09ce306802684d31804013424b8bba092a05bc3091075001600280b6848309d4171423d8b560f5a11bc5810e11089e06883b4842b176c10a41798cf605e204ec31f013905de2fb8176813315dc04c41cb839608da08bc305022d08862f786d2843717e413941a18bf206820fec6110791070e0e7823c80bf151402f41958bee06520d9c5ef091106a614b8414834b13fc1d6416582a2059206ec60301b9041e259831280f3033c03c40cd8bc607f2046c31b07a501c62fb868880b317dc110403788e201c2014c1a5005100c62f284250bc617642f081a9018e033405d80cf0ce21ec443181e91602016417481b3165609a417281070466070c01884130fc200dc3f640598bc207a458082e50cad00de38d816905ea18043dc87f0806317642f2841d08e60c84046805908ce00dc06786710436) (q (ReplayFast.packedGroup 6 0x1ac0c583a90626026208dc2a903560eaa08bcadb0fee0d7a07dc3c902fe0262079c36906e2063c1e440e7863e17f406488e503aa0e7a064c0b901921d9a065c30f025a09cc59789bb0522046c19b87f709350266172832506d501d61c0825680d7062c172832506d60a0c15e405780220b4404c80cb00ae1f840cb871b0aaa1f9c2bc80e71385015e065806b01320044168857300ae1fc40cb871b08de0ad42ff80e70fcd015e134819700ea1f9c00b87970fd217c420e84750436015c152840880af17c420e84750746086c07d805680eb065c38d8569095603cc3cb87b1051207c403a8287037a1f7c3f440f3837e04f2065c0cb002e1e5c4c785f300d602643d88981115e23cc1d240cb81e60b442b9801101321fc438d846f002e1e5c08b87e703ca1f843d887e903e215a412f811f0fbe0cbc06540d786fe035c3da406b80d602643d8842d029d03ce0cb809880d71fc41688011013201ac079846f0ae6045e07385fe81e702643f382d103ca1f8400b80510f2e0c9c3d887e90d9610ea035c1ff00d502663af8099002211bc168857b01de0ab2066c9af0c5e116c31840c1817e260205bc2e9019902660a780b70f620a2404c87e706761fa204cc2d10022030404c8143029e1ec414484ab0e3616945ae87e114a2118435c88910fd211f450282a0816f1c6c0a780f30fce031c3d88289016d03ce16880f30021026638d814f01321ec4144849881e7118445840c18e36026400882d1018217cc4c780bf13021ec2060c71b01e61f9c1c085f101820acc3f440f38af6118445b879681331d7c168809901de00442bd817d1391033609182ec817718ac3cd409981321c6c3d8814f0512031c05bc8290fd1026604c87b08143038c572823513ee02ec1a480f281331f9c00882d102261d7c3f8871b01322d3c05087c905d21aec3f440a188c21cfc18086d5142e25e43f089eb0fd2029c071847d038902663af82d10af60be4008409585922c94167403186420d4a008c0310022025418f81fb04d2026421f852c813300440188095063e080204ac01104d200c40fd809906260f2404a819b0be60dc41408065062a1ef204cc26903f602641a94095840200c2048c16f0f79019631789af0b2a0e3201ec20b040500562b982d0802300c40fd803d00220c4c25a849480231f1401e80310022128c25a8413012209f2008c011007a00c40fd82d1002a0194048852f01420332048c30905a2168c2b98011007a00c40fd836f04de093c3fb4065888a1bfa00ac5a30ae607ec0c9801504de09f43fb834f06a201942e183cf06d61af418e88f5111a058c4a581bf0f2900560c9836e8023045c00a830905a216a40a580310792066c189812d007a07ec2b9847102d21ef4008847b08f211cc005813f016e1c7a01fc03f0f2900560a580310792066c189803d03f60b442b985a30f7a11c417a831b002211ec2398385030e08fa008c091012a0054252840b0c3e1b5c2a085cf0b8600441b04117829600c41e4803d068a0d0c18981fb05a207243fb85730f7a11c41eb8153070a045c11f415388f6088c0a98180839300c40fd803d07920484238418784a21eea0a5c0310626028616a87bc81330dac1b48187083101960fd827306a900f601881fb007a028404c87c5076a0b8c153895d06260d442e18773064214bc04a884705a2169413a857b00ca11e423986bd102e20f447a8800814300f416a8846813300f401881fb0132040c1f24099807a1f12032c5d308160054289847908e612941bd403d806207ec01e875b044a00b410b403d85a200f401881bb0b5207ec00b85bb0daa1afc0b180990b8601941a98273080e1e5417a82170f5d01962d481bb0b761b540b1812d06261eba01ec03d006207ec3ad8103044900f601e82d905a215ec01881fb00ca040c00b8079876e17fa032c2d1007a0b6401881fb00ca01e40ba869f05461ef203cc2d90295019616c82d115a201e201ec03100ca00f420887c480cb029401881fb033201943ad831306d600b4112406581420b4403281bb006206640fd836b05ea101a050c2d100ca06ec018812d06260bfc2034065806207ec0508065007a1f140cc831306de0a0420a40a183f61d6c388831303320282032c03103f6072438b810300c9072601882d10382082410081c1033215ec0fd85a304520ea40e4841305ea09bc1e3824f869e0a7a114c1c1033207ec568879308260a041e38589069e17941da4209806207040fd81210906080618986fe83d30a9c1a6835283830c6c0fd8199052d06e618582730a9905460fd819906260dbc1b5816906ae09cc148894704520ef406d812882830f241424009818e11fc15380090e81040e18d82168143104c1e3834f01be21341da40798062064c09081fb052d00ce19384428063114c168803102061c6c3d880a1006623543f885a9027e1f9c03c87e8827f11a41ec403380620504215813f04d20ec42f8806f05fa1fa416a8473062a00cc100413f828202843d8803108a604fc03cc2d50382053c03c8289084a19c409882e9160104fe0a080a10f62040c01880170f2e0a24212813f0261050605087b1020600c422982d10fce05043f882690fd20b5418a835504da0d1c03f80170f2e17cc0dc862d0b2a0e340f883eb0fbe144c0de808902a2084a0dcc2d1020602843f381410fe2) (ReplayFast.packedGroup 6 0x11b43ad83290f690076000831b127600fc11d4005800e11dc31580e3000a1c0400e4015802a1d6a00fc17f031e261c250807e803704ec3d8401985b21c5a00ac5fd063e1eec1d3842907f619ca008c31105cd0006168801100360064000400d85c60d041aa40018036015c000801f0636003416880150066010e2fc83a70ae20adc15c803f819e1732019c0510ed2127c3dd40158022015c006801f003611bc000831b05a200542d18033053a04ec0ac849f0ed100ce254804a8037015c000801f05a200340088033003602942bd84ad063602342d18043007e012e30b86d512f2235c21784410a6d010e046831b08c200fe2e68133011d006e00680110002007c1688057014a0c6c046803f08be071c13e81cf000e006c3da403f823e17340994033801a000400f805705a200fc2bd85a300660a74011813a80670c6c05f8033031606d4021835d02c1010e033824908cd00fe00f829d00ae04ec011849f038d007e168804301de005c0c68861001a004400f8017008603bc0c6805705a21d6400a85ff165a1d3401f83010faa0bbc296401f802e010c077818d05a215cc50782d100ae00040068043002e048407786150eb209f40268b2d0626032c00f83db02fe063c03f815503da02543ef866b00d2074409c82590102165c1d9804b020216e44ec83f302bd01362b980788087003402b801105a2010c0ff80170e2a01341d483130f4627dc12185df0bd60a4c00e87a108be19b43cd404d8af61a7c16d852d0dfe11ac05d87a08087015c00b81430e29003600882d10086003400cc2d91671003600c800d00ae014c39740438032003402b80830ee500860e7827d063611141b8812d0792059404280890386165c115401f86262c02006c011003e00544ce800104d2015c172831b0be626bc4d3810300220034010839107c21c5c046803191c60f7a010c26900ae0b9400085f3134e0eec081885e803f17cc000805705ca0eec081875b07ea0f9c00f85cc803715a410e401980320f94000805705ca09a419185f107760c641788017100d00661f28019002213cc000805706461bfc011838b144601f200cc05700020b9408e86fe801b0b9409080f3050203ec1e3400180220b4400c800d000209c42ac400180320b44008800d02a60b64000829d00ae04ec01180110032015c000829d02760c4c14482cb063a085c0ff801b031602fc35d85890bb20d9c018808705ee05840ab821900850036008801905a215dc0008057004200343e283dd133a1cba006c0010bf2015c172800c80430084008801905a215dc0008057009a20f4230807500a70f743e2404d8002015c17285f300a500860008057063a01342fc810b13021f141728020809b01340324075941e1cba032c01109e60b4400c8577141e0292026c01903fe000414e8057003617cc1ee813a80630d9c013835702da01340ad400d803207fc0008057002209a4006831f042a26bc03289a7042e0e341a98361068a0d0c0268049051a00c2029c00100ae0044134831f01990086134807480370c740c580bf0576249415b828d03c6006c010810502c2055c021c49713b10066000805700220b4400c8043005a1dcc2d4801500a61c4404c87690bf21d6c189879f16c622bc0fa8260813300b43b583af0e8e1d6c36a80a70626235c15b82430345014e02b8001038e010e16880190b4a010c02b8001093e004402980830612156436c86ad013202a438b846d0f6902a638b87bd0f7611bc200889a813304fc38b4083893e1f12029c04300ae000424f82d10032004400a85a508920c2425680a900a61eec2fc80c705f61ef423b83030d1e060c08787f706c6200a029c083013220d423e80530ad2045c0874083818e030c04188348153117c58c80d70f7902662b481d3100609ec1af404380ae000424f812e8033000402b801105ca09a42f9800d134e0c7c1f98215042e01941c6835306c20d141a1804d01aa00640668049051a1d9c06781d5006307e411e401981ce1d6a000c05700220b4400b8019013200040ff857b05b20ea438a831300621eac18484ad07d2103c3cd87a30cda17ac4fb403185ca09a422785c30b4a08dc35e88f50809000604c8019002e1ba4168805700221d6401887ab0b520c24256861f0db61b5447e88d70086063438a8385162605ec3a6803f002a02a4236840d027e0002021c0170eb204f402b40318132006400b805700220b4417282690b4a04f438a8385062607c42c78b01076a00c416785df0bd60a54335817100fe03b4021844d05de06d401283030f3606bc0ba4099802e0b4402b8011013202dc0a987aa816f0b9413485a504721afc11b85c3089e1e4a04cc01700ae00540a54019802e015c00882d101321eac00c81ff01d21e54139830f02a60b641d4871507da0a444a380b7094e201406f811a82a715ec0dd8239099e1afc12d84f90bfd03a62bd87ab0896282a00cc011002e02643d582d10b52015c3ac8015029604f41c2831303e2032c2c78b010d8e0b3c3ca85df0bd60a54335844b02c61b5429688d70a6e0bbc07481b50f361fdc109804308be006403f87a116360c8422680268297050c0c685fe82871d6409ec0070dfd026600b805700220b941348325002a01d40ba8461027a17fc16c80990e2904f6192875907161bfa091c2730911047e1b687688133))) (q (q (ReplayFast.packedGroup 6 0x9400e80c7063e20241468267056e017c00a4025802e00343d1400380120b9401b82690022015c0a18043015e054c04a800300d6099c09e855700da149c1ce826b09ee0d341e4807f041a0d2c1aa400d80120b94134801100ae050c23b84f1006a0094015807d011a083425b8341001a228c16f84d9068a049a015c037001209a402b81430c5a240c31784c9041a0d340f481b10b3d009601c8009004a050c02b8269083a004423b82e5062204b4015825502460a6c4d7812b049a0abc08c4039802211dc20e80f3001200d4172803704d2015c0578153000601ac09e839d00da13dc1e4800d03d20832012c01108ee10740798009006a00dc012879b08d615fc01c83a90bfd00e6172826902a601ac09e806d073a13dc1e4800d03d2201a01ac31f006900de00480370286012c0a7403780b60022015c057083e07f401580f307bd00ce19a84b10a1d00560a1855713be149a009c0d10023005c0088009002609a402b814311aa0054037828903b600be03e808d0d0d004e0088009004611bc009896b011a01f4134802f02861d640ed824c80270044134802f00ae05a40098797003309a40b1800080270274024401180ae050c01c826900260ec446a82d300de01f40468019053a1ec40088325041a0cd401f835509b205ac01b40198286005402987b0802b09a446a806f05a602dc19a803f06aa1364170816b01461e5c09383248027005c019842b004a0144009801b0bfe1ec400c8014802709a402b814302a6025403a814b023a0234077841f084e004a028c02500660142012c057028604e409a802502ea066c03a82dd06ca04341478116804b04d40b48065016e107c1fc810d004a069c14c809a80b70b9403d404b830e060c025818e807300e43e2405384d206da028c38513da1e6a025c18704d2015c4b281970c6a0ddc21e83c480931d6438a85110f3500e630a8008806f028c093403388ba219c375841d0bf60182004c017001100ae308816c803716041e64013832a0dda004c01b0096014c1448057032205dc00980c700e204cc5af809301060b740008273001204c408940138056050c14481f5006e004c153834d009203c2009c03300ae004c07784bd066600e2019c14300ae0b8c20f840880571c6c01982890286014401b803f0056021416e8001011e0a9c20b4033819e06a2015c0a502860a2401f819100ae016415f813104e600cc17484090842058c16e807900560d3457983ab069e04a2015c7f9065a0fdc031802b04620e0c02d40a582860a2401f810b022a023c21080e50512042c357408f80ae000422382a701dd00de0c88057034200da028c2890286024c028803f014a023c15381630151029607787f9010202920d0c17702f901460c8805105b200da0c8c05702d204d409c819b02ea068404940518512015c0bb8051005a0ae2029c01b00960994144817b00ae0c4c3cf82cb03ea069402980c700e2036c3c683df07aa0644198800880a7127c029858100460b6426041ab8b020a240bd8309095a267404f871e834b015c0b4817503430b7400081a1054e0f02000c3b90001015602a8000834707cc000417982f200020a4c1490001037606e8000833f2d6400040f181e200020cdc27f0001065e20d8000805f00bc00040af815e000204ec09d0001017e02f800080c301840004195832a00020c7c1b300010116022800083130e4c0004187867e0002049c093000101ee03d80008307077c0004181886a00020bfc1cb000105ee11d800082ef089c0004175834a00020b8c1ad000105be13b800082db0974000410d821a00020b4c651000105961ba800082c7092c000416187fa00020afc21f0001056e1d0800082b30d64000415787a20002038c071000105560c4800082a715ac000414b8c3a00020a1c4ff000104f611080008277083c00041398ace000209ac403000104ae2c58000823f0b04000411d88a2000208dc54900010396072800080b301640004117833e0002087c4390001040e18380008203159400040fb845a0002079c6fb000103be5ad800081db221c00040e98f9a0002073c5d50001035e0ec8000819b2a7c00040cb954e000205dc943000102de48f800081531b9c00040a58d46000204cc9e9000102564d08000811f0e5c000408d8b560002044c54f0001021e2a18000810b07840004083839a0002040c35b000101f62d8800080f30e64000407583ae0002034c5f70001019e2f7800080cb0e3c00040578bea0002029c0010bea00b44578051800200b41d3830680971e5c00d804b000217d400287a2809700042fa804b0eb21c540c68a23151901360fd82e30779012e0008045044d006e3e2801b0f61007609580008037000437f801d09fe17d421587170086006c131800908fe07840e6817705ba0aac2f6401b8002031c025812b00360c24256875b0f6a160404f404b80020c6c49d40358002031c2fa842b11c605dc01a82b708ee078433240438002031c27f85f50ad626840eb83fd026a123200ec01d0f8900fe00085f505c60cd4258841f0585007600e87b0806f1a143f0401d8002007407780190dfe00fc1df8037151900fe077801915ad00ce00084ff0bea0a2c13984f0803b04ec00e81fb0dfe00cc3ad8001077e13fc2fa856b03ae153c1ca81f280670c6c021401d80021e4c00e85a70612) (ReplayFast.packedGroup 6 0x2c0078015001a000c033809d04d20a2400c8071003e02d43c681f5138a1fa200fc003000a001c033800b013a09a4000800d001e005400c814316be005c07280d5090d007615c88e301c900663f3802302fa1d7c07b87e0802b00340018067013a1f9c4c780c102fa009c3af400f800a002c0038067013a003c00a401796be071406d80e4802b09a446a87e9023e0e8c21f82d508f20b1422c4011823603ec00a80e4801f003c005800700ce05d40aa81890272001413480010512000c0a1801d0022008400b8317003218b4046801504660394432878c80330c5c033817502aa062409c828904d2050c3138101028a1e3406d842705961a1c18280dc802f019c01280e9006100460068067013a008c0be8afc801f0014005800d000e000c033809d0fce263c060802302fa0912006c0d10021002e0a78005001e0344001800704d2002c017805b001a25d40048017089e0d34026824d007a046200bc00301a200bc02d800d12ea0024134844f069a0134403400d802e09a43d087590f3611842558275081e0b9422783b50b86137409b8ab48017001c17280170031001e0028007003e002c00687f1001a00cc184802900e201a401680a70ce2020c5af403380d2024c0c08b5f097e029c016c0030fce12bc17984610cf900a6144806901b6238c22a8130801b01c414483130d761e7c16581f501b61992005c01f000a001c14480030022002c41e87f10e5e1dcc0bd831308d202b416c82c90596079c06c800d102e161401d80f50cee18dc102400d85120c4c16481f500d205d433f8243108d002e0028007003e0044001800b0fce05f43af800d004f1f840ee897c801b000c3f3800d005204e40348093021e057c04087f905c61fa4211800080170a24001817b004e07ec00585a7005304fc011402780220a2418982cb0f3e07d40148027035500a6034802d00520214457402780060c4c3cf81f505120b2c008806902ea009c014814d05b2008a014c069005a190404b8980804f1c943b485811339007e0038069000a007c05f8981004e084418e87e8804f001c0348005003e02fc4c0831d01a2044a00fc005000e007c00280110ebe16040be80550bfd007e0348003063a007c18988af1302085c0748367010a02e406481fb0052040c1f181b900b90046144806903e205dc02c811f11f1001e0a7800f000a004400b800700061e843d58759095e00bc3cd8585004e00dc0a84027805e1e6c00187a108ca12bc1898143093a1e54180861b0a5a1b5433e80e3048627dc4bc80a7058e1c04167866b0bbe179408281f701da01042ad807f067a009a017c1390042200c0194011800a003c0c58011002e00bc2964011802e00140078035000e000c3d087ab0eb21e6c2548011000a0c4c0c58007000604841b3827905020f1c2c489f9009e037c0b985e5052619ac24380bd067a0414013855b029100be071847b0e022b940178108806b003c0c58005006714b423e80a0801f003c0a7402182860c84039400f800a003c0198017004200d2007c005008a003c00b8035831a2a343ac4033800a003c010c17102ae07c40a9898701ce2b4a007ca2310ea1c52006c5a10b4e057a002c00d000a1bfc00787b08037235413484b3066a143c0c28360802b09a4033842702dd003e4ba831f020e00240b288da801309a4033807d011500163e28009001a1bfc00287b1000607ec0cc81c10016081c2c0812f095e0c241f4840b0121001600486ff001a1ec41d6800303f6002c010800f0f7a001400d400f800607ec00583ad0636006c034800302ea005400780d3086d008600181fb00160eb4010801b803607742ff4021804200143de402182720c740c981fb00d2050c00a828d02fe03e41718335070e05741e5401582be020403481390286024c044810f02ea00541bb837905c6109a004c00d0dfe1ec4004806902a6050c03a808907de07ec01081a315e20f041e481e8805f02cc335401d89260e42009c4230219001609c8069028604ac088800501060d341868088802303fc2d38b0c801b1ec400181430dfe01a4006826905ca0c7c00889a702ca26bc00e8391084e124c248819506aa0f7c1a28175002603ac1d6848f0786115c117401d848e236a006c6ff0006003401787bb0f8a1d6c255801d075a00cc3da8585006a00de184809e806b0c6c0bd83d30b9900ce0348143027205d42e6817b0482170c08887bc805f04bc37f401d800605343dd400d8dfe01a4001814302a601d4004800d01121684279837f003a0c743dd87c508661c5a00ec06901320334074828f01ae0dda00cc26900ce0c944d7826900ce0c940b28631048e201a009c08504a5004618f806702a6032c2fe80cd00ea0a3c06b83770239003603480030286056c0b0807503de07ac044880306ee13440ba80c302b2011c24387f701c20412004c06900ea052a002c14302720e8c1b2813a800700dc00482690022000c00e8013000a05e44ba800c8027002400e8057051200ac00c40058006053c004801d002600dc134801100ae001417283b50552059c03b8140805709a4017401d84d2004402b841f096e209c0868295003a0f7a012c2690c6a02ec03e8686803b03140cf400380061ec2006c00d024a0fc2006c07d011a1fe2001c00900220b94001847f033200cc0bc400380120b94008800d0006)) (q (ReplayFast.packedGroup 2 0x241cd8011002a2354033828904d2000400e80e50562021c1b980170c5a156c2408360802b019c04e84b904d200040018b5f08c602c419c870101fa006a009c0050016001c006826900ce027446a819d001a001c0a1800b000600140338269001e235400482890c5a00ac0098147091602aa006c005000e) (ReplayFast.packedGroup 0 0x140018143000e09a40058001001e0034009807111aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2369363 : (runProg 6 (evenMask 217) (s2369363,get4 s2369363 0) p2369363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h59 h60 h64 h92 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369363 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4090,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R u37 (R u7 Z1974 7) 37),(R u121 Z3132 121)⟩,⟨Z334,Z1222,Z2262,Z3512⟩,⟨Z583,Z1510,Z2462,Z3926⟩,⟨Z788,Z1724,(R u60 (R u56 Z2665 56) 60),Z4005⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4117 u43 43),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1025,(R u121 Z2100 121),Z3186⟩,⟨(R u65 Z427 65),(R (R Z1310 u25 25) u58 58),(R u101 Z2322 101),Z3708⟩,⟨Z632,Z1540,(R u121 Z2516 121),Z3949⟩,⟨Z811,(R (R Z1791 u43 43) u51 51),Z2753,Z4025⟩⟩,⟨⟨⟨Z178,(R Z4140 u43 43),Z178,Z178⟩,Z1106,Z2165,Z3247⟩,⟨Z479,(R Z1340 u92 92),Z2368,Z3829⟩,⟨Z685,Z1586,Z2578,Z3967⟩,⟨Z883,Z1866,(R Z2805 u120 120),(R Z4044 u27 27)⟩⟩,⟨⟨Z264,(R u71 Z1165 71),(R u60 Z2235 60),Z3319⟩,⟨Z526,Z1474,Z2409,Z3897⟩,⟨Z704,Z1642,Z2633,Z3986⟩,⟨Z910,(R u101 Z1899 101),(R u121 Z2939 121),(R Z4067 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4102 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,Z997,(R u101 (R u71 Z2000 71) 101),(R u121 Z3142 121)⟩,⟨(R u71 Z365 71),(R u121 Z1265 121),(R Z2272 u124 124),Z3568⟩,⟨(R Z595 u92 92),Z1520,Z2472,Z3936⟩,⟨Z795,Z1749,Z2677,Z4010⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4122 u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1054,Z2112,Z3200⟩,⟨Z441,(R Z1314 u58 58),Z2341,Z3753⟩,⟨(R Z647 u69 69),Z1544,(R u121 Z2529 121),Z3953⟩,⟨(R u65 Z847 65),Z1817,Z2771,(R Z4029 u51 51)⟩⟩,⟨⟨⟨Z182,(R (R Z4146 u43 43) u63 63),Z182,Z182⟩,Z1114,Z2169,(R Z3259 u123 123)⟩,⟨Z483,(R (R Z1389 u92 92) u123 123),Z2372,Z3861⟩,⟨Z690,Z1591,Z2588,Z3971⟩,⟨Z895,Z1870,(R Z2855 u120 120),(R Z4050 u32 32)⟩⟩,⟨⟨Z290,(R u71 Z1172 71),(R u60 Z2239 60),Z3335⟩,⟨Z538,Z1494,Z2418,Z3903⟩,⟨(R u71 Z742 71),(R Z1654 u92 92),(R Z2642 u123 123),Z3990⟩,⟨Z945,(R u101 Z1933 101),(R u121 Z2943 121),(R (R Z4071 u32 32) u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4107,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1012,Z2048,(R u121 Z3150 121)⟩,⟨(R u71 Z369 71),(R u121 Z1274 121),(R u101 Z2304 101),Z3613⟩,⟨Z599,Z1530,Z2477,Z3940⟩,⟨Z799,Z1753,(R (R Z2698 u120 120) u124 124),(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4130 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1072 u69 69),(R (R Z2141 u41 41) u58 58),Z3207⟩,⟨Z459,Z1331,Z2356,Z3775⟩,⟨Z652,Z1551,Z2553,(R Z3959 u63 63)⟩,⟨(R u65 Z854 65),Z1843,Z2796,(R (R Z4035 u27 27) u32 32)⟩⟩,⟨⟨⟨Z186,(R Z4152 u63 63),Z186,Z186⟩,Z1123,Z2214,Z3293⟩,⟨Z487,(R Z1393 u123 123),Z2376,Z3874⟩,⟨Z696,Z1600,Z2592,(R Z3975 u51 51)⟩,⟨Z902,(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2881 56) u64 64),Z4055⟩⟩,⟨⟨(R u7 Z315 7),Z1183,(R u60 Z2243 60),Z3359⟩,⟨Z568,Z1498,Z2430,(R Z3910 u32 32)⟩,⟨(R u71 Z749 71),(R Z1658 u92 92),Z2647,(R Z3994 u51 51)⟩,⟨Z952,(R u101 Z1938 101),(R u121 Z2978 121),(R Z4077 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4113 u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1020 u92 92),(R Z2058 u120 120),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z418 65),(R u121 Z1280 121),(R u101 Z2313 101),Z3653⟩,⟨Z626,Z1534,Z2484,Z3944⟩,⟨Z803,Z1758,(R u101 Z2740 101),Z4021⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,Z1098,Z2152,Z3240⟩,⟨Z472,(R Z1336 u92 92),Z2362,Z3782⟩,⟨Z678,Z1582,(R (R Z2565 u49 49) u58 58),(R Z3963 u27 27)⟩,⟨Z875,Z1855,(R Z2800 u120 120),(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z190,(R Z4160 u51 51),Z190,Z190⟩,Z1128,(R Z2221 u123 123),(R (R Z3311 u120 120) u124 124)⟩,⟨Z493,(R u60 Z1414 60),Z2380,Z3878⟩,⟨Z700,Z1635,Z2626,Z3981⟩,⟨Z906,(R u101 Z1892 101),(R u121 Z2931 121),(R Z4060 u51 51)⟩⟩,⟨⟨(R u71 Z321 71),Z1210,Z2254,Z3437⟩,⟨Z573,Z1506,Z2446,Z3920⟩,⟨Z759,(R u101 (R u65 Z1698 65) 101),(R u60 Z2661 60),(R Z4000 u27 27)⟩,⟨Z964,Z1957,(R u121 Z2982 121),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4093 u51 51),(R u65 Z19 65),(R u65 Z19 65)⟩,Z994,(R u101 (R u71 Z1988 71) 101),(R u121 Z3136 121)⟩,⟨(R u71 Z361 71),Z1225,Z2264,Z3534⟩,⟨Z585,Z1517,Z2463,Z3928⟩,⟨Z790,Z1726,(R u56 Z2666 56),Z4007⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4119,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1032,(R u121 Z2102 121),Z3187⟩,⟨(R u65 Z430 65),(R (R Z1311 u25 25) u58 58),Z2325,Z3710⟩,⟨Z635,Z1541,(R u121 Z2519 121),Z3950⟩,⟨(R u65 Z840 65),Z1799,(R u56 Z2764 56),(R Z4026 u43 43)⟩⟩,⟨⟨⟨Z179,(R Z4141 u43 43),Z179,Z179⟩,Z1108,Z2166,Z3251⟩,⟨Z480,Z1379,Z2369,Z3830⟩,⟨Z686,Z1588,Z2580,Z3968⟩,⟨Z891,Z1867,Z2806,(R (R Z4045 u27 27) u51 51)⟩⟩,⟨⟨Z284,(R u71 Z1167 71),Z2236,Z3321⟩,⟨Z529,Z1475,Z2411,Z3898⟩,⟨(R u71 Z736 71),Z1647,Z2636,Z3987⟩,⟨Z913,(R u101 Z1901 101),(R u121 Z2940 121),(R Z4068 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,Z2011,(R u121 Z3143 121)⟩,⟨(R u71 Z366 71),(R u121 Z1268 121),(R Z2273 u124 124),Z3569⟩,⟨(R Z596 u92 92),Z1527,Z2473,(R Z3937 u63 63)⟩,⟨Z796,Z1750,Z2683,Z4011⟩⟩,⟨⟨⟨Z87,(R Z4123 u51 51),Z87,Z87⟩,Z1056,Z2117,Z3203⟩,⟨Z452,Z1319,Z2342,Z3759⟩,⟨(R Z649 u69 69),Z1545,(R u121 Z2532 121),Z3954⟩,⟨(R u65 Z849 65),Z1818,Z2784,Z4032⟩⟩,⟨⟨⟨Z183,Z4147,Z183,Z183⟩,Z1116,Z2197,(R Z3260 u123 123)⟩,⟨Z484,(R (R Z1390 u92 92) u123 123),Z2373,Z3866⟩,⟨Z691,Z1592,Z2589,(R Z3972 u43 43)⟩,⟨Z897,(R u37 Z1873 37),(R Z2856 u120 120),Z4052⟩⟩,⟨⟨Z293,(R u71 Z1174 71),(R u60 Z2240 60),Z3337⟩,⟨Z540,Z1495,Z2420,Z3904⟩,⟨(R u71 Z745 71),(R Z1655 u92 92),(R Z2644 u123 123),(R Z3991 u43 43)⟩,⟨Z947,(R u101 Z1934 101),(R u121 Z2944 121),(R Z4072 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4108,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1017 u92 92),Z2050,Z3155⟩,⟨(R u71 Z370 71),(R u121 Z1276 121),(R u101 Z2307 101),Z3620⟩,⟨Z602,Z1531,Z2478,Z3941⟩,⟨Z800,Z1754,(R (R Z2699 u120 120) u124 124),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4131 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1073 u69 69),(R Z2143 u58 58),Z3208⟩,⟨Z467,Z1333,Z2358,Z3776⟩,⟨Z653,Z1553,Z2557,Z3960⟩,⟨Z859,Z1844,Z2797,(R Z4037 u27 27)⟩⟩,⟨⟨⟨Z187,(R Z4153 u51 51),Z187,Z187⟩,Z1124,(R Z2217 u123 123),Z3294⟩,⟨Z488,Z1408,Z2377,Z3875⟩,⟨Z697,Z1603,Z2593,Z3978⟩,⟨Z903,(R u101 Z1889 101),(R u56 Z2882 56),Z4056⟩⟩,⟨⟨(R u7 Z316 7),Z1194,Z2250,Z3384⟩,⟨Z569,Z1499,Z2432,Z3914⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1666 1) 37),(R u60 (R u56 Z2658 56) 60),Z3997⟩,⟨Z954,(R u101 Z1939 101),(R u121 Z2979 121),(R (R Z4078 u32 32) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1021 u92 92),(R Z2060 u120 120),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z421 65),Z1282,(R u101 Z2316 101),Z3654⟩,⟨Z628,Z1537,Z2485,(R Z3945 u32 32)⟩,⟨Z804,Z1760,(R u101 Z2742 101),Z4022⟩⟩,⟨⟨⟨Z161,(R Z4135 u51 51),Z161,Z161⟩,Z1102,Z2158,Z3241⟩,⟨Z476,(R Z1337 u92 92),Z2365,Z3783⟩,⟨Z681,Z1583,(R Z2567 u58 58),Z3964⟩,⟨Z877,Z1858,(R Z2801 u120 120),(R Z4041 u27 27)⟩⟩,⟨⟨⟨Z192,(R (R Z4161 u51 51) u63 63),Z192,Z192⟩,(R u71 Z1158 71),(R Z2222 u123 123),(R (R Z3312 u120 120) u124 124)⟩,⟨Z522,Z1447,Z2381,Z3879⟩,⟨Z701,Z1636,Z2627,(R Z3982 u27 27)⟩,⟨Z907,(R u101 Z1895 101),(R u121 Z2932 121),Z4063⟩⟩,⟨⟨(R u71 Z327 71),Z1213,Z2256,Z3439⟩,⟨Z574,Z1507,(R Z2456 u64 64),Z3922⟩,⟨Z771,(R u101 (R u65 Z1703 65) 101),(R u60 Z2662 60),Z4001⟩,⟨Z966,(R u37 (R u7 Z1962 7) 37),(R u60 (R u59 Z3061 59) 60),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4094 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,(R u101 (R u71 Z1997 71) 101),(R u121 Z3137 121)⟩,⟨(R u71 Z362 71),(R Z1231 u120 120),Z2267,Z3563⟩,⟨(R Z593 u92 92),Z1518,Z2464,(R Z3929 u51 51)⟩,⟨Z791,Z1728,(R u60 Z2667 60),Z4008⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1050,(R u121 Z2106 121),Z3188⟩,⟨Z436,(R (R Z1312 u25 25) u58 58),Z2329,Z3712⟩,⟨Z644,Z1542,(R u121 Z2523 121),Z3951⟩,⟨(R u65 Z843 65),Z1813,(R u56 Z2766 56),Z4027⟩⟩,⟨⟨⟨Z180,(R (R Z4142 u43 43) u51 51),Z180,Z180⟩,Z1112,Z2167,Z3253⟩,⟨Z481,Z1384,Z2370,Z3831⟩,⟨Z687,Z1589,Z2582,Z3969⟩,⟨Z892,Z1868,Z2843,(R Z4048 u27 27)⟩⟩,⟨⟨Z285,(R u71 Z1169 71),(R u60 Z2237 60),Z3331⟩,⟨Z531,Z1477,Z2414,Z3900⟩,⟨(R u71 Z739 71),Z1652,Z2639,Z3988⟩,⟨Z915,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4105,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,(R u56 Z2025 56),(R u121 Z3144 121)⟩,⟨(R u71 Z367 71),(R u121 Z1270 121),(R Z2274 u124 124),Z3570⟩,⟨(R Z597 u92 92),Z1528,Z2475,(R Z3938 u63 63)⟩,⟨Z797,Z1751,Z2689,(R Z4012 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4128,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,(R (R Z2138 u41 41) u58 58),Z3205⟩,⟨Z453,Z1320,Z2345,Z3762⟩,⟨(R Z650 u69 69),Z1549,Z2537,(R Z3955 u51 51)⟩,⟨(R u65 Z851 65),Z1837,Z2786,(R Z4033 u63 63)⟩⟩,⟨⟨⟨Z184,(R Z4148 u51 51),Z184,Z184⟩,Z1118,Z2203,(R Z3262 u123 123)⟩,⟨Z485,(R (R Z1391 u92 92) u123 123),Z2374,Z3868⟩,⟨Z693,Z1597,Z2590,Z3973⟩,⟨Z899,(R u37 Z1879 37),(R u56 Z2871 56),Z4053⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1175 71),Z2241,Z3339⟩,⟨Z541,Z1496,Z2424,(R Z3906 u27 27)⟩,⟨(R u71 Z746 71),Z1656,(R Z2645 u123 123),Z3992⟩,⟨Z948,(R u101 Z1936 101),(R (R u121 Z2945 121) u123 123),(R Z4073 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4109 u51 51),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1018 u92 92),Z2052,Z3158⟩,⟨Z386,(R u121 Z1277 121),(R u101 Z2310 101),Z3632⟩,⟨Z605,Z1532,Z2482,Z3942⟩,⟨Z801,Z1755,(R u101 Z2729 101),Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4132 u43 43),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1075 u69 69),Z2145,Z3209⟩,⟨Z469,Z1334,Z2359,Z3778⟩,⟨Z659,Z1580,(R (R Z2562 u49 49) u58 58),Z3961⟩,⟨Z864,Z1845,Z2798,(R Z4038 u27 27)⟩⟩,⟨⟨⟨Z188,Z4156,Z188,Z188⟩,Z1125,(R Z2219 u123 123),Z3300⟩,⟨Z490,(R u60 Z1409 60),Z2378,Z3876⟩,⟨Z698,Z1605,Z2623,(R Z3979 u63 63)⟩,⟨Z904,(R u101 Z1890 101),(R (R u56 Z2884 56) u64 64),(R Z4057 u43 43)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u56 Z1195 56),Z2251,Z3433⟩,⟨Z570,Z1500,Z2434,Z3916⟩,⟨Z754,(R u37 (R u1 Z1672 1) 37),(R u56 Z2659 56),(R Z3998 u63 63)⟩,⟨Z958,(R u101 Z1940 101),(R u121 Z2980 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1022 u92 92),(R u121 Z2093 121),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z422 65),Z1288,(R u101 Z2317 101),Z3663⟩,⟨Z629,Z1538,Z2486,Z3947⟩,⟨Z806,Z1761,(R u101 Z2746 101),Z4023⟩⟩,⟨⟨⟨Z162,Z4138,Z162,Z162⟩,Z1103,Z2161,Z3245⟩,⟨Z477,(R Z1338 u92 92),Z2366,Z3827⟩,⟨Z682,Z1584,Z2570,(R Z3965 u32 32)⟩,⟨Z879,Z1859,(R Z2802 u120 120),(R (R Z4042 u27 27) u43 43)⟩⟩,⟨⟨⟨Z247,(R Z4167 u63 63),Z247,Z247⟩,(R u71 Z1161 71),Z2223,(R (R Z3316 u120 120) u124 124)⟩,⟨Z523,(R (R Z1469 u25 25) u61 61),Z2382,Z3881⟩,⟨Z702,Z1640,Z2630,Z3983⟩,⟨Z908,(R u101 Z1896 101),(R u121 Z2933 121),(R Z4064 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z1219,Z2258,Z3458⟩,⟨Z576,Z1508,(R Z2458 u64 64),(R Z3923 u43 43)⟩,⟨Z785,(R u101 (R u65 Z1704 65) 101),Z2663,(R Z4002 u32 32)⟩,⟨Z969,(R u37 (R u7 Z1971 7) 37),(R u60 (R u59 Z3062 59) 60),(R Z4087 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,Z996,(R u101 (R u71 Z1999 71) 101),(R u121 Z3138 121)⟩,⟨(R u71 Z363 71),(R Z1232 u120 120),(R Z2270 u124 124),Z3566⟩,⟨Z594,Z1519,Z2465,(R Z3930 u51 51)⟩,⟨Z794,Z1734,Z2676,(R Z4009 u43 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4121,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1051,(R u121 Z2109 121),Z3199⟩,⟨Z440,(R (R Z1313 u25 25) u58 58),Z2335,Z3713⟩,⟨(R Z646 u69 69),Z1543,(R u121 Z2525 121),(R Z3952 u43 43)⟩,⟨(R u65 Z845 65),Z1814,(R u56 Z2768 56),Z4028⟩⟩,⟨⟨⟨Z181,(R Z4145 u43 43),Z181,Z181⟩,Z1113,Z2168,(R Z3258 u123 123)⟩,⟨Z482,(R Z1388 u92 92),Z2371,Z3854⟩,⟨Z688,Z1590,Z2583,Z3970⟩,⟨Z894,Z1869,Z2850,(R (R Z4049 u27 27) u63 63)⟩⟩,⟨⟨Z287,(R u71 Z1171 71),Z2238,Z3333⟩,⟨Z535,Z1487,Z2415,Z3902⟩,⟨(R u71 Z740 71),(R Z1653 u92 92),(R Z2641 u123 123),Z3989⟩,⟨Z917,(R u101 Z1932 101),(R u121 Z2942 121),(R Z4070 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4106 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1006,(R u56 Z2028 56),(R u121 Z3149 121)⟩,⟨(R u71 Z368 71),(R u121 Z1271 121),(R Z2275 u124 124),Z3589⟩,⟨(R Z598 u92 92),Z1529,Z2476,Z3939⟩,⟨Z798,Z1752,(R (R Z2695 u120 120) u124 124),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4129,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1070 u69 69),(R (R Z2140 u41 41) u58 58),Z3206⟩,⟨Z456,Z1322,Z2348,Z3763⟩,⟨(R Z651 u69 69),Z1550,Z2541,Z3958⟩,⟨(R u65 Z853 65),Z1839,Z2788,(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z185,Z4151,Z185,Z185⟩,Z1119,Z2205,(R Z3263 u123 123)⟩,⟨Z486,(R (R Z1392 u92 92) u123 123),Z2375,Z3873⟩,⟨Z694,Z1598,Z2591,Z3974⟩,⟨Z901,(R u37 Z1880 37),(R (R u56 Z2880 56) u64 64),Z4054⟩⟩,⟨⟨(R u7 Z306 7),Z1182,(R u60 Z2242 60),Z3353⟩,⟨Z546,Z1497,Z2427,Z3908⟩,⟨(R u71 Z748 71),(R Z1657 u92 92),(R Z2646 u123 123),Z3993⟩,⟨Z950,(R u101 Z1937 101),(R u121 Z2977 121),(R (R Z4074 u32 32) u51 51)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4112,Z35,Z35⟩,Z1019,Z2055,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z415 65),(R u121 Z1279 121),(R u101 Z2311 101),Z3651⟩,⟨Z609,Z1533,Z2483,(R Z3943 u27 27)⟩,⟨Z802,Z1756,(R u101 Z2736 101),(R Z4019 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4133,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1076,Z2150,Z3210⟩,⟨Z470,(R Z1335 u92 92),Z2361,Z3780⟩,⟨Z675,Z1581,(R (R Z2563 u49 49) u58 58),Z3962⟩,⟨Z871,Z1848,Z2799,(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z189,(R Z4157 u63 63),Z189,Z189⟩,Z1126,(R Z2220 u123 123),Z3306⟩,⟨Z491,(R u60 Z1410 60),Z2379,Z3877⟩,⟨Z699,Z1634,Z2624,Z3980⟩,⟨Z905,(R u101 Z1891 101),(R (R u56 Z2885 56) u64 64),Z4058⟩⟩,⟨⟨(R u71 Z320 71),Z1209,Z2253,Z3436⟩,⟨Z572,Z1505,Z2435,Z3919⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),(R u56 Z2660 56),Z3999⟩,⟨Z961,(R u101 Z1941 101),(R u121 Z2981 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z4116 u43 43),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1023,(R u121 Z2096 121),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z424 65),Z1302,(R u101 Z2320 101),Z3665⟩,⟨Z631,Z1539,Z2487,Z3948⟩,⟨Z809,Z1765,Z2748,Z4024⟩⟩,⟨⟨⟨Z164,(R Z4139 u63 63),Z164,Z164⟩,Z1105,Z2164,Z3246⟩,⟨Z478,Z1339,Z2367,Z3828⟩,⟨Z683,Z1585,Z2577,Z3966⟩,⟨Z882,Z1865,(R Z2803 u120 120),(R Z4043 u27 27)⟩⟩,⟨⟨Z261,(R u71 Z1163 71),Z2234,Z3317⟩,⟨Z525,(R (R Z1470 u25 25) u61 61),(R (R Z2408 u43 43) u63 63),Z3896⟩,⟨Z703,Z1641,Z2632,(R Z3984 u32 32)⟩,⟨Z909,(R u101 Z1898 101),(R u121 Z2934 121),(R Z4066 u32 32)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1220,Z2260,Z3509⟩,⟨Z577,Z1509,(R Z2461 u64 64),(R Z3924 u43 43)⟩,⟨Z787,Z1712,(R u60 (R u56 Z2664 56) 60),Z4004⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188),(R Z4088 u43 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2369363 ok2369363)
