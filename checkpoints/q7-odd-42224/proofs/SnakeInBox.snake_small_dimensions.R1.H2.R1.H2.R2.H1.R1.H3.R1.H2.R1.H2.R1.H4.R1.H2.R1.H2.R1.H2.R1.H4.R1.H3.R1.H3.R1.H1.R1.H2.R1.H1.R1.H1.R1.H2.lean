import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 139652339056726) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 31339772698647) (lf 123709890977949) (lf 3309863)) (node (lf 10537345173) (lf 140200551866527) (lf 127558718357668) (lf 3539301)) (node (lf 12819095703) (lf 1695949) (lf 69826572574823) (lf 126454038577176)) (node (lf 102266259734699) (lf 118761551593620) (lf 139104060407996) (lf 139650460008506))) (node (node (node (lf 9739988966106397196292) (lf 16644964464) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 105016045559963) (lf 53332690001951) (lf 3522875)) (node (lf 1253401) (lf 869299194305052832) (lf 132506789404873) (lf 3359091)) (node (lf 106113677910169) (lf 14832738501) (lf 132507192107241) (lf 125354795368476)) (node (lf 103915728511147) (lf 53332287332377) (lf 8389402689) (lf 14362001475))) (node (node (lf 1302673) (lf 12953559227) (lf 6510338129) (lf 3260747)) (node (lf 972861642219094152) (lf 125907840344261) (lf 109412288176133265261609002) (lf 3539325)) (node (lf 6644097059) (lf 62128917192777) (lf 811059) (lf 131952938975276)) (node (lf 16040583343) (lf 136903762026649) (lf 3514795) (lf 139651399532616))) (node (node (lf 14027071633) (lf 35738356244535) (lf 7181475939) (lf 3473751)) (node (lf 85837127663781805736280076) (lf 99135754527523827993837576) (lf 139104396091627) (lf 16107044871)) (node (lf 11879637157) (lf 6107619411) (lf 1144050660230742198) (lf 16644489270)) (node (lf 16174817457) (lf 14832853147) (lf 3408153) (lf 17046683727)))) (node (node (node (node (lf 4630585349) (lf 16644833376) (lf 4630585349) (lf 4630585349)) (lf 11437260579666835947542) (lf 139103322218709) (lf 3359031)) (node (lf 1237015) (lf 9371810785588751548590) (lf 13208337187768711561254) (lf 3506535)) (node (lf 18144022470681) (lf 1925327) (lf 132507192090855) (lf 139648178307096)) (node (lf 1417261) (lf 12617996333166656897046) (lf 14093884496544365527102) (lf 13893107776))) (node (node (node (lf 13490135177) (lf 17047683198) (lf 13490135177) (lf 13490135177)) (lf 104466155389082) (lf 105785658228184424664121374) (lf 3522881)) (node (lf 48930482233353) (lf 581699) (lf 132506789388489) (lf 3506547)) (node (lf 123705863938201) (lf 15906480269) (lf 132507057660081) (lf 138548935098396)) (node (lf 8707709976289488486564) (lf 136903762043093) (lf 3195139) (lf 2031683))) (node (node (lf 1695919) (lf 12685107357) (lf 123710025212065) (lf 3178833)) (node (lf 32437673631771) (lf 125358017413317) (lf 1941613) (lf 3473791)) (node (lf 55528357404677) (lf 123709085556937) (lf 8389566549) (lf 102266795671606)) (node (lf 35737416605713) (lf 136903761928345) (lf 3293449) (lf 14362992726))) (node (node (lf 1269909) (lf 69823350956087) (lf 107598678076773038304280644) (lf 3211615)) (node (lf 8117288054694580748428) (lf 119310502109321) (lf 139104396091621) (lf 94568200896536)) (node (lf 11879620745) (lf 102762974726248130400632900) (lf 8389615723) (lf 12482797626)) (node (lf 3959873587) (lf 51133398294557) (lf 3522841) (lf 125358553464916)))) (node (node (node (node (lf 188423) (lf 131956697071716) (lf 188423) (lf 188423)) (lf 104465886920854) (lf 139103053717709) (lf 3506487)) (node (lf 10256777031044749778950) (lf 4362592313) (lf 1071984270166769830) (lf 3539307)) (node (lf 35736342732825) (lf 7315529805) (lf 140203907735727) (lf 105563585773596)) (node (lf 59926403964965) (lf 1777753) (lf 8523849841) (lf 125357211287616))) (node (node (lf 24740957888517) (lf 68723839311931) (lf 140202833862871) (lf 3375433)) (node (lf 84628054252200188107210760) (lf 55530505183301) (lf 15638241481) (lf 3187075)) (node (lf 123705863905425) (lf 909391) (lf 1085498367650955440) (lf 105564659515436)) (node (lf 11879702699) (lf 136903762043081) (lf 3285391) (lf 116561655005256))) (node (node (lf 2214731785) (lf 16980123837) (lf 123709890896033) (lf 3391829)) (node (lf 120409073901723) (lf 98531217785703672605851654) (lf 68727060930661) (lf 10469212167)) (node (lf 30239724199971) (lf 123709085524113) (lf 2040023) (lf 12214460470)) (node (lf 12953460911) (lf 9150593986187843141784) (lf 3260687) (lf 15302516836))) (node (node (lf 46731190542357) (lf 106115691405487) (lf 107598678076771388835266596) (lf 3408225)) (node (lf 6375596059) (lf 8560226109437932765320) (lf 139104396091565) (lf 10201096216)) (node (lf 1044931881714614408) (lf 102762974726246480931749908) (lf 8255266875) (lf 116560715481146)) (node (lf 12617810068) (lf 53332555702301) (lf 3473693) (lf 138552693194836)))) (node (node (node (node (lf 13745036271621) (lf 131956831289446) (lf 13745036271621) (lf 13745036271621)) (lf 94902964506261946789871642) (lf 9298154428528259072156) (lf 3391803)) (node (lf 14429659287) (lf 106115691421857) (lf 62129454243913) (lf 3408241)) (node (lf 35736342700049) (lf 100344827939109294114897932) (lf 9372022478413690945710) (lf 13892812828)) (node (lf 90671650296583557193433100) (lf 53332287348809) (lf 8523751489) (lf 138551351017536))) (node (node (lf 647185) (lf 35738221912093) (lf 9371950412022486253726) (lf 3490121)) (node (lf 119307280490633) (lf 55531042086981) (lf 16712016073) (lf 3416479)) (node (lf 8264866511433774596240) (lf 1958095) (lf 958515) (lf 117659287601196)) (node (lf 11745452199) (lf 136904298930389) (lf 3424517) (lf 126457259802696))) (node (node (lf 10805715085) (lf 16980091053) (lf 1013431976714698912) (lf 3539285)) (node (lf 51129237069845) (lf 1646665) (lf 68726792429613) (lf 14227767303)) (node (lf 10847144907794593103878) (lf 8855378520966094717072) (lf 2089143) (lf 123157516910646)) (node (lf 16174686381) (lf 8255168603) (lf 3211543) (lf 2031695))) (node (node (lf 14295441557) (lf 106115691372703) (lf 128108474179749) (lf 3391845)) (node (lf 10805829783) (lf 647245) (lf 8855504637150434525356) (lf 116558433779736)) (node (lf 1400875) (lf 119311307415701) (lf 139104127525053) (lf 126456320278586)) (node (lf 12617810068) (lf 68725718491165) (lf 3522847) (lf 126458199326806))))) (node (node (node (node (node (lf 872488965) (lf 125359358771296) (lf 872488965) (lf 872488965)) (lf 30239992635415) (lf 139103053766869) (lf 3440941)) (node (lf 117108525703317) (lf 140200551833775) (lf 1892455) (lf 3359079)) (node (lf 14966579351) (lf 1794253) (lf 69826438324327) (lf 131951596797976)) (node (lf 128654538801323) (lf 120960574849172) (lf 2089087) (lf 12885450816))) (node (node (node (lf 9740205138888510980100) (lf 138554572243056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 104466222637226) (lf 69825364451415) (lf 3375425)) (node (lf 13745439023113) (lf 106115624206496) (lf 16175145191) (lf 3391859)) (node (lf 123705863954585) (lf 15906480325) (lf 132507192107217) (lf 126454307012636)) (node (lf 130304007577771) (lf 48933972287513) (lf 7584096321) (lf 15033172035))) (node (node (lf 1433745) (lf 106115557187741) (lf 106389051217826615441096736) (lf 3342667)) (node (lf 972865490711134344) (lf 125908377215173) (lf 16040960235) (lf 3359103)) (node (lf 87650737709102135901454371) (lf 53331750363153) (lf 679987) (lf 16644407340)) (node (lf 8781505959783715651750) (lf 136904298930377) (lf 3522821) (lf 14227767375))) (node (node (lf 14027202705) (lf 69823350956091) (lf 6778806307) (lf 3490135)) (node (lf 85837127663781805736230924) (lf 99135754527527676485877768) (lf 132507057873069) (lf 2031623)) (node (lf 11208532105) (lf 12470404365078758056002) (lf 16712016089) (lf 138550679928886)) (node (lf 16174686353) (lf 122060556427418) (lf 3424537) (lf 17047347326)))) (node (node (node (node (lf 2483200005) (lf 138553498501216) (lf 2483200005) (lf 2483200005)) (lf 11437233557518980268054) (lf 123709890928797) (lf 3408183)) (node (lf 30238650343447) (lf 9371810785588751548574) (lf 13208364209366475784230) (lf 3539303)) (node (lf 35736342749213) (lf 1925339) (lf 140203907735787) (lf 94568469331996)) (node (lf 26941055131685) (lf 12617969311018801217558) (lf 17114718399) (lf 116561118134336))) (node (node (node (lf 109961364504713) (lf 139654889193596) (lf 109961364504713) (lf 109961364504713)) (lf 1548349) (lf 123710025195735) (lf 3547567)) (node (lf 84628054144109948558278664) (lf 680003) (lf 16175145189) (lf 3539315)) (node (lf 106113677893777) (lf 663631) (lf 1085498367919587536) (lf 139648446742556)) (node (lf 8707709976289488437388) (lf 123709622509769) (lf 3227907) (lf 17046683715))) (node (node (lf 113261375897744) (lf 16980091067) (lf 123710025179345) (lf 3227987)) (node (lf 50031738724379) (lf 125358554316997) (lf 62129722712109) (lf 3506559)) (node (lf 1417381) (lf 132506252353741) (lf 7852564565) (lf 105565330604086)) (node (lf 62126769446957) (lf 8265118743802991411352) (lf 3162383) (lf 15033172047))) (node (node (lf 10335994004) (lf 34638576148527) (lf 107598678076773038304280612) (lf 3277151)) (node (lf 8117414157133615939732) (lf 128106595131529) (lf 132507057823949) (lf 100065759117336)) (node (lf 15637717129) (lf 102762089264516544363790356) (lf 8389615707) (lf 109963645616186)) (node (lf 3691405347) (lf 53332555767885) (lf 3375389) (lf 126458065109076)))) (node (node (node (node (lf 319495) (lf 16644866148) (lf 319495) (lf 319495)) (lf 35737953558553) (lf 139103053717661) (lf 3522871)) (node (lf 10256777044239291965446) (lf 4362592289) (lf 1908841) (lf 3211631)) (node (lf 53328528777241) (lf 5436448781) (lf 140203773485231) (lf 10469531676)) (node (lf 26941055082509) (lf 53332287348821) (lf 8523849825) (lf 126456722931776))) (node (node (lf 42334217805837) (lf 33539064438813) (lf 123710025162911) (lf 3408201)) (node (lf 84628054252200188107194376) (lf 55531042054213) (lf 136905372803273) (lf 3219847)) (node (lf 123708011454617) (lf 1712335) (lf 1085497268139327664) (lf 109962706092076)) (node (lf 11879702695) (lf 119311441666201) (lf 3326211) (lf 117661166649416))) (node (node (lf 3288473609) (lf 139101174472877) (lf 123709622460577) (lf 3424597)) (node (lf 981886983952629915) (lf 117661570236615) (lf 62129722662957) (lf 12214255623)) (node (lf 56628540137507) (lf 132505178546321) (lf 2039991) (lf 13893025846)) (node (lf 16174686383) (lf 1794139) (lf 3293455) (lf 15436734566))) (node (node (lf 46730922074117) (lf 106115691405471) (lf 107598678076773038304034852) (lf 3490145)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 132507057627309) (lf 109961363914776)) (node (lf 127554490237064) (lf 102762974726248130400518164) (lf 8255135803) (lf 117660227125306)) (node (lf 1540260) (lf 68725987057693) (lf 3490077) (lf 139652204838996)))) (node (node (node (node (lf 40133315338245) (lf 16644882534) (lf 40133315338245) (lf 40133315338245)) (lf 94905178124558541550665770) (lf 1826911) (lf 3440955)) (node (lf 118208171548823) (lf 869299194305052832) (lf 62129454227529) (lf 3457393)) (node (lf 53328528744465) (lf 14027432133) (lf 1974385) (lf 116558702215196)) (node (lf 90673421238059478307651620) (lf 53332287348761) (lf 8523620417) (lf 139650862661696))) (node (node (lf 647199) (lf 68723839311917) (lf 1843297) (lf 3162443)) (node (lf 119307817394313) (lf 46734412128261) (lf 9150666052579048063176) (lf 3441021)) (node (lf 8265006124671624773776) (lf 1712209) (lf 1007715) (lf 123156845821996)) (node (lf 12819226795) (lf 123709622493337) (lf 3449251) (lf 131954818023496))) (node (node (lf 10805715081) (lf 16980091037) (lf 1013431976446263456) (lf 3359063)) (node (lf 51129505521685) (lf 44535120453701) (lf 59930162339885) (lf 14362001415)) (node (lf 12282355879) (lf 8855446076609906966672) (lf 1892567) (lf 125356540198966)) (node (lf 106114751766673) (lf 6376087579) (lf 3227927) (lf 2031823))) (node (node (lf 1286293) (lf 140200686117039) (lf 130307497435301) (lf 3424613)) (node (lf 12819112095) (lf 745551) (lf 9298226494919463764140) (lf 117657945423896)) (node (lf 32438747504683) (lf 121510330671253) (lf 16980476124) (lf 131953878499386)) (node (lf 1499191) (lf 105180088500219139439820828) (lf 3391779) (lf 131955757547606))))) (node (node (node (node (node (lf 1409359877) (lf 126458870415456) (lf 1409359877) (lf 1409359877)) (lf 34638307581975) (lf 139103053766813) (lf 3457325)) (node (lf 14295441557) (lf 140200551833759) (lf 13208364209916567371846) (lf 3408231)) (node (lf 14966841503) (lf 1925325) (lf 69826438291503) (lf 16644243480)) (node (lf 128655344107691) (lf 1761367) (lf 8523833439) (lf 109964048269376))) (node (node (node (lf 10268844169) (lf 139654083887216) (lf 10268844169) (lf 10268844169)) (lf 104466222637210) (lf 69825364418591) (lf 3408193)) (node (lf 31337759301653) (lf 106115489988768) (lf 16712016103) (lf 3424627)) (node (lf 123708011454623) (lf 13758931085) (lf 132507192107185) (lf 131951865233436)) (node (lf 130304812916909) (lf 53332287234073) (lf 1729451534465237088) (lf 15301640259))) (node (node (lf 1433759) (lf 139101174472891) (lf 123710025212121) (lf 3440973)) (node (lf 972865490711117960) (lf 125908377247941) (lf 15906726059) (lf 3383707)) (node (lf 1351717) (lf 62127843385361) (lf 13651140117477859147826) (lf 138550008840236)) (node (lf 1450033) (lf 123709622395033) (lf 3547567) (lf 14228774996))) (node (node (lf 7674638256168252833928) (lf 35738356211759) (lf 7181492323) (lf 3539287)) (node (lf 103914654638235) (lf 119311039013061) (lf 139104127639781) (lf 17046683655)) (node (lf 15637733541) (lf 1744981) (lf 16712007896) (lf 139650191573046)) (node (lf 132504104607889) (lf 1810525) (lf 3473689) (lf 117661971955796)))) (node (node (node (node (lf 78582687194285503361908741) (lf 139653010145376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11437260579666835849238) (lf 139103322218701) (lf 3424567)) (node (lf 47832447000599) (lf 9371806279240076607646) (lf 16040911015) (lf 3359083)) (node (lf 35736342749209) (lf 128657491869900) (lf 140203907735783) (lf 100066027552796)) (node (lf 26941055131661) (lf 12617996333166656798742) (lf 140203773386943) (lf 117660629778496))) (node (node (lf 1155085) (lf 35738222026797) (lf 140202833862875) (lf 3260743)) (node (lf 84628054252200188107210772) (lf 811075) (lf 136904835899593) (lf 3252619)) (node (lf 123708011454621) (lf 647239) (lf 1085498367919587504) (lf 100067101294636)) (node (lf 1433647) (lf 136904298930391) (lf 3252619) (lf 13422420040))) (node (node (lf 1187857) (lf 12953559213) (lf 123709890961617) (lf 3277139)) (node (lf 12550643867) (lf 56630687899719) (lf 59930565189677) (lf 3244417)) (node (lf 1876133) (lf 123709085556881) (lf 2089209) (lf 12214362166)) (node (lf 62125695672337) (lf 9150593986187843240088) (lf 3211535) (lf 15034081376))) (node (node (lf 1220629) (lf 34638576148511) (lf 107598382910851810972958756) (lf 3318163)) (node (lf 8117414155484147122316) (lf 119311039013001) (lf 132507057823917) (lf 102264782405656)) (node (lf 96768164659336) (lf 102762974726248130400632852) (lf 8389615675) (lf 12482895930)) (node (lf 3959840803) (lf 68725987057749) (lf 3391773) (lf 131955623329876)))) (node (node (node (node (lf 581639) (lf 138553766936676) (lf 581639) (lf 581639)) (lf 171527639580696) (lf 8265136760400524181660) (lf 3178809)) (node (lf 10671562903) (lf 4362477601) (lf 62129454243941) (lf 3285391)) (node (lf 35736342732817) (lf 6241755205) (lf 140203773452463) (lf 109961632350236)) (node (lf 59927477723173) (lf 48934106603593) (lf 8523849793) (lf 131954281152576))) (node (node (lf 112160656195725) (lf 68723570860077) (lf 140202833862815) (lf 3424585)) (node (lf 119307280507017) (lf 46734143692805) (lf 16712081641) (lf 3375485)) (node (lf 123708011454609) (lf 1695943) (lf 958563) (lf 13892943916)) (node (lf 12819243183) (lf 136903762043033) (lf 3350935) (lf 123158724870216))) (node (node (lf 5435957257) (lf 139101174472861) (lf 1013431976714764496) (lf 3473749)) (node (lf 1286173) (lf 126457663258823) (lf 68727060930605) (lf 12482723847)) (node (lf 56628540203047) (lf 132506252353681) (lf 2089191) (lf 116560447045686)) (node (lf 132504104607919) (lf 6241869907) (lf 3326223) (lf 16107044943))) (node (node (lf 46731190509573) (lf 140200686117051) (lf 130307766132933) (lf 3514795)) (node (lf 86441664369572614550798358) (lf 8560262142083443769480) (lf 139104127590605) (lf 10201194520)) (node (lf 127555161342088) (lf 121510599237829) (lf 2072701) (lf 123157785346106)) (node (lf 1540244) (lf 51132995575837) (lf 3522845) (lf 123159664394326)))) (node (node (node (node (lf 40133852209157) (lf 138553901154406) (lf 40133852209157) (lf 40133852209157)) (lf 94905178124558541550665754) (lf 53332690034775) (lf 3473723)) (node (lf 12282224791) (lf 106115624304816) (lf 128108608659657) (lf 3482023)) (node (lf 53330676293657) (lf 14832771277) (lf 62129856946257) (lf 117658213859356)) (node (lf 90673421184014633310388236) (lf 48934106505241) (lf 8389533793) (lf 13422362691))) (node (node (lf 647215) (lf 68723839311901) (lf 53332690051153) (lf 3195211)) (node (lf 720660063086346376) (lf 55531042021381) (lf 1925227) (lf 3473789)) (node (lf 2886000675) (lf 53331750395977) (lf 1007699) (lf 125355869110316)) (node (lf 12819226791) (lf 136903762026697) (lf 3482023) (lf 16644636744))) (node (node (lf 14026940553) (lf 9298023808194401632412) (lf 1013430876934635680) (lf 3408215)) (node (lf 85835946946058649289785356) (lf 40136939708425) (lf 68726792233005) (lf 15033171975)) (node (lf 15503581351) (lf 5839167571) (lf 1892535) (lf 126456051843126)) (node (lf 132504104607917) (lf 6107586587) (lf 3277079) (lf 16912449615))) (node (node (lf 14295474325) (lf 140200686117023) (lf 129757943210180) (lf 3457381)) (node (lf 14966595743) (lf 876623) (lf 1957999) (lf 123155503644696)) (node (lf 32438613270563) (lf 120960776315076) (lf 16980476092) (lf 16644522042)) (node (lf 31339772796967) (lf 123709890978005) (lf 3211559) (lf 16644751446))))) (node (node (node (node (node (lf 2483101701) (lf 131956428636256) (lf 2483101701) (lf 2483101701)) (lf 11437260579666835947558) (lf 123709890928845) (lf 3522861)) (node (lf 14295474325) (lf 7084410014100092207262) (lf 13208364209916567371814) (lf 3457383)) (node (lf 1318945) (lf 1794255) (lf 110621361578709332567638062) (lf 138548666662936)) (node (lf 128655344124075) (lf 12617996333166656897094) (lf 8523735135) (lf 12885549120))) (node (node (node (lf 13490069641) (lf 16913465468) (lf 13490069641) (lf 13490069641)) (lf 103366643761306) (lf 105784551419033653416149022) (lf 3440961)) (node (lf 31337759301641) (lf 565315) (lf 136905372803301) (lf 3473779)) (node (lf 106113677893785) (lf 15906611405) (lf 132507057856721) (lf 16644276252)) (node (lf 6936768500368374268044) (lf 123709622509781) (lf 3187075) (lf 16107044931))) (node (node (lf 1695903) (lf 12685107373) (lf 123710025212113) (lf 3457357)) (node (lf 1269787) (lf 116561924391109) (lf 130857723322538) (lf 3408255)) (node (lf 55528357404707) (lf 101553901350691461298487312) (lf 8389566565) (lf 139649520484396)) (node (lf 35737416622125) (lf 136904298930329) (lf 3178761) (lf 14362001487))) (node (node (lf 1237141) (lf 35738356211743) (lf 1876069) (lf 3277149)) (node (lf 121508719730837) (lf 114912455598217) (lf 139104127639725) (lf 85772107743256)) (node (lf 11879637129) (lf 46734814781461) (lf 8523849851) (lf 105565599039546)) (node (lf 8855301943827497320592) (lf 68725718605909) (lf 3490073) (lf 123159530176596)))) (node (node (node (node (lf 73735) (lf 126459138850916) (lf 73735) (lf 73735)) (lf 11437260579116744491030) (lf 139103322218653) (lf 3473719)) (node (lf 47832447049751) (lf 1581121) (lf 131407143297191) (lf 3441003)) (node (lf 18143888220177) (lf 1679437) (lf 132507192058031) (lf 102265050841116)) (node (lf 59926672416811) (lf 999917878962077846) (lf 140203706269886) (lf 123158187999296))) (node (node (lf 24740957921293) (lf 35738222026781) (lf 123710025195679) (lf 3293511)) (node (lf 84628054252196339615170568) (lf 1613893) (lf 16712016101) (lf 3449251)) (node (lf 106113677861009) (lf 778319) (lf 1085498367919390896) (lf 102266124582956)) (node (lf 7449468967) (lf 123709622509721) (lf 3260675) (lf 13893173320))) (node (node (lf 5435957261) (lf 12953559197) (lf 123709890961569) (lf 3375445)) (node (lf 14698143899) (lf 98530627489893313900199942) (lf 68726792478765) (lf 10200743943)) (node (lf 1368103) (lf 132506252353737) (lf 2040039) (lf 109963377180726)) (node (lf 106114751783085) (lf 9150562459341049888920) (lf 3244303) (lf 15301640271))) (node (node (lf 15944596496389) (lf 69823216705591) (lf 107598678058756990325784612) (lf 3375457)) (node (lf 1302559) (lf 8560262142083443769540) (lf 139104396091597) (lf 105563317338136)) (node (lf 127555161342116) (lf 102762974708232082422267924) (lf 8523833403) (lf 13893058618)) (node (lf 12684927125) (lf 53332555767837) (lf 3440925) (lf 16644735060)))) (node (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 1531963) (lf 9298167940976811278492) (lf 3359035)) (node (lf 12282175639) (lf 96716463925156082222497824) (lf 57731273498697) (lf 3375473)) (node (lf 53330676293661) (lf 5167947789) (lf 8855513644349823500462) (lf 10469629980)) (node (lf 59926403915789) (lf 48934106603545) (lf 8523751521) (lf 16644571200))) (node (node (lf 112161730035853) (lf 68723570860061) (lf 8265145767599913156766) (lf 3457353)) (node (lf 88520954912905) (lf 55530236715013) (lf 16175145161) (lf 3391869)) (node (lf 7084274890716363292816) (lf 1827023) (lf 958547) (lf 116559775957036)) (node (lf 16040468655) (lf 123709622493385) (lf 3416479) (lf 125357748158536))) (node (node (lf 82209907429036952849055752) (lf 12684992669) (lf 1013431976714764448) (lf 3490133)) (node (lf 18143888236557) (lf 126458200178887) (lf 68726792429645) (lf 13422362631)) (node (lf 10846928735012479320070) (lf 8265082710607389065360) (lf 2089175) (lf 117659958689846)) (node (lf 12953460909) (lf 6241869851) (lf 3440913) (lf 16107823216))) (node (node (lf 1253525) (lf 106115691372719) (lf 130307766132901) (lf 3375461)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 139104127590573) (lf 13892780056)) (node (lf 127555161325704) (lf 121510599237781) (lf 114852565098911132447113276) (lf 125356808634426)) (node (lf 1343636) (lf 68725718556701) (lf 3490079) (lf 125358687682646)))) (node (node (node (node (lf 40133852274697) (lf 139653412798566) (lf 40133852274697) (lf 40133852274697)) (lf 105016045559979) (lf 69825498701911) (lf 3506491)) (node (lf 963870386419859607) (lf 106115624304800) (lf 15638257893) (lf 3539313)) (node (lf 106113677910173) (lf 15906513101) (lf 111225344864161882050265136) (lf 123155772080156)) (node (lf 90673421238059478307602444) (lf 53332287332425) (lf 8389533761) (lf 14227767363))) (node (node (lf 9961593105864873607174) (lf 68723570745373) (lf 6510338141) (lf 3244363)) (node (lf 972865490711134356) (lf 117111747322053) (lf 7449976939) (lf 3506557)) (node (lf 3422871587) (lf 62127843418185) (lf 811091) (lf 126455380754476)) (node (lf 16040452263) (lf 119311307448473) (lf 3490053) (lf 138551887888456))) (node (node (lf 11879587985) (lf 1564735) (lf 6913040483) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877828) (lf 132507057873125) (lf 15301640199)) (node (lf 126456052433063) (lf 6107603027) (lf 1761463) (lf 131953610063926)) (node (lf 12953460881) (lf 14967087323) (lf 3375385) (lf 16913129596))) (node (node (lf 1745045) (lf 140200551866543) (lf 129757943210148) (lf 3506533)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 62129856929895) (lf 125354526933016)) (node (lf 58827831877675) (lf 120960776315028) (lf 16980345020) (lf 138550948364346)) (node (lf 34638441930791) (lf 139103322218715) (lf 3227943) (lf 138552827412566))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9bc10440038112015402980510036006400380050012000c00b847b10fe0674382488f87ca0e0a338c1bd02e917c6161847c8b6f01a40fa419d8dde1bcc25c88d90df216dc383819d049e093437386e90be22344338419d921607d43738069033916de25c82510b6e07cc2a58671829a1bfa2dbc56507220f0c1d888f90a9a1bf437d86510afe1c2420f85b707ca19c4221487f803211ec00d86f310fe1c1231ec63d05fd17ce12d890a8b8317042f9487f897223c2432c22d0efd19ee13f8281009517be3c884e90f2909ce13882728b7703dc112822701f622f223dc8990112014c028801b000e00140048003002e21fc0448901111e1ef444b847b105a08ac06e85ef0b76194c33d889d07220ed4432836e913b11ec2b2888d092623ea447c0891202230444e88cb01ba17bc2dd8653111e0e441e2836b07de202244cc0191206006c37988990dce1c1448486fd1216096c12787070b421bba485c07b03e9242625c88aa9207226404480530036001c00280090006005c481490784b620b2482c8f30595240e480887f810202f40608127025221fc1e48797101220b412d88bf8b42209a43fc08101820e443de889708f60ed441681f70f6608ac12d825710fe0d743df873309b20dbc0cf88bf0ca5240638a88c10e4d23fe20982550afd23f613d827d009523ee25287b70f72117c23748f987220ec41b7835d0df5233e0e98174917b06ec02545ed8d7217b244cc01b0032233c37988bd0032233c44c870491ef13a423f48f587ca15ea07ec45508ba03f409b48f386460c842bd48998032233c00d86f3113223c62b283c30dfa166c2a687088c5b1a5431648ef84b220b2476c3230a6523ae1df82c300f20e02474c0770179239e42e848891cb168c40448e38a9e154416b4899818e022402980510036006400380050012000c00b88cf113123661de85649133067438248618d3a1af22f8c17703e60784381822b04a21c1c1fb84d50be1067637786f3097222cc37c819d11b21ba20cec6f309721bbc430819d0a9e16f62a9815e833b1bcc25c86ef1132067446881790e0e09442b283c307621bf437d83ef0b7a089c11986ec90c307440bb8175029a06f437f88d110c21c1a470c2c3090109ce139804a91bf19f434e865491bb210446dc59d104d23660eb814b02ed23560ad88d491af06d407d804a91ab09dc10845f58b8a17d2302c69d0c09234e0e8804a919f022446746798d7219e2467c0c7119d234611f84d907ee17c62f8819e919f01dc03548cd84a207ca465c22b10592326278857c918f0bd4179831b059523161ae836e8be3038c302869d0be106760ba81e10e06067437c88c380fe01aa0cec4d30e0a152c0ce84950a9e1c02460c4b91169226e4208822833b11cc44d819c917f1abc30148bd89721c1245dc8bb03ae07643ca48bb8e6207843a048b983ae052c0b644f789ee15f2217c42f07c522de12c81f2913b22743f748b587921592459c3bd116312e42b248af86ba152c2a248ad869e0bd244bc8970f6122ae1e1856491530f241e28808914f0f241df87ee914b0d3c22e48a1810a01aa44fc19f08e2226e30188958d5e19ea449c25110f305340f945bd81c617bc2f885bb0b7a194c302819f112a21e426c84d31142224c3c287b111461efa449c89d0f16224c3f6487990f2135444d889f0f0a1ec43df87b704a202140fcc14d03f122561ae836b06e20e441c9854b1136030c4528891112922963c881331005228e128887491431bcc3778703112712dc450488f80ee030243cc88f10f2227c37f84a90e0521e643c87b6911f223c44948a183c205d2447c89f111e1eda44fc89d11221fa244ec085077e030244bc89707821ef244dc6f311331bfc38284ad1125225e04280c0912b11ec3de43b387920ecc3fe4893911e1bfa448c4b1111f05340b9488b83c214c2439c4e510e511ee23d87b10a961edc445888d895e1592445c47b0f6215243df854b0f6e158c0a6847f090213d416346098c121b142ef4889807e0bfc2e688878d6618f2441c40b06fd22061dc888488f701fc43a81f708f61e1412888810f7d11ee44187bf08f610243da854d110d11ee03f88830f7e07dc1c1847b05920c8c2bd48878b361f0223dc38308f615ea442c40906fd220e03f81f71103151c43fc14d0f6d19ce33a867290fb053443dc07f03ed21e625587ba90ef09440fa46138b8a184a361c6c50d8521d603f81f48c1b1abc306465f8d5e197a439c4f5061921c635c85e090df15343de486d80f20dfa435c14d10d301dc0fb45d58262012a2e3c6a10a89008e01f80230b961ac42e345b5807e16d42ea4867855e0dba32bc5c10cad21961ae87b28d6f1ae435b4863829a07da430c2510539217e0a7814502dd217633b86838d8a1a0a42dc62310b31b1430448578956078c0bb805d0a65215607180df006203242d6c001007e16a435985cc8b5700042d685aa90a71a7433e46298b8a18a2428c6b90ca1213e163847c909b0104021828690970b241be48498376087c0c04847881215ea422c2510af9210e12882a490830944416483f82be05d241ec14d08fd20ee1aa81e30a6116ce17f8643000216d42d94839849a052c0f948378ed61ddc3b8883585660da21b9c08d07360e2a1b5c36b0a6e0dca419c2c306f920c63b08213105f1c14416c07703e9) (ReplayFast.packedGroup 6 0x1dec2cc8766922f15944c68379122d265608980ac932701fc3b8498d931a1dc42a588630eed2646274857c931f198c34449898afe15f41ff8988931b1df443187770a8e1dfc44087750a9a21dc3c0859b0ecd262e1bf8321059123ce47982c893131dbc4394987895623da4c2c5fb0d7525de118897693070334112496d922a25b431048bd83c622f228ec2b30a96117c1d182cd0b76231432786550d0618dc242851d05bd091e0a5824703e526062a887fe92ff0d3c17b497d8c96183a4bdc407069611724bcc3610b6525de115823d12161c3a4bac551079525ce0ee824d054925c612781f492df11a429f836883b709340ed469187460d74166808d0d22082a4b6c6630c2125ae485870a918b0e5c462493f872e24fa084c0c90212037a4b4c007112a11cc23481450a7e07c4036836e92bb0e8448e426d84da09ac2df47138d76001c1b546d18d76001c1b441db853e0a940ed88fc811707a4045895c88c718fc23185aa87f71b443898888837306e41fd4967849e093438549658f9e1e9436f888892c7196c1c54923854a248c14f4961849e0a7a4afc1190b7d2576136820892b713a42bd47d18fa221fe27484f50fae0c323e8c8110fa221fa4acc34f08b1255e128825b0e2124f6315847b86da0c541b7409386ba11ec0494933814e0e2a491c27903a924660fa807b0e511b1640286c50ff1238e2a9872c8d8b0d7435446b98a9a154c3b246b385c211bc358c6790c651abe340846e8d5b214435446ab8cb6177a354c3a100e20fbc1b64517836e145a353c45f09111a960be821a8d47134c44845e58c6e179234ec14503e51a6e0bd85ac856b0ad41b546958ece22643bf46918c22198c1c546758cea1c2c116870e8d1f153c2a887f88d1b120423f868786460b1a33ac22f04721cba336c7a30f961b742d6438f871e156c167442f864e0c8c1c140d181a20ff4217463d88c20a2a16bc33511c50b5619a82d685a70cd416942cf866a0b5200ac32d00290aa619682ce802b0aa400a42cf85520b3a01fc66d007d172633685c88c5f19b431740018d2a00021b1c6ad06c517fe35685fe8bb71ab42ed462b8d6618f22d4c6b30b51170e35885c281eb18ac07a400d8c560032303c62b0c0d17ee35785fa8b731abc2dc46358d5e18d22fcc6b90bf1050e35c81428c331ae430c45cb8cea172a2d7c6750b5d198e33a86628c7319d431c45cf8d3a173a326c69d0d35192e34e86868c6f1a7431b45f78d8a17da2a2c6a70a89191e35485448c8b1aac2a245fb8d4a15122fcc6a30a89130634784c08bef1a3426045d78d2213021b1c64b06c5174e32683628633191418c45cf8c8e0c620a1c5fb028503d62fc80f48b9717dc07a40578bae015a01fc5d3007d170e2e5803e8b7f173c01f400d8b8600322dcc5b9001916be2df800c800316bc000485584662152481c93b1279235e00889188d43152c35045bb8a96248a011c0470b75003e00780228c430e5c31043678a6e0d9a448c54b1205221e25b8932800b07a40024507805222420abc01302ad0566009815886c70aac1b144298662141a213c32f084d0b4619784288043003c0104015802a0b42167c015059d0d1e19583468127004404940918022024231dc3390c750d66199835886af0ccc1ab435b86660d6a28bc3390a2d10e619b8438886f0cdc21b451986721462310c35d011a0e222e8c5d1007d11ee000847b0bb10bfe21382ff110e19a22d4c5a90001185e31586208b8f1b1430b405f80be235a145c6c50b8d0a2614580450511255601480c492a70c74193852e92a31314111494f884a108c444494d89fa14b24a5c04300820a324a4c09b08660e3a2e8c6950ba1251e0a28170928b0f8411249438eea1e0420f87728833035420c43678a7e0d9c2374941855e01b41b8493f86ba0db249ec5310a660c9c261830c91a70c8418e82ee84ef09e413b804a850b077c469428385060a14025493b86720ccc298493986ba0e2a49bc4d909aa204249ac0cd01d524ce0f1802702e924c61c3865b0c6124be277857a925b075c14e40b780b602dc015492b896a1592321c64305fd24a6124890a924f100c1f149258422058c0fb492386ba0e54159836f11be11a2490c24903e5247e1e484b905e700a4179491d8a920fb41b6485b842609840f4829710b6245248dc4b31155246604585ac922f053424048af856622ba004c5490aee00241b64915811a0822430c2cd0911073e0ed81cf009519f6430867c8bc71abc2f145e980fe0dfa2e2c5c50bd117362e6803e92270b34488c45f0909243e0a281f68c7f18fc17f4871899a16ca328c8710ca122be22f84688d43117c1ae836f115e1a84327490d85be0da421e83868d431b1435049038566126c239466787de0e7c33349018836110a47dc2b31189199e159836a8c83127c23f45b183c214ca0dcc66705fe16c432041878372061a47cc47f102d179e33a85e68bab048c2ea48f188060e0a32dc6c50cb5236609781df0545127612081f285870b0c24e848091a310ac22a48cb8a16138429548bd83a6012a44ec4b70a652266128857e83ab07940ea804a912f138443fc4ef061918ee02f81b70095169e2d3863b05fd194e103815502a616b223dc6b30b5106761ae838880a30b8402a82de803715bc10d4019837e06dc0ba40098d76001e3578652800b)) (q (ReplayFast.packedGroup 6 0x27ce4f784f893d72264128887711260f940f9857d00da200c264854b13d6237c49f49f19132094444981f30afa052c19384f9121627be185841492d7091c4b549eb828a05344ea880293d3084c2f785990d712796125822493c717cc38649d192161c322f7c4b90bde15342b283c30aa627444f1859b0e112746147821313be166c3ac48f7829a23da2f7c4b90aca0f0c1de85530aa2279c4f589e913a21e343c787990f161d2c1ae841f0c42197442885ef0a961aa44f289ed92ae20f61f2857e8bdf1e442f7883c93cb0d7449f86a900da255c0fa49d1897215941e183bd0aa615444f287fb1046201c3af87ed083e226443b88930c420f9403688110cba152c4e849eb8e06279437749e993ce12e42b283c313d227942c9878e93cb12e42a685650786153c2a989e493d312e42b283c30b26201a4f3c4b90a9a15941e1854f0aa61e6c41289e583c2279c0ba888705da14c429984c30a3201140e089e493cf273c0af8353008a06f44f2c2a3053a093c09c49e38e06246c37e49e186460b2a4efc79b04261d924eec4d90011276e337865b033927662c987f293af151c26889d588be125423549d38aca0f0c37e854d0b2e1c224e8c851127d273e2998531037e130c28c420f83d209bc10749cd939a273c3f3839b0fc9273e1d083970fe9273637c86fd07261bea4e5c4b9139300a40bb49c5804e05da3bec24b04a21df41318796938715642af8829083e1ff2442c3a7110927061fb893e935f20344058591100d1c6638c830c934f0e9c204884a90e71f6c43948978fb6225a4b1c2330439229603483e288c70edc452446188c2118a4aec0c501f2030208fc12b023d245e0f0816e8ef7025405e411f823e012a3b9c22b10f11dae23a877c8e1f12dc29844759386154c3a489af0ef6084c3b384750efe258c2c9895d0a9e0e443ba87790aa20ee41e187730ee21dac38784bf13651dee4e184750efe1dec2ca87668ef7270c23a877f12ba245c327877b0aca15443b9870f0ee2164c1dc87748ef711d43bd877e922f11d43bf89c3122e1dee25a877a922f196c42c89c312ba153c3bc85530e92245c00b89af014215940ba85510722053c0af8773008601140de808d05460a74105824f0a8604e41c583c3059a1daa4aec4750efe07843bdc5910ef5245e23a877f122e1d9c2ca89c2922f11d43bf8917138a1dd248bc4750efe245c25a877b0b22270a48bc9af0aa61d242b28391075a0ee41e187730ee21dac04689a70a9e02bc3bc85df0cb626ca387c9a706ba26bc23a877f122e24fc4ae83f70eea1c3c09689c0934f269c4d749c7808600aa4e2c593138715343c049c1849e0a924dfc2cd071926f6304891486370774276847d0a660c6c16349bb855e0df24dcc24f121526de046839d059a26dc1c585430a7e082c4be8488936f199433086130c96082c2a08488936b150c1c549b3811a0b3449c49b180e616a24d7c9af0dd91ac623486b105bd26be2a68781135e258e23a877f0b22258c2b249af8f0211d43bf83c70b261dd24d6c85106d126ae2538564883b108420e88889353192c32a49a780da01c44b8870e9223125428089109227140448949a5810a07da4c7c98f0719268e036838086430c8416549a1829622da4cbc0c300ce03124c9c35d070d263616f84850d0618c24c4c2b108d1250e29f84848d2b100c1bf44758d2a1d9c23a87750a9a166c3c048f58cee117c3418484906f129c23e831b036f14cc29581b70a311a5634a84750eea15343c084b50b2e1dea3b6c12b0ed3077c15246d586ba0db425f83868d2b154c3a48475122e09442b2854d072215fc2a7855107ca07d43bc8773128601b41bb877106ba0db4327865b0c420e1c37682cd07921daa25fc8510cb911d64c4877708ea15941e1854f0ed612fc24b8778897f153c3bc854d0f0226243bb86950ee215443b9835d11ea245c36a87690eda1dac1ca898d056613242be857b04a60f94397883709b612fa4c4c8f504a2262234ac8f50aea0a3c204869491eb11d447a87710772159247ac8f50a9e1de247ac5510ee623d4264876713260f0c3b5898d0eee13a43bd854d0b321e024c6c4971319264e2b2847591ea132424985510ee611d43b8899713121ddc25287791326263622f835d122e0e544c682b307ca267e234899d91be0da24cbc99711ea15e423a87710aa21dcc24984c909721dac4c684af0eed26361ca82cd06ba245c22f82b30b7611a433b867f0cb618e41c5838705be0b8420d833b014611541e386ec88eb23d41dc840906fa11d419184b9059123d647a88470ee123d64c688f4932f12943bc44bf8caa214c31b864f0d06196c22f82cd08d20e1c2428051097e14144a74963896a1dea47ac5510ee60d7447a84930eee245c3b786d50ed21db42a6854f0af61e043bc83e5081a0ffc22f84b9132e0c343b5864f0caa12f41598395059a196c341863710a611a41c3848505be014421184250a0a0c46188888891eb0d942a8877306ba23d44b1499b82220db44ccc6510159265e1ae8365122e1dac1ca8836932712e43b549638aa21dcc48b85650aa6153c1c883c707861d243bc86ed0ed620dc04682cd12c6193a4c6c4af10790e261c486ab0159245e3be898d122e12bc4c94917931a245c4c9c7770a96264a48bc54d0f02245c3b885490efe05340f9898704a2) (ReplayFast.packedGroup 6 0x152c22f8497056611bc33b867f0cb618e432b838b05c20dbc044801700da0302209c54d0e1201f43f985511002153c40f856307920f1c3e0880d059a104c0fb806d010202e4395868d102e199c32786830f821a1c0b98817029e18aa209c54d0a9e207c2a888010e120f243e082cd078e20341c8807d0fe60d740a28413029a205c22f8497056611bc33b867f0cb618e432b890c8827153403e87f30a961eaa1b9c56d07ee002426484d911f10d0e4d6863285c724ac412411b8686046c17185e50161047625688e080fb10fc494854d087e1e0403e808703ed01f62a6843f12860dcc16c84130e1201f44c583b9101a242c0a5822b049e1d1c3cd811d0cf9104e1e0808313150dce21f808703ee15344a18817087e1f041de837f082620ac441880d07ca0514485814b04561d1c26c8372928705340fb8087087d24c6273857c916302341cd8994887f21d42a6872b128624c4406855110021ae421f882b04b2094412587470f361e0408b867d125620940e5885b0e1220fe04281f7029a22c233ec54d0aa2200435c854f0aa6158c1de83c10e12216c0e281cb107e209221fc8750a9a24c440689bb0e8e01fc0fb89df0a9a1cac498880d128621d403f81f7028a0fcc3d583738a9a1544400854f103e1ae42a3867d055e0e041c883bd07821f0438482cd1122023433b843f0cb614f41b9467d8cfa15b423a82411299277e26c87ab829a205a33ec45f0a8e11c433e85768dcb044c1f987e10dca1eac05685df0bc221642f680e3005e16843cd82410f0207a442a826b041126ee2a6824d129b16843cd4943845621d2499c24b0afd24c649883b900fe22c6458898a92630ee4446492d8fc60c32448c45f092e11aa433c55f0ff909c611382710305218e24c82cd10c3196c341894307151e0e272857c8c6b14fc43384808a6f094c496411f853a0a7c0e8811e814b004c2a685ef13d2277c31a854f140e1a1c50b80a50b2e27f2052c4990a0215444ff8913059a1a1434486790c72198c05289fb0f060ee44dd85368f0710242c889ea8a6f0b341ce845f09322634170833b014e0e341c5841b0a6e1154234840909a227aa052c39d0a960acc0524687895e22340a68863090211fc1bc86868d4f01c4333465f91be224231ac75f04261e52315c4970d4d180e0bf85f68a0b125c22f886081df08042444013941a12d42a685ef0aca0e444a681c503c607642a9854f0aa2284445e80ef141e053c5098145029a004c37987090df61c0437786eb0dfe0b34100849708be14140fe83b90df2152c50d89388a0b0acc37c8311877207f62cd86fc802712d42a8854f0aca27a44ff89df140e285c0fe874b0e5a004c15989fb0772197a009c4b50e9618d42a78a07142e117c24b855113fe0b342b2839106221214281801309b611b4340867f0c0e18e40cf831305bd0c4634286890cf218e4331846f05c214dc4994013896a1d2c31a874d0ea2153c5038a17092e15444ff82cd002615941c884fd0a0a0c440ab862b027a180c0cd84c909b214ac3b1857b089a197e2cd89fc8c6b08ac11c89d08c5718d432f805105c2253c4fc43118bfa1804315803f08460d84498805083fb117c24b82cd00260e44109808d02aa054c0fe81ff0f061e1c50e89fb077221d44fe822b083e0e344c786650cba198428186170cf218dc2c987990496255c23a856f043a032c50f846d00a20c4416f4a1f85620adc2d94a1d88be125c159854b1366286e4fb846e94231e2437b82130ea5283e25a8a0d0aa615442a7894d03c615942a685ef1422284c0a2814d141e1bfc37987090df61c04377849708be0b3424486850cf2166c37e83b90df22866159854b08dd283e1c889e913fe277c50382cd142e125c22f8a0f091227ec34483b90cc627f420f838d011a166c3a54a0f859a0acc2a5849708be283a509c02b02e528462a9854f129a074c0af4a0f89120296342868910a2198c46280a5127125362a784b50aca15342f78a110772283c19d834b129a05341638480941f14cc5078530929b12d42b28a11075a0ee41c88a0d0bde154c50989e913fe27ec503894d142f1e44109875a929b0acc2a582cd092e117c358898d09922532509c6f30df21bfc37d87011426152c15982cd092e117c27e86b1099214b250ac49708be1ac2509c6f30df21bfc37d870105660b3424b845f1319284625a854d0bde154c41f4a0d896a15342f781e10aca153c2a989cf107f28342968531063e0d5c021883e941b283c2998a0d0a320c141ab883f80ba20fa507c4c30a322836021802b0031282e2968531063e01841ab49cf83c2273c0ba802b008620ec1aa8519098614ca4e7c1e1139e114c1518a09837a057a21fc677112a196c35d838d087e15da503c79304261d720a1c1e908be054c0be81470912050c3424a058716280e331864689ff13fc0bf84c094030d741fb8071001127fe3c682130ead27f63ac82130f1d27ee3aa82130f1527be18289ee93f3029c1c649f78cc619fa4c7c2cd011a263c242496f8aee1aec003889512dd27d62a588ae9317262c1c049f18e5201ec0fb49eb8ec6084c3cc49e98f0a084c3a7490f88de01b448749d38ada00222f7c4b90bde274c4d7c55313d217bc28d8551097215942a783bd078615344f885970fea1e3c3f3880513d626ba4f8c51b101a277c2ce89f11055))) (q (q (ReplayFast.packedGroup 6 0xacc4ce846e935f152c40949ad821604542df462f8c5e18024d4c41f132500861708051004125c60978121009513ce3a184f309c6104a4b7c4eb09be104a031c06306ad24ee05f80c501360094025492d880e104a491c25f122f13f420d858e87330e641c9839f0f650e663f283990f6123f6443804a8f9315fc4bc857d0e561f243a348f38b3e2082473c3ef088522f6208830c90bb056c02547e3880a15fa3efc2c50619047e2bf89790806104a023c047023d0a16023828483b7011c0ed47db808e22f23ebc04712450c36023830c839f011c0e74277808e09da02fc04700bd0a0e02382828cf7011c33d47d3808e23f20eac04703a9175602385d484e7011c139404b808e012a3e4c40509ce24b2180c3010e851e262018411082514de479837c867301740318174861312cc2b243018afe10341ff89310825060e1d187bc8093206c25a8818808f1f6c0c1807d0f12011c19c88450fbd011e19c87df0306146c1848301008e14dc44984f8808f1f2403e85830092011c2a9828c8f930ce43ef87c90f9b09142be47898b321e223e4c3390fbe092c0c1851b06120c0412381f3029a13e23e2c879134213e23d7c085018a1dbe014898a86730ce43ed476d8dca217435647538b2201f219cc1830a9a16443f14333859a0e1a0c1c7db03061f5c1998339096a14aa39ac09701811c66125857c8def092c0fa45bd883e26fa2dbc14b03e10cde0f4896e866b021c4b8430788be0b3447386ac83071f5c0c181d90fb612d449d41a38906057a0c1c7db0306153c02485bc83071cd43eb818306120c040d184fa85d312ac0a6891683471f6c255814d05d212020c1c7d703461f4c0c183070092011c184833706721f442db876f0eda1bdc38c8753050e07a42bf858f0fb61f8c25a85510ade24ec3e484b509d20cd4199892b072207cc0fa816900da0ddc3e289e10d420bc415987ae8e33154c3ed46f78ede1db43c4822d0fb60c04183830904b61c6403e84b50aa624ec3a98551038a1f2447086f7121a166c3e648e18222216a3b6c33306721db444545b7849616dc11341a3894623820c1c0490612068c0c142e9894e05cc34382e91119068e3eb81a312761f5c3b6c4b50fb5090e30c860a823f090c3b68273023d266e2a485470fd126562cf85910f35263e409882109a2209a4bfc78f0f2a165c3cd49798afa0c9c2bf496f84de081a4b4c40f0afd0c7e298831f0a59258626f850b0a5d253e1f6836a929b0f1c2b2494389b20acc45b492183c20a92138c4df08fd08961388224922713842be46098c120822486c3c7125523e6201857a906f009405e462b80e218aa155c4eb106d046e00f811a81270aac04948e1866a0ce4248462b8a9218aa45bc54912dd22be2a5896882370e9408d48ab9182279a153c2a7143d220e1ce898e883b0cbc20e487f865e253a400c39d14391c5e15589788a3b126428e40938022024a1fdc71707f51b9624a89128d730e544d946ad892e27d2052c0a10149008e02080228d23154c4e1456389ca21fa256c7350619104e3ed830c86e706ec0e084c685c70f144bf407d915e15342b1879b06e601f43f985511002104c1cb80a106ba153c40f86b905c626bc00987c1104a287445b8879102d0b8e2a685630f360dcc03e87f30aa2200420983970d720234050835d0a9e207c2a984ad02a626e4348872b0456220c12688b710561d1c41282e30dca12d44f389cf10191a461cb835d137221e439588170a9628743e08909101a22c432886a8895b15342b1879b06e601f43f985511002104c1cb86b906ba153c40f89b90e561a4443c8817143a1f04484880d0d5a12b435446918f360e5c050835d048222dc3c081e913ce1a443e044ad811a14e42a5820b102e184425688ab0bce22c440648b784560944126824f048220ac3a3872b0f0213541fb89d2915f15342b1879b082601f43f9806d00e207d4127872a8d5b0234327865910b2171410688b1015a097c395810712c1191612889908ac71ae4209821306e6153403e87f30aa220041cb808d06ba153c40f8563029a205c2a5845f143a1f0425c86450e5601c408880ad11561784356880c8c8b084c485825b049220ac3c081e904c215b431ac9150c2619122b1c6b90826084c2a6807d0fe615444008397011a0d742a7881f0aa607dc0f9806d110620ac2a4862b0e5624843c081e904c2167c2b68915104a182c25a863486e7104c05085530a9a0dcc3cd80a5115d0dce2a685530d721544400841300fa1fcc1cb814503e607dc0368883105608ac2b1835d093a093412787810e8e0dcc39548af8a9a01f43f985530d7215444008413072e05140f981f700da220c41585490ac602341ae854f103e18ac39589210f0207a4130856d122a182c31ac8510bf2117c31a881691070234050825b04a2092c395879b014a1e0408881e904c226f4056462b87ee266a2b1c54d028a01f43f985511002153c40f85630c551eae03380c28bcb0acc2be857f09920f944ce88ae88271534384807d0fe61544400854f103e104c2f287ab028a223425c8817087e1f023d5c5e5082615342a8880100fa1fcc2a7881f0c5707dc036862a8cfb117c2a5835d059a0e5415984890ccf26a41b7462b8926223425c84b5102e1f04412845f0b76134c2688747116e20aa2f2c4130ac910fe1ca82cd06ba) (ReplayFast.packedGroup 6 0x1c0a178c2f10b2a2052178c1eb016a1654486870713020e5c2a78553123620743b187bf0d72200432e814510a227fc0fb42cf872a23ea155c4f509590856125857d0afe25e40d2c4e107fe0c320c2c2591191059e18282aa827b0f1c4d540cf821a257a048c4230121029e10d813d02b101260f5828f0092084c0678761042a029c3de82cf015725ac12d8727022215744b5825b0e4e01c42ba89b3069e12dc0f389770142160c1b2816703ee0614443855f0ffa0b54482839705e2005c0b485310a660f1427e8579008a070442e813701122564055841b0bbe1b0c2c4418582b605841e2416783ce204c40d845f12d6096c393807104961dac2ba89b304560d944d7834f096e25dc4d087430fb21b8c3d4858303de061402280670abe1ff416a835d078a241417881670422041407d895907ca10341ff8579127e0c34295864f0cb212f427e86c3051617d42c481ed01c6108c0d243c58a6214cc2708518859f033c144c5991041029e02480cf04261d8410a81eb0b3220840f3896b1026096c393855d00e20acc1d1858306ca206c4de855f0ffa0b3447d864f0caa196c31b8939014e0b82006c0310292007400686ae842b033c0e1c595104d061625b87db030a056c0b74185896e1f6c4e2804a81df09244c140cf851e01242a980a4816b16542cc8822809307ac2cc80490e0a208441680ef094602d43de83c50052070c29a40b5809208542cc882101de128c0f58595104e1c14416824b0b060a3c144825905b201dc0c284a3075e0b4c0fb86ab0a1e14242ea848d016a02f4012804b00d6033c26040b5816a02544fa40ef83d6165402488270b3220840f387050b060d9407782cb0f79079e0a6898681df141c024881b042a1d842ca88270e0a20b4125876b03d217cc0f58599104225dc1b282d9059e21ac40989af01de079c3fe89490182026421580d300d50646159845f0c3219e40c8821a8a0f012403b87048983225c209840d0af508562cc80490b2a209c0f581fb10421c144b5824b0ed6085430a855d0abe1ff41ae88ef0e86241c393882112ee1f643d4858306ca206c39a89bd072a21ac40989af08be0acc03b81f7028a267423783f507d222542d3817f099a140c26041b5836a14c20d2c031006616ca024c5990aa6141c0f583c70aca124c2cc859506ca0a3c2a8854f121a23040d280490ebe1fec41187bb10220d741598395087e152c3bdc5e5028a092c0fb8a0508e9141e0098702838700a41e28506830b1dec0ae850f03a6070c29684e103091dee2ea80c5017e009404a804a8d57128c41d849102ba058c2ea877b0095141e0ae85d50d560312171c21d018e0f8a165c029096e0d3c17189e105960c140db41918d5a064423740ef86ba0e5407741e787220ebc3fe835d01dd06ce25c802905ae231a0d2c90d078e053425789fd139611fc16b80290a0e06cc43c82f5034a0d440f34a0580da15bc0f486a093fb0534257868c93cb009406249bd90360b6424984970932204c41084e9137a0b1c182834b036d26f625584e908f925fe1fa82b906d125de2b7876b049625ae2bf857d07fe225a456c4b711591cd63de83c500521cd24a3c35d072a0cca47bc04b038214c233ec4970cf91aae0ae85d50f5507ae2cd8583051e16540f5880a8cdb07a43b54585838e07242d6442580f61c9a11ec22b047608f44b58976841b12dc29541fd894614620f5c1fd0b360f84355826303d6154c4fe41eb80e204442a98759128e08e42cc854f100e201425a892b0aa20e4447b87f510060d74046854b08be02b41c485df0bc2178c2f38585084a216442886270c8e08341b7829703d6055415e81c90cd9251e4d0873a8d57166c2f9871e815f24e435580ae87c3166c404426384be098c1f0847483fb1dd40fe46ed84be098c37683e1849627942be857f12f20f844a8830c906b0ae41b547758eea01f44148775906a1dd440585950f1d1dd641a89bd0eea20241e089468eeb20d43c7877512fe24ac4ddc599100d1dd641a87e70f1e26f43ac82690dba1e8c3e5839112fe0ed41e487f50f6a0d7450787750ade07a4416825b0e3e21ac401854b0566153c40282cd092e117c35089bb01df0b3424b845f0bf2281434280ee937717e4329ca0500ea182c319808f00a2194a4bfc809106b20d42cd8a1f137624ac4bf4a1f878226ea4a3c54f12560b5c4a38a0c943b128c47b4947878200a425c891f05ea0afc4a34835906a166c5084835906a166c3c548359376166c41a892b0b2e1e5241ac82d0b3626ec1c883b507921e344ab83ef0a9e0d743c28793059a26a4343865d0f2221442a58834928f0d6c021815f067114d60ba81730fb607bc4ae438f838a251a060c07701320304014838e88e702e40fb446d88da14d4239406380c614b250dc74504621cba50bc24b0ed50d0e24d82b306860b7a509c35d012122f620188bc9423164c3cc4a0f80ee1bda3a4c26904c61d224d7c9af0fdd28360428a0783ee05344c549ff80da23ea4fdc4970f7923ee2a588fa8e6b01dc39a49f9896a27d24f5c19d13d527d63ed817493d70e3416687b093cf12dc4f349e9828a10fa4f3c35305e9277e2cb87409387092c0f949bf8bf6186a4dec5531052154c4de466786ba0acc33386e48a8b1b943258544937b20244ddc59b0f2d26ce3be882690bb2174108499d88be)) (q (ReplayFast.packedGroup 6 0x7410e819104360324001817d012510ae40987ef056626bc125876b0ade096c39382590e861df4115857b0992225c21583e3018e157c3b081e9043a186c30f8007112a17041b780dd0a7e064c238404982a20a240c280490fde1024239428982a20a240c282cb8b32079c4104289830a0f840a882cb0512102403f8383125e0b22144c18505110b2e0a8818510261ef401f87fd073a160c3f78599009220844b5825b0e4e01c426082cf011a21443b0855d103626f422f82cd0ba9098e4b58288831f021c49a41858aa21a1c01f8151095a02440c782630142061449580130aa6153c2ca876b0596166c3fa88030eb220140f4808d08be125c16689150c1e18443258663090a161c1c6459584961bdc1bb857e830b054425684cf012306141dc8090895b1a1c2568551007e02841e5892b09bb166426e44ad84c6054401f85510a9e165409f87e50fd21fac1ce845f092e0b342dc876b095a084c0f4808d122a183c308864b0cc612142c389ea8b73092c37b857f12f215f41ff8069061a089e26282268b2b04fc3d844dd827e1fb2267c59b1375098e1318150895b154c3aa4473874e17a2237c4dd099e190a0e1c14b10f505460a881c2868f170c3248346831f063c3da818f07361eca188c08d10b2196c1884423851e02920a8c59502a2108c1dc892b0169108e2cd880a866f165c4114311936a2452165c59b0f690aee0508012852b01fc503418f874a0e743fa4151827e16543f8414187fa24b2053c50109321212048c409121214da01fc03f0b060a3c04880a70fde1dd41dd8595104e102443640a78122029c08ac3c1107d042e09e891b1315029e01f80910b060a3c3ba890d0b321fb2048c03f0df21c14188892b084500fe256813f031e206c2ca882703d61664410896b04b21d0c125876b04b61c9c11589770fb21ea4371804906ca28744d7855d0ec207a404881c9052a071c053861b0c1a001419b803f011e156c3fe403f8ba200fc2ee86010229029e0f4801b043a05f40bf818d0192032c01f85bf111218042d583f5014e01d430585ed01c5024609f81eb0b3220844b5824b0ed6206c2ae876103d228744098365135e128c12c874304b61c9c11589770fb21ea437180490006186c30e85c70c32183430286230d8e001419b8297029e041c085814102f605440d78589011208ac3ec87a90dc61c14048814502e611cc0ccc077017d02460cc819b006600c426685ab0b5218fc2ec80908283042c4d685db0bfe04565098159028217ea001c1e9003608740bd817d02fe03240658003052e04544d680d7111217fc2d584db014e05240cf86050c1d000e0f4801b02fa05ec311862710b2001405385fd0c0216a401f80750062052415e80030b71063e241813f0b2a209c0f58599104225ac12c874304961dac12d8727045625dc3ec87a90dc61c14024858306ca17943b081e903ce0b2c4d788130f7a117c24b82b30322182c002833702aa054c0c7861b112a17ec23786ad06be052426d8870831f0644312804900360874064818f052e04544d682bb029216aa0c7c45f0392063c2e886ad0bba19dc509828a8bcb120c09f8595104e166441081eb0b060d942af873503ce1ff44de89af10260e54166845f056617544288679121e0b3a2eac6850cba12142c389928577117c00d821d02f605f40bf80cb01ae17342d488890576136c44f45b789ae11a2256c13f0e0a12b40e145858426182417840a783d215bc05383368323152c0c84535892e1612006c06f001913fe2a5853488c3125c23044cb899613fa2d3c3931351064624b81908b0b152c2f2400d856e00321a1c54b068514d61ca866688c3152c4ce41b3879206ca156c2ad08c10c1e24b830689ff15c427f452b845e2382284c02713cd141e097883689eb09342db4325864a0b22256c77d10590bc608880710159085648d8686827f04fc0f5818592121a1a09fc04903d60d94178813f0a9e203c2cc8811121a154c37f85510eb61fdc16a808d030a1edc35c86650c26001410a8474830b12d4284413f83d60bc4024813f095a13d40c244c18746130227ac553121a24ac2a783910d1e1c043ae84f5011a1c8c260c11100e2266447d44ad8a9e24243dc41858a9e166440c413f8a9607ac1788049030a12b42a8813f0a0e1302284c3c3069e24141774507872e154c49583c30e9e13d40468715022201c405685df0bc221644288005127e11d41f28932827f12b415984970746154c22f854b00922684283835d0bca08ac12584750e9215bc28487510da61d344f1872d022201c400685bb0cfa23ec35084c90cb204fc2bd86290bea0f9414b81090b0914260f486348a0f07ac27a89a10566125c1d185510aa6117c2a580490f8e1e843ab873904d2085423a856f03d208b40c8860b0bc20824103815302aa1c740888071001a02cc00f88d689eb096c4b444ad8aa207ac256859912121eea260c9090f6512b62a98049095a130404686b9100219940a286131386001423a44c18746152c3af89e300e2199a256c5990ff5061622f854b03d60bc4024855312121544256890d12561b3c37886f50dd61bec3798391042a061437685f306ba125c15982cd08ea1ba437386750ade07a40c886530d4112b60f582f11212154c2a585990e061eec3af87fb078e10fc24b82b3072a0d743bd44238b32) (q (ReplayFast.packedGroup 6 0x2c414b8891002e0e3a06cc821094612dc40d87bd03ce0e7424989b702a60554166854708be003408e80ef027e160c3f784d9047204443d487d90dc60c442ef85eb0c4619dc35a80ad01620a5c448846900da007c0c982af0b521a4c2e680d901e2223c07040d9859a0e344418665085203d42b480d90aed047609f81110f521f64371825f04ca099c0f3839d059a26dc0a985ad003e02c42ef865b10c2245c1c640d181d21c9c413859f0e8608e42d08821101203bc3f7811d0f7a0534255827102821d8409f85551036155c23f84810ffa1f7c1ce82cd085a0f8c06380d10ed609840f4856d043a090c48a40d1885a03440b8883b0cf6163a0b8c7db09fa1444291804b08b2016c0b8814f03160e2c2a1853f0856082a0c5c6650cc2184c325820b0a82122a086c59f0fd903b61e8853681d315642f9854d117e153407687431012209c14988f303161dac2b6876103d203bc3f7840b020e118c11d8087021a063c3058619043a031c07483250705063e48a81e68233151c26c856d03d2125c22f82090c16186433c86b70bf2086c234857707aa05fc0be82a6821b03bc3f788270ed615b43b081e9020e23cc23187bd052604fc11d8119021a079c48a839d0c1618442aa86190cc6206c10d821d059a05fc0bd80c7071a0f6c0c7418b81de1fbc205818a831f0534255827104c610b41f1418b820e09240c740ed8a9a1d0c0768761104e23cc404813f0ed608b411d80d5045e204c413854709b21d84077876b0ada07a4130823b0f521f640f3885b122a182c30c86790d6e086c10e857702fe062c1eb81b9062a11c422f82318aaa206a117c0ef0fde1dac2b6876103d20984205813f11e60534138848104121f7c305842d0c320b8a116c56d03d2098411d8493094612ac40d881308be13642a382090c16216430c86790c46086c235818b052d03b607780ec8393160c03e413f811a079a076c7ef0b0620242058249010e072433d80cd01d903be001813f01de08bc3c08231045a20aa117c13f000608bc395824701dd03b6076805901d504fe148813e845f03bc115890a827f04fc077822b045e1c9c18082390e862324187422f827e03bc115896905a104fe11e80ef059604fc3b5822f029627c2165c0ef12520b2a11ec23d01df000c0778291105106460388549138103be2a683eb01dd03f61a9889c81df15640c882f101de03f2211c7db0a5d06860d0818085e31564178400989920022178c191084611cc077c55700e203bc3b087fd072e02342c282f10a7207a42f0876b10a2092c41e893e88e7167c413442388760644077876108460db42ab87fd04960e5c046876b03d21612215c97d0915108e41387610322108c1cb81e68847155c3fe835d011a18aa0c8c19107d715640f5425787d620d20c8c25703210f862b187d109c22042143c0fb050d095e2f9825685a30b44404830f8b462082168c25b0a9a0c3a12bc54d06de1564413854901de000c3ec87a90dc61c9c3b0824904ae1dac3a1856d03d216840f3835d072e25b448a860b0c32214410d821d02fe05f41ed80f105a219a44d8893c86df242c39340fd81fa209a077c00300fa03bc0018828848f08e41238746845b08ac116822f0f91014e029800e860308ac393880904720c021b6c80912d62082187c57f0afa101444b42cb8e5208e4123874481df0b2c07742ff881a24ba165c55904be15343b082610ed6092c11189790afe15f44a284c508250afe12c84f681df03bc4138291800601f2144c35f06d909a616784bf128d098e3d486e30fb2104c187888883fb0d741c440ef80060834077876b04c2000c03e81fc82a31f6c0a840ef800603bc106c07d105103be148800301de01f439381e706ba0e5c315808d03fb15643b040ef84be03ba0e4c0d5039107ae10984230ec1079e2ab87fc8393072403e89830e4d0726124872b03231534393418583da05f400d4151804e019209fca1b04762192055c4e90e3100fe103820902aa054c46b4003800600741f0400382a200fc0018409076e17a401fc151007e0074165403f803a1fbc2cc882102a226bc05581eb007e1c9c12d896a807f00743b0803f022200742cc8821000607ac1a7815104d2084c4bb896b0456092c12c876b0e8607a40c8813f12da1ff40e48185052e188c361858909fa08320e4c8970af223420c8c3910756161404687fc827f08ac1a78111083604fc22a86250af20a5c0c2c1c5113904fe42885ed087601c43ec87a9083611541f2840d07fe24fc08480df01c6104c0658033097a0bfa055c01d0fde166c404801d0b3220840018151007e0a3c055411d876e12a42f8883309be050207ec5a1101102d615f830c803b166c00e813f00061f9c1de892b099d01261a7850901f9007602480910039024e0a6811c8093000c48d84dc803b000c48d80b4800706141f08151030a098c0a881850b3220840f381850b32208401f815104b60a240508583051e000c20483a7110a269c1be897b03de0c141a58323016e03f402181e302ee07f42974003830a00fc3de81510efa092c3b582590e86096c3938111102601242cc88210ade08ac14487d90dc61ea43f789af07460acc0388003038e072421583e506d6193c32c85c70bea21540f686a4800701c415983a3022215bc14b86230c4a189c2e388510bc60dbc17880b30a86) (ReplayFast.packedGroup 6 0x27dc35642f180fe10ba0c7c233031d079e24181e682bf120c0af413d890604f2177c4830a2d0076320801c85d7120c1e241b7890606da0b3c48302cd0b0e161801c82bb057400e42e3891e007216ac50f00390b4628a801c8597155400e42bb8ab6007215ac54f00390a4e251801c8513127c00e4267894a0072132c55d0039098e250801c84a7124400e42478a1a0072121c48d003908c624182d4845f120c28c422d890612ea113c4830ac108660f084ab0a6505661f38288802b00543178158841709140c9829f03be09ca0f3c1c10a3107261ba837b0189071e1298930834b0a7c15281e504e5057e25b81e1053a0a940af8a0902e9057e07d805b05da23da09ec1e1096a1594490829d027a03ec3e98273009606f40e089f90a620bb40b4413d8086010402d815f13f1007600e81e70f25018e23c82eb1315007600e881900c6094440e813d0b22207a09ec1c9103500760d28805003a1c0428d806304821de4128881d0ada093439f824f0e4608ac40d813d031a1a3c4a6880f0f72124c0a083f7072a250a0d2c06304a2089c40e401d9036018c128881d049e1c8c105875d057612d42b2801d12120ef440287eb0a9208bc2a8881a80c708b40d2881910360864347880510721cfc0f981f5028a01b443a87eb12121ee403186a2834b08c440d8219100a246c3dc868f10721cfc10582b3034a207426c854d03e607d40a2806d059e1954429846d0926071a0d2c219100a0bfc44c81a50af9086640d82190142082c3ae8227103a090c40c8551113215f44bc84e1061a101420187230fd6004c2a5822e848720e439f84d310360864050820b0eba21d43f5854b12161c8c0f9814504861ee42a885ef045d090e32f86a6844f206c2c9854d103d089637b8069044e089211ec10f01c508c643a87ea845f10ec3fc86c50ca20382116c879101d08664168700842b0a9414f82790509082e2a9881a838f071c2b241e78522206a00ec51b00fa15342a9801d010e07840e3880503ce082c01280bb054609cc2c98169103a07041e28519060a0d5a105c51b003a021c0f0802b008601742c983c51039079e0f0817502be00640de8a0b0545071e4a689ce8387151c268849b08d106e6043879683270a9414e812f04e5063e2b7821d0036032434d418d896622d20b8c12f054905060a0811502e1062e1b08717054e16da0b8c7ed121a1f9c2a689d90fe1050646081150fda078425a890d04a205020b4c31f141614c4151894b06ad050614e82a512e20704505411f89b6067c18b846c8093012410640918a9a02443cd878f01eb165c04340e98ada0a2a043c5510f1a03d43c28795096a15941c8808702161a1c2a9854f0dde004c03e81f70f221d2c3c98145011a0b34400878b07721e3c07486650c2600143b386f7142103d63ca84b50aca021c48d88b5077a1e3c37780130f1622ac2a9841f0e9607d42c980f50c4101ce03982b4823b0ef41e189ee81eb19943cc85c501c2255a043c795010e1e142598565010e1e141de878b07621e341e1878f07921bbc1c8879500da154c3a580a5011a03d43c8811d06ba06741c4865d0226214448e879912ae264207ac0870f0a0ec43c683c90dde154c3a583bd0f160f0c3c7839100da152c07a864f0cb6188408ec41f115503d61ae86a9123a24fc4f68798810f021c2a9810b014a1bba043c07f023e03d408f80870f220b643ca84a712ea1592043c553023e1e3c036874b02161bbc1d285510f1a0474046878b010e1c4445885df0cb6153c03e85bd0f2504fe046865b06222184491838c823f047c2a8878c823f04fc3c5811f0f2201b42a9811c827f1e541dc892a823f08543ca411d82161bbc3a582cf0c9e196c35c854f0f2504464c28576821704443c58085078203d408e810b0f2904762a6879b023a16443cc411d82221e2c042854d11021dd2088c86b0221046e2c9807c82230d940d987910f0a01dc07a83c70aa2153c3c681f713d21e4a07ac54d0ee903b61a9853081d3107c1c640e180e222c206ec0030fe603bc38440d986060c2c27c40c786060c2c27d406f812a23a2031c8df059d014e0a684ab02ed01262a6804901de070c3f740498ab2072402480e90e861c9c02988e5039603bc3f784090afe092c3b0876b0aae14ac3fe405381de1fbc410806f0e4e031c21d87610fb2028406c824b0aae03743b587fd00c60b64029406f9226047a029c39b011a0444295826103d2071c10486110bce22c4058806f00a6108406485ca80c703b420884030f12225c465850b00c503760a6895b04e21e2206cc43b0e4e044407787ef0ec21ea437180a1092612ac25184b71026206c3de83a50aae1ff404689b7059a055408d80ed07ca100c3c48897097a142c2be824b0ed614ac13081c5062214bc318866f0676110c16f82b10839031e41080ef0fde1d843d486e30aea160c404836d027e211c2048557112e1ff421683e3018e285c08882390a5609840f482090c1617b430c821902fa06342d280dd0d9a01bc2d5404983920122068c7e707521fd2024c8270b3e209c06888130e8603a42d0876104621c9c06c8809104203bc3f7828f0142120c07087bd069e0edc2ab82d5009222b417783fd06f6240c078c16903ed038622f813f0a8e136411c8111092e00340f3811d092e26dc0a782cd073a0c442ef86230cee))))) (q (q (q (ReplayFast.packedGroup 6 0xcec305861908ae24840af83cb0839115e2b783910db208ac1268251049e087410d87370fe21c6c065817d02fe164c1ba87b10d0e0b343f4899b08be125c15386b088a311542b2854d0fe6078414e82a30a620944228841c88ab15443f284550aca0e442a987550a9a1fcc28d81e1053a0a8c1288241020e1fc43b881410df2004c04680050c22179c0588593002e049409a80190095115627e85510fca154c3aa85650a9a1fcc15a851b03ce050426186f9011a0784009853308aa1ec434383cb059a1fa41aa845f092e09cc24287710d16184c002445583c2154c2b282b50a9a1fcc227815f04a211462c987f0837706ec025444f896e1142225c7db0a611116042898a87f704d40928444861f18b4335403980720c3a0c5c0390315063e01c818e872700e42374371807216ca1a3c039068d00fe01c803e819f00e406742ad80720ab2153c039054d0db601c8888866300e42da432f80721732196c03911ad003e01c800e865700e442a4203826a09da061c5410406122201cc0390fb1026e1d580290266030c151809b05090c261a8813501a100ee0a6868c807300e43ee807d0b22164c3ea803b0f5a0bf61ba8308807715443e3803b0f860e5416c803b0f860ad43438370807700e43ee82fd0fb2164c01d42fd8fb20ee449587d500721d4c3ee42fb829a09c217cc3fd061907ce2198061086103761f3844881270f9c2c04039807215443ec403983e600e419887d4807b0f9444c40398fb200e43228787000600ee2a687e080731f6425a87d90aa600e41c8856480731d443e3844f03e600e43e7845f06da1a24331803b0f861f64197832d071a023437a83c1010a0c244c5403b865e0cb41c9899280731f640f9844f0f8e0cbc19680930f860d741c983870cba214422587d50aa600e43e784970a961eb4460854d12561bd406e86a90f0e255c0af403988961f543e3832f065a07cc04987c307260d741c3865b0cde0bf417d82f9007a00ec01c832b1322191412d878707f6045c473444b83e60cc63ec854d0b2e1f82049c7d9089e0bf417d82f9007a00ec01c83310faa126424a87ad01262592198c7d9089e0cc43e7849711661eb2198c7d903e601f4322859b0f0d07ce3ec87c708aa1e1c128844b089e0bf417d82f9007a00ec01c81f307220dd41dc87ad0f860cc4343896483e71e1c128832f065a15940f981f50afa226423b806d07ca0f143e787c30a960e5c36a445585221f62229c3c508620d3c274853688a30d3c299444f856a1f62226c3c510d9112e41686f488930ffc1864447878a15fa222c04b03aa0b54298443b915204cc217418b8a8e062a187c233061d05460208150879b10ec1e64139887604e209dc43b0275105e21d8416882b10ec20a43d188760f421e5c43b07950d5e21d835686b710ec1ad4437887610da068c45b01a110d622c80d08867115c068443188aa0342217c45d01a104c609880d0826b04d4068412382460342092c12501a1100620080d087ff0ffc06843fd87fa0342216c44f01a104ce09980d0874f0e9c06843af875e03421d5c3ab01a110ae22580d0885311440684421889a034220ec45301a10d361a680d086ab0d54068435186a203421a7c34f01a1103e22480d0881b111c068440b88660342204c43501a1101e21680d0880710c4068434b869603421f5c40701a10f9e20680d086930d2406843e388160342094c12901a10f6e20780d0878f111406843bb877603421e2c40901a10f0e1e380d0875b0eb406843b987720342096c12d01a10ede1db80d0876313841d4c4ef06190e3e122813c86eb0f0c068437186621f3a023c0470ed50cc6198832d0656117c24b82b313190db619683310909070e15983710a7e070a068c0d1101109b60eb824d0539064e25b89c882d302dc152414383d203a209fc12f13c904f60f08192812f025c03b88d50a0e25c413b89250179034606886fd105a034437e886906da1d4c0a6880306da04f426c814b0e7504f606886fd0aa21fd440382b5031a1ed4166849708be0db42a3814508d619dc341848509fa04fc06886fd100e06340fd854d096a1dd412081e102d1034615a813d100603443f380ef0f1e0db44dc871f029a127423a823706da1f9c257854d101a159c050847f099215443fa89cd140104f61b6854d101a159c0a180d10fce03bc3c789b90e3e0db42a887f50322237c09e414381a21f9c077878f13721c7c038836d07ee1524115824d0e7613642bb86bb000e24fc2a887f4827b1e3c1b681f3028a275c4038553027904661fb894281a302841b2887d10060ad41c78391077a03443da837510ea1e3c1158241049e093423a871f0e760ea408c813f8aa61d6208cc36d0a8e117c24b800d059a1b743d187cb011a050c2d5811904de09b4406801f021e04fc2ef80b08753004c2a68807075220321c7c54d101a0e3c1d4c59106d90e3e495880686f30de40fb4389877a1a1a1bac0030a9a20321b6c80906da0a443c7436d90160944416837506da20244058251071215940f9857d12f211dc49589a110ea27ca1c4c37506da2024405838913de0e3c1d2c251056a154c0af857d12f21f121c7c38912ea20221c4c37510160ddc43b43759132202a1b6c80b064b094448543178242075218ac29304a50c3e0c2818e860709140c9430184ee0a8a17fc2cd1272) (ReplayFast.packedGroup 6 0x64408d8742831f08543a18191031e224c39e8251064a1c2c15a88750e6e09dc39984b90aca0e9408e857e84ef0944353865510a61a74267419184ee1d0c0c785530e5a154439c808d066a1324155873d03221cdc1cb82ff06261cca0c8c1910e8a08541e28898855708540c88745066a0aac1a9c3ff11310cd60c88745108a0852155c4e5055506463a187530e861d040c8873906470eb449541918e821d0c25a83130e66064415a87430aca0ee439b818f0d72238a0c8c743096a08542b283b90e6e063c32e885103221c2c09689671241085610a8730831f1ba43a1818f04ee1d0c19184af0e7a12e439984b50e82000c39889df02660cd439b83530b221d121a9c54b012e1cb422f820b0aa21cbc39c81e90ade0d742a2433587862832191c2770e860c8c19a854d0e8e000c46085650aa2238c398873307821ce44ef838f059a1cdc1ae81650e5e169c39e81e90ade198c22f854b0c8d0cd63a183230e8a15342c98746864713dc3a14215842a1d0a13bc2b50e850856001818f8a9a1d1a0b2c4e9094e059c4274161811a0d8a0adc031005e07a40c7411182b608741eb83dd0221056e30d85c70bf61ad41ea8576829f140c0bf85d70c2e006a02ec1610a1201740ad85591052053c22883230296058c0b284770b220a8c10a882104ee093c1aa848c8647142402e815b029e15640b0850d0e0a114419188668233125c08c432390522334413856710f61fbc1cb83230456093412787430e4e145c50088130b221324151882110ae09da191c8cd023e12ec410414f8ab220a402e850904ca14342af814f0b26209a0a7c2310ffa053c44988cd04a2204c0b1816510ea07d43f783cd00da231c33e87bc82a31144151414186a60542053c2cd0a02162436586c90cc6192c1c3853f014d027621682a280cf14c429984c303cd0176284816104ca1564414805d028a052c0a687431026157c22f87fd00ce1fbc43a807f04560904128876b104e15bc2a384d90b22208404e85770d7622542388891055e1ef41c08593076d0276409887504a2209c2a383350e4e0f941f9837f070611e41db814106461ef424b846c80cf142402e855f0ffa02740a6881302961d0c132855910521434382839706ba26e439380710a2a07d403388d5009611bc348826909661ef228bc39709b2280228ac22b048209443b5882707ee15bc4ee447788ee209a02ec50902c20994286816d03ee21ec3f788cd104e15644148705084a157c04e80670ffa23541cb835d0322012c327802700b6017432d87bd079e0ccc2c9841b01a1141e1d1811882c31424283851502c2233228ac09d0509141e283882703c2143e2c8882085cb12dc172450d812e14263cb80030a0f156441442e5805222a417244f9819603241b644f78786159226ec2b109b61ac2268c13307760312259c8870965133e22f84971431130640b85971021063e0c2818e897f1eec3f6867d102101e603c87ee897720a42c88826896720842cb8828895b04c4091804a86a304c41a880d0894b10d4219834f079d10be1db834f085d11361dd844c894722a44aa44a1848221e20e8c1d112e1127e27088bc8923159c2b787070efe090441643bf80520efc062448f93721c321a1c35d059a0d0a246c0650a660ca401b448385720dc223cc07f0bd20e0c1db82c888ef0944237c46f08c511b6299852f052613f416688f5112100f601e836a85ef12dc1a782f686cf057446740758a96214433c836906d60d7c03a8367028e0dc2079c0f3035e0d1a22cc46900ea0ab222bc3c50af5013e3f784570fda013c34383130423165c03e409d84f20274108440b824a102c06844558362131a180c8a9069e04cc21780d107be12dc0f08902809f013c3f7403f809a00fa16dc433063a0342101c3e70af5047e3eb820308c504362b582a6809f115423c878b08b21fc4128804f08ee1dc2027c10d08f21e2c22c83010fe209443f787ed0fd21234027410d89061fba027c597009e071414e825f021a1cdc0e6890b0e360ad424a84d30db21e7c2a8846f0fca1d540f4811f0cee11b418987b1056e1b9401c86170d15047e37c88590d06245437285ef0f61013e2b782b50a02043439b890b0e3608cc24a84d3009e147c34b869f0d321b0c30386790336067c08f817f02f600bc248404f856a1254086873709a6013c340868b08da244416d85970f620c4e25c83750ac9013e2b782b50a02043439b890b0e3608cc26986d90f3e185c303819b033e05fc0bd8313009e00c424786c30923165c36c879f0aa2118c3f2825f10fe1622247c4d30cee275429c85970072097c231448d88f21e2c22c87f10917094434e44598fda11642a687ee890715343f9447985221fba23bc10d0fe208943e64023853a0a7c011828488e70a14151446f84ee04d410a446b81960dc2231c29d053e0494142445d824a04d40e787d30539116e0d582a4837709642be41ab835606a402c80fb0375043608689a10fe1043608688390f1511662c887f2821b043422bc7ef08ab01842a6878b00061fca228c125026a012a180c8410fe10b961a782f483cb0d5406841b785ca06da0a0c355083a0c02030c4b508aa11440a08771048209cc0d281e500c214c20a0c5510fca154c3aa851b08a2097c0a086f9011a11542b282b50a9a1fcc0f481e1002614b429880050992)) (q (ReplayFast.packedGroup 6 0x146c1488087056a002c37f84b5002624ac0f08553062615441c883b90eb61edc3fb835b011a1ae416680710cca02bc2e28017015a05d41b48107037a0a8a002c51b0522021c005807d000a00641ad804700ce1bfc1d0811d0e42044c03880130aa615443ad87f7011a107c0fe411d84aa1f8c1f0857c80cf146c1488087056a1534253816512b62644274856504aa11f408e81b6808f146c148808700320d6c03e82b50aa204fc3ff4019800a006440a84a707121592002c047000a146c148808700c2006628d8291010e0ad4005854d096a24ac0f08553077a23fc1b0833900ce11dc17540058a360a4404382b508be154400c807d0ffe12d40f08553000a107c3b187bf092e0f644414047803201f428d8291010e057c023898082bf0d9428d8291010e002c15a82511256154c0af85510795006628d8291010e002c38382b51256154c2a8801906ca0f2c128815e8033002c24f86f88017146c0058291010d002e00584a70a9a063415a85530aca0f0c0b381e10672019c298897101760062005c54d0a36002c0fd84b5041a000c043818d125607840dd82b5078612cc4b881e106d2019c0128357060a079c18f41bb92560f0c0f0818d096a002c0fd81bb054602ec1b3801907ad06ee49583c303c2063425a800b03f607041eb82b4804308d40c4400b80160f0c495400b856a02842a6851b087e1dac0dd818d012e1d943ad874f0ade117c24b892b07220f041da835b0eae152c159835d083e0b3421e894704d20e1c005866103da00820ddc54d0a3606ea21fc54d0a3604f40ddc1bb010d04f6120813c87bb23e41ee830c887b133c33f86390cee196c15982cd087e0e541ae894707860b7c21e846086d3068c0ba406780ce0a8a138c4ab04e10c861bd832083130da414881890422021a1ccc0f310d106ee001820c831315341b48291010e06ec4ca879881b3062406c418f88ba063a1b4c839031d06ae0d5818e84db09b40c74225831208920e3c1c7031d031e0c480c6866f13d40c7431d9342063a18dc31b031d076e0ed818e839f073c0c7428f9172063a01bc189006d09de0c484fa83af075c0c741a98352063a12ec18904b90936271818e83b313c40c7414b83b2063a079c14b031d03a6126818e81c3097c01f827281871c4c2bb4051904201442a6833680a30144381889b063a014438189b90e4a025c3af857507ee152406183c30aa20c4c2a682b5111a1fec3dd882510220d741ca843f09220acc22f8369028a193c24e866d0515030e18e854900a226e439283f70e06025c3af8365056a23042a887bb0d0e1fec1cc881106ba0b3422f82b3092e11841b481450c9e127432d86830ed60e2c06180e880a30144408868711260c4c13b882280a30c744dc8725056a01c41b286e108ce152c22f80e110460fdc147855106261fec3dd839706ba24fc25f8269059a0acc24b864f0caa16ec32d86830c6e135c1c5848500a203cc16f428f81c2208c233831d13721c9415a828f04ee1eec353865510a6133c3568145099224dc0c788bb04da093422d4277851e164c45540e1863a02844dc8725056a132c32786590cb6171427382770f7615442f785530ff603843af44e784a20c7415a8551062611bc3fd87bb0d721d7a265c31d13721c9403884cb0aa20c4c3fd82cf0f75132e2a5807107de24fc2a887fa863b01f41ad84cb063913961dc82948997164c1dc831305290c76451882286070f0c06882bf88660c741ac41d183a20c0a0d3c1a7031d06c6099818192e6063a055c50b098e02ac15f8181109206c42c7840d12c112ce4b882a2893f094444c849f0af9123600186ee89130cf426e438794060e1a23bc043008a04e21fdc3fb0e0909660f4828a8377063c0dd82590afe139c06e43fb87f60a4437743fb856a09442bf825108ee1bfc1fd8703078a1be42a8854d0df61c2443b806d09fe0c4c37944778afe1e0c06e43fb88da1c2400186ef08ee2262131c34f04c60fea23bc46d0e12000c37780dd08e31384422446d8b06119603e8704887709640c743e789da063a1d2c34f07490f76208857a879309bc2c4435b80c21fb219bc8250006021a17ac34f08750b062a3856709b215da133c3ff07ce104a0cec55100fa000c3c6413f83c200143df813f083e251c32e86610cf2192c0ce868710290676282885f099d04fe25a8336808f0d9420f80050f7e154c3b18385014218841e58661111a24ac2b2864b102a208c3728266800b154c3b184b91182159438385ef07220ef404687f100fa107c0ce86650b8a184c0708005008e1ca2097c4b90792247c01482c105ea0d6c09787ab027d0f6627e83d78a620c7c19cc3570672010c0d143d582161bba1e6c46509950efe1a78430874b12b4068401b83d209bc00d41dd83ba063a1b0c411125d0cce39383330ea61ca2199c727051e255c43a804f0afa210437382b5051e255c39084c906660c4c2a8846f0e2a1c7438683a3011a0bfa199c28f12ae146c2bf828f12ae21d41938415107203620abc65b06c20a2c1ec8332804318dc325815700421724300438f846615bc4b1818508d50d8e1af83e906d1082e02e876083a30744105433580ee128a011c2410045062e29f818a864b02141df42ab813202fa10ac12d054906be14f829d024a07520c8c3a706f9055e2428489035e055a0c7c18f0e8a) (q (ReplayFast.packedGroup 6 0x15ac088415b8466056a0a7c571029d089612282248507152c4cf41c38a92070a134c395068509261cb8a0083a30fbc0e841c183d207020c3c571030d08f62a5897e844322a41d241e3872a0bfa024c0030091069e07981a681db078c076421f83c2113a10ac8a906a106ae25582fa80bf017c0d541598a920562039c3a300e503f60f180fc83d7001427940638a9a018a0cfc00512dd02960f580a50f2d008600288130f7a1c14166839500420e620cdc00b00a100c6005882109a6119c3cb81cb1062241c115824b008e1dac0f4826110d2051422687ef135e0d744ea86770d02171c08c86070dc61ea40a2819f033600bc019803102fa023c2b9837084071ef400287ba83fb1b8c00286e083db101c10641e78e0a001438141db8f5200143d341d9869623b2008c1e904de1aec30d822b01d2093c160801b008e0fe400841d180e2044c07141c184c2081a0ddc249008d06de0c487ee8367100c10641af83c2024a01cc1e902b608f401c41a781d2075c0d341ad8a7a150c11980e3043600bc0be817b0659063e41088f30f2e03a42ba859d0976063c0ed41a583d217ea0c6c3e50581061e266860282db09044a84167846a1daa0b2c405008d019e1208066826f0a3c0eb8187034d04a61fe83eb06190476218834906190396120829e81bb001408580a680eb204c3fe87bd059a01d2005c0dd06a6002a02ac17d02fe0dc2005c00500aa002c085820c81bb002c10680bb800a042a055c4ad075e24ea02ac47100a9024e09982a4811f086c4b1817b09f101561d4825101260c32008c17f071d002e008889900aa13bc005844880ab2114008c01104060154005830c80ab00441ff857a802300440028897080e0ffc22983bf08621fbc3de833b02ce0e5404740118016004420383a900220f1c2bd40118722004419d834f084201541dd886f009e023e4ad82cb000a15ec0b384c9059a204c03ac45f092e152c15986b080ab155c008834b0842256c20e800508f21292008c00b011e00442c780750a2210b4256895b125e11b40778479009d004603a80110016015407783fb0262023e06e843480ab002c02a83dd009d0156008800b09de0c3402a804f088e088449340558ab22132008c00b0022013c22383c508ae0eec21a84ef01f604dc07289270619004600580dd0596001403a80ef07f622a443782830cf60e444ad843500be0a1c09480bb0b1614bc0d681bd008e059c29884c9092605b40a28813059a0d74002851b0a96117c15982ff08c21acc358801107ea01543b0808f068d01d600287968017142c27081650af6002c210818c8017142c0b2858f001604743e9400b82ca0b2c285800509c2115c2c7857d098e087c027816706e6156414380d1069e21bc1668395067615ec1ed804707ca12f43d486e3001602ac4d788130566117c24b84dd05be01d431941a181de1e5a0b2c4e10a1605920c6c4e10a5e11542c7857d098e087c0d041678aae00143fe41658af61384204840d0845042e0018796801315b430d86bb043608742bb817b0196032400440a785960832031c00500a208340318003014221041ea4063814e018c085820c825f04a4023410b8312134c2a882b50b221ffc460876d0f7d029e002820d014e0f0c2cb8050814f042c053831300c6029c002816505ae04ba0b2c3650365029e0028051041a16440534025804a265a053c005014e2234260410b841a000c08540a7841a000c085816500c6001410681330aa6154415a805103a222343b587b70eb61fdc2b7826f072a029c20d8303129623620b2c88d1029018e027820d07820014028800301420f542cb8565009e021426881f700c60e020afc00500a1020e0418046827f0f8c023412d825a011a08ec13503c903b625b80ec80cf019c0d74047808e1c9a08cc5710c7901860de81a2808f011c1488710808f011c00283330e49011e0028725029a15343958597002712bc189888d07721a32005c1d9087615f2004c33107250016005801300fa001428d8291010e07842c98009023a1b9a010c5490566136450a40098a360a440438013000a002c03e859312560ee41ad80210722159c00482d903120ad434381190dfd004e03e80050b26004a01ec3790901004e28d8291010e004c03083b91255004e002807d0ace002428d8291010e12d42b283ad0026062426c8553056a125c356803d0cee123c32d86b9008e1c7208ec24f042902be01581748027004c00482d90a360a440438687008e1c82009c00905b21a1c0094021800a146c1488087045600840d7847500cf09cc09a81a4807b08fc283400980fa002417e859300090026002854d0f82164c191851b0522021c02387150f66153400287c10ace002c379851b0522021c15a892b07220ee41ad835d00e20fdc01e87b7094e059c18d884f047e002201ec0050312006611f8516800b24ac00c800505fa1efc28d8291010e0784421842d113100664958019000a146c148808700160e441dc83ad06b6019c2a980af07f601c415a82b30a360a44043848b099e19fc32b803c815f1c1c3ff876300e20b3c327865b0d720ad2033c2b50a360a44043800500ce001428d8291010e0ee41ad83ad072200640f080af0e3a095410a40af86ba094429a40678e52011e096824f1241006600282fd0d0e146c1488087000a205408e87210027) (ReplayFast.packedGroup 6 0x8341148223078e01a40dd898b083102e600283270076104c2618065016e0d3c06780b90419033e140830c81730bac18640b78ed602e41a784c907ca002c00288270076067c409854703d600fc3cb823b0ada15dc36086290d6a216403283270826130c37180210a36017425b80a7061a1d84298845f008a0bac0f48261038207140a18221022208240aa829703ce02dc0b080ce817313241f2800b000a209c01d819f1026151c0f5803f0f2e08ec2b685770d7622540328327082612f437187a90f7a01740538761092e117c44881e904c211a40a3814902220ac41b8403f80ca001401d8327082607ac00580b902ce00fa05cc27502d900fe0738065000a00ec0cf881303d60c9c00581e100ce02ec3b58419007e21d414c80e080cb0014032403b800a00ec032c10b01ce027201dc3df0132083400283fd0fde0f7c160803b0172039c0d8806481730e6405b403b800a0c2c005832704ee02e408583fd0fde02dc1ef8099041a00ec1a78221095206d201dc4ab007502e6073819f07be0ff404c809d0172019201fc00b000a209c2b680dd0f7a1ea401084c907ca146c2a3845f092e15dc02e86b503c202e43b088590546079c0f4825f01fe003401f40e1881e0c8c228409d813a02e6193800b03c202ec05c84190206137c17c40b980160c2c05c409d81ba0c9c26483e5000a027402783fd027e03842b386e3033e204c3de841300ba07ac43a854708be125c25e8761047e09042bb876b0d6a1aec13781e90b8e22540c28111054e11a2070c00b000a209a04ec09901c2078404e40e181ba001407089fb102503860a580dd004213241f2800b000a146c41387a903ce204c3de856708be1ab415982830cee19fc45b854310b2195c115807306d6047c03889d105fa07ac0b380e10045037614980dc8297001428d818303cd039e04c812281bb039c04c83270016078409180bb08320c2c06e88690055039e04c807f052607840918a07084214c205cc0dd10d102de002851b0342079a010c02101331484292800b064e130c06e816f037e0a3c04c81a3048d026626185210a4a002c06e816f00c306fc11782428043002c1938021016e018404c81b080c30c9c010800500c2042c10683df082501860058327004202dc030814b013321ac13b406181720264005832700420374147806102dd03760a6827701e502e605b8021064e002c2558277073102de010828f064e002c00280a503c202e422884290a6212ac05b8277037a09b205cc12303c2002c0c08277013b12ac0a6802a80cb0014106827b01fe0a1c2288355079e0342010c099051e0c9c00580050616093401080a503c202ec01b8419017210b4210809d074e0ddc29881f702d6089c03280fe817704b412782a481730a3c26f80dd0529008626f8327051e0374185800b004204bc21680b880430c9c18584df051e0374010800b0176039c1dd8419010207d2073c44508320204062816b03e102ee193830b09be0a3c06e80990042149c081800b000a039c06883270992042c3de8813036602ec50687fd017e013c04481e281cf0c9c26483bb075e013c20c80e703ee05ac05e80890f7a204c0f187fc8207002c0d7824f01820eec20c40ff84fa09ec0254021851e137c06e830b064e002c01081e1035e14c421080c1849e02e6222841880430a3c26f80a101ba0264005800501720cec2068421052a0304027882700421ff205dca0d0832020205cc0bb06160c9c00580050a621f6c08183c70776042c20c820d020203fc05c8081017902e605c806a82070344081819881bb001425b8123014a02ec06e4123896e0d3c44540dd915200a4251832105ed029605287048177048c214844a813302ec1858293051e0c9c00580a701ba14a4214835508420d3c04c82a5049e0a5420c4099814a123403b80bf012a026402582d302ba094a06ec293000a14c40f0810a8177029c05d800b064e09dc0a58293000a03cc0b7815d021611440c040bb829a0374149816f02ba029c29880bb08520d541a782a30096040407f802b11421a3206ec1e101b900ae298817706aa00aa191c2d704190a3e002805c816f12dc1748277066e02dc147431b904e1ff40f385670491059e0b3882685c70b5417188fc8067136c1f880330562173a170c251105d067609382a481eb0a4c2d84087810e1e5a041c3bb010604fc1bf409187fa0dfa043c07d01221e642c88086812303d4048804e81eb0ad403e80f506260672051c4d30d5a19fc31c82b309320e8c166851d0636028c170419d8f0a0f540c480870aa61d2c343879109a61ab433b865b0d72067218fc2eb00950c6e26981e2861b1f6c387425d859614ba06ac0d504b904e606a81388277035409d430381aa1052075c0d5082d00de06a8036806b035401a40d381aa034a023c0eb008d0bfe1ed804685fb100402340e781ce011a095c12b008d049e093804684b7096c023425584aa011a127c24f008d01ee03d80468103020402340cd819a011a146c5830519089e2c18226845f160c11742fb8b0610e2106c58f04190bae204820c85bf144c106427f84fe0832140c281041909f613e820c84f709ec10642d185a2083213ac27504190b5e288820c8597142c1064247848e0832160c58b04190a462c6820c850f155c10642458ab20832047c233011d002611a80088223)))) (q (q (ReplayFast.packedGroup 6 0x1fbc04f83b7009a0144054845105be024406a841281230ff4452809081530834049822b09fa151c151843301a207141f2833b0aee1af4053864d092a147a04fc039006209b426c820b0ffa0234050820d0a8e1ef41ce809f024a114409a863b05a206fc16b822d015d027e106809304821dac2b6822b054607840ef8051013e0c1417780a6813f1ef410684fd06b210d41f285770d6a218c053409b8a8e01c41fb83a30566030a049c29f053a049431d408f801200c4096824f053d01360f0814a804b002401c8031008e01f4105870502660a7c15184730456075c26c80250ffa093c040876b009a1fbc1dd8085064a0b6c2198091018101362b6854706ba0fdc2bb86b5017e050a012c1330546078446c83af0816026c15f4009807200c4023807d04161b8c3d4854704be09d413e80ff0ed60a1402681350ada07a401282870ffa036411580bb01d2136400c87ef01260f941f580090aee0be444a86b5097a171c047809f076e0c2204fc7bd014e117c24b8988812710d41a6847880f313640f4856d0a8e01c41fb80090aee001c35a86c10d7e171c2fa821b043a04240be817f02f60cac047832f01ae0ae42d4836b029202a42d74025806209d43b5856d01fe04d413e82850072011c03e85470e0a024c10a822b0f7a01e43fe80db004a0eec3f7835d0566027c1fb80c509b203a204fc09f006101e601c8031008e01f407f82150f7a09f41428093045609d43b5856d04f6151c1d780ab026207cc0368051131e0f942bb86bb000e22540e18078813f09f414280ba808f091401c8031008e046403e81b305d6047c094856d0ffa04bc00c87ef03da085c06980a1013e230a097c03105d60a14096824f054104a6011876a823f00c408c826c823b0b5c0914119808e028417581b3013e00c414281ed007209d43b5856d0232047403e80bb01a6006446187ee823b01f43fe4119806203fc07480d881cb03a443a404785d600c4023847302661192023c03103660bac07f80db04ea1dac2b68047046a119409a803909b20a142a38093066a00941dd83c30fde1ff43de835d056603141fb824e81b704d41c8802508c903561f5811c814b03a4099811e8107097c13a866d1229020613a80e480eb0e5c1ce87b0808f06241cc8704806301d4043804700620fec024c213009100c6018844d008f011c03ac07d0415011e023808703f601f438280a50091011e01883bb07320214416837f0702020c3b78129039203540b784ac80630a1c0238087009e03bc1fd806300ba05c4005805100721ff4053849500ea00c43b0407580ea011c043804f01de0fec031805d0ec2002c02881710ffa20bc125876b04c215d40ae82390dc61ea40e58039014e020414b81070669020622f81e906ba134c2a586230c4a216408c828b0cf2081c2b989d508d2054c0a4848280eb011c043804f01de0fec031805d0ec2002c02881710ffa20bc125876b04c215d40ae82390dc6072c01c84d30f7a01a4040807502da029a03ac075052d0206023800b010e013c07783fb00c601a43de805102e21ff42ba815d0072134c04080bf88be029a040c39505660d7414180db0b7501d61ca82b306ba152c31288510cf20b3c1b1823d08b1011e043804702ee013a023c171009e0a1c023806300b9011e0238063104d011e043803904760604028815f0ec2011c1fb8075027e080a03ac1630ff9011e3fe835d007213642a5812f0102128c3de82d3072a02fc023816307ca10d419d8075014d058e0b58497014d011e20d82eb08560f1c3ed80470ed607a42b6816308be0b341c34163848e0a4c29840c58da215da05fc0c5017e02240f18247062a058c43441818b3e021a023c1bb008d05c60b88086826304c40f2414b869e052c2274171873205c20bbc0ef02c2167c0f34171809e03bc0c4870482df103c13f82df041904fe1a782e5046204fc171830c82db078c100830682d70d741ca84d90566250c29d8282827f011409f416187f61c1a0aec063104e0bfc0aac25b0afd052e0108430827f0bac110411f854a0a7c13e81ce822308943e6410d83aa05c201cc0391025040e0f080ba81c3093c093829f054a09f40ea40dd852210d206cc1350ed1033e0ef80fe8073001401c88150ea62042066c0d9060501ce1288462807303343c882510afe03343c880dd0aa21fdc067804f00c61bfc1cb8251000a20440c487a50dbe0f9417f80710afa01f403985650aa60ad43ad8501011a12e423187b704be089435c88630eee19942f5864f0466185c01c4073819a1e4406e82510afa01f403186ff019e013c17f807107ca15443fb81890f4a1b7c1ba842d0f6e0a7c152825f044a1ddc119828504f20ad43ad86b90cca197430b85f510a200e6039803881bb00141088810819f03343c88251000a20441088446819b000c03e8812817304cc0684033867a00ca05bc37108d615cc4b1406980a2204c24d87bc808f0334023406586f60b1a01fc26f011d00ee077804e8043001405c87bd064e00ec20984c300ca02dc12287610016209c0f5803f0f2e08ec0cf8813098a12f4371802109920f9428d80a7050e125c22f87fd00d2097c06787ef05660d741ca8282819f0b3422f84970a8e0f9406e83910776033c0f340dd859a117c24b8547141a079c1ce80cf936e0c440a986770d6a11a4086857680d3) (ReplayFast.packedGroup 6 0x21a008c827084a21da005c2e1104d0016028800b002e00bc00280330fde004400081e1052601fc4c58025013a108407a402580fe0e0c0ec8478802300c401c80250a8e002c101845f004e125c0068001047e001401987ef03fa076c017856709b2005c105887500ce1dac0f4826f0022053c44a85fb112211a40a382af0562062c1c787fd0b8e064435a818c8067002c1018027000200942b3803909b200c411f809a801700bc002803300161fba019c017069e00bc01380a1000a00040128567007213642a38575006208fc1fb831b0aee0eac20586b503aa1b0c105814b0246106c03384fd07921daa018c017020600ba013c02f000a1c1400b8133000a00c401387ee8063005c1808203035e093c00280250aea04f40b381330002159c01c84d90a8e0acc1fb80330ffa0e54018403380ee0ebc155403186ba0312017c00502160002005c017001600041a78123043e039c1db80c7098610bc21880b5024a064417d402980ce07841a782630246087c13282a301320b5421a81050519009e1dd87ae804b005c0cd8008804715bc12c40198466015400d401780a200042c980170002002400181b904a20124002805d03c2210c14e811101f60a340218138802f014400c80170011006600280a10002000c17081b8802f164c000c0010032003e07981d701d209b4152827501fe017c02c805b034e131409b4009904e00144114001814e0094004800100a201f446d4001803200043b582750045000600280390012006422f80290a36079c01288270416078402280170fde003c11f83f3022613642a3856d0aee1b042fa86b502861afc33986bb112a1af40fe81db00d6009c3de8497001a22440198469028e0abc000806f005e13f44a98031061603aa018c0390a36076c0fe8005104e08fc1f984d90a8e15b42bb86b5092e117c00686bb112a22440a380010286104c1e980310ba500be34185c703d2117c0c3848703fe02da013c009003207840228113000a017425b807b05ae0da401380ff00960a8c07c80f71185005e11f83f3022613642a3856d0aee1b042fa86bf0ce61aec00386b50a3607f40ed83a100e2026c0ac894f03a2095c0848203057a00bc03d805500f213f42fb826b06d9003e00280390012146c0ed802903ce0094413820b00320784022845f0a8e08fc1f984d90ada15dc35a814310b2022c00787ef02261afc339806b002e0c1418582cb01d601ec143804680f7078425b80ed0a6203fc19d89010419005e00280390012146c0ed802903ce0094413820b00320784022845f0a8e08fc1f984d90ada15dc35a814310b2022c00787ef02261b042fa86bb112a171435e805d03fa005c3de8497001a22440198469028e0abc000806f00f613f44a9841307a60f7c2e98083041901ee24b86830b8e07a422f8187090e121405b82dd040a02c2037c37d07060f44036838501be032c2e94017801200640f080450226009400b82f104ed005e25b852d0a660b5c1b4801705da0b9c4d180b280d70014004839b0121003e11f83f309b2151c2b685770d76001c36085f50b8a1ad42e38113074201c404d894f03a202cc05682bd005e06b4135800e808b093c14e82a5025603fa012c01904a20024026802500320134014846504a209140048039000a127c0f089af009e210c14e80ff04f6016c0d180ab110e124c02287bc809b01ec43b40498afa15fc0b283b0805300e4004801900520124026805100d601bc2ce8341104e04542a8804f0ffe0fbc134406f824e093c14f80cf054901ae2ce87be809b146c00280e1027a080c413823f07e61dac2a384d90ada15dc35d889511221ab40a289a5009d012600c8251009a0124035404d809a0a7418b829e809b09f408680fe809300640048251004b21d4012402980520144004801911822372014c0190052025c0f084b7009202ac1b4812100320b5c10681e1096e14b414e800904a2031c026406b824e095414f80cf033901260f084b701560a8a00cc019010d011622f86a70566196432a85f510a6133c2348197032a0742018c6830a0a196c2e3845f059a12240f48157040207fc1c5838d0a7a110410d86b1056e015200cc093001202a400480190b46057c0f380490415006600485a300a2011400c804f010a023c3ed80f100de02540354019808a080c004815f014e00641f78869001200e40a2803106ba0242022c051003200240148045009e229c04283250d2a25741d880fd02750116028800902be017441680a70032045c057804503a61f6c0d18095013d01161f784b7005201740c9836903de010c02282d702760c341068997017a0cec20d8391076602244ed8442815f12dc014805d0156074c3ed81010346027a047c085001201440af805d105a092c04784ef07620b24478408f8af623e4057878900822134165808e815f15ec208878906ae0972055c67106d1027e01484b702ea05cc3ed81ef00de01ae07b806a8033027c00480870b46006204fc009010e027c054c15f117d027e04380938b460022048c2870ff9023e106804d850e10da023c3d1109500c61cf8460804b25e42be80cd0afd006612d81550afa05941d88050801300c4004825101b203fc14f8093041a103c2bf4009801201f44134009806200e4023807d00120834012808f01260a1c3fe826d048213643b5856d0032)) (q (ReplayFast.packedGroup 5 0x1dac00584c9055e15b411b87050aee0e8403886bb000e253a00ec017003900be127802e80a7046c2cb800880330064028400184320002009c0130001013613880008097128400040498c8a0002023c1ab000101161448000803b0074000404380a60002020c68d000100fe1748000807b21cc00040398d0e000201ac773000100ce0fc80008063224c000402f90f20002016c481000100962548000804713ac000401f88fe000200dc3e7000100662558000802f0534000401589620002006c8eb0001002e4358000800b0004144814d09020b0c16281f7007a01942f4400390fa00060058005001a06dc00281890002000c0438005002e00e42a580010006021c0028567041601740eb80e9002a0cdc079806d003e00641fb876b046e15dc35a86c10b8e17d400d8179034e06a4016832901c600d4083804300820a3414d401f800a00040018087084a0cda00cc0010006021c0028067031d005e0c480e9104e071c133857e802b00040018087000a132407981d701d209b402f82a48023000c043400d8002000c00280e5010d002e0008593000a0624413831d000b000400285910016005401784e50072001400580010006021c01782b5092a117c03181610aa2134c00b804f003e0acc35683a3014619dc33f87ff0db61e842e38657002209441b18071001a11bc088836b0eae1dac1fa8018803f002c0278017007200040018087005e0ad422f806302c2154400a80050f7e1b5c3ce87b30022094403a835d00e601c4237825f02221d3c3b5856f03d20694350861b079a00c2008c0010006021c17f82550afd002e00280010b22002c41380010006228c043400b804a209c01c80150f7a1fbc15980050a3601a437187a90002000c04384d3041600bc00882510016036423183a304e6097c457876b0c3615bc0f4823302b6086c0bf8023007e043c0e6801f068a015a011c3f5067e0c6200bc0390a96013a00ac015005e0c4a00ac025104e000400180871146000410588270dc61ea400b82d90006021c01c87ef135e09440058071005e118c12f81110ed615bc0f4823300460aec3fe835d072e023400a864f127e231423d83e9057a0ab44df8018802b21642e3865b041e006c0c2838b02f60052011c0170466082c0f480010ade01c437187a900720014269845f029e008c3fe835d072e0694350861b00630af415c838e804700e4119800509a60b641c280230cee1a744ea40238072117c000850103d215bc2e386830d86008c10e89110b120d7c06482a9061e109a017c0010b2e0012013c24f06dd009600085910009005e00080050b2200040018087049e24640008003009a) (q (ReplayFast.packedGroup 4 0x6003801903c2010c00089c702a100060f0804300260a640004013800e05a40194009801a005c0048013004e209a004c597001a00240248050801b002c2c88593000e014400b8019009a00fc0f08061005500060f080ff06aa0004298802101b9001e018801d0626209c002801d005e006c099800d003e02940408287047e013c118854907ee008c02884d50ed61ff42b6835d0aee1aec00388a90946250400a401f80361644002800d00a2007c1188022802b00541794023803a22a401782f5069e009446980b907be106200fc01d1152014417a834f003d006e01780030046013c3828071003600a43fe839706ba0fdc025800f0ed608fc26a89d28053008c143401b8046014400e821f0042006a011c591003a008c028401f8816008400f4023800a011c01f8123037e08ba00dc01d069e006c017811d043e11440118037086a050418f401f83aa113a00ec01d00a601f200ec00b104e00740178015002e012c00187050fde1ff43b582370ada0924264801e803b209c2c982868037009400d4005856a029c00e810b000a009e1a9803d108900160858827003a143c00b8045000a00a4020401b869e077400d8532803b029c00e80310215007600287ef003a1e5c077800b0e09007600287ef104e15241f680450096005c00e8027005a) (ReplayFast.packedGroup 2 0xb0002000c01d800508c900060008086800b0044000c007001a09140058007001201f400088210e0a00bc004804b001e1dac01a84d50ada00143fe824900061fba002c009050d000600480050a360002002c005000f001c01c8031104d00160028009000e16740288019007e07841eb82d70345))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  intro h60 h64 h73 h84 h90 h92 h122 h123
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4146,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1349,Z2359,Z3505⟩,⟨(R u90 Z478 90),Z1595,(R (R Z2591 u113 113) u122 122),Z3783⟩,⟨(R u71 Z748 71),(R u101 Z1889 101),Z2811,Z3955⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2167 u105 105) u122 122),(R (R Z3210 u122 122) u128 128),Z4064⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4162 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1476,Z2389,Z3596⟩,⟨Z546,(R Z1656 u128 128),Z2679,Z3833⟩,⟨Z790,(R u101 Z1936 101),Z2886,Z3974⟩,⟨Z1104,Z2236,(R u64 Z3280 64),Z4087⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1527 90),(R u64 Z2443 64),Z3666⟩,⟨(R Z596 u92 92),Z1750,Z2722,Z3879⟩,⟨(R u1 Z827 1),Z2028,(R u57 Z2927 57),Z4013⟩,⟨(R u71 Z1175 71),Z2265,Z3337,Z4113⟩⟩,⟨⟨(R u71 Z369 71),Z1554,(R u57 Z2493 57),Z3721⟩,⟨Z676,Z1842,Z2781,Z3931⟩,⟨(R u84 Z997 84),(R u57 Z2076 57),(R u123 Z3050 123),(R Z4047 u60 60)⟩,⟨(R u84 Z1226 84),(R u101 Z2311 101),Z3433,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4150 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1364 u59 59),Z2367,Z3572⟩,⟨Z493,Z1601,(R Z2618 u59 59),Z3791⟩,⟨Z759,(R u101 Z1896 101),Z2833,Z3959⟩,⟨Z1076,(R Z2193 u59 59),(R Z3237 u59 59),Z4069⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4166 u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1499 u89 89) u125 125),Z2406,Z3619⟩,⟨Z564,(R u37 (R u1 Z1672 1) 37),Z2685,Z3840⟩,⟨Z797,(R u101 Z1941 101),Z2901,Z3978⟩,⟨Z1124,Z2252,Z3319,(R Z4097 u60 60)⟩⟩,⟨⟨(R u71 Z332 71),(R u90 Z1532 90),Z2465,Z3689⟩,⟨Z602,(R (R Z1761 u66 66) u97 97),Z2753,Z3884⟩,⟨Z883,Z2048,(R u57 Z2952 57),Z4034⟩,⟨Z1196,Z2269,Z3357,Z4117⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1560,Z2562,Z3752⟩,⟨Z700,Z1859,Z2790,Z3941⟩,⟨(R u84 Z1008 84),Z2138,(R u57 Z3110 57),Z4051⟩,⟨(R u57 Z1248 57),Z2336,Z3439,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4154,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1388 u89 89) u92 92),Z2372,Z3578⟩,⟨(R Z515 u9 9),(R u64 Z1613 64),(R Z2643 u113 113),Z3809⟩,⟨Z770,(R u37 Z1908 37),Z2841,Z3965⟩,⟨Z1083,Z2223,(R u64 Z3266 64),Z4073⟩⟩,⟨⟨Z264,Z1504,Z2414,Z3652⟩,⟨Z571,Z1724,(R u84 Z2689 84),Z3866⟩,⟨Z802,(R u37 (R u7 Z1974 7) 37),(R Z2910 u128 128),Z4002⟩,⟨(R u71 Z1158 71),Z2257,Z3324,Z4105⟩⟩,⟨⟨(R u7 Z339 7),(R u90 Z1539 90),Z2476,Z3708⟩,⟨Z641,Z1788,Z2764,Z3897⟩,⟨Z928,Z2055,(R u123 (R u121 Z3028 121) 123),Z4039⟩,⟨(R u84 Z1213 84),Z2274,Z3386,Z4121⟩⟩,⟨⟨Z453,Z1581,Z2566,Z3759⟩,⟨(R u7 Z720 7),Z1867,Z2794,Z3946⟩,⟨(R u84 Z1019 84),Z2142,(R u57 Z3123 57),Z4056⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2344,Z3455,Z4138⟩⟩⟩,⟨⟨⟨⟨Z152,Z4158,Z152,Z152⟩,Z1468,Z2380,Z3591⟩,⟨(R u73 Z523 73),Z1635,Z2653,Z3827⟩,⟨Z775,Z1931,Z2858,Z3970⟩,⟨Z1097,Z2228,(R u64 Z3273 64),Z4077⟩⟩,⟨⟨(R u7 Z306 7),Z1514,Z2434,Z3658⟩,⟨Z587,Z1729,(R u84 Z2693 84),Z3875⟩,⟨Z806,(R u101 (R u71 Z2000 71) 101),(R u57 Z2918 57),Z4009⟩,⟨(R u71 Z1167 71),Z2261,Z3332,Z4109⟩⟩,⟨⟨(R u71 Z362 71),(R u90 Z1544 90),(R Z2485 u128 128),Z3715⟩,⟨Z659,Z1818,Z2771,Z3921⟩,⟨(R Z940 u20 20),Z2060,(R u123 (R u121 Z3038 121) 123),Z4043⟩,⟨(R u84 Z1221 84),(R u37 Z2290 37),Z3424,(R Z4126 u60 60)⟩⟩,⟨⟨(R u73 Z470 73),Z1585,Z2583,Z3776⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),Z2802,Z3951⟩,⟨Z1023,Z2158,Z3204,Z4060⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z2349,Z3467,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4147,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1355,Z2361,Z3530⟩,⟨Z479,Z1597,Z2594,Z3784⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z2817,Z3956⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2168 u105 105) u122 122),Z3211,Z4065⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4163,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1495 u89 89) u125 125),Z2394,Z3614⟩,⟨Z548,(R (R Z1657 u92 92) u128 128),(R u84 Z2680 84),Z3835⟩,⟨Z791,(R u101 Z1937 101),Z2888,Z3975⟩,⟨Z1106,Z2238,(R u64 Z3284 64),Z4089⟩⟩,⟨⟨(R u71 Z321 71),Z1529,Z2457,Z3670⟩,⟨(R Z597 u92 92),Z1752,(R u101 Z2729 101),Z3880⟩,⟨Z833,Z2029,(R u57 Z2928 57),(R Z4014 u60 60)⟩,⟨Z1177,Z2266,Z3338,Z4114⟩⟩,⟨⟨(R u71 Z370 71),Z1557,(R u57 Z2497 57),Z3722⟩,⟨Z678,Z1843,Z2783,(R Z3933 u60 60)⟩,⟨(R u84 Z999 84),(R Z2086 u9 9),(R u123 Z3086 123),Z4048⟩,⟨(R u84 Z1227 84),(R (R Z2325 u105 105) u125 125),Z3434,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4151,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1365 u59 59),Z2368,Z3574⟩,⟨Z499,Z1602,(R Z2620 u59 59),Z3792⟩,⟨Z761,(R u101 Z1901 101),Z2834,Z3961⟩,⟨Z1077,(R Z2194 u59 59),(R u123 Z3255 123),Z4070⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4167,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1500,Z2409,Z3620⟩,⟨Z568,(R u37 (R u1 Z1677 1) 37),(R u84 Z2686 84),Z3841⟩,⟨Z798,(R u37 (R u7 Z1962 7) 37),(R Z2906 u128 128),Z3979⟩,⟨Z1128,Z2254,Z3321,Z4101⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u90 Z1533 90),Z2466,Z3701⟩,⟨Z609,(R (R Z1763 u66 66) u97 97),Z2757,Z3885⟩,⟨(R u90 (R u84 Z901 84) 90),Z2051,(R u57 Z2954 57),Z4035⟩,⟨Z1197,Z2271,Z3382,Z4118⟩⟩,⟨⟨(R (R (R u73 Z436 73) u89 89) u105 105),Z1564,Z2563,Z3754⟩,⟨Z701,Z1860,Z2791,Z3943⟩,⟨(R u84 Z1012 84),Z2139,(R u57 Z3111 57),Z4053⟩,⟨(R u57 Z1250 57),Z2340,Z3451,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4155 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1400,Z2374,Z3579⟩,⟨(R Z519 u9 9),(R u64 Z1616 64),Z2647,Z3820⟩,⟨Z771,(R u37 Z1909 37),Z2847,Z3966⟩,⟨Z1088,Z2224,(R u64 Z3267 64),Z4074⟩⟩,⟨⟨Z267,Z1508,Z2415,Z3653⟩,⟨Z572,Z1726,Z2690,Z3868⟩,⟨Z803,(R u101 (R u71 Z1988 71) 101),(R Z2911 u128 128),Z4005⟩,⟨(R u71 Z1161 71),Z2258,Z3327,Z4106⟩⟩,⟨⟨(R u7 Z340 7),Z1541,Z2479,Z3710⟩,⟨(R Z649 u69 69),(R (R Z1813 u67 67) u97 97),Z2766,Z3905⟩,⟨Z932,Z2056,(R u123 (R u121 Z3029 121) 123),Z4040⟩,⟨(R u84 Z1215 84),Z2276,Z3388,Z4123⟩⟩,⟨⟨Z455,Z1582,Z2567,Z3762⟩,⟨(R u7 Z723 7),Z1868,Z2795,Z3948⟩,⟨(R (R u84 Z1020 84) u92 92),Z2143,(R u57 Z3124 57),Z4057⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2345,Z3456,Z4139⟩⟩⟩,⟨⟨⟨⟨Z154,(R Z4159 u60 60),Z154,Z154⟩,Z1469,Z2382,Z3593⟩,⟨Z526,(R Z1653 u92 92),Z2659,Z3829⟩,⟨Z776,(R u101 Z1932 101),Z2859,Z3971⟩,⟨Z1098,Z2230,(R u64 Z3274 64),Z4078⟩⟩,⟨⟨(R u7 Z315 7),Z1515,Z2435,Z3661⟩,⟨Z590,Z1730,Z2694,Z3876⟩,⟨Z808,Z2011,(R u57 Z2923 57),Z4010⟩,⟨(R u71 Z1169 71),Z2262,Z3333,Z4110⟩⟩,⟨⟨(R u71 Z365 71),(R u90 Z1545 90),(R Z2486 u128 128),Z3716⟩,⟨Z665,Z1819,Z2772,Z3923⟩,⟨(R u84 Z948 84),Z2061,(R u123 (R u121 Z3039 121) 123),Z4044⟩,⟨Z1222,(R u37 Z2291 37),Z3425,(R Z4127 u60 60)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1588,Z2586,Z3778⟩,⟨(R u71 Z739 71),(R u37 Z1879 37),Z2804,Z3952⟩,⟨Z1025,Z2161,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4061⟩,⟨Z1341,Z2351,Z3479,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1358,Z2365,Z3531⟩,⟨(R u90 Z482 90),Z1598,(R Z2615 u59 59),Z3786⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),Z2824,(R Z3957 u60 60)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2170,(R u64 Z3214 64),Z4067⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4164,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1496 u89 89) u125 125),Z2401,Z3615⟩,⟨Z549,(R (R Z1658 u92 92) u128 128),(R u84 Z2682 84),Z3837⟩,⟨Z794,(R u101 Z1938 101),Z2889,Z3976⟩,⟨Z1117,Z2241,(R u64 (R Z3285 u60 60) 64),Z4091⟩⟩,⟨⟨(R u71 Z330 71),Z1530,Z2462,Z3674⟩,⟨(R Z598 u92 92),Z1755,(R u101 Z2736 101),Z3881⟩,⟨Z864,Z2030,(R (R u57 Z2929 57) u59 59),Z4015⟩,⟨Z1182,Z2267,Z3339,Z4115⟩⟩,⟨⟨Z386,Z1558,(R u57 Z2499 57),Z3724⟩,⟨Z681,Z1855,Z2784,Z3937⟩,⟨(R u84 Z1000 84),Z2117,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4049⟩,⟨Z1228,Z2329,Z3436,Z4132⟩⟩⟩,⟨⟨⟨⟨Z61,Z4152,Z61,Z61⟩,(R Z1366 u59 59),Z2369,Z3575⟩,⟨Z503,Z1605,(R u123 Z2638 123),Z3801⟩,⟨Z764,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2837,Z3963⟩,⟨Z1079,(R Z2195 u59 59),Z3257,Z4071⟩⟩,⟨⟨Z247,Z1502,Z2411,Z3647⟩,⟨Z569,(R u37 (R u1 Z1678 1) 37),Z2687,Z3854⟩,⟨Z800,(R u37 (R u7 Z1971 7) 37),(R Z2907 u128 128),Z4000⟩,⟨Z1129,Z2255,Z3322,Z4103⟩⟩,⟨⟨Z334,(R u90 Z1537 90),Z2472,Z3703⟩,⟨(R u73 Z631 73),Z1773,Z2760,Z3889⟩,⟨(R u90 (R u84 Z905 84) 90),Z2052,(R u123 (R u121 Z3026 121) 123),Z4036⟩,⟨Z1198,Z2272,Z3384,Z4119⟩⟩,⟨⟨Z440,Z1565,Z2564,Z3756⟩,⟨Z703,Z1862,Z2792,Z3944⟩,⟨(R (R u84 Z1017 84) u92 92),Z2140,(R u57 Z3112 57),Z4054⟩,⟨(R u57 Z1253 57),Z2341,Z3452,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4156,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1418 u20 20) u26 26) u60 60),Z2377,Z3581⟩,⟨(R u73 Z520 73),(R u64 Z1626 64),Z2648,Z3823⟩,⟨Z772,(R u37 Z1910 37),Z2850,Z3968⟩,⟨Z1094,Z2225,(R u64 Z3268 64),Z4075⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1509,Z2418,Z3654⟩,⟨Z581,Z1727,(R u84 Z2691 84),Z3873⟩,⟨Z804,(R u101 (R u71 Z1997 71) 101),(R u57 Z2916 57),Z4007⟩,⟨(R u71 Z1163 71),Z2259,Z3328,Z4107⟩⟩,⟨⟨(R u7 Z341 7),Z1542,(R Z2482 u128 128),Z3712⟩,⟨Z652,(R (R Z1814 u67 67) u97 97),Z2768,Z3907⟩,⟨Z935,Z2057,(R u123 (R u121 Z3036 121) 123),Z4041⟩,⟨Z1217,(R u37 Z2281 37),Z3390,Z4124⟩⟩,⟨⟨Z458,Z1583,Z2579,Z3763⟩,⟨Z728,Z1869,Z2796,Z3949⟩,⟨(R (R u84 Z1021 84) u92 92),Z2154,Z3158,Z4058⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2347,Z3458,Z4140⟩⟩⟩,⟨⟨⟨⟨Z156,Z4160,Z156,Z156⟩,Z1470,Z2383,Z3594⟩,⟨(R u73 Z531 73),(R (R Z1654 u92 92) u128 128),Z2676,Z3830⟩,⟨Z777,(R u101 Z1933 101),Z2862,Z3972⟩,⟨Z1099,Z2232,(R u64 Z3278 64),Z4079⟩⟩,⟨⟨(R u7 Z316 7),Z1516,Z2437,Z3663⟩,⟨(R Z593 u92 92),Z1732,Z2700,Z3877⟩,⟨(R u1 Z823 1),Z2022,(R u57 Z2924 57),Z4011⟩,⟨(R u71 Z1172 71),Z2263,Z3335,(R Z4111 u60 60)⟩⟩,⟨⟨(R u71 Z367 71),Z1550,(R Z2487 u128 128),Z3718⟩,⟨Z673,Z1822,Z2773,Z3925⟩,⟨(R u84 Z950 84),(R u57 Z2067 57),(R u123 (R u121 Z3040 121) 123),Z4045⟩,⟨Z1223,(R u37 Z2294 37),Z3427,Z4128⟩⟩,⟨⟨(R u73 Z473 73),Z1589,(R (R Z2588 u113 113) u122 122),Z3780⟩,⟨(R u71 Z740 71),(R u37 Z1880 37),Z2806,Z3953⟩,⟨Z1028,(R (R Z2164 u105 105) u122 122),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4062 u60 60)⟩,⟨Z1343,Z2356,Z3500,(R Z4144 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4149,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1363 u59 59),Z2366,Z3534⟩,⟨(R u90 Z485 90),Z1600,(R Z2616 u59 59),Z3789⟩,⟨Z758,(R u101 Z1895 101),Z2830,Z3958⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2191 u59 59),(R u64 Z3219 64),Z4068⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4165 u60 60),(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1498 u89 89) u125 125),Z2404,Z3616⟩,⟨Z554,(R u37 (R u1 Z1666 1) 37),Z2684,Z3839⟩,⟨Z796,(R u101 Z1939 101),Z2897,(R Z3977 u60 60)⟩,⟨Z1123,Z2250,Z3318,Z4095⟩⟩,⟨⟨(R u71 Z331 71),(R u90 Z1531 90),Z2463,Z3675⟩,⟨Z599,(R (R Z1760 u66 66) u97 97),(R (R Z2748 u113 113) u125 125),Z3882⟩,⟨Z871,Z2035,(R u57 Z2951 57),Z4016⟩,⟨Z1184,Z2268,Z3351,Z4116⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1559,Z2541,Z3746⟩,⟨Z697,Z1857,Z2788,Z3939⟩,⟨(R u84 Z1002 84),Z2126,(R u57 Z3106 57),Z4050⟩,⟨Z1232,Z2335,Z3437,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4153,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1367 u59 59),Z2371,Z3577⟩,⟨Z512,Z1606,Z2639,Z3805⟩,⟨Z769,Z1905,Z2839,Z3964⟩,⟨Z1080,(R Z2218 u105 105),(R (R Z3261 u125 125) u128 128),Z4072⟩⟩,⟨⟨Z261,Z1503,Z2412,Z3649⟩,⟨Z570,Z1712,(R u84 Z2688 84),Z3861⟩,⟨Z801,(R u37 (R u7 Z1973 7) 37),(R Z2909 u128 128),Z4001⟩,⟨(R u7 Z1148 7),Z2256,Z3323,Z4104⟩⟩,⟨⟨(R u7 Z338 7),(R u90 Z1538 90),Z2474,Z3707⟩,⟨(R u73 Z638 73),Z1787,Z2762,Z3895⟩,⟨Z917,Z2054,(R u123 (R u121 Z3027 121) 123),Z4038⟩,⟨Z1210,Z2273,Z3385,Z4120⟩⟩,⟨⟨Z451,Z1566,Z2565,Z3758⟩,⟨Z705,Z1865,Z2793,Z3945⟩,⟨(R (R u84 Z1018 84) u92 92),Z2141,(R u57 Z3118 57),Z4055⟩,⟨(R u90 Z1331 90),Z2342,Z3454,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4157,Z141,Z141⟩,Z1447,Z2379,Z3589⟩,⟨(R u73 Z522 73),Z1627,Z2650,Z3826⟩,⟨Z774,(R u37 Z1912 37),Z2855,Z3969⟩,⟨Z1095,Z2227,(R u64 Z3272 64),(R Z4076 u60 60)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1510,Z2430,Z3656⟩,⟨Z583,Z1728,(R u84 Z2692 84),Z3874⟩,⟨Z805,(R u101 (R u71 Z1999 71) 101),(R u57 Z2917 57),Z4008⟩,⟨(R u71 Z1165 71),Z2260,Z3331,Z4108⟩⟩,⟨⟨Z360,(R u90 Z1543 90),(R Z2484 u128 128),Z3713⟩,⟨Z654,(R (R Z1817 u67 67) u97 97),Z2770,Z3915⟩,⟨(R Z938 u20 20),Z2059,(R u123 (R u121 Z3037 121) 123),Z4042⟩,⟨(R u84 Z1219 84),(R u37 Z2285 37),Z3394,Z4125⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z1584,Z2580,Z3775⟩,⟨(R u71 Z733 71),Z1870,Z2797,Z3950⟩,⟨(R (R u84 Z1022 84) u92 92),Z2156,Z3183,Z4059⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2348,Z3465,Z4141⟩⟩⟩,⟨⟨⟨⟨Z159,Z4161,Z159,Z159⟩,Z1475,Z2388,Z3595⟩,⟨(R Z544 u67 67),(R (R Z1655 u92 92) u128 128),(R u84 Z2677 84),Z3832⟩,⟨Z787,(R u101 Z1934 101),Z2882,Z3973⟩,⟨Z1102,Z2234,(R u64 Z3279 64),Z4085⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1520,(R u64 Z2438 64),Z3665⟩,⟨(R Z595 u92 92),Z1749,(R u37 Z2703 37),Z3878⟩,⟨(R u1 Z825 1),Z2023,(R u57 Z2926 57),Z4012⟩,⟨(R u71 Z1174 71),Z2264,Z3336,Z4112⟩⟩,⟨⟨(R u71 Z368 71),Z1553,(R u57 Z2490 57),Z3719⟩,⟨Z675,Z1839,Z2780,Z3927⟩,⟨(R (R Z969 u67 67) u81 81),(R u57 Z2070 57),(R u123 (R u121 Z3041 121) 123),Z4046⟩,⟨(R u84 Z1225 84),(R u101 Z2304 101),Z3432,Z4129⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z1594,(R (R Z2589 u113 113) u122 122),Z3782⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),Z2807,Z3954⟩,⟨Z1032,(R (R Z2166 u105 105) u122 122),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4063⟩,⟨Z1346,Z2358,Z3501,Z4145⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
