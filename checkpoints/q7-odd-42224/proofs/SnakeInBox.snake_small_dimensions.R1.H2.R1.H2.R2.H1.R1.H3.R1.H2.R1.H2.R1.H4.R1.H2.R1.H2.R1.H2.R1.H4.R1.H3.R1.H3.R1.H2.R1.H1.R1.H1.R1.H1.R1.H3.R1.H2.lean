import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 117661971955796) (lf 286725) (lf 286725)) (lf 11437512784544503578662) (lf 6913024035) (lf 3227907)) (node (lf 30238247673875) (lf 106115691372719) (lf 7449976939) (lf 3506487)) (node (lf 35736342749209) (lf 6510223437) (lf 13577312604388730732592) (lf 3457381)) (node (lf 15637749927) (lf 6376087579) (lf 2056315) (lf 125354795368476))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 136901614297257) (lf 61029808365639) (lf 3244303)) (node (lf 819742003801809042) (lf 1441187619047604256) (lf 68727060930661) (lf 3227975)) (node (lf 123705863954589) (lf 6107619411) (lf 2007267) (lf 3408241)) (node (lf 3288719399) (lf 53332555702301) (lf 68727732019293) (lf 131952670539816))) (node (node (node (lf 2214731789) (lf 138555109113976) (lf 2214731789) (lf 2214731789)) (lf 12550774941) (lf 1908841) (lf 3490073)) (node (lf 1269787) (lf 6912925767) (lf 139104396091621) (lf 3195219)) (node (lf 11611218083) (lf 12618104422856248672326) (lf 16980549861) (lf 3375485)) (node (lf 35737416622121) (lf 53332690034719) (lf 14093884494345342271550) (lf 1572928))) (node (node (lf 1237139) (lf 35738356211759) (lf 8121098345) (lf 3326247)) (node (lf 6375612447) (lf 1794253) (lf 13503584176538450182190) (lf 3277149)) (node (lf 10847144912193109418018) (lf 136904298930391) (lf 16712130775) (lf 94568200896536)) (node (lf 106114751733905) (lf 53332690051153) (lf 16980582641) (lf 126456051843126)))) (node (node (node (node (lf 872488965) (lf 131955623329876) (lf 872488965) (lf 872488965)) (lf 93696104730988573316399126) (lf 15369789603) (lf 3350935)) (node (lf 47832446984211) (lf 105015911309471) (lf 8255299691) (lf 3506491)) (node (lf 35736342732825) (lf 7584096337) (lf 974947) (lf 3424615)) (node (lf 10994736881380318601250) (lf 9224371956933029675162) (lf 8389615675) (lf 138548935098396))) (node (node (node (lf 24740957888517) (lf 139653010145376) (lf 24740957888517) (lf 24740957888517)) (lf 136901614182553) (lf 108203214782563847118798886) (lf 3457297)) (node (lf 1261025489527685128) (lf 1581241) (lf 68727060930605) (lf 3424585)) (node (lf 106113677861009) (lf 14698586323) (lf 2023635) (lf 3539313)) (node (lf 4228243495) (lf 68725718491165) (lf 208915598770268) (lf 1409068))) (node (node (lf 3288604689) (lf 16980123821) (lf 66528037642343) (lf 3326235)) (node (lf 10404368998033204142098) (lf 15436792007) (lf 139104396091565) (lf 3424597)) (node (lf 11544101026) (lf 103367511432038389123694614) (lf 8523817079) (lf 3473789)) (node (lf 62125695672361) (lf 69825364451415) (lf 140203773386943) (lf 1867876))) (node (node (lf 10403111059) (lf 69823350956063) (lf 132506789404901) (lf 3457321)) (node (lf 4228112407) (lf 5436448837) (lf 1974385) (lf 3318163)) (node (lf 127005875314855) (lf 123709622493337) (lf 17114783927) (lf 117657945423896)) (node (lf 3691405331) (lf 1585320401457348688) (lf 16980517057) (lf 116560715481146)))) (node (node (node (node (lf 22541666164741) (lf 123159664394326) (lf 22541666164741) (lf 22541666164741)) (lf 9076653869361651925142) (lf 13134568226422340206660) (lf 3514795)) (node (lf 10256777044239291965458) (lf 140200551833775) (lf 9224444023324234498218) (lf 3375425)) (node (lf 53330676293661) (lf 12396716473473078755344) (lf 1007699) (lf 3178861)) (node (lf 26941055131661) (lf 53332555816989) (lf 16980599003) (lf 100066832859176))) (node (node (node (lf 112161730035853) (lf 139653278580836) (lf 112161730035853) (lf 112161730035853)) (lf 11585104751532957909034) (lf 128108608413863) (lf 3227927)) (node (lf 153933775577096) (lf 6778691653) (lf 59930162339885) (lf 3162443)) (node (lf 3422871587) (lf 1744981) (lf 2056371) (lf 3408249)) (node (lf 16040468655) (lf 123709890978005) (lf 69827243663423) (lf 123156845821996))) (node (node (lf 14026940553) (lf 138551351525532) (lf 66527500754985) (lf 3522847)) (node (lf 1279072873855819802) (lf 7047094341) (lf 69826572574827) (lf 3359063)) (node (lf 56627600613411) (lf 8191327264458147414166) (lf 8523800679) (lf 3383707)) (node (lf 35737416572945) (lf 12913288357382577635358) (lf 17114833121) (lf 2064508))) (node (node (lf 14295441555) (lf 69823216705583) (lf 132506789404841) (lf 3522861)) (node (lf 10671579287) (lf 6241755205) (lf 62129856913457) (lf 3440993)) (node (lf 1384489) (lf 1117015867454570648) (lf 2039929) (lf 94568469331996)) (node (lf 12282388643) (lf 1585320401323032608) (lf 16711950529) (lf 117660629778496)))) (node (node (node (node (lf 1677860873) (lf 136353804124246) (lf 1677860873) (lf 1677860873)) (lf 106115288719529) (lf 1603340847951945796) (lf 3178765)) (node (lf 118208171548823) (lf 35738356162593) (lf 62129722712109) (lf 3506497)) (node (lf 53330676293649) (lf 1728595) (lf 679987) (lf 3285391)) (node (lf 1351139265060642828) (lf 53332555767885) (lf 17114816699) (lf 117659019165736))) (node (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 9224227823600260169882) (lf 8781695141208057757862) (lf 3375385)) (node (lf 14563877015) (lf 125908377247941) (lf 132507057873125) (lf 3293515)) (node (lf 1400995) (lf 186923151433796) (lf 9224480056518695862450) (lf 3506553)) (node (lf 16040583343) (lf 139103053717661) (lf 14093884496544902529118) (lf 136350985551916))) (node (node (lf 1812127763) (lf 35738356244535) (lf 62129454227497) (lf 3211559)) (node (lf 1302559) (lf 1477237857751449608) (lf 69826438324327) (lf 3490135)) (node (lf 56628540137507) (lf 9076798001593970114710) (lf 7986798647) (lf 3506559)) (node (lf 91882494582086001678942224) (lf 140202699612375) (lf 17114800321) (lf 116560447045686))) (node (node (lf 14228324498) (lf 96114251527134608856825886) (lf 136904835899561) (lf 3359031)) (node (lf 14966841503) (lf 7315496973) (lf 13577312605488510992464) (lf 3539297)) (node (lf 1333122667058085896) (lf 8255152219) (lf 206716307161192) (lf 105563585773596)) (node (lf 1499191) (lf 6913040483) (lf 1144050660901912768) (lf 131954281152576))))) (node (node (node (node (node (lf 141839281831940) (lf 123159530176596) (lf 141839281831940) (lf 141839281831940)) (lf 11437512784544503578646) (lf 13060772241828668530722) (lf 3252619)) (node (lf 30238650343447) (lf 106115691372703) (lf 7315742819) (lf 3522871)) (node (lf 53328528793625) (lf 7583965261) (lf 16175194349) (lf 3506533)) (node (lf 8560118009301034123400) (lf 14967087323) (lf 8523849851) (lf 126454307012636))) (node (node (node (lf 11275468937) (lf 131956428636256) (lf 11275468937) (lf 11275468937)) (lf 136901614297241) (lf 65428391780423) (lf 3260687)) (node (lf 963857191877664914) (lf 1441187619047604256) (lf 62129722662989) (lf 3342663)) (node (lf 106113677910169) (lf 5839151123) (lf 2007251) (lf 3441009)) (node (lf 4228259887) (lf 68725987057693) (lf 1711436586065690716) (lf 136350717116456))) (node (node (node (lf 2214731785) (lf 139654620758136) (lf 2214731785) (lf 2214731785)) (lf 16980074669) (lf 62129454243941) (lf 3522841)) (node (lf 32437673631771) (lf 179227241136199) (lf 132507057823949) (lf 3227987)) (node (lf 15369314467) (lf 12618104422856248672278) (lf 16980549845) (lf 3391869)) (node (lf 62125695688745) (lf 69825498701911) (lf 17114816735) (lf 1736788))) (node (node (lf 1269907) (lf 35738356211743) (lf 66528037642281) (lf 3375401)) (node (lf 2080595991) (lf 1925325) (lf 132507192090855) (lf 3211615)) (node (lf 100616656707747) (lf 123709622509721) (lf 16712130743) (lf 1245208)) (node (lf 132503030800529) (lf 53332690051105) (lf 16980582625) (lf 138550679928886)))) (node (node (node (node (lf 4630618117) (lf 136353669906516) (lf 4630618117) (lf 4630618117)) (lf 105015777091751) (lf 15772475619) (lf 3416479)) (node (lf 47832447049751) (lf 140200551866551) (lf 16040960235) (lf 3522875)) (node (lf 53328528777241) (lf 6510223377) (lf 974931) (lf 3457383)) (node (lf 129205167038635) (lf 1810525) (lf 8523833451) (lf 139648446742556))) (node (node (node (lf 42334217805837) (lf 131956697071716) (lf 42334217805837) (lf 42334217805837)) (lf 864792845495894168) (lf 108203214755541699262988326) (lf 3490065)) (node (lf 153933775577110) (lf 1613893) (lf 62129722466349) (lf 3457353)) (node (lf 123705863905425) (lf 14295916691) (lf 2023603) (lf 3359091)) (node (lf 7449468967) (lf 105180088500219139439820828) (lf 2072827) (lf 100067101294636))) (node (node (lf 5436088337) (lf 16980123805) (lf 7584161895) (lf 3391773)) (node (lf 120409073868947) (lf 5436399685) (lf 130307497500845) (lf 3473749)) (node (lf 15302230184) (lf 119311441649815) (lf 8121147495) (lf 3506557)) (node (lf 35737416605713) (lf 69825364418591) (lf 9408965512754617893054) (lf 1884262))) (node (node (lf 14161207443) (lf 34638576148527) (lf 136904835916005) (lf 3506473)) (node (lf 6375596055) (lf 6241787981) (lf 62129856946281) (lf 3342687)) (node (lf 127005875298467) (lf 136903762026649) (lf 16577781975) (lf 138548666662936)) (node (lf 3959840803) (lf 1585320401457348640) (lf 16980385985) (lf 126456320278586)))) (node (node (node (node (lf 1677795333) (lf 125358687682646) (lf 1677795333) (lf 1677795333)) (lf 9076626847213796245654) (lf 1603340847951945826) (lf 3547567)) (node (lf 100615582834835) (lf 140200551833759) (lf 1941613) (lf 3408193)) (node (lf 35736342700049) (lf 132506252353741) (lf 1007667) (lf 3309933)) (node (lf 59926672416811) (lf 68725718605909) (lf 16980598971) (lf 102265856147496))) (node (node (node (lf 253969) (lf 131956831289446) (lf 253969) (lf 253969)) (lf 11585104751532957909018) (lf 131407143526599) (lf 3277079)) (node (lf 10805780631) (lf 5704818693) (lf 68726792233005) (lf 3195211)) (node (lf 6644097059) (lf 1531274456545771588) (lf 1859795) (lf 3424633)) (node (lf 11745452199) (lf 139103053766869) (lf 69826975227967) (lf 125355869110316))) (node (node (lf 14027202705) (lf 138550948757660) (lf 7047274537) (lf 3178785)) (node (lf 10478164982626875817996) (lf 5436383241) (lf 69826572574823) (lf 3408215)) (node (lf 30239724216359) (lf 9076798002144061571222) (lf 8523800663) (lf 3408255)) (node (lf 62126769446953) (lf 123710025195735) (lf 17114833089) (lf 2080894))) (node (node (lf 14295474323) (lf 69823216705567) (lf 136904835915945) (lf 3178801)) (node (lf 14966579355) (lf 7315497029) (lf 62129856716849) (lf 3473761)) (node (lf 57727649128487) (lf 1794139) (lf 206716307161192) (lf 1277980)) (node (lf 12282388627) (lf 15101321425) (lf 16175079617) (lf 123158187999296)))) (node (node (node (node (lf 2751602697) (lf 138552827412566) (lf 2751602697) (lf 2751602697)) (lf 106115288719513) (lf 9003074085041039229124) (lf 3195149)) (node (lf 118209782161559) (lf 1441187619047604256) (lf 68726792478821) (lf 3522881)) (node (lf 87045020344130017658339344) (lf 5839167571) (lf 13651140118577370775602) (lf 3309935)) (node (lf 1417387) (lf 68725987057749) (lf 16846250171) (lf 123156577386536))) (node (node (node (lf 11678236816) (lf 136355548954736) (lf 11678236816) (lf 11678236816)) (lf 12953542829) (lf 9076843046387410583718) (lf 3408153)) (node (lf 119307280507017) (lf 14228750533) (lf 139104396091627) (lf 3342667)) (node (lf 1466531) (lf 14564368581) (lf 16980582645) (lf 3539321)) (node (lf 1450033) (lf 1826911) (lf 14093884496544902529086) (lf 138550008840236))) (node (node (lf 3422740499) (lf 35738356244527) (lf 8121032805) (lf 3227943)) (node (lf 2214846491) (lf 1477237857751433224) (lf 69826438291503) (lf 3539287)) (node (lf 56628540203047) (lf 123709622509781) (lf 7986667575) (lf 3539327)) (node (lf 91882494649641645491191824) (lf 1144037465621479582) (lf 17114734817) (lf 117659958689846))) (node (node (lf 14228357266) (lf 96114251522628260181950494) (lf 136905372803241) (lf 3408183)) (node (lf 1318945) (lf 100344827939109294114897932) (lf 13577312605488510992432) (lf 3228003)) (node (lf 10920940892388331929608) (lf 6241869851) (lf 25233924200) (lf 116558702215196)) (node (lf 30239992635415) (lf 7181475939) (lf 1135043461647171776) (lf 136352327729216))))) (node (node (node (node (node (lf 1335443) (lf 125358553464916) (lf 1335443) (lf 1335443)) (lf 11437512780695877238806) (lf 15504023779) (lf 3285391)) (node (lf 47830836387863) (lf 140200686117047) (lf 7315742763) (lf 3359035)) (node (lf 53330676293663) (lf 62128917192781) (lf 8892402629997261095088) (lf 3359079)) (node (lf 32438613270563) (lf 16846151899) (lf 8389615723) (lf 131951865233436))) (node (node (node (lf 15944059559941) (lf 136354475212896) (lf 15944059559941) (lf 15944059559941)) (lf 136902151184553) (lf 61029808136231) (lf 3293455)) (node (lf 1253401) (lf 175926222913568) (lf 62129722662957) (lf 3375433)) (node (lf 123705863954585) (lf 12470404365078758055954) (lf 2007219) (lf 3457393)) (node (lf 7449485359) (lf 68725718556749) (lf 208915598884972) (lf 138549740404776))) (node (node (node (lf 3288473609) (lf 139654889193596) (lf 3288473609) (lf 3288473609)) (lf 16980074653) (lf 66527500755045) (lf 3195163)) (node (lf 32437539397651) (lf 1753287) (lf 132507057823917) (lf 3375445)) (node (lf 15369347235) (lf 12618104419007622332438) (lf 16443547861) (lf 3416479)) (node (lf 62126769446959) (lf 53332690001951) (lf 17114718399) (lf 1753174))) (node (node (lf 1466515) (lf 69823350956087) (lf 7584161833) (lf 3408169)) (node (lf 4228112411) (lf 15705260236) (lf 140203907735783) (lf 3244383)) (node (lf 127004935774371) (lf 136903762043033) (lf 17114783975) (lf 105563317338136)) (node (lf 3959873587) (lf 53332689952801) (lf 16980582593) (lf 139650191573046)))) (node (node (node (node (lf 1122313) (lf 138552693194836) (lf 1122313) (lf 1122313)) (lf 7010591510958326464662) (lf 15504007331) (lf 3449251)) (node (lf 10256632915856673923090) (lf 140200551866543) (lf 16846282987) (lf 3277119)) (node (lf 35736342732817) (lf 7583965201) (lf 974899) (lf 3506535)) (node (lf 1053937981860438178) (lf 53332555817045) (lf 8523833435) (lf 94569274638376))) (node (node (node (lf 9887797112474236461060) (lf 136354743648356) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1116998273120665752) (lf 108203214782563847118569510) (lf 3358995)) (node (lf 153933305790472) (lf 5704884293) (lf 68726792429645) (lf 3490121)) (node (lf 1335331) (lf 14698602707) (lf 2056419) (lf 3252619)) (node (lf 7449600047) (lf 105181121531399715726917660) (lf 2089087) (lf 102266124582956))) (node (node (lf 5436219409) (lf 16979959965) (lf 62129454243881) (lf 3490077)) (node (lf 1286173) (lf 4765294601) (lf 1957999) (lf 3490133)) (node (lf 1368103) (lf 122609976533143) (lf 8121147479) (lf 3539325)) (node (lf 62126769446957) (lf 12913153249393756520478) (lf 17114833145) (lf 1966192))) (node (node (lf 14161240211) (lf 34638576148511) (lf 128108608659625) (lf 3522857)) (node (lf 6375858207) (lf 7315529805) (lf 62129856946257) (lf 3375457)) (node (lf 819750800968704162) (lf 136904298930329) (lf 16577781943) (lf 139648178307096)) (node (lf 3959840787) (lf 12986944728738600452128) (lf 16712081633) (lf 138550948364346)))) (node (node (node (node (lf 2751537157) (lf 126458199326806) (lf 2751537157) (lf 2751537157)) (lf 9076653869361651826838) (lf 1603338648727339076) (lf 3383707)) (node (lf 118207768879251) (lf 9371810785588751483038) (lf 62129722712165) (lf 3440961)) (node (lf 53328528744465) (lf 132506252353681) (lf 811091) (lf 3211631)) (node (lf 1351106279510458380) (lf 51133398294557) (lf 17114816747) (lf 105564391079976))) (node (node (node (lf 148437157003280) (lf 136354877866086) (lf 148437157003280) (lf 148437157003280)) (lf 11585104751532957843482) (lf 9076870068535266394310) (lf 3293463)) (node (lf 10268893321) (lf 6778560517) (lf 110016382146554406048989228) (lf 3244363)) (node (lf 3422904355) (lf 186923151433810) (lf 1859763) (lf 3449251)) (node (lf 12819226791) (lf 123709890928845) (lf 69826975096895) (lf 126455380754476))) (node (node (lf 7674638256168252833928) (lf 138551351410844) (lf 66528037642341) (lf 3211553)) (node (lf 1279072873855819788) (lf 1477237857751449668) (lf 62129856897071) (lf 3424599)) (node (lf 56628003282983) (lf 9076770979996205891734) (lf 8523800631) (lf 3441023)) (node (lf 62125695639569) (lf 140202833862871) (lf 17114800369) (lf 102266795671606))) (node (node (lf 14295474329) (lf 69823216672815) (lf 136905372803301) (lf 3260721)) (node (lf 12819095703) (lf 5167947789) (lf 62129722695729) (lf 3490145)) (node (lf 1333091880732508168) (lf 6376104027) (lf 206716307161192) (lf 100066027552796)) (node (lf 12550824099) (lf 8302034753247350751392) (lf 1144052860462039232) (lf 125357211287616)))) (node (node (node (node (lf 2751668233) (lf 139652339056726) (lf 2751668233) (lf 2751668233)) (lf 136902151184567) (lf 1892455) (lf 3162383)) (node (lf 118209782145171) (lf 175926223028272) (lf 59930565189677) (lf 3547567)) (node (lf 87046200935750735069642768) (lf 6107603027) (lf 2023669) (lf 3342703)) (node (lf 1941677) (lf 53332555767837) (lf 16846119099) (lf 125355600674856))) (node (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 12953542813) (lf 9076870068535266164902) (lf 3424537)) (node (lf 14564139161) (lf 15302492357) (lf 132507057873069) (lf 3457357)) (node (lf 11476983971) (lf 9003002018649834406084) (lf 16712114405) (lf 3187075)) (node (lf 35737416622125) (lf 53332690034775) (lf 14093884496544902398014) (lf 1490998))) (node (node (lf 5570256915) (lf 35738356244511) (lf 66527500738601) (lf 3260711)) (node (lf 2214846487) (lf 876635) (lf 13503521126143666995246) (lf 3178845)) (node (lf 10846928735012546469922) (lf 136903762043093) (lf 17114800375) (lf 85772107743256)) (node (lf 106114751783081) (lf 1144036915530088606) (lf 17114734785) (lf 123157516910646))) (node (node (lf 14228357272) (lf 106115691405495) (lf 1117024664621465828) (lf 3424567)) (node (lf 35736342749213) (lf 14832738445) (lf 13577312605488510795824) (lf 3391845)) (node (lf 1333122667527872520) (lf 6376087635) (lf 16712016089) (lf 117658213859356)) (node (lf 34638307581975) (lf 6778806307) (lf 3187075) (lf 138551351017536))))) (node (node (node (node (node (lf 1327250) (lf 126458065109076) (lf 1327250) (lf 1327250)) (lf 11437512784544503480342) (lf 15772459235) (lf 3318163)) (node (lf 47832447000599) (lf 105015911309487) (lf 7449960547) (lf 3391803)) (node (lf 18143888220177) (lf 53331750395921) (lf 1007735) (lf 3408231)) (node (lf 58827831877675) (lf 14967070875) (lf 8389615707) (lf 136349911810076))) (node (node (node (lf 24740957921293) (lf 138553498501216) (lf 24740957921293) (lf 24740957921293)) (lf 136902151184537) (lf 108203214782563847118798918) (lf 3326223)) (node (lf 18143619768329) (lf 1581247) (lf 68727060930637) (lf 3408201)) (node (lf 123705863938193) (lf 14430150867) (lf 2023651) (lf 3482023)) (node (lf 7449468971) (lf 68725718556701) (lf 208915598884956) (lf 139649252048936))) (node (node (lf 5435957257) (lf 12953428125) (lf 7047274597) (lf 3277083)) (node (lf 50031738724379) (lf 1884359) (lf 139104396091597) (lf 3391829)) (node (lf 15369347241) (lf 12618104422856248573974) (lf 2023543) (lf 3441021)) (node (lf 35737416605737) (lf 69825498701855) (lf 17114587327) (lf 1835104))) (node (node (lf 1728659) (lf 69823350956079) (lf 8121032745) (lf 3424553)) (node (lf 6375596059) (lf 1679437) (lf 1144046262788374702) (lf 3277151)) (node (lf 100617059377319) (lf 136904298930389) (lf 17114783959) (lf 116558433779736)) (node (lf 3691405347) (lf 53332555735073) (lf 16980517089) (lf 105565599039546)))) (node (node (node (node (lf 22541129293829) (lf 139652204838996) (lf 22541129293829) (lf 22541129293829)) (lf 9076653869361651925158) (lf 1876069) (lf 3482023)) (node (lf 10256777031044749778962) (lf 140200551866527) (lf 16040943787) (lf 3350935)) (node (lf 53328528777233) (lf 62128917192721) (lf 1007715) (lf 3539303)) (node (lf 1417261) (lf 68725987057755) (lf 8523833403) (lf 1376296))) (node (node (node (lf 9887797121270329483268) (lf 138553766936676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1531963) (lf 108203214782563297027211302) (lf 3211543)) (node (lf 1261025489527685128) (lf 6778626117) (lf 68726792429613) (lf 3539273)) (node (lf 2886000675) (lf 14430134419) (lf 2056403) (lf 3375481)) (node (lf 11879702695) (lf 105181121517887267174711324) (lf 69827243663455) (lf 117659287601196))) (node (node (lf 82209907429036952849055752) (lf 105565599924380) (lf 8121032807) (lf 3522845)) (node (lf 51129505521691) (lf 5436399625) (lf 62129856929895) (lf 3539285)) (node (lf 30239321546787) (lf 9076798002144061571270) (lf 8121147447) (lf 3359103)) (node (lf 62125695672337) (lf 12913288357932669026334) (lf 17114833137) (lf 2031736))) (node (node (lf 10537345171) (lf 69823216705591) (lf 136905372803303) (lf 3195179)) (node (lf 86441664369572614550798358) (lf 5436448781) (lf 62129856946225) (lf 3408225)) (node (lf 1035923583082487970) (lf 1117015867454570708) (lf 16577650871) (lf 92369446043676)) (node (lf 12550856883) (lf 1585320401457250336) (lf 16712081601) (lf 116561118134336)))) (node (node (node (node (lf 22541666230281) (lf 131955757547606) (lf 22541666230281) (lf 22541666230281)) (lf 9076653868811560468630) (lf 1603340847750594628) (lf 3178761)) (node (lf 100615985504407) (lf 1581121) (lf 68727060930667) (lf 3473729)) (node (lf 53330676293657) (lf 123159329734800) (lf 811059) (lf 3244399)) (node (lf 1351139265060642858) (lf 68725718605853) (lf 17114816731) (lf 116559507521576))) (node (node (node (lf 1302673) (lf 138553901154406) (lf 1302673) (lf 1302673)) (lf 11585104749883086422042) (lf 9076870068535266394278) (lf 3326231)) (node (lf 12416393367) (lf 11953940565911115702276) (lf 110016824868412175078228012) (lf 3260747)) (node (lf 1368227) (lf 186922681647172) (lf 1728691) (lf 3473785)) (node (lf 16040452263) (lf 139103322218709) (lf 69826438225983) (lf 131952938975276))) (node (node (lf 1204243) (lf 1564735) (lf 7584161893) (lf 3277089)) (node (lf 1319069) (lf 1477237857080344584) (lf 69826572574767) (lf 3473751)) (node (lf 56628540153895) (lf 9076798002144061472918) (lf 7986798679) (lf 3473791)) (node (lf 62126769446929) (lf 123710025162911) (lf 17114800353) (lf 105565330604086))) (node (node (lf 10470228114) (lf 69823216672799) (lf 132506789388457) (lf 3309873)) (node (lf 14966579351) (lf 7315628109) (lf 62129454063665) (lf 3514795)) (node (lf 1333122667527872550) (lf 6241869907) (lf 25233924214) (lf 102265050841116)) (node (lf 12550824083) (lf 1859683) (lf 1144052859925168320) (lf 126456722931776)))) (node (node (node (node (lf 9740061028098951421956) (lf 125359358771296) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 101717107875993) (lf 57731273252903) (lf 3211535)) (node (lf 118209782210711) (lf 175926223028256) (lf 68726792478765) (lf 3227973)) (node (lf 87046201075363972919820304) (lf 5704933395) (lf 2056437) (lf 3375473)) (node (lf 3288719403) (lf 68725987057741) (lf 2072701) (lf 126455112319016))) (node (node (node (lf 1140957193) (lf 139654083887216) (lf 1140957193) (lf 1140957193)) (lf 16980123835) (lf 9076870067985174806694) (lf 3473689)) (node (lf 7969822190145161576584) (lf 1630279) (lf 130307900350637) (lf 3178833)) (node (lf 15235080355) (lf 1761367) (lf 16712114389) (lf 3219847)) (node (lf 62125695688749) (lf 69825498701915) (lf 14093884496544365527102) (lf 1523770))) (node (node (lf 10109185075051814371347) (lf 69823350956091) (lf 7047258153) (lf 3309863)) (node (lf 4228128799) (lf 181426532859980) (lf 13503584177088541573166) (lf 3195229)) (node (lf 10847144907794660253730) (lf 119311441764505) (lf 16712130791) (lf 92369177608216)) (node (lf 132503030849705) (lf 1843297) (lf 17114603713) (lf 125356540198966))) (node (node (lf 1237015) (lf 140200686117051) (lf 1117020816129425576) (lf 3473719)) (node (lf 53328528793629) (lf 1712209) (lf 13577312605488242360368) (lf 3424613)) (node (lf 11342766217) (lf 8255168603) (lf 9187586568371679461560) (lf 123155772080156)) (node (lf 11437260579116744491030) (lf 7181492323) (lf 3195139) (lf 139650862661696))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x278e2c1854913c321942d349df80fe0eec1a949498a3a14844a449dd86420ef41a049db8b0616f234fc72d0d3d27660d0820091b3153446c40ad810e02b24eac74513a9275e39987350e45275636389ba8dfb1cc43a286fd0831274e2b2840d0a71274622582c105aa0d0436886a48dab0fac306c60d0da914ae10c852a939f0d541ab832d07b51f9640e855b0fc927362fb853b0afd272e2c489c98746169a35dc6bb05bd271e057896905492716294833c87130ecc1c449c386160b624a9c4550942254c2bd49c190e615da4dfc9bb125e169a4dec3090af6237e46f873293770e6c19a4999856226624dcc92f066926de0a6817a936b16944d9c8b30a0126c60b188c0935f021c2ad820291f30b0421547018e021042475c10b07e11c0647c87008c8323ac32046438942169231ec7350c79184e3098642935b0734483461f8c3e00d24d5c2c113530fe421349a7838e2682484c6950cfa258a334c9090cd1183e307866890ef21dc2bc49a582d2083a4d1c111120f241c2bd48d78a9a0c6c2bc88d706690316062817c8ccf1cd433349a1920e24c2062c0c50ccd267e00e817c931b0c241f8460b931a182c39885790a12142c474c41511d20cda4cec09d04251ad635a82de9337042414f498d8d8e1bf44c6488b91161b1a4ccc3f90821265e04d8354932b0ac422b8418932705340bb4991822e02aa4c7c2b1131b105428a833693170e744c2498983a60a924c3c2b111b5261615883389307026c1084981821625fe00e80b092fb026c10f821092f7152c4bcc44f0af125de0b1820e8d6f1b84302c2df0c0a1ada4bac15304d608024b9c01d0af625c64b680ac92df15ec055896d8e7225ae37b8640853702ac14d8969818a18f24b3c46506120b624b2c09b0425258e2ac81570401258643d829c92bf104c28785a49197144c28688ca92bb11ac21b495b82ae114c0bc4959822e22fc2d246d18ea21b424abc03504f6255631187190d19254e42d85a485730ae419e495185720b924a7c5490aed0f4e1e9832d069d2536132829c891b123429c41df83be00ea3c0c94b0f021e124a5c4610af525260b4843a8f0315ec220846708b6113c3b787810f0615dc20285470a92153c3c58775128f13940b48436928b00c402a49438a9215d2358c511066917f62fe86b105bd250626983c30b7d24fe1878500927b160c2d2493b8aaa0994269844d10a524e62408487082124de18d83428b830b5c02382d48b7f170428385be926b163c11849338a1a144c2de493188ce15ea497c7470d931cd4364492d8aaa09bc101492b89b216e2494c31906a5249e26984f88c9b1acc16f46118c221932492c5690421248e2a78921920e15da48fc2410f51182631b82df0c121aea3a7c3c30b790a2e14582108c2b18543a785bc8333059c143820c831306540cc84850311035e06b80be923b092c3e8491b8a9e15da48cc137030523161cd83f08e0b2314382491784fa084248ac1670075244e2b1857e922301d43c3490f880a106a325c7450c9524362b482930421242e29e857e91fb14ec47e857e9213183c39b490790e20a92482c583095e169234dc69b0549240e2ce8238920316242d348ff8a22169a47ec55f0ac20b2247dc1470f9123e6393874891ef058c0f8821291eb0fe4222841491e70fe422288f1882a23be42c857291d31c0439386ca8a57059c4748281042b14ac10a48ed82c607c410648eb8dee1d2a474c2810419193e309864e90b3216437e41dd83ba00ea473c5010832239639088e38e8a1bf2470c0710c6b050c00346078c0e18d246fc3f10c1b183437848dd8b0616ea46dc31b066d221643882a28d371a6c442857491b311542ba462f8c5e191639f8644916f22dc363466f8e7e19ba46bc86b0e6123563e488d3828e1ea2468c4450ae9233e22485748dff1cd437f48cd8f821f442f287ce8cbb1c6432e48cb915e0a72464c5b9118f22ac37648c58ea21c7a461c03505be187c39f86b29183083c10980f5014522fe43d82a4917b1a6437ac6f70de922ee1b5857e91730fac3a1c743116f1d1437748b5864e0d52459c8790e4122c6455871e915f16ec447c88f0e9d1c2639a87088d07184c34148ad873a04441f548ab8ea21d3a454c7090e6a1d52453c7350e6522961958538914710142368436914321d4397489f82120a9244ec405086d226e3aa867d8e6a19f244cc343112f1d5444ac7350da9224e19485389123055c214488f8ea21a42446c327069d222e3a2863a8e570e9c2d3451b8e56146a444c5590852145c10246a38d46189e01a86090c4d221e1d183ea910b184c39d4883822e0a7a366c6110d9922061da82e490ff21ec14f487d822e0a7c2d3887b8d2621e63a2874290ef19e439748758ea21c1233cc7510cf121ce14f88718e66031639a8694805303540688029018a030c301c003006a17fc39f861e8c03000c301860090df1c9c380486d8c261a6a435c7450d8d21a61fc841290cf000c16f86010e5a1ad2432c7430c161cc42bb48638b121692430c44507f215d4398860b0dfa104a42fc5a510bb15d442dc74310b31d1439848578092049e01a81d90c3a1cf43394121824e048401d485588e205a40c1485382ae10a428b820090a3022c1e28263109f0d0c28c8202909b0c141d083f090970e441de83ea90930964423c1cd0539) (q (ReplayFast.packedGroup 6 0x97430e86a30d7e007418882d88d6f040c04180ae87571adc1d54925850a2492568c0e304652b3e1d28acd894e168a565c3fd08252a7e0e985890af62a7c483873b0e62044c4368879151e16942d384a7092e2b261c988c2905320a43c74a5b94b602ba563c871129d20a641487d0958b040414f4ac3932610da52dca5b02f52b0638a84e0957f0eec2de4abd83a60a724c7c5490aee1cc443588e3131d041e00b810701612aee2a6893695732a8c3d44ab78392288a55ac34300fe0842559c2590f792ac62a787bc905320a43df4aaf84ee09d430f4aad802e044c058482990521d8a518c50114620c3c30f4aab82220a7a554c54908c6074c553c575154b1cec436829c875b2a541d64aa384be1cf2550c01d02f12a7e12e810115352a7617582e906712a6e23181d3110a15ea54cc01102f92a5e182839907d12a5619a82f1066d0eb630286e107591b76540861d0c461b7437383cd0636236c19a82f1075929fe54083cc905320a453f8a8b0fa617442e787c70f9a045c549c46303a6241a548c10104ba0a7a547c1c104b60a72546ca8d0ffe173c3fc4a8d8ba617a441f4a8b8fa6174c3e04a898dc60f32531c58f14fa298c0554a7f905215242bb873b10da29fc12f899b0e7a2a1e3b98a85849a1ea2541c10101d602aa540c31d06ea0cd253fc8290f8217ac2a485770f8e1cec309824b13021dca531c58f01d6298a53ec0df01c216f253dc3d7023d29e62c783c714c528c628084fb060a28c253bc58f04e2135c2dd482990521e3a53ac4cd086d19762c7855504b2079414f86910cf21a144558745040224d41198a710b7a16ec0408083035604bc1c080c902be19743234a7384be16f2168c4fd05a213ea538c25f147d20a641487d094df196c0b0482990521f3a536c3bb14d7134c2a885b894d31254533c3fb0825299618e838d0669298e13985bc94c322c427d4a5f84be266a52ec5fd0c31296e0a6807f042d296622f817c948f291c1aa4a5784ce09a43104a5590d62612529c24d0ee529460f98a4f83e2001a526c58f04be1d3a525c1d3022e1cd415148298bc21f3441487be8e530c2427f87291493184c4bf482990522332472c8e509f5291e04f83db069d29161ce8334905320a43b14a43836a05ba520c58f0e9d28fe2c78a2c9053074c2e685e3003a11940be866b0c1e25ac34b829d04be1cfc4144a3d8e9e1f6a51dc435087606dc2734a39826e05b251bc5b9112e0d02473c1c9094a0c244734a358b1e097c519c29d111e28b2518c4d10c9928be202862b0ca2140427f8493099a106c21a82ab057e0b523a7c5530e9d28b62a884d30b7528ae354872294530fe4215498f88be263a3dcc2490f71289e1df83c71185289600b811501610f961f2850094470074232817c94430c7c19a4a1f84961dca4cac4a5132925ce01a871b09b9259e315863e92530c144614751857e0d4239fc11712fd1cd634a81170e691cf60e3829c8e6b18f44bf472d877624a2393c01d12cd1c9637383cc8e1714ec3e846fb8392140237bc6670e451a8e35182c28dd307342804625804e0c2c31246df8aaa080236cc3a302220342361c1c5092e230a360c5830e5e1cec39888ab10da21e44ed829f053a169c0708375079a012435ec6270dd51ae61a883530ad60b1a347c545080e14e2293c1f703ea001a21cc4390a4e10f2065c0cb000d16462338972871316441c446618d1e1982324c68f0c9118de347863685bf1ba416f40358dd200d2201c72d08050c9639683248cb71cb432d46318e5a18c2350c72d0d4118a639f86288c9b1cfc32640038e7e000a34ec73f0dbd186e39f861a8c3b1cf430e40ef8d3a03ba336c69d0cd919c634e86708d531cd435446258dee1892356c6f70db11aae37b86ac85f71c9c17d404f8e4e013a328c7270e4918b6393870a8c571c9c355405f8ea2017a201c6fb08050c9636183248c531b0419242fb8d7a0bea16fc6b905bd03be32880ee80bf18b402f404f8c52013a312c62b009d00d631280348c3b187401a46218c4200d248ac21f122927462ab89d090a3156c42849bd88c226f250ec54d0aed23462a588d087130ca41c4492d888a21a20ccc1ef03311d160f2892c8c47188c01a45ff899a172a001c5ff00051a1e34387450ea5286e27c850109a20754461468b8d3a1a2a342c7510d09286604e82108c2b0eec30a4a1788ce15e228dc7510a3527d606482368e330e6c4fa46b385be1374359873f0e2919d6455872e8caf19d438c8656942b0eec1a74a138ade027c1084a1181360d42507c5831286283642d85a29417152c4674a0988b615e2503c4610ae525561e583c911850f5e1eb80348a530fa41658340823700d408d83d78c3a1cf4329409981320f5c1a8435790b6169a1a8c3510a520d5a13cc27912aa00d2311c7190c4528162c185a6940702541a949e993d215d2500c07f126d1cce2b986c78e661cc439a87450e8e1b1c4f9c6b10b4d2456108820f012e245217ec9f305fa00c24dcc9b90b4d27fe12b84cd0b7527f603f834285270c6c19a428185060a0401d41e188ce113c3cf41dd83c20772148c291052600ea4fdc6d10e5d27e625489f790ca16a24fac57710b624024f9c02100a927c639987310e6a1d143a386c713df169c4f6c511066527ae18d834493d3216c2d449e7861214024f2c4630ae9) (ReplayFast.packedGroup 6 0x7645eec585093e1692361c61d0ce6169c2d485850b0e1b0c46184b303b12f6e08b82a497b311cc1634bd78dce0f4247fc87910d60e6c47f89ba97ab13644614bd384ca2f464ed8bcf911e220a5e6c39f11852f2e0eb86c3894e1b0a5e4c2c717752f1e08a81d5015e1404328863e961f054c0a7860295f72bec05746db8ab2021c16086db068a146428a8205161e10aa36dc5590db61b5c341862d040a2f1628b842a9787045c5e0c39b07d52efe28c8344977b16f446383ea97770c9c1ae856116cd298653085ba95bf184c3368adf015d2ee617488c2976f21e43324bb58a7e22ea369c58713ba1b4c2d347018b5214543804bb388f2242a5d8c39b0b4d2ebe1c78bad8b0e169a5d5c5a70b4a0bdc1c786b4924f21ac19948b38b06168c459892697530a741528b1904c20464461416d8abe11ac0b64b578abe11ac485490983a22d5a465c2651212134c0e988ca8da721e43694b7596ea0fa25d3c3c5077a230a5d2c1c913652e86436866d174126ce4d985a8974712a42d4442f829a10ba5d0c17b15ae0a9414e81a90202255a5cfc6ff0e8e24f25cec6cd066921a62218868973711640bb4b9986420f242a984d3058228da5cbc267172b09a44614b93889a135427f4b8f892e2e3a5c8c1c50d86230c5c7c5850b492e3626b84d1118522e645c85a697170a7c4b480ae8e871d0c2d34b898612112c4934b878216221a21ec47308790a562e281b905292e160a6842c95db2bb416d4b3996721bba5c1c4a108ae26d25c0c7430b5128ae00d830d16f628ac27f4b7f89a6099c0aa8a2d115210b2382c44b058213543824b7d863626fe1cd89be96f7112c16082d896f31bd42948332932f026c4cb83510a6e171c1084b778b461d0c1f44b758c1a0d025b9c63101192dc61a98213036a03e414a49a98886154426989a89357154c26989aa96df14242878a0d941a15ca5b6c9db112e0d1a5b5c93d04ca21fa5b4c1f10ada05ac10b4b6786aa2d9c1a748b18b7e22c459e4b6781ee028603080a096cb28b4287842694631a5437887230eaa0a8c2df874f020a046426b84d10b1a230c518892905ee0fa2340c6810cfa1ab43aa8b3e942722f41f749cf86a20d544e7853701f2284a44cc20f0426095c03f88990b7d186615d841a805b187430c802c96c70c241f74b618dda1be4455886d0b7e13c41514aef83ae0a9254bc34b087522de13384d7038a2bbc2df439987320ab454b88b706652d462c58b5096bf074c0bb4b5d86360d025adc1470f592d6613381c505452d5e08c82a496ab0c9c19e4b5389a628b42df858b144d2d462c688c2969f0f0c51386a3055e0b525a6c07f06a12cd659a8752969714542134b4994a2084a5a3c58d0b7124a61878928968b021c4d7851906852d0e43a84269683220c34886d111562cfe1a185110e9d05b6202843b026e05b259bc44707f22cda382c70509fd2cf6184846509fd2cee25284fa967321ac19a47058e0a109a59bc6d3166b238c20a4b33884e1c3438486ad0eaa0d042888af6966313bc2094b2f873a2cb618d8335068221ac3694b2b8a220cda445c109066a222c055490983a60994484894c965307c41074b27822e074c00e830908ca02c431f863d0ca21a5437884ff054616dc1f7470f85821c3a592c6ad0e192c8e31586f29643074c5114b1f962a0a9258ec40508752c6e03f83bb0d71031606282a49633098c58bc105053d2c563288696962715841ae888c831b06cc0c648938a7e224a0c6c13d0319077e0f181de962307344728410922f07bc48b461b81a20354072802f0c36187a587c62d0cfd2c3615e833c802300440584b0b8a2616ea533c49d14cd2c26190832310cd2c1e0f9800695e3079c0f480028e1f1564229870f0a2e14544b18af106811c3e2ac815708561c3c38686830d5a258c28c8340917f22fc2d44b058b722c0e45884f896031bfc2094aff927a22cc27d4afd82ae05ea57dc63d0de12be643787490b492bde2a983c30b7106de00e895a82db157c21d8435036e05b257ac2b108be104428a83328c9308cc02c8485846208cc24280c90c921aea579c10912fd2bc6356868095df22c427f48c991920fa2576c62b0d952bae0e9889e94830c3c08a88c4890f121c28d489b84de0794520889b135d2ba625082b10b4a2b9e3a386ff083121f61cd887c84d709b41358620823f119c08f4ae5874e278a4acc39b13c120a60e38958823f047c3df46478776276a08fc7630f8620a432382970af61cc443c86550ee619dc2bd873110f216242d383a507260e6c2d28655093e047a33bc2470f51191e3e185890cee15ec397873b0e621ce4436866d0c2621e435586550b4e16943e0839b07260e9456b8a8f1522230c24184850c8d2b8e33a85bc81b7097406d829e823f15ec39d86130cda25fc08f8049002e05f2569c1ab034a05da32ac5890e55036e06d8232823f19344bf865515a6047a570c1a50d6525d60f2897495a7164406e897e9533145421549f587fa1802323c68515a61884311864713ea146c0f581ed0c0203240088a99046a0a6405849f58a320c7c4fa4adf83fa05ea56ec1c104ce0a7256dc56d081a05ac21b4ad9835a230a54fc48111851c4e3d482470ee519de54f87c0896b07944b141db8cee076a16fc4b505be1c4a56bc1d115ab044c1524ad3955a14342a6854b0462))) (q (ReplayFast.packedGroup 6 0xa5c6168c0e91cb1294434844311c932a636182c4994f03d461f803a994b0d841624ca381d202aa103c0a702f507fe103850d03fd2da62b6816b16d202dc1074ca18aa61f1264fc563043a312a50ac5170a1208024d4c875115626a453582bf142932764ef85bc836306c42734c9b8ac6088c4b24a6f94de295a42cc85911e932663e68c9783a61e3a511c7630f9a288c3c74c958b061d3a5b6c2c5087d1fe63f987f90ffe30b43fb475f8f361e643d287910f3e1d7c1e182c1010e2db23d3c79b0f321e9c3cf4c938f9a28b43e54a3d947a1f72648c46508be20aa647c4a1083132361b282c49917141c2d24c898036270a3d3c7a1185a1e9a36fc26f0dbd321e0ea81c3144d321627684d707e20fa408a8a268cd3118c2bd86691445320e33a874e99030ac44734c7f8c022eaa63ec2c706b131ee42d8904866f0ac419b4c79914e15ca63bc5bd035a16e238dc0350e35280e1978a0298eb188c319809098e712b41cf85a898e3160c5fe893d0b4e12b41c788c298df0e8c08883c3177931b61d3831b13710f5e1eb811c98d724cc4b14a7584821efa4adc01d0cda256a25ec14d14e9062e0c584bd09c612425e3c017178d18662af861894570754515434b88e60d2a054c56d015114a61cd85830b4e1d04368831b0aa60f0c3a386c906661d2c37a852894630f0c5184b9183ae2e425e3c30f178d22662a988988e53119439446198a7a18625bfc55116fd28ae2328a2a91cf11944734c1f8aa6307a035c56d00d5213e2ad884e968b156c5a248538ab2214a382c5570e092d2e2ab8b4a973316345cc4a478ade291a312c10f0c490d2e110834a9727070c5c949ab888626aa634c54f0ae926662238998842b088410a4c018aaa3002054c221015110f62af843c933b15bc4ce4c278ade309a5f4c4c117d104f609e816e96bf11345af488b874e222a474c31b07f2111c15888e898cf249c353496792ce02ba632c0730c69318e184844b05a931862ae87d298bb055c62e4c5f83aa05da614c4a91851317622986da98b71bac1e74c59985a1f1262bc44b05822d2a62ac04b009213f25a5c6d110ea2d2c1a24c53813a001a628c1690ada2c72627c163000d31362b68169041e25dc5834c4b84fa07bc1074b03960616fa3dcc7b9108131260a08006988f01cc0034c4592ee001a621c2490fa12c762368b1c969f115c18485830942168c5bb87470e921d2c1e386a90ca21bd427c83f109a2135c08a8b4e9883160c250839f071e2e345824619880a10d451d82e30916186261fc1ef02ce0a1c1074c3d839a234a61dc061000d30e63d48c37828a001a576caed066530d61e18b62849309243d44869894a21a2619c7c9186312a44694c2f828e1eaa616c44b09a628da615c40d02ca10da361c5610d8528a62238a28936300144d84c2990f216a2452c8a5000d309e197809d06b11b0e29f86c2869705a42b1834b086e14842bf4c25861604641f84c2386160fba306c60d068d23e622383f911f1308615782b510cd307e1e1874f0a220d0207ac21301ea083a60ec5830b71306e356870298170c2460542478efa091c3d74b81874604445c049ef90d621e44f74c0b82160e8c5c0cb8107e12be62508af9181526c60f889b092ef07c44bb4a9995320d1246ac4a90942235260cc2450ee5028e254893c80d301a4051429582d210dc107821301ea0a5260bc55104ce136c2dd4c15848a1d72609c2450f7d2ce6088839d167130462508afe981f1fc40e687ae973f12845cf8c0a981b08f43df4a3f84de28fa605c4a110d1300e1e385bc96732ce41f54c0183ca09bc10440f18a7e1f0a051c0f101452d060f8816b0425008e01180be929310c41634769874e0a4a054c0a90a4a11cc0b48949041e084c29d87690f7e09f412a8141000e02741624769845e05a40548525041e11cc2908437042603d415382948153300c05487688edb0e74149476988e61da40b48433058a10ea219c43318011da60b487688153300c0b480a90ed30b1421e40a982d207cc10782570426024c07a807f1806171403585ed0bde17840ef8855001a2d043e380a90ed21db43b2876b078630260888583180f0e8c45c40a9821602a431d863d10f21a54085829f0ffe1ff4602c58313912d063be875d0efe1de43c5848d8aa60f0c5a0406b83e6083c0dc85c5042601ac602848d09cd300e0b48c03133b07cc4ce4c058a6a102c10785c509cd0d2e0b48473087a10dc1a585350425300e239857f02d230041a58a4f949e084a600c16908e610ec247c40d000d01b60f7855f080a11ac29e843b147610d40b5859b091e14e411c806d000d2e0e2c185530942115c53084d109ae16945c1874106060c3445589550b7908562af8473129215fa106c21504192cce38487550e1a1ab42a983410a2216e251bc2c10aa60f0c599850f0a2a28da263c549129e099457144bb898e12ec1724bff8b3a0b925fec5850936169219bc3370a2a10425fdc30907d12eb604d856f06be22d21cbc39717592fe628985a497ef0e441df83e897eb19a42bc4bf389422fc64a18bef90b624f25f6c65b0c412fae0d281a108512fa623484050a82106a5f3c4e3081610da023c04700860fba5f2c54b08a215d25f1ca9906812f86334817897bf228421646c386ba15fa339c26104c6189c30e86730d860e3c1cf8b910d76) (q (ReplayFast.packedGroup 6 0xf0c6b9826904ce1f2c3b98a370582308c08884d913ba189c67d86ba9ae70f0c39788ab0da2229c3a78c1f0b7e162c2c6816f1aaa044416087829ae335c42bb873b10da090c66d4d718f961ea43b98d6f88a2071c4d14d558e721bd439d886d054633ec0e082c10d6506d605e8245036a2ae63c98799149a19d44a741b58aee1cbc45581b5049a35520dac5770e7621b455187be82df074c2318a30817b1ffc0f0857b0e7621b405e81ef1572093466d40bd8ade02f410987ff042206d40b74cdb8ee6301e6a88aaa93fb06e45b649a78222301a406c81b19b62032412c1c705491ffe412856d134e05a410f89fd0ffe1fcc67bcd6b19ee1cbc6b74cf78fe20f0c0b4856d0da222ac6b085110b1e0d0c67b87e69adf15cc162845b163a1fd24fec9fd0f8d35b63e282c516c62c7437887c9114e23624fec825134e087c0b4856d0fa635ac3e283c313f935ae10f8169013626746b4cb41000d27f61628b1d0f92116c2b9872f0da222ac5268d610f7e14444fe8cf49acf11543e44d6587861b444558abb149a01fc67a87be9ac701d41b74d61878605a42b6874f0b72095c266820f0a6a2db24d3c9a70f81308e0878c22934f269c3e34d5f83a2295a6aec0fd021a18826adc01b02f935661348b169aa70f0c5ae49a7904a269c6a987d30fa232fc3b94d53934e20943e9878f0ee6119c088857b13461cec0e3886d0f520a7c1218d5184be1efa4d3c8251aa235646a982410fa61e3c3e887a908ce15dc2c189e30e5e217c4d3838f073e0f8c455849f020a046463b88c29aa71f4c3df87c30aee0d7c6a94d59904a093412287d30f1e1efc3d484671546355e438857a9aab1ebc52687ac9aa71f1439788ab149935464128d330fa6353e59f87d09a67093412287d3157315dc39d886d0f1e2ae43df4b418ada2d02637c10507d52cfe2c1895885770aec5f449958b0631ba412c56d132a05a410f8433104a1fec4218d3306be206416283c31a9e20ec03a878702222d8c37686d1115629343df81ef19ea083c03f8257167d353e10f81690ada11c421d8535042603d405d88549a6710cc10f81690ada34cc1b741b1887610e420581b08867087c0b4856d191a11cc21949958ada2b443e7822306d626543e387c10fa61f143e18773078604441ce83eb0dda1be436888ab10da24dc526807f0f7e07bc1088257192a1f442f08c99054131b62c18c6c8f13206c4068cd70f1135363cc879719ae1dba4cac36b191a1f1c3e9878f0f8a1f0c29487d1049a17843d487cd0c3232043e4479d8f321e5c3d2824d048a17843c687bf0f421864526879d0ea6238c4ca4d4b98ee1acc2dc4d49831e0522493c2b1124d2de618d87530eb221ac3568b788c3311ac30c4d47820a230a447caab111e2932568c3650f9d192656886489a7711bc2fb4a4b881a34ea218c09d08622672394c1170f1e1f3464c8a4b0b661ca268bc0051a2d328665087d286af0d5c2bd4d4585860b5a6a1c071000d04a609481230075350613081c505392ec62838bb09a7f05a45a4485583be21525a4c21f169134f603a880a8bff17fc27e4d3b82d610ea69cc291122934de0e98b3c9a6b15442aa87e08fcb1f942aa85530fb534ce04d8b4899370d940b48cfd0a4a326a219c43b087214d4109809308650fce1f985049a6312045704d2f80de001a696cd2d0d8510c621889ce9a5b2eb42188a51193534ae04d82c7139d20e641c85510aa62052694c47109ca10e2693c0ed12ad18be071862e9a4b101452885389a47118422d882a9a430bc416a4d1f86b625445aa4d1d89860b9268dc4090a710a2e0f7828a9a33018403b4d1782d6230268ac7310af5344e0e986688e7f184c39f4d0b8c26264241ccd0b1071344612b829e9a1f0534686c2570419342e2ab881c9a1307345ed420b841610ea683c4e5086d1bde37b817a9427045c509829e9a0b1bac1e84d0387e20dd41e849c98a0e27224e9c59903ea274a437c86f082126fe2858507137d014e122877480a3014402981829a0309143b74215858a085267fc47308d61e7267ec4731225062e205859b03152a5e54b82128a1314242528459082518be02c80c90c5e02422dac5071172169c2da887e99f70fac17583ee99f3097c14f4cf780fe33d60f78212917711cc2af822911751a061e18680922708844894cd199a20a8a679c259053933c608b89ac98c70b04631497d8ade07bc4be4aef82322bba677c14d00fe0832676c87914092fce22a8bf291670c24225839b116513d627a829c99d71a14436887904660a7406d85a706f62e42674c45518d1339e0e684a915fd3396160834095f3162457c4ce3894e16a2670c4a719bf0ea42d44cdd8952169266dc3c3126d05be09b816e99b30e2c5024cd7863633561e18b38925f0ac42508333125e168a669c23f0f7d334658a84fe999f0ac418d83c305822cdc1a04ccd80fe0d1a665c0930425260e2b78982999309645554cc7809a230a662c1c717b5330e08c86269983055c0ff4cbf8746278a65ec72f0af51b7e0f286de99770d7c44646fd85621bf42bc4cb9914e15da65bc58310bd21862a58860996b15bc4464cb38396230a658c109124132be32681bd0396187a656c94d195721ec49e48ef83d2020410248698892152c477886891cb134c65587b1039a2392655c4d31956239461687ae9957) (ReplayFast.packedGroup 6 0x1dca386c0b7011a15bc04d870d00ea01c41938a51000e0d4c1dd89bb0fd6290c3c08aab0d2222ac2de858f0f7d290e39d877310da2aaa3f5c25704be2da43f549bb8ef624ae20687ca8e1b24c439d886d0e1a336c3df88d195462a12386c7c3013615bc05b808d048a1f2c3868772911f1efc52687c4904f074408c89208f131cc443c8c050fa11c3639c86f50e6221ac08888ad073a0eec1a983190666263415582b10f9a2fa43e440b7816e1f1a304cadd1aba0a7c6af82a4816f1f0405b808d0c121c343c487bf04be01d43c387f3111e20623c4c70d0c1202dc04687890fe715bc04d832714a22dc4108470d8f9e182420e808d0e1a1fcc2b7809b058e22d2386c60900e201d405b813f0f8a1c34304807508a215ec39d886d0ee6044441287ff84861ea209fc1ef0ade026c1938cf5000e04fc3bd47f38f8a1c1c3e8470d8e1a1dba304c609016e1f3c3f98789957211443e287890f7d1fce04d856f129e1cec4368cdb00de001c52881370425182630487ce8c2b21fc60246098c2a02dc04687f30c121f0a3f9c41d0ef315bc695472d8e5a26e230ac7cf0f86107405b8615129e1ce437a87c5078622b460c46158ade026c521813719e918263c787c50fa211446ba40b78f821f3c304808d0ef202dc3c787c30f7e114403a858f04be1e243b987c5155615bc19386910c2a0d4a3c4ca4d0eff19d42bd47798c121e3c3e180b700ea01c43b980070ef21f445f2873110f230123bcc1110ef21c343e247798a86164c0f7856f064e14e409f8409042e1de43e4477b8b26150c29c477991a2095c439470d82220f0c50e89210e5e1cec39c88ab10da1bd46ac829f07de33ec425892a8e0f160c1e18a1d13c61cbc39d8739073e0e3c455886d0dea305c60e8d5909b2230c08c82a50daf01341f746098f821f3c05b808d0aee1cbc39d8731115621b4435860919b61e3c3df858f04be2a8c52685bd0f521f141dd856f06a60c644dd824d0fa118262bb87390dea1cc443580b7011a1b5c30487730f8a0e74456856f0e5a0cd236bc2451a9d18261e1833f083a15dc6bc87390dea22b46b8876e817b23dc003408d811a1f4a05dc85d0b4d02e638a84de811b02f410f8cf90ac602e43ff88210fe602ec47b836510220dac401831b058207e40528d2f0efe31b441385e11046112c2698b9900f6015c0f982130422053412b842d0e0e1c343848b3310d61ab43aa83cb152a27ac2dd808d0b16182205dc36510220b041b58803043e01fc0498097017627ac36b88950c5a19443aa87790ef606ec0ef88230896134c21384ff0a1e0ffc1868303182e2554535477b9232001a3bcc47908f6207c4d58822817333e41b5856306ca02f410f87ff017223dc3bd87f70fe21fbc1e18d2f05822cbc3bc477b86d60d943bd8807102a0c6c1e18b391a5e1e0a3bdc36b06ca366c1e18d2f1b321dec6168c090f1220226cdc3650f8936662948d990f1317843c44d9987860c6c59c8d97985a1e126bdc7c50f861dcc1e18d7a9b2b30b44044d9398b21f326c3ca4d05821d643568d5299f333e43e34d7f853e0a7402481bd07ad343e4558d0e9afb1bd439c4cf9817a087c3ff8cf91afa0eec1e187f10ade026c47b82c71b0d35f667c87fb0ffe1fdc6be807f013635fc3f84d7d99f21fec3ff87f7017a087c6be87f1089e0b0463c85730e5e343e36888750682144428a85bd1a1e10aa6bec35f0fde1ffc3fb80bd043e15bc47b844f0ae61cbc39888ab10d635f412b8d83960e08426bec7ff058e15bc05e8d831afa29143bc4cf999f21f3a6c8c2410f5d363e3e587c51aff113c160857313f60d1a6b1c075172a20dc604878295c736345714c79889e31e267cc0b919f124ae133804d16a224ac4614cf99afe02f46c78d63078633e43e24d8f8ffe1f2c6bf80bd1ac633e45cac7730f8a0b04227811118f215cc51b872f0e72136426d86d10dea307c4ee8c2319f62e5267cc35f0ef604442bb873b10da33e414f87e904ae25f26b1c0bd1afa358a6c6c7bf0f8a113c63c8a4c9b172cfc41b4d89967e206a6bccd790f8936162b984450f912aee55d8d8193f615da6bfc33106de026c2b787ff058e02f46bf8d890a6e07bc1ac83bb1b0a1e1c3df825f1b0136166a88d849b130cc43ff80bd1afe087c1b7809b0ade0b1c108821304ae058c6c287871b020eec6c3cc27000d361616387cb089e15cc3978731115621ac6c18335073a1dca6c1c3190a222afc1ac45af8a1e16bc2144d81873a04445de8511167135fe198836f013635f610f806f14a215bc627821295c720d43f5858f04be2b8c2bb4a738b1e29ca63ccc790ea935ee1608111073a1b546a940bd8f8e02f43ff87cf0fa61f2c1b2836b0f8a31643e187cd0bc235e629487d0966f0ac459b4d778b122df2521c1ef19ea290c1084d738f0e0dac3bd41b390320dac400413d836604f205ec7c1017a1f1a5b9c29d053e07441eb40bd817a1ffc0fc80a50fa61f2c3c787d108a2253c39787390da222ac3558d730f8a0f0c64a826905820d04644834706462dcc52b4d758736235a6b9c7d106be2cfc3e140bd8f8202e405e87c695b305f40dac04307ad02f63e980bd0ffe06d46b9879f0ede1e6408883c3129e1cec39c81e110da1bd46118a371ab20a7c4258cfb09b22b626b9c1b5017a1ffc0f0857b0e5e1ce436886f50f8a)))) (q (q (ReplayFast.packedGroup 6 0x5bc4288c1f0e9e24cc2df858b0b1a1e7410047d98fb21f1a3f7c1d1021a0a8a3ecc7c10f1e1e5c04687ef191a0d943b9880504ca1f6466b87da900b2164088886f10020f0c387880702da201422f8aab0d221a4c34c86d11156238c37a874f183e0fbc287887f85961052437caab0d321bd445683c30f89216608887d90fb60e741e1831b07d62ef437686f90dde162c2c686d1115621b44358d530b7e0a8c19982c103a60ab4570480b820a330a3fcc87f14091fbe3cb87cf0f3e099452185768f3f02343de479780ea1e5a3cec1530fde04646aa47978f8e202c6468365011a21643ca87910f2e09943cf87970f3209943fc879c8f3f1e643fc879f0f492166405808d0f820d943de885910dd206640c874c90df1f143e182650ff21f4242cc7bd06ca099412287bf0f8a29343ad886d0e7a2a1241ac5e10c312066436873c90171f043e187cf1a66353a401c04b07ad1e7e3cc879f0582354c44a8755149a304a3fcc3c307362de464a47f78d96143c43746d780921b5a3fac4cd029a10e23f7c4c70b7e162c4b947798cf222ac635472d84ca097c3ea470d8562216210ac2b111e904fe21284fe81eb0734490408d811a1f4a06bc62b0e6d02de43a88ab0852143c535408d816e023406b80f50e1a08542b1821f176a11ec09f470d842a2fa43f887ef043e158c5d987f511d21fda07ac08d016e035c10a80f517d2087c2b18bb3103e20843868bb508f6208c47281411a851c36401821517d2204410f85631766207c4748820842b35ac10a40f581ae02dc3868563043e2ed407a847b0a6d1c3605b80d7011a2fa43e187c5043e158c5d987c911d21f2a144c47b14a5035e06b87c681eb087c2b7809b11ee350a06bc0b7043e1fe407a80b7043e023406b88410b060a246b588190a523584405875310f23014488428990820a2440c83c30e1a30243c3470d908214a469e4289843e1de206bc0f5016e035c6b582890f8a0f0c406428980ea087c41a821300fe2264397894e842705a42b6821f16822c1c10940d781ea1cb406b82890e1a0f0c6b1480d8ee630243e8470d903632fc3be42899af21f0a06bc07501ea1cb405b821f106a0f0c06b802115c622c403f819900760a24383c8ed1a5d035e07a872d106a035c03f870d129e1cbc3688707101922c641a83c31b1d035e05b821f011a035a41acd8910011cb605b821f011a15bc04d88b111ee350c3e187730fa20e6c2c1872d134d03d605b821f01ea1fe63fd87f90ada05a467b47f9816e087c3fb87f9106a1fc245bc44f058222da3fcc21f011a1de2247c3eb1afa15ca07ac48f016e1fe46b580f50f0e044440c83c30ada05a45a4807f043e2264376856d02d22d2404b821f016a21545b1883a91330f0c36888ab068614446b040f5816e35ac3e283c30ee6044452881690ada087c10980f5041e024c44c8021000e00ec20689fc9133087c2b6816901ea21546b687cc891f02dc3fc856d1ad605a45188b49103201fc0498d3d078605a42b6821f06360d0c44a8755149a1efc0f78899099a123c5b64a3180ea05a42b6821f0f8a1f0c6b283c306361cbc2b98a311663116c3e44a3182d215b452888a3099a226249cc99d017922c603789388ff31fe4458856f1461294e0ef81828ff322c403a856f016e087c3fc87cb0f8a20d62278a528ff320d440c82450ff12286450857294a70b041e188b7916e15ca458c8b114a52cbe10f809b14a20842529c0b7043e02341638b3314631f141e187cf172a1f2a49cc21f013602f245bc38d0e5d22c604680b7043e0b1c59982450f9e36343e547f99016361c3df47f3965e1ed23d3cd3b0afd02de05b87c6871b1b446668d0e816f02dc3e0413f858e1fe45b887f0816f02dc2b18223071a2ed409f85f708de0b1c5d687d10f8a160c1e189a70f1111d6150850f166104fe04680b7071a04fc2f08c6d0f8a32643e683c308ea223c3ac86f516c604443c4c0750ee511d62f087cd0ac6088c5da830916ae1f2422082450ee604445b186f30ca211d428045379b261f2a23ac4a50ffd10c66cb8782827f088c038813f0fe50e363e18431071a35e2218c08d016e088c2188b57071a158c04d85f708de15fc292852304220d4c12b83bb0f861f243e8839b13b6261436687588863023405b8be90ac6088c23a890b086111d604680b7071a2fa42fb847508631f2c3e187c9199e1f121c6c0b70ac6088c046859f0a7615fc2f0838d0f2e1e842188cff05620c2429b82c50f3a353229bc4410ac6088c04d8b71057e252416a820d042633d435282570a6e1efc45583530b1e2afa218c5e117d21e9a1ccc39d14a50e3604680b7044633e45ab85630a7615fc22085e108621e243df825f0f8632643e687c90f8a223c18d82b114620c241e1875b0eb22de435486ff116e0e64458886d0dea0e3416d89390546011c6a3478984462d5c2f087c30f9a1f2464087fe8863158c111808d08621e2267ccbe918db31b43e54cdb848a1e0a636c5e11b252fa61638b718ac6088c599c09b139d2cbe3d78c2d0f6d02de3e387c10f9e02dc3c74789813635a205bc0b712621e246a78ab98ee601d43e149bb9a9e1f0a386cd8b100d02de49880b70e1a1cbc3f5c8ab111d02de49880b70e7621b43f5807500e21f2c0f78773000e04446888b688fd71c3412287c30f8a0f0c39c86f5115a) (q (ReplayFast.packedGroup 6 0x1f442c1800f10fa1d8a3cbc32f013a0d4a387c00b0e1d197600e864b88ce05f21d6c3ad0d61130626084770a0905d60e38a58801725cc3e3800b0f1e05d4325825704ca097c3de87bf0ac608840f782430bc208443d487cd00fe07344c8896917b5192e3258773073a045c14f86930d2a1a64435863d0dea249a325c78f022e03341228a850f7e163c2f087cd039a342432e8a350d221ef43e588ab0b7623f4447417592e61f1c08b87cf129e1cec39887390c2621ac37a879704be1efc1228773073a249a005c9730f8e261408b81750ee60e74579863b0c7a192c435869501aa0ce4152829f15ba2b5c00582f5038e186a0bac245150a1efc0e3858f04be1cf434886951156199c2dd888f099a158400e817d14b205d422084530f92053444e87ca930b25cc3e381170f9e15dc39d886d130a1dcc4128a84930b15dc39d861315e525ce007876292bb06a42144941899a141249dc40514a20a52493c33907e20b4c058491197ba32ca064c31d063e032247ec4cd069523d62c683bf0b79003e00787d291cb08a45d948d1963232bc5d4481996322f746598ba8881b11cc20688188f3f055c5af42c980362c3a046c1cb1245003e00787c6809f134c43a88ab16c9003e3e0879f009e003c04682c9045220d43e887bd04ca1f144ca8788906b20d4361479f809e003c2a182c906d608a445d85e1057a14da218c4310ef90b2604687bd0f9e099416487730eaf04443cb42c980ea013a15ec2c90a86158458988b5176603dc1ed82e10766082615e8b54809f1f0c3e0879f009e1d5c1328d79001e08a41b2856117661f442c1839b140a1d043a3867911561b244ed85bb07761334104847308f6324a104c5610afe14842918353069e1f2403f82c7056210dc199814d0a3208223abc08d0fc614a43ed83650ead20d623d85f68f3f013c3874757811a003c1cd8a050e8e1b241148561176626143ef470f8fa22cfc3e7404f809e1f0a164cbd911f9013e3e0879f04ca003c3878229059223942f088b10eae1f143e6804f0f951d5e11485e104ca04441ce88f48593003c3878229106a178445888d105921d5a468c00f0e1e08a441a85e111621dcc46887ca906b0d9464687578ee61f145428245111e1d643ab86ad0ca2354c16087cb106a17843e488c78f9a1ba622b84a506121ba2027c941118e013a47ac7cd0ac22ecc3e4898d05621bb437788ab10d627b464948e5873a03341b28c8d1af61f143e5831b009e20d437789270f91234611485e10f9a14ec2b0857f176611043e482b107f209143df8b3514e122c6239855f13991c3e3e187c10f3e099405287cf129e1e5c3978731020a04640888679115621ac3b982450f7e163c0f284c707c608043878202915f0f1c6374859809a0fc2387c3350a221c3c2dd86330356188a40cc1650875003e00787c68fab074c2508cac8cf7099433d47a78c62023a33dc67b10b11de657385a2801f003c3e043ed83ee14e21a8c45305822f8a0b7c3c317f5053e58d85bc801f003c3ea808d0f7a09943e886150ee500962af87a6801f1e3c0b7881906a202343e287bd0786099403a88af0ee61a4434b8699022219e445586f512661d3c2df886f0402080c2c5858d09ae074c0a78089011624a41f683a1171a1ad43008025001d05be1a8816f00ea20642b08327011a1ef413288af0d2219e445587790f9601c400388ad0f7e163c64e8744915f2aac3b947798cf21de44ef8cc0915b10340fa877a860f24a426e86b30e3a0c1c31348998cf222ac1018b1b13b51856088861490331e3c3e7808d06a21ef413287891262044443947d580ea0d42029c0530fa90d461a887c0816f134c05b480788ae0ac463382d48ff32e345a885ba86a30d443c7470f86360c7c04743518e1e0d443cf88070f860994088839d0ff21f42403c7c302220e742f0826510de326415186990dea263233dc8b11132144c4b143518ee61f0c1a8879f0e1e201c1e187c502de1f4413285610776280c2c1839b103202943e4839b0b06099452a867b0dde309445685a30e8e1b2437f8af4915b0f0c1e383bf093612b451386bb02a618dc10081ff03d2023a40ccc370f5220642d3489989a6113451688b11152214a403c79f06a2099440387d086a31f0c387879f02de2264122886f07861f143df88ad115e09943a2807f07760d4415f84e91922074c3e4830905620b5435786a710da29541f182a2915b1efc1dd88ad115f19e434888d0915b1efc2c78265115a2a1426688af0e7922c633e87550cfe18b40ab844d0b5e28b2456c5610e8a1b7c03f814d06a20d4c163853312b922663cf8265048a1efc2c785bd0eb621b4468486f8bc21f3242cc26509a616fc3ad87570d0618b449d48078736276c6768752900b055c228842d11120afc5a6470f8e1e1f023ecc1570dbd1e8e0d081a50f3b2c2c100470f8e1e1f3a027c3c31159003e007804e8e1f1c3c3cf8265022227023cbc873129d1c3e38787728eeb06ac100470f8f9e26ec3c7879f04ca09343e785770e7621b414e81c70f5105be3e387c10fb20dac1af83310f2e02340b781110e1e1e443d1826513811c3e04687d906d60d7c3cb833102de1ef43e283c304ca04443e78a9b1262131c39785110b16163436888ab068235542df416f8eea35cc3b7877d04ca0f0c498870f0e5e229c33c86d11156) (ReplayFast.packedGroup 6 0x235a574c2231a592b9e2688c8494631554518475f9a6a1d7a1d6c58307590a562b682948da70e3c36943518aae0d4249dc46d12752b662b78b2e952f15346584a958ade2a5a1b0c5ed06c102de2a880b6809f154402742bd86ba0af2541c55718f1292e2b68d2493bf155c62b49cf889a2dfa4cbc56f139d24562b78996823f05c408f48f98a922cfa2d7c5070b5d235e0f88d169183151468f48bb8aae2302447c55711f11e5e0f88b6881330d8c04c47838ade1e5a206c55f08190a2e2b4828a8ee315b452543958a7e22ea121c24300f211843e7424389ea014c03c87cf0aea1cec43688d70539014e27a825f04ca0e540298d51122a0e544dd825709ea07bc1218449182a087c3878cda848715d439b865104ae07bc134826700160f7c60a821f0e1e090c12287710f060734269888e922b097c3df89bb001613d41ca89df0aea1cec336886d04d2099c48a49df88c6340248ac3df13be34021cac265072a1ef244ec46302f50e564dd825f09ea0e543df825703de1d8c10f897d0e1e1f143e58a1d0e6e1944397887504d2099c44e8299143a1cec43682a511af07343ff439584be1efc4dd84f50f1e326423185750e7621b44c982570ec609a4133878f03de1ffc23185750e6e1944398886b122a0c6c46b8a95072a2e34461849909f5245623185750e7619b43e2809b0ade2452540c1d71327043415249159326085a36ec5bd15061b7227ac4f50fa1223e56c890689eb13d43e64857911e33bc43e46c18b061cbc45585bb0e6221e439d886d00160f7c42b829d034a1b0242bca0507260e942c185770e5e1cec455886d13b616ec14e829f0796069448888568ec31d844be87ae89eb160c27a8915137615dc397873b0e6222ac436861310d621e44ed85bb159e134426b8a0315062a044614a038226075c151491584be1efc4dd85770e6221e40518ae515c513d62c18079122a1f3c5018ae90b4a2b9c27a4ae98e821d34455886d0b7613c414e4ae3923e1dca564c1cd12c2028a501c5830aea1cbc45585bb0aea1cec4368a0310bd2456564825704be0994133826913762ba43de857713c60e4c3df873110f2160c5678b9103de1cec436800b07be2b8c15283d7007a1d8c48a8af38ada1f2a574cae513750eb62c5858d07591b762dd85bd09ae1b721d6c51107592b9e34886951156229c2dd84eb0ae92b8e2c1800b07be134c22485750e761cc439b886d10f21944152872b15b3200c27f4ac98fa22b243e649ed8e5e1cec455886d13da16f2564c78f15b2074c4dd89e50e761cc44368879053a09a41338583159e28145c78ad715912b663c7800b03a626ec4f284630e761cc4436866d10f20a741ef826904ce160c39589df83a62b6415249bb80f21f3a4b2c3a5095a168a265c56f12c901e600585ed0016178c03c800b1376132c57187d10f9a2b9c3de81470f5207344ef4ae7814a14f41b087ca95c7002c03c89bb099614f457047bb828e1eea265c00b0bda002c2f18ae2897f132c25f82e495c701e44dd87d10f9a134c2258ce711a526ee00585e3137526563be89951b2128c633c88ab03fe16ec0a684cd087926ee51887cd0f921f442c189ba95c31d8c3e5836d045226aa1b0c22106c112f608084bc958709943de4a9b8f6a1d841b689ab8abe11cc2bf48a9945a22a44d54a758f9a232c3e54a5598321efa03cc00b0bc601e2529c2410ee5290e0d586b2946b097c53a4641821219043954079946201e2519c0e107ad28c62f6800a80f31f443e680790f1d280e277829c936f08c443dc12f02bd01e603c8a0310f601e412f87bf0b061d0c3b989b70952247a4dbc41d14621f24202846b03a6157c23285830b4a1d343368aff099a00744db8436946312840e985830b4a1d344368ad70e8e1bfc336826704ca1164565801d14de05ea43dc78f00f221ec501c1d30b060a7434886930d2a22ac43c86670b7624f426684a109d61f244fec55f08d61014561487b84ca1ef443d82230ec521ee12f87bf03de095c03c855f0422083c0b587630dd7024c00340798fa201e43c7467b8dd60f3203cc7cd0f9601e433d822303a628d43df8763089a134c4e6887a80f31e3c03c87cd0cf71f2c33d87bc93db2b7414f80e116e5277e2548cac8c83190405549cd99ce247a43dc5830ee61d0e575887b0e5501e63c787d10f961f340e98a350f7e07bc2c185630662270412b8211041e01fc0a6807901361d0c3e2407983de084403080789383074c51949bb88ae2ba24d2cc010f7d265648284af0e8e1bfc4cc4985839a2cea0ccc199049d23a6474881a92e70db45ab4969945a19d4505492786c62842460c31b19c90d860b4856319fa0d84652843d00d6294446048fd8726169a44ec2c109a6112c5cc84ff09f6109c176830d07fe230a447c8b7089e0b042db857316961cba3a1c4d308961d0a43ec8b7089e0b042db8bdf0ae5018e03182388887134c2218c108e870b044f58b2508591c3e2b689a48017002c3e344bd8226187a048c67911561b7c25e85ba801716b414b800b01221c3a318c8971265024643e825f0f7e09943de81ef0ac6095c3e8800f0ec60244110821112ee01fc3188bc30786314c3e246319a161be2048c7d10736160c3a1878f0fa20e6c502874d0e8e184c3648a21012221b456b409197860f0c134826514ae18c4048899090fb))) (q (ReplayFast.packedGroup 6 0x1f943cd87990f220f0c5e9448d8b061e3c3e287bd0f96099404385ed14621f343a08642871b1d6412183838f8a1ef43e38265010e12321b0c3fb0e120d8429f835d07061f2c67e878e870716b420e8b9f058e139c1c143618ac60fec38482430b5a0e341b087cb0f8a32843e3878f078608840b4852517a10d8629f80a50f960d843c7438d8b06090c2a88b9f088e139c3e287c70f1e0b041e18a37022e088436988b9071a2f4426c839f0d221bb45cb86d717b50096115802488332f4458d8b8a87f7090c38483fb0e861dcc121858308321f342f687c70d0e1ea451a873511051d0e1ae8327003a03343c087cd0bda1f1c4068b1b0e850fee12187c50aa6117c00e858308321f342f687c7022e0f0c0628bd1117207040e88269073e0e3c6388b970e8e126c1fd8b008833128420c8b208f0312846558aea8e8704242c18b8b138e02bc0e8863b10f21d0c2d243838a7e0d741938b13148e0b841c182088eef0f0c5e84759973e139a3a1cbfd072e1ca62568b968e1b0dd419083408e13090c2d987c30fa21b763e380790736045c2da4687895e20a22d9c5ed0f8615fe02887cc8a8f021c33c81210fea07fa291c143105914860e8899289e315bc04d8d3f058d12162348771000d10be12b82c10da221d44f588bb00fe16dc217820c88870b043688875117616dc213424384861f3a1a4c26714dd090e2d682970ec61214121853f08860d24114839508f22ecc4898547001e17b42f184f10fc220cc41b82651592051c54d44f188f214fc48986c30f8a1ef43e6826508960b0402784eb8d2230f44a643498886090c1a48762867b14bc2cd859d12a20cf21a4c2970b5a13c43c7800f06921f2c4b985ed0446178c64c87cd0f7a1f442c18265129a1a4434a88ab0cce16ec2668cad09d627f21a4c5ad052e13c400785210b5a0a5c278800f0f1e139c2c1841d09e213a426981d3119611343de856304460b1c5d687c50582273c291842d084e053428a83ff15fe129c2928c93009e1d6438f86ad09fe0c344aa8071069201fc527452584ae097c10781ef0f7d148e269858310ea1c2438f875509f613fc5358497094e0c344aa44438486110c3b142c9802a0b22221c2970b5a1f24278800f088614862f187d089e316b42a8855519421f2c57487bc888714fc22185ed15c22e7c3e644438f1e110c3de87d509cf17b43e644438b5a158c11185ed176a32643e6844108861f2c5748ca10f8a12842c18c110b4a26d45c184d10b6e1d04181830d04ae097c3688b970f7e0c840f78ab48487090c3e1448586ca0db4650800e88df0274120807688332edc49e417d883205f4169850088670bdc24243ad889a134c673434d80422c3a1a5c70d17c9090e3e789bb0aaa1544285854700a216b43b187cd0f7a32843e5822301360d9423785ed168215fc3e385230d7234bc1dd8b390ee501f6330871c80a712b42084051869a01f402987bf00a215242bb873b10da297c1214051869a01f40288053014a16b414b87cf00f214ec2a8855519421f2c3de83ad06c208840b4834b0f8e24ec4ce8309099a045c3e4845719a2073462487a8875b1f3c03c805309d20eb439487c6875b1f3c2f18050869b01f46a842958ada05a410b407d80fa306402840e381c6016463a407d80a60cc405280cd00f9090e02985490aee1cec4368a030e5e22ac398886b0c26002c1ef80510b3e0eb436e41218aaa19e44558b0b135d014602980a509d216b414b84f50a8e141c28585510aaa15243e887cf0f7a1f2c65082430f1e11cc11080510bee0d842908525052901461108169133a02a41a5847309d207bc61f8cf5161e139c028840b0c6a2a5421d87c911620d3409083f5071624ba121c4e900a602940b881d304861efc12f8399853a1a543338a22848713a427a80530a0e1f443a1877304862b2448f424389d213d402985070fa21d0c3b985b308ca2732029c5ad00a6142c2a885550a921d8c21987cf0f7a1f2c65082430446026c1b285e316ae265c3e387c9057e0c24640880707321ea2219c0530a921f3c3b180530a9215542a885070b5a1f443de87cb1942090c111809b03a62d04528898304ae34bc3b989610e550cde2198cfc84871f3c3de878f0f96326c6504053967e2c94278824300160f7c274805309ea01e43bb8847049a0a7414f87ad0f56075c0e281e50b1e0f5c19b86868eef1e1c3c087770e5e163c4558b329553200c280460781ba29f4289820289e326ec59a8b4d164a13a4029829d053e35043df80fd15522d344dd84e900a607942c78b650e5e28742ba844909e216ec3ad86830d161d1411989b700b2197c303808e96cb19e434288ab1aba196c53889b783ca163c4db86de955326ec274805315512d3612187bc8f3b22ac33c84d702a61e725a4c8ab0cf2039c071893304052cbe59787a8967f1a544538079167715dc3e746878d0e1eb2597c45511f51a1e2c78b2e866f1a1c06d424380f2090c34a88a70f9e11844a14243967613a41218053053a26ec23089430e5e22ac39888e310d613a43df858f0b76324c26684ef0ada05a445183370f912cee27480531376325c14e8b3599721a52599ca77165f16f4519c29f053a01245194b2589d2090a488c1bd122120162ac8804927715b449d4b1988b61bf2525c54514952c3e0f78ca695eb15a469c48d78ada) (q (ReplayFast.packedGroup 6 0x1f1c3de8457061215540a780810d4a1dcc16a83b90da9101e19388ad0f9a1f1c1848327142603161dd8c3b0d7101ae20d8061004a090c035840701890e0e00c82d8818b0e0c1628c510bc2051c20c80c5087a208c419888305821a4436888ab183d10f642386910d321bd421e8117186910f641082c10896013a062c2971022205c40a8c0f022e0c2422584d319a101ae20d8061004a090c20384750f7e01ac3e287c711361ef2035c58f0b5a3284162853b014a158c11089b10bc2031403588830d2222ac5388a4d0b7620542668169087901ae11082c51022207c454882102d210f4035800688eb178416285030f9a14dc23987c50f8e045c1e18b630dda1be43778b611156151c43688e3147a16fc23a87de8a6f091405445038a6e1f1a229c453004902060f284570612163c4cd86910d2a284c33c868511561aa41df86df0e8a24d42dd82d5010204bc2688c20891b15540a7869088bf2d5c163441b8f1e00942f08243080e1f3459387c6880f178c01240c5902e208c5e78a4c80db045c3e34061804a090c05285ad04ae097c13287bf018a01b4203856108a60c9c0308bbb058e10141ccc8ad0ef608ae0fb800680db090c012825f0f7e031405285ad052e01b4229835d00c208ac5ab8bc880c30c9c1ae85610b2607bc3bd8405058e01841db839880db090c012825f0f7e095c13280c50f7a178c3e385e1058a16b40368536818b09942d680c50836114c2f182bd04421ef2229c7c300a221ba20dc25704ca101c06244198fe61ec2203c7bd044207bc2f0870f0a6e178c3e340c58ffe1e3c3e4845f003a031412281090ee50fee49e8a0505ee0dd469843ed871e0d821e9c93d140a2f7417b83aa86c312cc24f86ba8417166c3474025804a1f3a0c6c61d0d7e0c42012c7d106c2090c2d9820b004a06343df83ed07f60f4a1f6c25f031a16b414b8221106a114a0c6c18d07da0fee1ae8327028e1f1c2c187bd0f5209942aa888308321a443498013113221e40f381e917ba31fa1f6c18d07a71f1c2d687e50b061ef43e28265010e0f0c246874e831b11e429e85ad052e158c11085f7106a32a462888390f8e0fb405289b103de095c1e9852d080e06321e9c8a50b3616744a88d1d083506360f78211041e01a411c814703190e36261841a804b082c2d983610a7a090c05285ad052e0f4c1c687bf07f60094162863c87f70e340fc85ed064e0cfc12f85830f1e1f1c00e8117110610645c586910a1a16d4342861504660e3c317438d8a7a02942d682970a060e34012cbbb004a0b1a1c6c503058a05b4052838d0ebe0fec2d687e507d90e362d687e504ca09a413387910fb61f743f0801d022e0e32281c53d0b5a0a5c2b181ef0a060c9c030846b080a14e42fb859b0b3a254468e890e80c3158c19381ef0a7a0b1c45a8a4700c2167429c8409000d140e2d68297058a140c321878e8a0707bc2b1853d08d6101421a85f70a06138c48789510b3a224a321c5830f8e045c32187c50e9e29243ad464384ce09a43e381170b5a20e43e287cb003a0e321e9c20b0b660d841e982428c7b190c0b685ad0fca097c1fd888317a21a441e186790fb612d440a45ed84be114e3e388830fd61a421e9c35d058a0f4c0b680a51586114c3af44eb8b3a14e2229c3d315860d742d687e507f61ddc1ae87c487f720443ee8c5d10410e361e182c108a60fec1c68a3706020c2c5ea44e7890211be1ff842687a7158c1ae82c507a611ac2028435099a0d742c187c70f1e1f1457b873f0eb50f4e1ae85ad10720f4c3e383ed8eee1f121e9c35d0b5a20e43e381170f1e1f143e5801d08a60f0c1608a3707f60e3426c83010da5095614b825487330c9c1e9868f1181082e2d983670b060d8429e8243041611e448983990f7e1cb43de83ed0abe10142f687cd012213aa1f6c3670b060b1c1f6867d0eaa17b464943ed83ca1d144d7807f0f8a158445a43998a7a0d9c23c89130f7a1554132863d0b0611bc3e5855f080a17b43e683990d2222ac2dd84cd1856001c19583ec873309941cc446f8a7a0d9c23c89130f7a11bc27343ad810e0eb2237c2650b0628b43ad886d0733253414f81cd02122b8a048c5550121082e10587bf04be090c05285ed19320e62105c5b306c2090c1058367014a0a5c3c787bd045617b45ab8a74875b19e43688686841716cc1b0824306ce14f42b185ed03de16b43c787cd193211bc31e83ad08d6101429c8327058a082c03643ad8b061f2c1d68257138118f62cd859d11020cf21d6c465003a07bc2b187cb075a1ea4120877302122bac34a863d0cce296a292cb130f8911be1b385630bda1f34232801d03de160c0528b570f96270426983ad04ae14943d48211029a01fc237817b0f8a277c33145b38b66090c36e87c28dab0aac5aa46d386162e5a1b0c3610fa1053e45586790b1e053c3a240c5838e03121b0c3610f91106608b84188d0f2efc4d7448d8d02225c5a243fb93ba0e3c36a438d87de2c8c16c43618b061c2412180a50b5a0a5c1b0838d06ba0c9c5dd82c7083a0fec3de87c70bee09942aa811709d22f444418b6b07760efc34884ad09361ae433c88ab00fe16ec52181fe87f70d7419385ed0f9a12843de893d195a2dac22b82650aaa1d043a381c511321bfc25e851715e20ad4208438d86c20fec12182c5071a12341c146438b5a) (ReplayFast.packedGroup 6 0x1cdc32888d509f510f64a98c330b490bd63e682990346073417a841904ba10be57187be88330ff44a543f38f9a068c0e682f50f9a0734571427b87e609ec3de826104c6153c2bb84190f8d09ee3de83f304c2098c2a7857707fa09ea1f9cab306921ef413182610f9e10bc2ea87cd0b0e16143e38117073624a41f886f90dde21b443c81d907e510be21783490f7a09843df87c7022e0e6c2d3874d10da342417a8ae2885f1f3420dc5d50f9d0fce2c3858507e50d262eb87ce84f7176c3e64033822e002c20d81a304f600cc076834917822ec465c86f08837045c5ed89210d2621e45d8427b8736045c005895704f61a340f586930dde21645ed4419822e0e6c39c86f507e21cc443c873b10da2f6c0c285a713e201342c28bb8880f2f744888ad511850ff639d873110da21e40c28b8f03b20fce4618b9115a90f5e43c88a7191615da1e6c54d1b022d721d2c463003a2e821a6c3a506710b460d682d086931d2c37a8d2717810ce625985a885f3153455d42f5874e0bd4152869310d621e4358872a85eb0e9c17c874d0e8e184c32786c90162035419c804500120bd430d42f9874e1cac2d486b10d9e184c32780b101aa011400482f90c350bce320851111150936250895e842b23fc3778bc083d721e40c285a70b5227bc2c282f30c0907661d28ce2830b161c47e400b804a15242bb872f0e761cc4455886d10f2061414e829f009204040ec800a830b354400580250a9215dc39d886d030a0a7c080829d00921cbc455873110f207662c189e3127a16ec1c983a5034a2a7a0c2c02500162b940c2800b80161f420c2c26704d200942a485770e6221e44f18393074a2b8c5ee81850226230a0c2c02513c60e941c985490aee1cc443c873b10da2444152413383d6061449a400b804a152400585e70afd003e02887cd0266179c00741338fa20094572813303b200942a4824d0aed076610a8ae31aa104ce10a8133001e0f7c3b7878d03b2097c1208792842b0094572800f07be085400781330f1e0f7c1338269038e00942a4857712421cec33681b50c9509362c180250a92003c1ef89ec8267026412687bb049a04cc0b8800f07be07662c180250a9201442bb8ae503b109363e88133001e0f7c10ac583004a15242bb8ae50e5e1cec455886d053a0a7c0e581bd14fa0f5a099c02501321d8c12f8265042a04cc5ad80250ec6097c1328215026602640288c2f03de095c10f870f081e15242bb89e30e5e1cc41c983a510f224f40a387610f6a0b7c241842e842b095c2a487e30fda07bc10f897d0e1e206c42b88368267097c3df82650ec61ef412b817103de087c4be870f04ce099401285490aee278c3978731072621e449e85490f8a1f2c1b0842f10fa1984099815c83b300942a4872f0e7622ac43683f2813302643e140d9804a152422a81cd154d02663e4824d01b2026410a80250a92003c1ef8349141200942a480510e5e1cec33c88ab10da0a7414f804903b2181c28989d907ad0d2612680d9013200942a4800f07be282401285490e5e1cec33c88ab10da0a7c3038d7e849b036404c8215004a1524028834914121cbc39d8679115621b412643498132003c1ef80250a92014422d8575154a1cec398873910da21ac47186ab053e261c1fe41d9809216ec53e81a503b109360128549053a0a7c08680fd0f46049a06cc0d90f7908564c7802481b31f243b18349004a152404c800f141215fc39888e30e7621b439788ab07be0f34203878f0ee609343d4821f004a152414f8d7f042a036453e87cb0b1e15b40b48855069a1efa203c3cd0e721aac39888e310d61cec436872f11562a9414f82b1004a152402883df021a03f44c383fd024e069459585ba87fb03f408682b108b608540de86a305aa2a740c643cd8e7621b41e68773049a1ea45518c12879b1cec43680250e721aac39888e310d60f7c552821503820ac401287ef08ba01442a4829f0c1203f4350898705860b540c682ed16310d2601285490132003c1ef83cd07fa20bc1a4857687fb0f3404c80250a92003c1ef8a0906921f421f9c5bb053a0a7c0d2804914fa07660ec865702390f36012834b95ca1f421a4c583004a152402889ed0d8102663e182650f7a097c3df87c901321d8c60c80250a92116c2ba872f05620d2c3c783490ffd0d2e0f78257043e25f438787c50f960fe42214349804a15242ba873b10da148401285490aea1cc4471873b0cda09940e3834b082a05dc1fe834881330264007c0250a9216b414b800f00161d9a04cc7c904ca1ef43e1825f0ec602643df42bd8c9a2a246a54099804a152427a87d1004a152422d85750e6221e4435872f115601441ef82690b062ff449e8a050e56259424983930c9a1b8c04c8d4b130e0f3204cc0250a9222ac32686e308b60fe45cb803d08861074163858303de0f7c1348257004a15242b88995079a15bc4be80990136249c2dc847f042e13341f981af007509465a1872e80c3021c1e18060848707343d04081852e0942012c0250f9d01ae2c780c3078e24cc11940618d0226bc3188b44804b009412180a50b5a018420d845300d615841ae83270bc60af41108bbb058e020420283990f7e1f1c3de848d1105020612180a5004a106c229806b0bc60d742d682bd04422eec16385e10a760afc2b08061080e1efc19387c90f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c25980ed080d0a3e349869510f2229c4e48576851b0ac423a425588ba15242ba873110f21cec43685830a420e5c394885e848712bc4af422184b212d20f3c1c70485075e5fe8bdd0f65064e2c485750e5e1cec675873081571624397873b0e621a1443688790462036c14e80ab0b4904062c4857510be1cbc39d868510da08c406d829d0157067c0c98126811b04dc59440738a9a0b04227842a80db1ef4036807300c6153c3d785770e6221e439d886d0e5e1b4404385ad011a08841ef85db0f6e075c6a08b8f0c461b9c05585a50b4e129c0f388c280e701b4031854f0b5a01cc1ef85db020101b603687a882270bc4208406d87b2018c089806c84831c6c26f41138bb60d6c1ea85670a9e15dc398873710f2194408980fb0f9a12a42d285a90b020e2c1fa82ff07ae095c14c85fe8227153c07a87cc811b153c2bb873110f21cec4368073011a1ec420d8882811b153c2bb873b0c2621b403987af0f62021c08b824080e7153c2bb873b10da088439888790e5e1b44050808d00e6044a110c2631589044e12a8810811b044c046406d80c6153c2bb806d0e7621b444187c680db018c036854f0aee1cc443c8923039619cc3e3410182020a342bb41018202044c3e280870aee1cbc39d87310da221b443c80a104410a36397873b0e621b44436887901420a9414f81cd0396098c40b8255810e0882120c0af12460a7c022826104c6049a110c6230c4e1b9c05585a70b4a0d840f3c32106ea0d0a055c5110b0e0f3c1a140a184c206f414e40738a9e045c491857703961cec398886d10f219cc44140638f9e17343c787cf07b216b46308255014a018c11085d70baa01cc4d887d10f8e1f3462387731816128447d40818a62172a039c2210b5a31841ae86c317b22c4c45a85c7013a3112031c3d904aa1f44031807304ae1f3c12a818f014a0a3414787bd007600f404087c5065a021c2ad8117053602ac31c863b0c7e19e436883ad10f219444d7884f10a207fc28981e7077a068409386211796196c2d1815f07c2107c21284f881030a3c2d68c6106ba0c9c2e380a106a5018e1ec825500c601ca03bc3a3131901ce04080731891018e12a80a5048201dc2cc819b03ee018a241c1f314310e364a8838c882f05a4694436786ce1f1a12ac48d04aa1ea43c784170f9e0f6429b85d509061f343e48d09162a1ba229bc2210ad2029423c86c31362311a281c6b50b0e2eaa25ec2eb0755105e20b848d8b9a1f3a20bc7bd082e1ea220dcbdb15de19ca20bc4830f9e1f4408b848d053e1a44349867910f20f6425e84170f921f14257841a882f0d7434988790a7e238c3e484af0b5216941c5850f082e2d5225ecc650f1d123612c87bf07b212f429f80a506ba123225ec7c5010e156c12c87bf0b32095c2d68c610baa12f43e685030d221a4c34b84a9039a1b4443c86510b4a14441a183bb07c217fa281c4bd0f9a30a434944bd9a121f32246c567064e311c5b389d3058d105e155841689070cb43e743d980161f0a196c5d70f8d00ce19683d906a5002e00580330fa511fe38587ce88eb116c30543a5910a15e2019c3a5006617342e885cf0f8e1f3408b829f0d2a229c4a587ce87fb156c1d643a58fa20ff401987c7022e0e9414f43fd8bae176c3e787cd129600cc39d873110da21e41fe44538c0a1b9c1e7444381d60f3a21ec96705ad106e5fc89ae8833074c2318d5705390ff614f829d02020ff21ebc1cd09520a7434983d70d290ff60ec8185172100ce019800b0fa50fce1168210861f0c3c1f840e38d7a0f42019c0e3063600cc1f987cf07fa1f1c50e873b0e6221b44358a450ee6173c3e68d0915090ff62e880328527287422a87370ca226120ebc11303ae2482071c0330526096412d85d10f8e045c1a483f30f9e2a4c4a5878f0e7621b46848b2f01c62a1a1a4c5cf0f990cd618e833481c7045c4d1857b12de075c39d80e30c9e0d22019c0330fa10a4e14980330fa21efc2e887c707e61f3c4a5873b10da34243ff43f3806617343e84349873a034210ac61304290a4e3e6803304f7173c3e8403380161f4c01985990b020a4c13d81f90f8e1efc08b839b04b609742d3874d0e8e1d2c43686130d921bd451083f116fa045c152804d05e731d405541eb8a1626e2019c1eb05261f1c6bb82930f8e09ec12b87bf00660d243e6839b022e0bcc64c8bdb074b23fc34942f383de15a4110821100fe0bcc57181cd095222fa1a4c59f052e17ea019c03308350856168895683d70a4c3e3839b04f607e41a485d50f9a07ac2c4825b04ba169c3a6874710da184c3648aef144231d44c841eb8f7e0a4c1a485d50f8e0e6c08b800b042a03b41f982a50d2621e40f5818517ad085608b821486930a4c2cf82970f9e17ec14987c70736045c13d856904ae00cc2c487191172152c1dd82f58f9613942e5403385261f1c13d81f900650b4606f8ca285270d2414985990f7e096c12e85db08321f32149c3490ae20f7c13d800b052e02942ed87cd05ea2874398873710d621e43288185171e076432686e3074a0ff45c883cf04b60be43df807f05160a4c46d822d05a2168421e43a581d203b417c42f58bb61f341a4827b0ad2095c3e283d50b96133417a894b0e761cc44368879054a06145c781d90c9a12f44a5873b03f2002c12d8443074a1e3a221c94b08c2) (q (ReplayFast.packedGroup 6 0x181e06f86068ab7155c31f42758aaa09d21c6c2e1071901862ad80608f4715545a445f78aae3392289c55712f1113622685128aa7119462f42f78aa60bda114c2290f4513d638784f480f31c3c03c43df87be17da2fac3df0be90dbe1ef836e86e30f7c1b845f987be17e218bc3df062d0f6e1ef83da87eb0fd43e3412b82561f1a092c1250f8d0ec61d887c686b70d6c3e3436386c61f1a18ac3150f8d0f561ea87c686270c4c3e343b5876a1f1a2edc5db0f8d17ce2f987c686d30da43e343b7876e1f1a1b6c36d0f8d179e2f387c68ba317443e345f18be21f1a2efc5df0f8d17ae2f587c681af119c00e82d901ae15e23dbc2c7177518fe67289fb12f1122e21a863f09161a323dac301073e0fc23d9c2d118051ec62db83ea8f5f15dc4f1873b0e620e3c1cf886d10f23564488409184de02423d6c2bf08751eae1d380ba8f4711e42b1836b12151e7e10f809305151e760f98cca8f372bcc62543d9925605941ec4799899a10fa3cbc58919ba216c50341af835e28e23c8c54f0aee1cc443c872f0d0a19e42c181e504de2b943a2893d030a0d34324445f98f6282220bc2c5082d088e111836508be1ca23c6c1ad09bd1e1e31d8c8d0c311e062028538875b19b43cf406382e2018a1d2c1cd07490486043854f04ca253c3978679075a04840ff82bf099a0534212877b88e210e2345c68b065618d23bbc129017d1dc64958af303e214e23b7c09704191c6643a84d308920b045c287188ecf19d446746d5843e1b5233fc0870e89183e0ab89630cfe183c5af476193fe083a3afc98d16461c9a3acc2c10aae27ac60d89988eaf00644e1474d8da221d454c474397de15da39fcaf3042d1cd6193856b0a711cb61cd89f68e53088c1b289148e37072427d47198582113c26989df00fe3434027470188e22bcc0b4843a87270e6c22b82b109421c041c9470f8a920092384cc4d0f9506460c887ca87b30f643e543d787ae1f2a20ec41d18f9105e20b87ca87330e643e5409181221f2a2a3c5470f950a5614a87ca890b12143e546dd98561f2a19bc3370f951b5638787ca8da726ac3e546c798a21f2a360c8ad0f95103620687ca8863107421841b183621f2a30cc6190f9505b60b687ca85770aec3e546bd96821f2a358c8d70f951a4e45187ca8d2321543e5468f883a20e2346c90f0f951a2e52587ca8d0f1dc43e5421384261f2a340cb6d0f9519ce57487ca8cc71e5c3e54395872a1f2a09ec41d0279195e4e987ca8c9733f43e5418b83161f2a321c41d1925190658e87ca815302a43e5463f94761f2a31ecbe70f9518ee5ab87ca8c632b6c3e5462f945e1f2a0f0c41d03c105960b287ca82d705ac3e544e389c61f2a0b4c1690f9511ae23587ca8acb15943e5456b8ad61f2a2afc55f0f9511c623887ca88db11b43e5447388e61f2a21fc43f0f9510e621c87ca886f10dc3e5443b88761f2a21ac4350f95139627287ca8817102c3e54405880a1f2a23ec41d08f90b1e20e82c688d311a43e5439385620e6c49787f706650cd61c98334804703dc011407d80fa138230dc58919b9185602182d88c1704540818b8c8c130e6c48045ff8b4e2e3c49e85a9073e19345604077822201da2fdc4a9174917b635187268bc3074c5ed4197830e065a2b6c73110f21cec436856c8b4f161c1c785a2886712a437d427584ea1e7215ecbdd0579080e1ce88ea82e701fc2c840db895e217a069c0d3051e2aaa067c45d0bc23452035c27300d501662c4825903ca153c397873b0e6219e4342886d02e621e4101823301b60a7c42f85a700b20dec067843282e709640f2854f10da1a0c3458cf3053e080411880db034201240b98bed10f5178e2bb84bd90e2220a007c00b001d0f9e2ba87370ca21cc443c84a9171e217c2d485010b0e0f9c25e43ed8b4e0fb42d245e191c621e412143518d8e15da001c4670a9a055c160835100e6277421683c50a2e10041ff8a15040a06b404480028baf2dbc2094355865e02541aa45b587462e8a001cc891186187c1808003002a0b622d9c5ef0f99014e19183211612308402945a1840a0804074808e8aff08ec3df456d9a82338429f8263083514fe5c7839719c2230c5c889928a7714744e245378a9a1f12298c1cd0af6275c280451389aa0554216450d83aa05ea284c26f029d141e00c8115015d11ee23d891289ef07540e188c289cf161424d85a2896b21ac43c89f2891b097c1fd44758b3614e21fdc583004a1524397873b0e6222ac436887913b616ec14e893d09de0fea17bc3c3068d06d606f81b485bf16942d382f709ce0b7a073c2730466039c2de446f89f6140426a8802883f133c237441b872e0a7414f80fd1721101e08882a487c31d5c012427186ca158447241a784e208c40d385ba87b311c41ebc5651a0d0f3e22c86ff114e14242ba435383922e6a14dc5b90b7e068c5a84237874602ea0c8c56908e2251a069c11707460a3c5ed81a301a61cc439c88790dea0e5c2d485a7170e0fc4176858501da331a069c0d3031e0a3c5ed81a30746045c2bb857b0a0e27244d3874b01da1bd41f8804d09ee24c409340d3851e2f6c0d183a313c6045c3d481cb053615dc50e850d0a0e153c4e489a70e821d3407686850c9e188c4ab86e707a20e0411b819101a50a6e1478bdb0f52068c1d187310e7221e437a83970b52) (ReplayFast.packedGroup 6 0x1dca05ec7c5013615bc10f80bc81f303e41ce81810f8a059c1af800f013615bc10683590366087c3e985c904a605a421f85350995094e2a5848e841b1f1410f856f013623dc197800682cf087c3e2856f013623dc0b38355000d059e27887c481f306cc3e2809b043e0d8c52884cb02ce05a40ee803b01f20b1c50841dd804204ac05f41b395b21f120c0c1290f8105fe6978772826f282c4eb86e8825304a405a817e8253087c0c08129013615bc49c4129841a06cc04980070302087c14181dd03061874094813704a608340d980930882050c198854b00f61ccc12588e9105d094e0c0821f050607740c181290ae21874291820d0dd606ca106c181043e0a0c0ee8183025218742b88529000e024c106806f04fa197c1b7847d028e17ac129436f825204dc198857106dd197e09b8331025215c41b785f28a53060410f828303ba060c09b8331025215c430e814306de197a221c31508f906060c081630dd50606153821f088624940c0444382c62c1a0c0c21f02c6053409b81290c3a260c3e281810fa60cc429484430d1f1f44123c5e90f9906062f985eb048d04de0c087c31a86087c09b891903ba0a0e141876e8367087c0d9443187ba0fd20c0c18108621a3c09481810ae2187410f80070276050c265847d1002177440787670be51a3e094861d043e07cc049899d041a2494400825704fa203c3f487670b1e17cc4b48808886301c42188007025218742b8814308fa14ae2ee87d2886318741638bad0f8a01c4218852b000d17963978a0a8a5704a42b8861d0a47050c32f44318252187410f876686db1d343f78b4a836714ac3bb4129843e06cc04d852b02fe04a456880be83671f3c21880930c6a10c429185ef0c3a1764347836d06d601fc0d987070d2610561608b3713d506ce291836d0c3a06cc40982b107f2111c20a87030dfe1b343a3898b0efa08f412587bf0c12206a291c5e50a451c1e4188c2d1055179605a84308a47087c218809703ba024c30e87110a46001c38389188a47148c218809703ba024c3b68181193e17643df8563043e2ecc30e85e50f9216cc3c28af910891e166168b9f10351db62b1821f12322ed4697807a8e2317bc3e745238a4610c2383c007028611f2291c0930c3a17cc2f585df0be220ec4208843000e2e7c2914431843e14ac094817f017e1f3c1b5843106d905fe10f817f00420a0410644318bde176430e843110021a4e6ca880e8863087c2b188f70fa618746978431073a1a3c3e282c107862cb2218c4310f1511de3e684770f91135616085570d0a1b4443a874d0bee01cc21680eb0a1e13541198627018e316a221c4490aae15cc397873110d61a4c6978443101d1a4e1e180b68c2f0e8c2d444438eda1e2a123c21f130618742a586170af21cbc39886d10d2621e4221893d140a0e9c38388170952091a383c6d10c3a152c10f82c10c7e27ac3c2807f0e0d110e0c2881d107e22ec16081d9171e19344f586e308851a4e41e88450c7e206a32fc5f308f9187652882a70da9185e691844f042518061ad83270ace1a4a25bc32b000d0d060e581bd0c410bc613283fa81171cbc36882f68003022c3e8800104ca1f0413787bf0a9e0bc42bb4307847a1dca178c73110f208f46028772859308f43e0415f943e1f02045c00104de0226132801e808f1ffc3df404188da11a43d0401f8f7e08fc3e040018a9e1f1c03083c30a9e19e436888ab109e1d3c2df893301160224288858d0b1613341008577068205340d58739057e109435586f508720c1c22083e90082187401a8b510c2e197c17882db0592007c000815e80830f0c2a788ab0e9e15dc39c86f50b1a19e436885bf0b16213c0458933040206ac2888341084a0c1c1f483ef029a133415f843908821cdc32886ab0e7619c40448c95101a011c087804105b60bc435986050bfa1ad428086e10e220ebc15882b3096e18040978194901b0f0c36b41d183a22bf2392c6050e49201e30286e68e0b071438247f783a62c7a3cdc21902d21e6a286c0170a191fd622d80ba8fe7219443147ef8356090205cc64d01711fb6630836d1765084e10987eb812618d2128c44f0a260b0412847e5831e093a3f0c5750e7621b4017829c891f113c24740db8a92036a3efc25f07c1123e1dd83d50222123a3b3c3c30e3105f62a7845502fa15d233ac5890ce91ab622a894302fb0f3c39d87310e4619b447184a5039205f206cc25f01b11a7e12e8b168c1f079412c860e8d270f541a746758a9e217a301c8730ae9171638789da8b7319d42dc4317895e218201cc039062d04060f2854f0aea0964397873b00b219e4436896319e60a7c02481008b3721744e544b98b8a1412248caf30d25062e2c18767145904e620284e30972166c248818b000a04e40034387870e0f6a1f3c69f0d6900be15280df09521cc439b88790ca2322c27d83e7035a14fa004c00905de00ba191c4a9141d004e16083090d561ab45bd8345068e004c19183c50c051f763e08149801e1f0a002c00502911b1e3638169133a0b12349c1690d2519a60e486688fb3152443b87d883f7145c0fd842a8fb7145c0fd80728fab13540df84fe8e670e6c39947cb86c628423e3c72f0aed053e2aa814e8f7709bc4db47198aa222da31fc5510e31036e2c180da834f163c0d340e78b1e039a036c17100d9))) (q (ReplayFast.packedGroup 6 0x1cc447181370e5e1b4445587390dea0fe443a829305620abc160842713ba223c0d5830f062b1274496430f8c9a181435d87150dc2202c26f83af0f62307a02dc05b06890bf632686050d761c54370880b09be0ebc1508c25172d0a4e1fc845b0a9623c2148c1ad12b90a2e0d4815c85130e442a5845b0ae61ce437a8c250e5e21d439888e3026e04441f883eb096212741fc845b0a9621fc143c3f91452109c0d58a2709be090438a83c10c990a0e1ad8508850311443ec4253839e24fa127c2c50f3108a63de80010f89087e2b780f88423163c048420d861a140205bc8750cf2118c2698157016d020e0818277010507d6324874483c7042c4de41df874623aa0eec587071e2782029c51500a506e62b689e48367122424341b184c21dd2077c119061d020e04187a3078e03ba0c9c695114e246a080c58904b207942a7810110be129c0c940998016026205bc0b707762012079c0f3070d067e1f188c309b230720ccc4e70b4612b435d4183874627820b3c40903ea14e20b1c565086904b6397867904420162095c54f08a22242092c4671541024e2d5809281f307c468d40c786b62d5205fc427085606ac0ae40b589b605541338c170b5e16fa054c25f0c05024e2a087808117102c23a403d807a0a02040c7f713cd01e643685e080df27543904055867e30b4358403b813a00c61ad88b4805324ac00340218d8e18d2006c079014a003404c87d30f861f24014806f065a176c2e887cf0f9a1f442a684550ae61cc447182b1191d003603c87c9005201bc19f821f06d201c403a8007001a008404b80b302821ea401d808b0aae0fe40548445012600c44bb85690fa602043e883b70a76179c15587cd094a134c58840318ae2110c1b4803103c611f2018c05505fa00c41fa82e10b8e0f72054c0250f9e0cb43e9409380f2022c01d800d043e01c400381410f52058c3e4818303c621a43e6408b801a087c03880070042025c0a087a902c601d403c87c900de0cfc57980a90d2224ac34087cf0f9a1334149403b8042025c038800702c601bc19f803b01162bcc495866303721a02045c21f00e2001c0108097028201d401d8129011630fc127408b805201bc03c87c900e2001c0a087a9067e07c457a8ca10fa6009404087d1076e0da429d82ab11e500860068071000e01d401483690252087c0ee80bf024a00ec0a08198801b01c400381f1025a01e43e4806f067e087c0fc8171001a008405a8af50d7a32843e983f9088e0b040128a090e321cbc39c83c910ea1aac514842705ae136c26c82af02ba198435d408188be009203cc0790286001c038814880f300a4037821f0fa61fb42b487cf00f205340b18169000e07cc049879f121a2bd410887bf007a008409581dd02fe095c1b480cd089e1f0c18d808b0f9a0c540ef814701022512045c2c10a9a282c3978875178a1352040c40f0f9a11dc0ef84c3097101e610f87d30ad21e7431a40298052024c31a806f00f21f3c014809700fe087c3e480810fa6031c01d802101f2059c57981690d22060c3e681b111b20afc04540f980de02043e983c300f21f3c2a6802900fe087c22085730e5e1b444558343149a14443df85bd03de095c07c40c780de02043e980790f9e15340148093043e031c22085730e5e22ac52687bf03de0a1c07cc7670da9031e037833f043e0b1400387670d0d02060148093043e15a406380810ad21f2403c87cf00de00a419f816702d2105c07c87cd0f52236422a84a50e621cdc4718651082626141fb84cd086d059e01087c900f21f3c037854d0052087c22285730e5e1cdc43a8651111e053407c81830f52078c463408180de01e43e7854d088215cc39888e30e5e1b442d687c9005201fc19f81670f9a105c1608b4b068e13341dd83c5010200f41b68481125902062b4829101022bd20b3c06f00f21f3c2a684410ae61cdc32887c900521ba43d480f98126312203cc079066215c4078836b0452009423d87c90fa61f3418485cd0fa2030e25080bd97021e2203cc0290126001c0a180290126001c0b1821f012e02f43e180790fa607c457a802105121f3401e807f01861f2205ec0290126001c05280290f8601bc3e787eb01321f4c3e4854d00fe02f410f89770282095c3d480f90f9a10541ec40f98a9a236422a84a5039a1cbc39b83a50da219441f28936818f0a4462240c3861201bc18d82b107261c2c19b875907f2274424a84a30e0a2e9a05ec7c30ac615a43e787d307860be2014c21f005223b40bf806f01f21f0c18d80bd0ad233543e940bd8052087c4768d8280e7311c3b94029817a05a40b1825700de087c0b8816705160a443df803d02fe044407c87c306360e7403985170a1e10041ff80c706661b1436786c90d0a21b432786f1030208c4150884b07e2030c0cf89290052049a063c3f90f92051c3d482ad07fe04440d986990d120a840c081bd018e030c46141b3873a0c6c5ce4073843e02f40b380f90f8601bc14587bf02d2053403987cf0b9a35dc3e8407380de155c039844f1141060628b850f0465059e00780f980e2313c05ec21f017a001c3ce856900e2003a05ec06f043e23dc35e85630ad21f3c3b387d280df087c3e2809b0ade23dc03782c702d22674003406f8f8a059c1b2806f0f9d003e3e1800f0fa501be05e87c500de059c1af87c301f2) (q (ReplayFast.packedGroup 6 0xc242ec87c102c60b042ab8b75028e05661de83c50aae0b04225830902b234dc5c984cf174e30945918c8882b3112c38f872310ea1aa420f815882c717343e885d50f9a0cb41c987c908d6067434640ef8b9a1f442ea87cd065a0e4c3e480ef028f051c3c740ef865a17643e085d50f9a018c3b185cd0fa20e6c19986c90de2263408280ef0d96194431586c507261f2418481d308ca34dc4f38aed05aa133424b84a7002a0afc03c8b930842108c16088c30c3e1f142c387290a362bc43de415b86aa0c9c0b3800682b319342268c890c3d018e2ec806281e308f430d87be810318345b1401385821aac3ab85570db6021c0ac815b002501e6202846b02c5018e2b887c100c61e3c00587c301e200742ea87cd08ca0d9c12182c50f8a32642ae857d01021f2403c840502c610ec266814d0dee34da078c5d50f8215c40318c990f1e002c07887cd0aba1194091832d06120a0c235862f0d2e1782141c1170ae2018c3c7801d0baa002c3e187cd0aba0b1c03c87c5162622d41dd807f15f62d8a03cc309003a2dec03c86ae84870d741b281958f8606260058762826f02b43e241238ae206543e481ab04821f342508457017a1d8c1c987c301021f042ec87d30b0604dc5a7839f071e090c3de855502461e3c11286d282470c2400e81230312182c58242438f9206ac05e876301021f042ec87d304821f34250858307261f0c09b8b4f071e0e8c3b9839f0612115c2b1821d0c961e3c00e81230312040c08a8b8d1606095c6238a5102d6083a0c4cb6314921be2091c38b07760f0c3e283e3064e2c4c35c8b55057e01fc155843c810306ac12087cd0942115c2cf8571052e045c1ef80630f1e326404040bd8f92048c0d582410f9a1284121839306121f0c0c485d9017a1f020c4c1ab04821f3412183930f860c2425087d30b0604dc3398188848715c40ca41238f92048c12181318f8204c42f842438ae200943e9823b81e215c423f8241065a0e4c3e641238ae2048c0cac5f1065a0652091c1230bb21f043e481ab04821f341c987c301870c2406141238f9206ac12087cd07261f0c18484a10b3e1f4c1ef8583026e089c369878f024606263e283c3026a2dda091c5830f7a15541c987c30612128422b818904de1efc091838b0b461d243288433006d048e5aa82ab11ce00de11d87a8804700dc0918022848315c42f785d5032b06543e041d78f5209bc2bf41ab8fa215c42e688cd032b00943e9418987261f0c250858303121d4c43c81350b45062618484a108ae160c2dd89db09ae0eec1df83c716260afc0c48a1b055e0e7c3bc418993b60f1c1df85830b76135c390872310f21aa42d1839f19121fe209bc7cd1712364c38f8561064e26a209ac3a30f1104c62b8847f01e214f43e483930b6504be193828282330f9c15b4085858217dc1a38321010a230a071c02710d21f3418b80bf8bce1f42016c35b1119009e2a5845b0ae61cec436802d1556009c0de802d0222152c22d85730e7621b44128293055e1ce437a873111c61cbc43a813707f202fc0718d5901da0fbc1658427125a127432687150f1902fe2a5845b0ae61ce437a872f10ea0fe40ba80bf0231038e22d854b0ae60a4c01381bd03960abc39888e3062a230a013c02d0222152c22d85730e7621b4412829307f21cbc43a87390dea04dc1508291004e28a4447842905960b3405f83ef0c4a03b42db80e2804f116c2a583f90ae61cbc43a802d02221cec43682a10522248c4128293055e1ce437a873111c619c409b892d093a0a2432686590e2a0a2c0978195004e230c5cb80ed0f1a0fbc08cc2cb084d00b62a5845b0ae61cec436802d037a0fe4397887505220a72016c293055e0ac41fc845b0a9615cc39788750e721bd4398887911c600b421382cb0232075c1f8817504860ebc37083150c0904662a5845b0ae60a4c397887507f200b421382cb055e1ce437a81310cb6198409a86bb02ea041408c862082eb0c3c1f841358a9615cc39888e3062904c62a5845b0ae61ce437a83f90e5e21d414982b1055e06ac0168427059604d439d866d059a05d421482b50e62238c098851b02ba0c5432641358d3a04d432685850b160ebc1f883e9020a202c682415d86fa0ddc1f4413182622bc40ae413586fe0de41f440b9877e2d1a016c293056a0abc22d854b0ae61cbc43a87390dea1cc4471873b0cda19c443681370172299c0e3817714b210940a8801b05a60a1c1f7810503ae0904016866f1546062205cc1370a96116c2b98293055e0ad439787390dea1cec33888ab01720b7417e81050232075c120802d0cde0efc2c685bd0532097c43a83f90312065409a812f0a3628a41bb82cb07d10bf6149854b08b615cc39d886d026e0a7c05fc54b08b615cc39c86f506160b741fc872f10ea0cdc32d82fd048216dc2d8826507d60fbc1bb82cb0a3628a409880be85fb152c22d85730e721bd4397887507f20f0417e83eb07de0de41bb82cb0a3604c451443378e2e295c26f430b984a0c2c187c37507dd0bf6076826307de0b2c05f41d7820a046430f40b9826e152c22d85730e6221e414982af01720ac439c86f50e7621b40eb849d10c1075e326860505fa1c5437081cb09be0ebc45788c28173063c20784af120a169c0eb80b88357116c2a585730e62238c0d584af125906ae2a5845b0ae6) (ReplayFast.packedGroup 6 0x1f341eb814d03fe080406e81e90f4e0d02030c0150f9e1f042a7859f0a3a147c03084e900de13d43e98075017a03be0e684a90e761cc439b886d10f21944050829d054a2f740ec818504ae098c2e588c3099a315205ec015140e1f3a030c0150f9e153c2bb87cd0f820184398887901de151405e87c881df01843e685db001d02f6482809f8bb61f4a030c0150f9e02443e185450f9212bc04a873b0e6221b443c80a10b4e01842d44095802a246c3e740918a9e1cb42bb84b3093e1cec0ee886d11a102062a78a1d03ba1cec398886d10f2028403cc819073e0ce203bc5db0f9901d62d683bb002a1f3c2a784a9039a01bc005872d07aa1f1450e873b0e621cdc2b6892105f221b443c865101ba02845ee834d030a200c326853109fa1c5422484e080df073400a87cf0f861f842a28d6680c71cbc6344061873e206202ac39f1599008e19a880714fd005600a82410f9900866068772802b15c400a87d3004a1f042f884e9002a1f4c010876300aa364c2b08365017a23940108763002a1f4c27480551b260d9405e82c70ac20d540d585830ae200943e0822700c61e3c03087c316260c9c5d688b50776008c3de807f14d60f6c00381570eb60e143418167134901860108763002a1f4c27480551b260d942b084d30aa20b1c0d5858306120e6c46483bb069e0c6445984a7092e321c0378b3c80ab06ac2b880150fa600943e080210ec6089c274807906d61f0c3c383930f91008600a87d30ae200943e080610ee6247400a87d300ea163c030877300aa1f0c2b880250f820e6c04085a310f201543e1839b002a1f4c03a858f0ae200943e080610ee601dc3c783930f9202042d1874108f20894377872102de1f142b08b89080a024401087bc810312a433b4077802a1f4c03a858f00aa1f0c18484e9003a119404a839b07261f2404f82bf0c32154426988c901de0b6c15682b300ee1bbc3908a4117122e4c040407787360c242a884d311920efc1e3886b10f228842d1849709ee219c0a8807681df0e6c2c786a50d4e1aa445588790de229dc56785a31482020204fc39b0e4e1d7c35386a9020621e43788723159e168c5fd849715ce0efc27b8b3c812b01843b98571002a1f4c012891d0f8101d603a87be8103125c51340778736160c232801d02f61994335866710f21bd43918acf0b462b9c59e40758ae200543e980250f820c1c030c0550f8600543e983090ae200941ce82030dde12d4466405580c201543de406180ea1f1400a87d3010e226c03087be80ab00543e98571004a233403a87c518b20b1405287c1043a015403c857d00ed01e6031863b024501d605280150fa6018c2b880250f8215841ae832700f201d43df812301021ef410e863b058e2c4c45a80f707b60e1468c80f9188d020600a87d30b1e0cfc2748571004a1f042aa874504de142433e86390d4a1d54283864314f229dc31d86a3044a1c9c3c7407986ba158403f88b5058e00543e980630ae200943e08123055218ea03ac35d0ac200543e980630ae200943e0806102461ef410e827d122e312c0f786c30c762ecc04f8949027a2c4c079890307b501862b880150fa60094466830900c21aa437881df0ee615c400a87d3004a0b22030c0150fa6160c052855503f2018c2b880250f8201d4393878f044a01e4369835d0f8a01841e182f704ee02043688895022a1bb43aa816f15ee0e7c1c78b8c80f313a400a87d30f6e364a03ac4e9014a07e400a87d3057e01d43c780791776364a03cc571002a1f4c01287c1044a0afc03186d3081a11cc03bc33b0abe13a4031801500ee1f24202848a80ef00543e98b4f074601ca03ac0150fa60c24052855503f205c42328bbb0f8a316403083c302da09dc3e484a1169e2f1c6204063802a1f4c2b880250261005600a853d04761f22019c3270b32195c1158734802b17643e080630ec617542ae80330f860dac05e807911ca02543e280751932005203ac0630ec600cc3e1832d0b9a04d43e840158aae018c3b182c10aba1f0c1b580bd11ca1e3c2ea87cd0896103c19683090b9a1f4403a862b0c5a19446318b7b083e279c00a84a700ee04641908b74812b1574031876300661f0c1b580bd11ca1e3c03c82c70bb21f042ea87cd175a2c4c3de85c30c1e056c3df40778aba018c3b1836b017a23943c782c7065a17643e085d50f9a0eec0ac852480eb17543e6832d0b9a1f442ec87c10de601dc3b9806300ea1d8a03cc0630ec600cc3e1836b017a17543e6832d061217343e885d90f82157423583950f1e3264232862f0de601dc3c440338baa1f340318763065a0c242e687d10bb21f041c9839b0f92025401987a9039a12a44d985a908ca112c3a4878f0ca209c427e82c5099a01e204ac5cd0fa217543e6832d00c61d8c1c987c907360c242ec87c10b5a1464285851106360c7c18e87c5044609c43de878f193211940b180950ca234dc4f38497094e1aec32686370dc61c541e883e90dda19e40d885a102ae138204ac39b0e921bcc56785a307d2125c40383d0806717343e885d50f9a0cb4031876307261f242ec87c10aba03bc15581470f8a0d9411182710f7a1e3c0ce846b0d1a051425f8007012a00ca0cec60f0f7e067403b8a52833b0eb437c416384c6041415188bd1189051e07782ad055617343e885d50f9a0cb41c987c90736)))) (q (q (ReplayFast.packedGroup 6 0x1af46a1414f8a8a0ed415c413384de053a060c58f06e604cc2de83bb071203041198181046a07b420881871841026604c87c282b32bcc14a83f282971f0c04c87c0828f152449041458f7a00cc3e84141804a1fea09ec30909fd04d622a873111c621e41264123839212a4091412b861217ea091c46513cd01f6252873b0e6219b4471835315a6299c565807d02c104864558875016a289a08dc54b089207343f040eb81d60d12087c70d07560bac690402f8e7621b439e81c708c600ba075c0eb08a500e601c85048097012c1884005831e0012085c18f029503a626487a881c3066c3d440b792c6330403f875103f5018e51980ed08a501560a087a8809315242b9873110d62992021c54909a61124063403589a6000a00bc4510a9e15d43988879016e00d40218a1f002e18243e84017802e00d455c40438e5e19e411087c0806b1cbc05b80350cf2088408587c0806b153c070401782ae1cbc33c86df0fa611440ab873b0cda05dc024845102ae1cec336872f0cf208842a7897503ca258c1368063002e010c3ae80b70dbe1ce437a873110f2000c02286270eca092c3b5858900aa0fb401a40558c461b9c26784f300aa04c45d383ee809311440ab8be08087046c021804902f5005e05b854f02ae07943978679040a021c03f896304da095c36f897504421ce437a873110f21cec3368003099a005c1dd80e90ace172c297841c81d311443f885dd0ba6205c40d84cf0a1a162430f862300aa193437385a709da13bc1038130802f02dc2a781570e5e19e422881e5040a1b7c11087390dea1cec336800302421f042ee810f07d603a400b839b1079005e228873b0e721bd40f2872f0cf2258c05b801719f60fac2a78157040a021c47789750cda000c074883d071e048a00bc0170dae2b7a091c26d03ca09ac46183250365043e0ab8451021d04860ab8a8d01d2043e053817881d3055c1f784f302ed018e05b81e50e5e19e44b1826d0a9e055c36f897504421ce437a873b0cda000c228859b00c61d943fe80e91519018e2a78451016e166c0f2872f0cf2258c13689750e721bd439d866d0006018c085876b01d2177441e410b8ba6018a074c10b02ae133c286884d11860c240ba40b78e5e19e411080630bbe1f02031c72f0cf2055c36f87d28007018c3e081230006043c1b184510be6177c3e687d3016e31a2031c1230006043c1b1854f01d2018c13287d307aa20142ed88750f9a1cbc4f2410f82ae11442a787c505822f7c28941018ace1f4a031c0e908a2018c42940e988a2043a001c1010e5e1ce433c86d110ea1aac00181010e5e19e4228887510a604ac0ab888901d2153c21687390dea0484130826502ae04d414c8176826b055c00d86230dce04c416781788037006c0e841319a060fba095c1010e5e21d4095850f08a2153c091813112b208dc55c41318fa21f0411f87bf05022a2a091c4510a9e15d43b1895b0e7500d601a81da816f02dc397412188a2153c5fa406390ea018a087c67900c504062288c6881ef129437d40f3839e0832055c1e504b2064c14f8cf3009202ac48d40f1804a253c078873110f21cec43685830e1e1ebc1f6880b054903c639788ab0b06305c13383fa81df0dd41d540d58ade00b2068c4c50f5100fe43c85b511a50026085896b0c221bd405880d501a20fac1f8803f00120bbc1c08a5c81cf14040d284f881c311442cd87d081bb037400a87cf129e1f4c070854b0a9e1ef400a87cf08b6118423387c90f9a1e3c202819081c3005459d40dd802a15ec3e740c9801a1ef2063c5b90ae502ce104831301660fd202cc1010892016202ec00104de07942a48589140a02ec3a0874b089e118434288ab0dea04cc118823301ce23d42dd81a7030e1acc26e87b50e2e1c5438e84030c8a189c28d810f0192017431440bd817a0e7c4f140bd84de07942a48589129e1cbc3f981dd0cf21a140fa40a1878e32243134095802a1f3a048c0250f81020631e84e30ad60b1421c4079828a1ea203ac4a909f501b62488af302d229443b040618ee603c43894033802a1f3c2a781f9031e1f0401980810aee1cbc39d87310cf21b444368879014201843e680750e7a0a7c3c7807900ee01b409087d280f3038406e884e80ef0a740e58bdd1afe189c1cb836119be1aea03ac0150f9e1f04019808100c21f34132809e80df012c30a40618a9e15dc39d886d01421cdc32884a9039a11842b680f5053a1f8428082630016200a019c7c1002a1f3c04a873b10da028439888790a9e00cc0ee807880671f0400a87cf0066113c08087bf012a01843e985990f8a159c16383d50c021f0c077807680c31cc443c873b10da1cbc455854f04ca160c65b85c5129a281414f8a7d09660dd4488403380c21f2404a873b10da1f143e0801503f2063c3e7856b00b21efc17887d30b3200cc3b1800b00da1e3c233873d038e331412b802f07aa0bd43e64061802a1f3c3e080950e6221e45ee88e30e7621b43e28061095e116c2d285a90a1e161c1c5841105560abc15888d1018e1f0a019c0a50f82025400a87cf00b21efc17887d30f8a1cec436872f0cf201bc131807500661f3203ac73b10da028439b865109520734230856d054a279c5544033880a018400a87c10f9e176c04880330f8501be202840f002a1f3c2a7873d053a0a7c3c781cd08ee) (q (ReplayFast.packedGroup 6 0x3943e080cf026a034c04a40cf81ca1f0409a87c9012a11742bd873b0e6221e443680cf15c61efc56b8baf17fa31cc548817681cb1e3c07287d084c714cc193868081cb1f041318763026a1f2404a89310e761cc4436864f10f21e241d1811115560e5c27382a5121231cc0e088c301ca1b62131c1350f820986007809484b71fcc3df42558be61f3209ac1910fa202543e48151026a0372096c12d01b906760068144833306443e84177951e230a0acc3a9095a27a20a8c09f0f9902fe05f87cc8277344c3e6412d8e6221e4431842e822731a402c842e81d305dc50840cb8892134c50589d700e901de08b85e30fe6077449081a304ba127c2598cb280df234c3c7405380a61e3c04a80cb12d21f343e8854b089e0b042b9872f0e761cc439c88ab10da238c43c86ab192a23742de84d909b60f2c03b87c907f203a403786030be61f0203bc0a50be61f0403b88d28197025406585e712d21f32065c09515061d3a029c053081e0254228854b01961f444b487cd0ae61cbc4558c950be61f042a584510ae61cec436873d0e5e22ac2de83c90e6221e443a896905820b7a065c09508a2032c3bf874e81970254228854b0bce1f34269877f0b75016e03c8d4280a71f241fc80cb012a11442a589690f9a179c3e8819d0e5e1cc439c86d110ea22ac47188790d5623742de84d909b60f2407482c1111e17040a882b51842014c02d851a81d30f2c1e489550c4e12b40898198819702542a58c8303390046008896d0af500ae180802a8183153c30140298276149c06e873b10da03044cd8029160e1ef2060c0c1150e032a060c5270196037439d886d01d21f342f38117053e00a406040e98a4e1efc06e873b10da212406040d981ba1cec436889e819703743e885270f7e0164060ca510f79016604a812d00b202aa014c2590f7d009e3e880250a9202640d387c90aea1cbc39886851156238c06c8027092603a425d80cb0f7e097c06040278bce00942a485750e5e22ac01487c5078629343df8c19004a179c2a485750e721bd439d886d0e5e22ac0888c2307de33ec3ff82ff104a009c2038d590f1e06ec14d8471128100a601285e70a9215d439d886d049a00a43ff8c06805300942f381110a9215d439d886d0a8615c414b8825004e0f843ef878f04ae09943df87bd0b2607bc00681590e6a0274014424d8f121d8c441825f14a903663e487cd049a09543df80d9150d095660c824d8f9a069c3e4824d0ffe09420bcc0250ae20a5c12b826502f21ef2128c0250f9a15242ba873b10da1cbc45586850cf21efc12f8a7714e2297c301829d1aba1d8c64c81d30cb600343dd87bc849b00942a485750e7621b40e686ad0d3625343c781090f7a00343b1424b95560a742f381cd0f990916563802481d703ac2ad424382ee040401642418b062832100c5490b0602ea0ffc20103fe0b9211dc8df0aed00ae25883a100560abc17d423984321c220cecd850129032e1d983290a860b8401285490ae2032c3e4819d034e2c343de857503de1cec4368241004e08e411d42418bce0da43e687630366306211dc371001a1e3c0e38407183108e60128571052e0d6c1af8763022e08e412b815900fe25ba11cc0250a9212f42ba419d804a1f24132819d07c230620cec5e7033a1f32065c0cb080a15041708593004a08ec3e685e705760ca429382390e6a08a211dc0cb080a150402887c3065208e43de823b01b908f629387348477073439d886d129908e6579816281970dcc012844f0196134c0e6823909fe13ec18682ed09322e5c14e8871141508e60128723114e282a065c0250f9a179c00780dd0e5e1cec39c8737183222ac43686f50ca20444412878f0286009422783730a92032c1c48c19077608e43e685e7134635640888cfb037a072c5ea829a8473134c0e68a6b150216fc27f84fb0b160bb45cb411b823606cc60c87d0846b0c9c1ad81770d7108ce16082d6819b03343f2407b819a01ea118c3b90ee508ae2d685f8844f16b42fa42258b961f4a111c5df0fa5088613f87d2843b0a143e9420d89ca1f4a104c5cf0fa5081e2e987d2840b15943e942018b2e1f4a0ffc5950fa507ee2b487d283eb16643e941ed84aa009205bc559016d02ce1b480b2825f155409740c78a92031a0a3c14700490796231871a83b7118c33a41d18aae09420d9c109135906c62aa860681ef116407b41af898e00920cbc197004906ae2a2833c834f2cc404a41a58ade120a0cec1cd154a33a20cdc5e70f9906462e887d2820b1514171838c801f063c3e1800b01ba1d8c3e8873b10da06443df8105001e00343de8cc9150d065e2a48a72801f1e3c082818f0fa2003c2e787cd1932118c4d18a86820b06443df87c301ba1cdc328873110d61cec338886d00161d8c0cb8849039a1ef4006878f08c6041425583050a01041653281cd053a096c577869f118612640824197801e063c13d87cc83271ef4006878e832303740c8877302221cec436818f0fa21ffc00782a5039a0d220c8c18f048a1f420c7c7c3137e1f0c1cd8350830f152c22881c70d3506060e384630fc10416152810512122a3c0cb88c281c3038411c40ef87c603ba0bcc1ef02b105de1ea87d282eb134403a416f8ba210c201cc1af007228e20b6c6311a91059e09d8d4882c707bc27541618b121eaa0adc21b0136) (ReplayFast.packedGroup 6 0x17ca015c7cd0f7a14ac3e685f300121f342028041020a000405e87c50f7e0c9c2b5802780121514293820b17fe14e2012c06f001100662078009812a00ac00c80090a921f240128045004d00ae3e0802b04921f4401280ab00310096004806b012200ac543806b0ae200241138019812a002400c80990f8201ac01280190f8500960d38053004a00242a4802b0aea1cc443c80370caa1efa029c07d004b00240a58019801201a4048809d0f121f2400c809d004a029c19880090ec6152422e85750e6221e439d886d0e5e22ac0158ae317fa014c3df40a780d21f0204ec025003201a400487c908ba15243e0857517e2056439d8731093621b443c8add0a420e5c3e4845d0012152446181ed01fa180a025c10714c6230a008c04b002100960128069812a095403e80190f921284004845d17e1009600480270f81006600c80090f9201a40138bf3004901a6053809500321f245f98008803300643c740558a92278c54b810e80a700242a487c910c6097c0cb8a5f13c612b407786028033015400c8015001209540a087cd017e01a404e80af0012160c06487c504ca014a04ec09d015f00242a481a701920bc42ba409d801215243e48445058e15d43978731115621e466c809d07762b0c4ed409d864e0da465d86b90a3a02ca034c2550f81015600c81f904aa03243e040198012095405f801502821f3400c805500d21d8c19880ae80ab00ac193835b0012160c02a87c10f7a03140d7406988e20b1400487630282253c39787c50f821ef4132854680bf1f5c02f87e68033002412a8015028202fc2a4802b0f9a00640b4809d058a15dc380877b0e5e14b429a84cd1156237412b80e70e7e01a4070409d86b600242a485830056069c3e08573091a1cbc3df88ab00aa027400340198ec60cc400c80af8f8a1f2422280090a920fe42b9872f0e721aac36885830f820b040e884d901b6043c4f040198f92111400485490ae61cbc45582c70b060d6c2b788b5196a01fc1dd80c713b631dc26c80e700121d8c2a4802b0f921f041348ae3088a15cc39888790e76184c0848159015e0e5c00c40e78012038e3df825f0f81027604e878302f22afa06dc10900121f2422285490ae61ce4355873110f2180c0ac8397028e2e5c0268382815315243e080a90f7d030615382388163069461382570c8d029e3e0807d8fa200ac124406b8e2600ae015807d09d2025469180c080bf19e433f812f0fe100ae3e88009004e1f042f5807d001202542748d230a9215c43e484a514120c2439787390e6e22ac35586f50ca22e2412980f701ce13e43c784cd09a2036c3e1854300be1ef4094816915e61e6c13187bf14f201ac173802b055e08c416a80b1067e1a8a035c8c317ee287a02fc07d001213a404a8d2306121f24252854914121cdc32884f909a2039c1298b890e721bd4355873b0e5e00043e2806b0ec6020c351861f0c420b5416c82af056a289c5a888c315e20fbc1f4815d06f6029c28d805f13e901ae06d87c3064e1f2403e84a5001202542a48a090e6e19445c4856b061213a469184f904a61ce437a872f11561a143c48d4317ee00ac3608b8d00d61efa06dc07d001213a404a8d230f9212942a486fc8183002406d87c880fb025403e87cd0f9200242f387d1120a1d1c45381a7128501f603e809501560302067c9810f1d030600480270d1e1f02055c7c900121524022c583008901f604a807d0f9212bc00481a717e101f6004802702be1f42005c64d155d00260058135001202543e480c11a461f341d1857b0e62238c085404587461fd2005c0450fa1002600587130011002e3e480950156002400582070fa201f4061c52b0f99002e00580950156002409a87c90f1e01143e884af074616a43a388a701862ac410e82388187069c2ba407d88ba12bc1e7872303ca05f403e857a801704d404a800b0fa21f2405580c10f9a348c257857b0e621cdc43c8651061213e407385fe818314ac00440ab8f92025402283170fa1011610380088017287c004c7c1008a002406781350f92025405587cd02ee067400540ab88aa07344d140458f82025409a80c1008a002410487cd1a4602aa060c7890f861f241468094808b002406781350f92025406087cd0f820114005c7d10ec60514071800a81831f2404a8009026a115402287c1015733c43b140458012033c0ce87c0801301140bb87c1008a033c09a87c9018202ac04a80c908aa04443b180dd0e761cc439c886d11c61bd442687ff120e2a0414f87bf038a09743138a690d760e4400440c18f8204d402287c9015604443ff87bf04b2025422a80c081630dc458640ab950e011200cc019118501163e887c1018604d408b80cf0f9204b43e6809501a60374397873b0e6221d4436861310f202ac3de800b07f211142a58ae30f7e2f6c5fe8baf15222fac63988c3008a02c2005c1fb01a6002c3e18471041a1b7403940ab82e202ac217412d8f8204d43e480c309420254069812c81871f443e080cf026a1f2406181c708b602520e3c261012a1d8c0b887890af61ce437a873b10da0e8c08889a31556221c61281a3024f03b409340c38f8204d43e480950ec6030c007410b894211542eb40cf819e1e3a072c117038e241a067c10b019e1f04543809501ca05de10487cc81cb1f2422e813503a6268a067c78f0fa2))) (q (q (ReplayFast.packedGroup 6 0x1cc528873480532bcc2d5802706521dc4014405d801a01740c8805d001a0824035808d010600e43e081e713460182035c05d040a01ac162806f02ca350c00f405d801a02242f3808300ba1f343e087bd0f1e099420c408b807e001a044c22900d70034035801f010600e4066878881070034103800d0bd608a400685e9011a020c00f835f064e1ef43df81331979017602e801e810708fc006406b864e01cc2b5839880d3017c106806b02d901863c4801e80bf01f400f403980b2007a015c00500d1007e00a801f001a064401c8094803f1f3c00f800d0ec600e42f385ab0116023401585eb0f1e1f043e681b3083230640714039801a007c3b1802b0b56022c01c878f0f82119c07240398ec617a43c786690f9900ae0208af3096e00a600381f300fd007e04a801f001a06443b18177005200ac334878e8057081401f84b7000e019403f402980a600e404687cd0af61ce437a86ab0e7619b430987bd00c21e3a00fc095001a017c01580290ec61ef42f3801f00f2020c3e6401f8bce02343e6857b0e5e1cec33c886d0f8a19fc3c7801f03922532014c7630b56009c0398735005217ac3e04083858a11842bd872f0cf21f142a3867f0111017e006805f00561ef400085ab004e01cc0b387350f89017e00687630f7a000401f807300f216ac01380070f8a15ac39a81f700521efc3e082110bd21cbc4a587cc8057026401587b9028100ae029802b0ec6179c2f587ff011a15ec397873b00be21b43de8c99129900ae3b180530f7a1e3c00089310f8a1cbc39d87390ad6020c33686ab0056049432e87cd034207542f640998b3e0032049c4a908c22fc2046c4610f99002610f800881171a2c004406d80da0022040c0f9001101fe04980088033006408c407d8426002203cc46d001101ce202800880df1904004406b88d20022034c4850011016e00c82de808b1304004404180f2002201fc143001100f62a08008804f1514004400d804e0cc404a87d1007a1f0401f800d0f1e0104022805b0f9a00bc498405b801211a410686311a85011600487c1001a1e3c04a8af3080a0cc42a481810f9a11a40828467128612343df806b02720b92020c027007a1f44004805b007f002404a87c106621d8c01480dd0e6221e4022803f00821f34254802f0b4a1e3c2c0868a8083002457984050a8a11a4082820d03fe10d439a82c4807f002402287c101ba1cc443c87630052101424680f101461efc66c87cd008200fc1628700808b00243e080dd0ec60254579802b11a604ec3c7402b8056009201ec7d1004e00f402c8045043a030410d8af3000a02340034045801202540ad8537043603043c78af3080a160c0228071000e07c40b5820f04ae17cc3e68463039212a41278a60808b056c060878f15e600243e283c3012a160c29b8405058a119c2bc80c70e6e13343288435024611a43e6403d81821e3c04a80450f9a118c2bd873110f200f4034861b0f7e088c2da830680d300f40608095008a1f343c784630af61cc443c80370f7e088c4e5804b801201e4039403d80121d8c0608095008a1f343c784630af61cdc328873110f21cec3368af3080a00f40e4861b064601d43df838b099a07bc0928123029a0104340403d812a15243b180c1008a1f343c784630af61cc443c873b0c261cbc455829715e601a401b87bf14ee012c039897f0b22298c0f8816b14f601fc01e8216809729dc4808863072e0ea424b804a80d700242a2832902c501a604a8763018201143e6878f08c615ec39c86f50612077c3894045818214ac01fc00908d2101408284e90ec61e3c04a8af30a8a160c2a4894f0e5e1cec3988739115619b443c86ab005600742338125029a020421d843705ca0afc16284cd06e60ca40b180d705ae0cfc2dd87bf04e60ba401f82bc8057002439c86ab0e7619b42348763012a10142a280d10d1a007423382ab024a0b5c0a687ac804f1f440158763004e051402c403980120814202846901a208340828039086d009e02c8027008a088a02ec8e10011011604a8ab1012a1e241d1852b13f21f32013c059012a2ac43de80270f1e01142338bf109520952022c095197e1e22013c095004e17cc02287cc804f0064004846d0b06025420280010f8a0c9c2b58789074608dc02e84610f7e1f34082802680b3016c004402b8fa200ac00484050a8a1f043de81450052037402c87bf00d208140fa8539065630e2034c7c10f7a0bc406e405391a60022015c02b012900fe00485a517ba124c25985030d1a1a841558d44805700ac3de8ab1007e014c3e689e50e5e1cec309806b00d201f403787c480fb007439d8613015901be00e823500fe25c2034c01d015a1f14004854506b60c9c097856b00d2053c3df83b105ca149c045406b8746078a029c7bd0a56253c397873b0c2632fc00e89e3071601aa01fc171156200fc3e6805313c901ae09b8069825e1efc293804080c3007439383090d6e018405682c30d461a8408a86e5026101860a981c3113900fe3de852b129e1cbc2f98009080a11a4082854500021f142b582110f7e04e4172859d047900ae04a802b00c201a411180090f7a1e3c48d803f0e6101a600485490f1e30c43a1406180561ef42a7857700a71cc443c8060808b12a43a14041801210142a2835b03561cd2015c0950f9a00ac29587cd197e) (ReplayFast.packedGroup 6 0x4e0048017004609540498249005200043c787d10026160c4b440298492014c3d2800100a60b040f0854b0b0615cc01b872f0e621e4c368887510f22404386805a8047005c012800100461792012c7cd001217ca011c00109a61e3c3b189df010e1ef410c863e804300042c184d30a961cbc39888ab10f223745358397171e33840768724802f002412a80250002113c00485eb0017002c3e840138252075c3de400d8002002412487d10b060b1c0218a0b002e0eec39787c306b60c9c65a80370051002e00084a90b06152c0658969008609040df81cf01da0dd4313867a80130254004820700160034000854b0fa21e3c50387310e6e21e43288123006e1efc4e58712801b0004005800d0252282c39c86f50a961f443b1830903be0c1c3df879700a5003600482070002002c2a58009052e1f443de8309140e1cbc39d87390e6e19e443a866d0dea194400680a5002600143c7822f02462e4c0ab855315c60e8c1f880ff0c4609e43198963198207a43ed808e802700042a58a070e6221e402987970b6a0082006c0010016152c50387390e7619b43de844900121d8c00987c50202003402981b70f1d003600087630a96281c39b86510e721bd439888790612112425487d504b613e412985a7044207d426684cf044a0eec5b183e902062f32005c0c300130254004800d00460004505872f1156112439b86510e721bd401c8763049200d4005878f02521ef201cc3090406287a011c247001b025401c80098f860254000800d007e00240f0857b0e6e19443c78247006a0922004c001047e08642d5803d0f7e113c2c7824709d2316419380090af61cbc455864304ae008a01fc7c300020034163803f04362eb400080950ece1f1201fc03f0002154404a87d10ec61e3c0f085790e5e1cec39888ab0c2619b443c812502aa2814000839f071e160c2a88a2512fe1ecc0cf403f801a1f3c0008219007e154416387d1089e1d9c2bc87c50e5e22ac0588006801700042a884d301720c245c484ff0faa12ac24c81cf00162d4a006c049000202543de844f0af61cbc4558247001a334a024c7d1000202542a88583030602543de80bd004100d600084d30612072427f4023834a001a00fc0010f1e00d43de401780020e9c22485830aa225a40218a0b048203b43988497094e21ac3b48022801b28fc000400580021ef43c780170f7d000604a8049000200343e0800f02920642000c001003e012402e807d001a0924002807a803f00340ca87c1000201243b180c100ba018410385e9011a15242bc873b0c2619b400f878f033607244cf40618492012202eca1f0093000402e80610092019403e800d0f8607e43e887c10f1e0e9c0c7809f0f9a326423189a1126210644f88357021a03f439d87370b12255c3368651035a06a427f82d311390196024800100ba018400687c30fa21f040c7809f0f9a01f4006818f013e32643c780a512621cc443c873b0cda21b4231829d15262e3c0c281d901be17f43298d5b02390126024806180ba00040308065025200343e187d10f1e0e9c2338067044614ac09587cc80cf04a43c78467001a1f0c1d380370f7e16240f5816080cb018402e8001025200343e187d10f1e0e9c233820080c3000402e821b00c214ac18387130fa21f3403287bf0a6e1e5a030c54900ba000410d8129001a2bcc3e187d10f1e160c2338a170e5e1cc439b86d110f2194403085f30f9a2b3c03287c50e26072403a861b095203cc0ba84d70f7e2554500891680cb026c35e817e80c300343e187d100ba0004094878f08ce0e6c100405d801a017402fc05f0f8501763e8805d00c2088c00080c10f1e007c4b6893080c3000402e80c10f1e088c233857b0e6e194438981230185017602e800d032a1f0400083070a9200343e88583129e1cbc4558061023e1e3a030c21900d900e647c87d08003025400080390322003400080390bce018400085eb007101863e187cd00a21f0201cc061007200343e187d1074e1ef45588001013e1f342308a0702c21cc43df8879174600dc2b687c080c300e402ec00d06961f0a01cc03900ba1ef43e8878f00c21f040a28467022501863c787bd00021c4c0a884a903b6008202ec05d0055017e0c487c080bb000411180398072012600687dc80730c1c00687c30f7a1f443df87910e2500ae0a2805280030254000800d005500060008039143e0814006807b00ca019c03f4039956201742bb873111fe1f42000c00d000200ae00787c0800300ac3de805f00ba17a404680010a9215dc39b86510e721bd4355872f115619e43e6878f00920c2413a8249039200e202fc079007e001c3de85490aee1cbc11480730ad60cbc108807f03ee1efa02ec00d0f8500e627f850109a212ac35a86bb0c9a1a841618c890142187c0d88b6280571f4400688f90f8500a63de81330f7d007e0678762801b005404a8039001a16ac00f802700ba2bcc02f802900d614dc01583b706d201c42f3808d0bd61f343e081e7000e07c40b5877104c613342ba869b0e761cdc07d886d0ca20a7427f825705fe085c04b816e8057017401c802b00d201bc02f808d001a16ac03585370f82079c34d811100c101be103800c80570174528800d00ba2bcc01c805f0b5601ac162802b00fe0a9c00f821b15e6083c0b584b6805700ac115406b804e)) (q (ReplayFast.packedGroup 6 0x2400284a9030e003439e4005802200642748c990f1e00143e28ae3000e004c00a800100220064224854b0aea1cdc328873110f21cec336886d00a2003c3df81d9030a2af45c78989151e018c12e81b5079a200c09f817a8013000400980030f1e1f4400880190892152c2ba873110f21cec436872f10ea01440dc872b19c2106c540898901fa002a002c013000e0004008800f003201445718005058e005a001c009000600440ce80528033004400c8007001e054200cc0070291005e001836301d1004e3e18007812a00040018013000e0edc008801d003611443c4854b13ca00643978737030e21d4455865101f603f40868191000600040e9801306d2134c05a84ff09f60bfc17683f516a229b2003c00300e2001c00d8011003a0cc400b8040803b000c00087890022004c3e6801b08a201c42a580bf000e15d439d873110da21e4290839700821cf45ee809f04020ea45cb401b800601c4045878e8033004c2f387ff04a2064200bc0010a96279401787d080270254000854b0026114400b801b0032072400881110d35006602c8002802f00040098011002e35bc00d40178012004400b801b0222004c3e8817712621cec43687ff01c60a7a009c0010a96006c00f844900220444009801d0036004400c80dd0e761ffc4368cc90f7d007e00087cd003a006c0088019089e15ec39d886d15560994104401d802e1f4200dc789000500660c98002802f025400180170f120e8c00881111379005e04a800300121e2400b87c10002152c22885730e721bd43988879074604444d186030c2e08ec4438827017607740e080ed05da1614461401780061e242cf80170012000c00c87c0802f002400b80530f2900660ce878e802f00041d181110a9615dc1478aab124208ec39c804d03461bd40938886802b0294001400d81be11ba005c0010a1e162414889568007002402f87630002005c00a8011012a002c006854b0006042407a8150802f00340018198802b000404a800b001a0cc42a5800301ba1cbc39887390da221e43558bdd058e090c22787c50582043c4f085a90a22161c25980ea8027073434d400d801a1f44008800b000608243e6876301ba1cec4368d08801b1d8c00080090016004404a854b0006045c2f180dd0066248403b873b037a072c10a400b8006002c0cc87630002004404a804b0a96042406e89210e761cc4436861310f2266c0d1800d05a214fa006c00b00060542005c04b0022002c3e8876301ba1cec436800d00a62bac3c7400d800605da005c0950096004406987628007000c3b1800b001a1f3400881cd01b1003600187cd00120004005876300220424048855101ba1cbc39d8731115621b443c8a7116b21efc3ff87d10a7e09a40c5400b8012017c00480010122000c3e6844900161d8c19880110af61cbc4558a7102361efa005c00900be00040048a87000602442b887cd0fa211242c18053045a250c39787371156194453583bb00160b1c00f80d50c7e1f12005c009000202443e684d308921f0464c813c8007002402f876300161f442f38011022e037439d886d00061e3c41280dd0e7621b45438a5f008d000e000876300161f442f3801101ba1ce437a873b10da1cbc455811700061544029800d0f8a0f0c1f78cfb05fe356415281bb03960a6c2668044801b1d8c06e873b10da014c30981170b56009c0fc833f0ade0c9c126808101b2092c0de81cb04d2001c02b82f280170024000800309d202442b887630aa2160c00682c7089e15cc397873b0e7222ac30986ab002608b40058c170f1e007400a87c505821c6411980d707960ba4556818c8017002400080910aa2113c2b987390d561cc443c872f10ea0b1c2c1833109d21e5400e80150f8a0b0438c823301ae0f2400b800b07a5005e00084e900b500562b780168027002400080910ec600342a8844f0ae61ce4355873110f21cbc45586d10b060cc400180530022305c5ee85a50966004c3e282c100aa072c4aa808480270004163856f0076022a006c001001202443b1800d00a6004408b80d30f1e114457180a8801b03c400840038012017c00187d10bce1d8c00887bd04ca09144414003801200043b180910006253c227872f001a004c3e282c100221ef413283fc802700240008091129e1cbc43a86790b060d6c00887bd035e1e3c13283bb016d0036004859f0055000e00680530006004600487c0800700240008763012207842a885770e721bd439d866d0e5e160c08b87bd035e1e3c3da800300361364090400d8012167c0a2400b85d22f741cb85fd00321afc0084009802a025400482230012004c005800d000202fc0b882c70fa2007c11f821b0f7e163c010872f12f5008600088ab0c7e29ac3e283bb0f950036000800b0026002412a800d0392032a006c00104aa05c400f821b0e26282c000872f0c7e0082005c001002611440058763001a15ec39d866d156e310a006c009017d002e000801308a2160c4a1872f10ea22ac005802509a629ac1e483cb000211442a58763058228ac06b841f089a187c181864c80170004009817108a2250c39788ab0b06009453583bb0b3e002416387c50016007c2b7800d005a0c1c08f401782e600c2009c009002e008c009878f04aa000409484490a96282c39785eb000221d426987e30582277c02781fd0859) (ReplayFast.packedGroup 1 0x25400c8011000600140c88000800b001c007400380a2004a000c0070002005400880190892152c2ba87370ca21cec436800f09d21f44001878f1932))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h26 h28 h36 h44 h58 h64 h74 h82 h94 h100 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4132,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1363 u28 28),(R u57 Z2503 57),Z3321⟩,⟨Z496,Z1584,(R u37 Z2703 37),Z3578⟩,⟨Z764,(R u36 Z2022 36),(R Z2885 u64 64),Z3780⟩,⟨(R u82 Z1000 82),(R u37 Z2291 37),Z3105,Z3974⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,Z1429,Z2606,Z3385⟩,⟨(R Z540 u67 67),(R (R Z1630 u30 30) u64 64),Z2764,Z3645⟩,⟨Z788,(R u57 Z2076 57),(R u121 Z2932 121),Z3827⟩,⟨(R u7 Z1135 7),Z2344,Z3166,Z3995⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4165,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u94 Z1534 94),Z2647,Z3437⟩,⟨Z599,(R u36 Z1773 36),Z2790,Z3699⟩,⟨(R u82 Z891 82),(R Z2191 u44 44),(R u121 Z2977 121),Z3873⟩,⟨Z1187,Z2386,(R Z3236 u64 64),(R (R Z4019 u26 26) u90 90)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1558,(R u36 Z2664 36),Z3506⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),(R Z2832 u39 39),Z3746⟩,⟨(R Z943 u3 3),Z2255,(R u121 Z3028 121),Z3941⟩,⟨Z1225,Z2437,(R u128 Z3301 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4136,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1367,(R u121 Z2523 121),Z3328⟩,⟨Z509,Z1591,(R u37 Z2714 37),Z3595⟩,⟨Z770,(R u36 Z2028 36),(R u57 Z2920 57),Z3787⟩,⟨(R Z1049 u5 5),Z2325,(R u57 Z3112 57),Z3978⟩⟩,⟨⟨⟨Z264,Z4152,Z264,Z264⟩,Z1440,Z2616,Z3395⟩,⟨(R (R Z568 u10 10) u44 44),(R u128 (R u94 Z1645 94) 128),Z2768,Z3654⟩,⟨Z801,(R u121 Z2096 121),(R u121 Z2937 121),Z3832⟩,⟨(R u7 Z1146 7),Z2349,(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1541 94),Z2652,Z3449⟩,⟨(R Z621 u5 5),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2794,Z3710⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2196,(R u57 Z3000 57),Z3877⟩,⟨Z1195,Z2394,Z3257,(R (R Z4028 u26 26) u90 90)⟩⟩,⟨⟨(R u65 Z424 65),Z1563,Z2674,Z3512⟩,⟨(R u7 Z722 7),(R u37 Z1906 37),Z2859,Z3756⟩,⟨Z952,Z2262,(R u121 Z3038 121),Z3952⟩,⟨(R u57 Z1251 57),(R (R Z2456 u44 44) u64 64),(R u128 Z3305 128),Z4056⟩⟩⟩,⟨⟨⟨⟨Z155,Z4140,Z155,Z155⟩,Z1390,(R Z2562 u58 58),Z3337⟩,⟨(R Z519 u3 3),Z1597,Z2748,Z3614⟩,⟨Z774,(R Z2035 u39 39),(R u57 Z2924 57),Z3810⟩,⟨Z1079,Z2333,(R u121 Z3137 121),Z3982⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4157,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1469 u30 30),Z2630,Z3425⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u36 Z1726 36),Z2772,Z3661⟩,⟨(R u1 Z825 1),Z2117,(R u121 Z2941 121),Z3859⟩,⟨(R u71 Z1165 71),Z2356,Z3226,Z4010⟩⟩,⟨⟨(R u71 Z367 71),(R u94 (R Z1549 u90 90) 94),Z2656,Z3467⟩,⟨(R (R Z675 u10 10) u30 30),(R u36 Z1830 36),Z2808,Z3716⟩,⟨Z921,Z2218,(R u57 Z3010 57),Z3881⟩,⟨Z1199,(R Z2408 u39 39),(R u128 Z3293 128),(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨(R u74 Z470 74),Z1568,Z2680,Z3534⟩,⟨(R u71 Z742 71),(R u37 Z1910 37),Z2866,Z3760⟩,⟨Z970,(R Z2274 u100 100),Z3052,Z3961⟩,⟨(R u121 Z1276 121),(R (R Z2461 u44 44) u64 64),(R u128 Z3309 128),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),Z4144,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1425,(R (R Z2567 u18 18) u58 58),Z3372⟩,⟨Z526,Z1614,Z2757,Z3618⟩,⟨Z778,Z2064,(R u57 Z2928 57),Z3823⟩,⟨(R (R Z1102 u18 18) u30 30),Z2340,(R u121 Z3144 121),Z3991⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4161,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1499,Z2643,Z3432⟩,⟨(R u74 Z576 74),Z1755,Z2780,Z3668⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z2945 121),Z3863⟩,⟨(R u71 Z1175 71),Z2374,(R Z3232 u64 64),Z4014⟩⟩,⟨⟨(R u1 Z398 1),Z1554,Z2660,Z3500⟩,⟨Z705,(R (R u36 Z1843 36) u44 44),Z2817,Z3722⟩,⟨Z932,Z2222,(R u57 Z3014 57),Z3885⟩,⟨Z1205,Z2420,(R u128 Z3297 128),Z4041⟩⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1577,Z2688,Z3572⟩,⟨(R u71 Z751 71),(R u37 Z1915 37),(R Z2880 u64 64),Z3764⟩,⟨(R (R Z994 u18 18) u28 28),(R u37 Z2284 37),(R (R (R Z3076 u28 28) u44 44) u58 58),Z3965⟩,⟨Z1341,(R u57 Z2490 57),(R u128 Z3315 128),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4133,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z1364 u28 28),(R Z2511 u33 33),Z3322⟩,⟨Z499,Z1585,(R u37 Z2706 37),Z3579⟩,⟨Z765,(R u36 Z2023 36),(R u128 Z2887 128),Z3782⟩,⟨Z1021,(R u101 Z2304 101),(R u57 Z3106 57),Z3975⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4149,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1430,Z2611,Z3386⟩,⟨(R Z541 u67 67),(R (R Z1631 u28 28) u64 64),Z2765,Z3651⟩,⟨Z790,(R u57 Z2080 57),(R u121 Z2933 121),Z3828⟩,⟨(R u7 Z1137 7),Z2345,(R (R Z3179 u58 58) u64 64),Z3996⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4166,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 Z1535 94),Z2648,Z3439⟩,⟨Z602,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2791,Z3701⟩,⟨(R u82 Z894 82),(R Z2193 u44 44),(R u121 Z2978 121),Z3874⟩,⟨Z1189,Z2388,(R u128 Z3240 128),(R (R Z4025 u26 26) u90 90)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1559,Z2665,Z3508⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),Z2833,Z3752⟩,⟨Z945,Z2256,(R u121 Z3029 121),(R (R Z3942 u26 26) u90 90)⟩,⟨Z1227,Z2439,(R u128 Z3302 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4137,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1372,(R u121 Z2525 121),Z3331⟩,⟨Z512,Z1592,(R u101 Z2729 101),Z3596⟩,⟨Z771,(R u36 Z2029 36),(R u57 Z2921 57),Z3789⟩,⟨Z1058,Z2329,(R u57 Z3116 57),Z3979⟩⟩,⟨⟨⟨Z267,Z4154,Z267,Z267⟩,(R Z1441 u90 90),Z2618,Z3397⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z1712,Z2769,Z3656⟩,⟨Z802,(R u121 Z2100 121),(R u121 Z2938 121),Z3833⟩,⟨(R u7 Z1148 7),Z2351,(R u128 (R u94 Z3188 94) 128),Z4000⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1542 94),(R u36 Z2653 36),Z3452⟩,⟨Z644,(R u36 Z1819 36),Z2798,Z3712⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2205,(R u57 Z3001 57),Z3878⟩,⟨Z1196,Z2401,Z3263,(R (R Z4029 u26 26) u90 90)⟩⟩,⟨⟨(R u65 Z428 65),Z1564,Z2675,Z3514⟩,⟨(R u7 Z723 7),(R u37 Z1907 37),Z2860,Z3757⟩,⟨Z958,Z2265,(R u121 Z3039 121),Z3958⟩,⟨(R u57 Z1253 57),(R (R Z2458 u44 44) u64 64),(R u128 Z3306 128),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u36 Z156 36),Z4141,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1391,(R (R Z2563 u18 18) u58 58),Z3339⟩,⟨Z522,Z1598,Z2753,Z3615⟩,⟨Z775,Z2051,(R u57 Z2925 57),Z3816⟩,⟨Z1080,Z2335,(R u121 Z3138 121),Z3983⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4158,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1470 u30 30),Z2632,Z3427⟩,⟨(R u74 Z573 74),(R u36 Z1727 36),Z2773,Z3663⟩,⟨(R u1 Z827 1),(R (R Z2138 u44 44) u58 58),(R u121 Z2942 121),Z3860⟩,⟨(R u71 Z1167 71),Z2361,Z3229,Z4011⟩⟩,⟨⟨(R u71 Z370 71),(R u94 (R Z1551 u90 90) 94),(R u36 Z2657 36),Z3469⟩,⟨(R Z676 u30 30),(R u36 Z1831 36),Z2811,Z3718⟩,⟨Z922,Z2219,(R u57 Z3011 57),Z3882⟩,⟨Z1200,Z2409,(R u128 Z3294 128),(R (R Z4033 u26 26) u90 90)⟩⟩,⟨⟨(R u74 Z473 74),Z1569,Z2682,Z3545⟩,⟨(R u71 Z746 71),(R u37 Z1911 37),Z2869,Z3761⟩,⟨Z977,Z2276,(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R Z3962 u26 26) u90 90)⟩,⟨(R u121 Z1277 121),(R u128 Z2469 128),(R u128 Z3310 128),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u36 Z160 36),Z4145,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1426,Z2588,Z3373⟩,⟨Z529,(R (R Z1627 u28 28) u30 30),Z2758,Z3619⟩,⟨Z779,(R u57 Z2067 57),(R (R u57 Z2929 57) u58 58),Z3824⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2341,(R u121 Z3149 121),Z3992⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4162,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u94 Z1528 94),Z2644,Z3433⟩,⟨Z581,(R (R (R Z1760 u66 66) u97 97) u100 100),Z2781,Z3670⟩,⟨(R u82 (R u65 Z845 65) 82),(R u74 Z2158 74),(R u121 Z2973 121),Z3864⟩,⟨Z1182,Z2382,(R Z3233 u64 64),Z4015⟩⟩,⟨⟨(R u1 Z401 1),Z1555,(R u36 Z2661 36),Z3501⟩,⟨(R u7 Z707 7),(R (R u36 Z1844 36) u44 44),Z2824,Z3724⟩,⟨Z935,Z2250,(R u57 Z3015 57),Z3886⟩,⟨Z1206,(R Z2432 u103 103),(R u128 Z3298 128),Z4042⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1579,Z2691,Z3574⟩,⟨Z758,Z1931,(R Z2881 u64 64),Z3769⟩,⟨(R Z995 u28 28),(R u37 Z2285 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3971⟩,⟨Z1355,(R u57 Z2493 57),(R u128 Z3316 128),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1365 u28 28),(R u121 Z2516 121),Z3324⟩,⟨Z500,Z1586,(R u37 Z2710 37),Z3589⟩,⟨Z768,Z2025,Z2908,Z3784⟩,⟨Z1028,(R u101 Z2316 101),(R u57 Z3110 57),Z3976⟩⟩,⟨⟨⟨Z258,Z4150,Z258,Z258⟩,Z1438,Z2613,Z3388⟩,⟨Z546,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2766,Z3652⟩,⟨Z791,(R Z2086 u33 33),(R u121 Z2934 121),Z3829⟩,⟨(R u7 Z1139 7),Z2346,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4167,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 Z1536 94),Z2649,Z3443⟩,⟨Z605,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2792,Z3707⟩,⟨(R u82 Z897 82),(R Z2194 u44 44),(R u121 Z2980 121),Z3875⟩,⟨Z1191,Z2389,(R u128 Z3246 128),(R (R Z4026 u26 26) u90 90)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1560,(R u36 Z2666 36),Z3509⟩,⟨(R u7 Z719 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2837,Z3753⟩,⟨Z947,Z2259,(R u121 Z3036 121),Z3945⟩,⟨(R u57 Z1248 57),Z2444,(R u128 Z3303 128),Z4049⟩⟩⟩,⟨⟨⟨⟨Z141,Z4138,Z141,Z141⟩,Z1388,(R u121 Z2529 121),Z3333⟩,⟨(R Z514 u3 3),Z1594,(R u101 Z2740 101),Z3610⟩,⟨Z772,(R u36 Z2030 36),(R u57 Z2922 57),Z3791⟩,⟨(R Z1072 u69 69),Z2330,(R u57 Z3117 57),Z3980⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4155,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1446 u90 90),Z2619,Z3401⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u36 Z1723 36),Z2770,Z3658⟩,⟨Z811,(R u121 Z2102 121),(R u121 Z2939 121),Z3854⟩,⟨(R u7 Z1149 7),Z2353,Z3211,Z4001⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1546 94),Z2654,Z3456⟩,⟨Z652,(R u36 Z1822 36),Z2806,Z3713⟩,⟨Z917,Z2214,(R u57 Z3002 57),Z3879⟩,⟨Z1197,(R Z2404 u39 39),(R u128 Z3291 128),(R (R Z4030 u26 26) u90 90)⟩⟩,⟨⟨(R u65 Z431 65),Z1565,Z2677,Z3515⟩,⟨(R u7 Z725 7),(R u37 Z1908 37),Z2862,Z3758⟩,⟨(R Z964 u67 67),Z2268,(R u121 Z3040 121),Z3959⟩,⟨(R u57 Z1254 57),(R Z2459 u64 64),(R u128 Z3307 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u36 Z157 36),Z4142,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1392,(R (R Z2565 u18 18) u58 58),Z3341⟩,⟨Z523,Z1603,Z2754,Z3616⟩,⟨Z776,Z2057,(R u57 Z2926 57),Z3820⟩,⟨(R (R Z1097 u18 18) u30 30),Z2336,(R u121 Z3142 121),Z3984⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4159,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1471 u30 30),Z2641,Z3428⟩,⟨(R u74 Z574 74),(R u36 Z1728 36),Z2776,Z3665⟩,⟨(R u1 Z828 1),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z2943 121),Z3861⟩,⟨(R u71 Z1172 71),Z2366,Z3230,Z4012⟩⟩,⟨⟨Z386,(R u94 (R Z1552 u90 90) 94),Z2658,Z3470⟩,⟨(R (R Z678 u10 10) u30 30),(R (R u36 Z1839 36) u44 44),Z2813,Z3719⟩,⟨Z924,Z2220,(R u57 Z3012 57),Z3883⟩,⟨Z1201,Z2414,(R u128 Z3295 128),Z4034⟩⟩,⟨⟨(R u74 Z479 74),Z1571,Z2684,Z3548⟩,⟨(R u71 Z748 71),(R u37 Z1912 37),Z2872,Z3762⟩,⟨(R (R Z991 u18 18) u28 28),(R u37 Z2278 37),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3963⟩,⟨(R u121 Z1279 121),Z2483,(R u128 Z3313 128),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4146,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1427,Z2594,Z3382⟩,⟨Z535,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2760,Z3620⟩,⟨Z780,(R u57 Z2070 57),(R u121 Z2930 121),Z3825⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2342,(R u121 Z3150 121),Z3993⟩⟩,⟨⟨⟨Z334,Z4163,Z334,Z334⟩,(R u94 Z1529 94),Z2645,Z3434⟩,⟨(R u74 Z588 74),(R (R (R Z1761 u66 66) u97 97) u100 100),Z2783,Z3675⟩,⟨(R u65 Z849 65),Z2164,(R u121 Z2974 121),Z3866⟩,⟨Z1184,Z2383,(R Z3234 u64 64),(R (R Z4017 u26 26) u90 90)⟩⟩,⟨⟨(R u1 Z405 1),Z1556,Z2662,Z3503⟩,⟨(R u7 Z710 7),(R u37 Z1885 37),(R Z2829 u39 39),Z3742⟩,⟨(R Z938 u3 3),Z2252,(R u121 Z3026 121),Z3939⟩,⟨Z1213,(R Z2434 u103 103),(R u128 Z3299 128),Z4043⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1580,(R Z2694 u100 100),Z3575⟩,⟨Z761,(R u101 Z1940 101),(R Z2883 u64 64),Z3776⟩,⟨(R (R Z996 u18 18) u28 28),(R u37 Z2287 37),(R u128 Z3095 128),Z3972⟩,⟨Z1358,(R u57 Z2497 57),Z3318,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4135,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R Z1366 u28 28),(R u121 Z2519 121),Z3326⟩,⟨Z503,Z1590,(R u37 Z2712 37),Z3591⟩,⟨Z769,Z2026,(R u57 Z2919 57),Z3786⟩,⟨Z1032,(R u101 Z2317 101),(R u57 Z3111 57),Z3977⟩⟩,⟨⟨⟨Z261,Z4151,Z261,Z261⟩,Z1439,Z2615,Z3390⟩,⟨Z551,(R u128 (R u94 Z1636 94) 128),Z2767,Z3653⟩,⟨Z799,(R u121 Z2093 121),(R u121 Z2936 121),Z3830⟩,⟨(R u7 Z1145 7),Z2348,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3998⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1540 94),(R u36 Z2650 36),Z3446⟩,⟨Z609,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2793,Z3708⟩,⟨(R u82 Z903 82),(R Z2195 u44 44),Z2999,Z3876⟩,⟨Z1193,Z2392,(R u128 Z3247 128),(R (R Z4027 u26 26) u90 90)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1562,(R u36 Z2667 36),Z3510⟩,⟨(R u7 Z720 7),Z1905,(R Z2856 u103 103),Z3754⟩,⟨Z948,Z2261,(R u121 Z3037 121),Z3951⟩,⟨(R u57 Z1250 57),Z2450,(R u128 Z3304 128),Z4050⟩⟩⟩,⟨⟨⟨⟨Z153,Z4139,Z153,Z153⟩,Z1389,Z2541,Z3335⟩,⟨(R Z515 u3 3),Z1595,(R u101 Z2742 101),Z3613⟩,⟨Z773,Z2031,(R u57 Z2923 57),Z3792⟩,⟨Z1076,Z2332,(R u57 Z3118 57),(R (R Z3981 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4156,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1447,Z2620,Z3424⟩,⟨(R (R Z571 u28 28) u44 44),(R u36 Z1724 36),Z2771,Z3660⟩,⟨(R u1 Z823 1),(R u121 Z2106 121),(R u121 Z2940 121),Z3858⟩,⟨(R u71 Z1161 71),Z2354,Z3225,Z4009⟩⟩,⟨⟨Z360,(R u94 (R Z1547 u90 90) 94),(R u36 Z2655 36),Z3458⟩,⟨Z656,(R u36 Z1825 36),Z2807,Z3715⟩,⟨Z919,Z2217,(R u57 Z3003 57),Z3880⟩,⟨Z1198,(R Z2406 u39 39),(R u128 Z3292 128),(R (R Z4031 u26 26) u90 90)⟩⟩,⟨⟨(R u74 Z467 74),Z1566,Z2678,Z3519⟩,⟨Z728,(R u37 Z1909 37),Z2863,Z3759⟩,⟨(R Z966 u67 67),(R Z2270 u100 100),(R u121 Z3041 121),Z3960⟩,⟨(R u121 Z1274 121),(R (R Z2460 u44 44) u64 64),(R u128 Z3308 128),Z4070⟩⟩⟩,⟨⟨⟨⟨Z158,Z4143,Z158,Z158⟩,Z1393,(R (R Z2566 u18 18) u58 58),Z3351⟩,⟨Z525,Z1606,Z2755,Z3617⟩,⟨Z777,(R (R Z2059 u100 100) u103 103),(R u57 Z2927 57),Z3821⟩,⟨(R (R Z1098 u18 18) u30 30),Z2339,(R u121 Z3143 121),Z3990⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4160,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1472 u30 30),Z2642,Z3430⟩,⟨(R u74 Z575 74),(R Z1737 u33 33),Z2778,Z3666⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z2944 121),Z3862⟩,⟨(R u71 Z1174 71),Z2367,Z3231,Z4013⟩⟩,⟨⟨Z387,Z1553,(R u36 Z2659 36),Z3472⟩,⟨(R u94 (R u74 Z690 74) 94),(R (R u36 Z1842 36) u44 44),Z2815,Z3721⟩,⟨Z926,Z2221,(R u57 Z3013 57),Z3884⟩,⟨Z1202,Z2415,(R u128 Z3296 128),Z4035⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1572,Z2686,Z3550⟩,⟨(R u71 Z749 71),(R u37 Z1913 37),Z2878,Z3763⟩,⟨(R (R Z992 u18 18) u28 28),(R u37 Z2281 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3964⟩,⟨(R u121 Z1280 121),Z2488,(R u128 Z3314 128),Z4074⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z4147,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1428,Z2604,Z3384⟩,⟨Z538,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2762,Z3635⟩,⟨Z782,(R u57 Z2074 57),(R u121 Z2931 121),Z3826⟩,⟨(R u7 Z1132 7),Z2343,Z3158,Z3994⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4164,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u94 Z1530 94),Z2646,Z3436⟩,⟨Z597,Z1765,Z2786,Z3689⟩,⟨(R u65 Z853 65),Z2170,(R u121 Z2975 121),Z3868⟩,⟨Z1186,Z2385,(R Z3235 u64 64),(R (R Z4018 u26 26) u90 90)⟩⟩,⟨⟨(R Z410 u10 10),Z1557,(R u36 Z2663 36),Z3505⟩,⟨(R u7 Z713 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2830 u39 39),Z3743⟩,⟨(R Z940 u3 3),Z2253,(R u121 Z3027 121),Z3940⟩,⟨Z1215,Z2435,(R u128 Z3300 128),Z4044⟩⟩,⟨⟨Z493,Z1583,(R Z2697 u100 100),Z3577⟩,⟨Z762,Z2011,(R Z2884 u64 64),Z3778⟩,⟨(R u82 Z999 82),(R u37 Z2290 37),Z3102,Z3973⟩,⟨(R Z1362 u28 28),(R u57 Z2499 57),Z3319,Z4078⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
