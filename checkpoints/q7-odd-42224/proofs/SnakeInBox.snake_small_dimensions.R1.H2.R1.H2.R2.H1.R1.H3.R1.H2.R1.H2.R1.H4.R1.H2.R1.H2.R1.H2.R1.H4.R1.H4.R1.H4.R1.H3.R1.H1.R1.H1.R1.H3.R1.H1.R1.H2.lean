import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2486831 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 11879702695) (lf 139103322218709) (lf 3473719)) (node (lf 29138736029701) (lf 1107989974220161190) (lf 128108608643271) (lf 138550008840236)) (node (lf 981871590655615122) (lf 9371806279240076607646) (lf 132507192058031) (lf 981871590655615122)) (node (lf 15369281699) (lf 62128917192721) (lf 17114816747) (lf 15369281699))) (node (node (lf 7231862348606289805445) (lf 11215908654132681342992) (lf 123710025195735) (lf 3244383)) (node (lf 117108525670533) (lf 1126004372998013082) (lf 15638257893) (lf 1638472)) (node (lf 86441664369572614550798358) (lf 55531042086981) (lf 13577312604388730732592) (lf 86441664369572614550798358)) (node (lf 12282355879) (lf 14698569875) (lf 14093884496544902529086) (lf 12282355879))) (node (node (lf 112711552868493) (lf 3959873587) (lf 123709890896033) (lf 3408241)) (node (lf 100615985504407) (lf 4362444829) (lf 1941613) (lf 100615985504407)) (node (lf 88521357631641) (lf 127008023060679) (lf 2023651) (lf 88521357631641)) (node (lf 127555161342088) (lf 999917328870719638) (lf 141304358904033) (lf 127555161342088))) (node (node (lf 10805715081) (lf 12148162708) (lf 1876069) (lf 3408255)) (node (lf 720660063086346376) (lf 106115691405471) (lf 139104396091597) (lf 720660063086346376)) (node (lf 8264866511433774596240) (lf 1925339) (lf 7986667575) (lf 8264866511433774596240)) (node (lf 3288703019) (lf 14832853203) (lf 3547567) (lf 3288703019)))) (node (node (node (lf 10872832132) (lf 12819226795) (lf 139103322218653) (lf 3506497)) (node (lf 99516071190675) (lf 35737953558581) (lf 9076870068535266394278) (lf 1474612)) (node (lf 121506840682651) (lf 11806208975238511067168) (lf 140203773452463) (lf 121506840682651)) (node (lf 15369347237) (lf 132506252353737) (lf 16846119099) (lf 15369347237))) (node (node (lf 10268778629) (lf 16174686383) (lf 140202833862815) (lf 3391845)) (node (lf 7822122132367603810436) (lf 4362559533) (lf 132506789388489) (lf 1753174)) (node (lf 14966595743) (lf 125908377215173) (lf 9445818464107210014928) (lf 14966595743)) (node (lf 127005875364007) (lf 6241820741) (lf 141304358887647) (lf 127005875364007))) (node (node (lf 918828891648401540) (lf 12550840499) (lf 1153045214564941984) (lf 3359091)) (node (lf 118209782145171) (lf 8389042221) (lf 62129722662989) (lf 118209782145171)) (node (lf 123705863954585) (lf 1646665) (lf 2056403) (lf 123705863954585)) (node (lf 102815948431523) (lf 9076798001593970114710) (lf 141304224686273) (lf 102815948431523))) (node (node (lf 14027071633) (lf 1499191) (lf 13134568226422339960868) (lf 105563317338136)) (node (lf 87971199107208) (lf 140200686117047) (lf 139104127590573) (lf 87971199107208)) (node (lf 11476967587) (lf 15906513101) (lf 16577781975) (lf 11476967587)) (node (lf 130304007577741) (lf 14967070875) (lf 3326223) (lf 130304007577741)))) (node (node (node (lf 11074084997) (lf 16040583343) (lf 139103053652125) (lf 3227975)) (node (lf 117110136283283) (lf 1531963) (lf 9076870067985174806694) (lf 105565599039546)) (node (lf 720662262378037388) (lf 106115624206496) (lf 1144046262788341934) (lf 720662262378037388)) (node (lf 99517413499013) (lf 1008921229187940496) (lf 141304224653533) (lf 99517413499013))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 1144037465621479582) (lf 3359079)) (node (lf 7822230220957885309060) (lf 3959857181) (lf 1080992019110461640) (lf 1966192)) (node (lf 12819095703) (lf 117111747289221) (lf 9445818463007429755056) (lf 12819095703)) (node (lf 15637733541) (lf 120960574963860) (lf 9445881521099734106302) (lf 15637733541))) (node (node (lf 1433745) (lf 12282388643) (lf 6913040483) (lf 3449251)) (node (lf 963870386419851410) (lf 69823350956091) (lf 139104396091627) (lf 963870386419851410)) (node (lf 123705863938201) (lf 936859236700815496) (lf 1728691) (lf 123705863938201)) (node (lf 129205167055019) (lf 6510272585) (lf 1157564759124213952) (lf 129205167055019))) (node (node (lf 10403094675) (lf 93696104703966975552176150) (lf 1044961022799544484) (lf 102265050841116)) (node (lf 102815008792731) (lf 105015911309471) (lf 8855504637150434525356) (lf 102815008792731)) (node (lf 12013887651) (lf 15906611405) (lf 8523849851) (lf 12013887651)) (node (lf 8707655931444491223180) (lf 1810525) (lf 3522847) (lf 8707655931444491223180)))) (node (node (node (lf 13221601413) (lf 62126769446959) (lf 69825498701915) (lf 3244363)) (node (lf 99516071190661) (lf 138001260044443) (lf 62129454243913) (lf 1572928)) (node (lf 990879889489035404) (lf 1153027620231053472) (lf 62129722499121) (lf 990879889489035404)) (node (lf 56628540203047) (lf 14698586323) (lf 139105000063196) (lf 56628540203047))) (node (node (lf 15944059559941) (lf 16174686353) (lf 6510321745) (lf 3539303)) (node (lf 47832447000599) (lf 8389091357) (lf 15906726059) (lf 47832447000599)) (node (lf 53328528793625) (lf 1026932878649892996) (lf 1007667) (lf 53328528793625)) (node (lf 96768164659336) (lf 1761367) (lf 9408965512754617893054) (lf 96768164659336))) (node (node (lf 5436219409) (lf 1482805) (lf 15772475619) (lf 3416479)) (node (lf 88520954929301) (lf 69823216705583) (lf 139104127639725) (lf 88520954929301)) (node (lf 106113677861009) (lf 1044949476249731208) (lf 8523800663) (lf 106113677861009)) (node (lf 1053944579064430763) (lf 6510256153) (lf 3195139) (lf 1053944579064430763))) (node (node (lf 12013756563) (lf 105015642742935) (lf 108203214782563847118798918) (lf 98967589650476)) (node (lf 102815008776339) (lf 140200551833775) (lf 62129856897071) (lf 102815008776339)) (node (lf 55528894341157) (lf 1712209) (lf 17114833147) (lf 55528894341157)) (node (lf 3288719399) (lf 123709890977949) (lf 3522869) (lf 3288719399))))) (node (node (node (node (lf 1204357) (lf 12819243183) (lf 123709890928797) (lf 3522871)) (node (lf 46732801155093) (lf 1107989974220161174) (lf 131407143526567) (lf 100067638165556)) (node (lf 981886983952621714) (lf 1581121) (lf 140203907735727) (lf 981886983952621714)) (node (lf 99517413499043) (lf 12396644407632368042000) (lf 17114816731) (lf 99517413499043))) (node (node (lf 1122313) (lf 11879702701) (lf 140202833862875) (lf 3277151)) (node (lf 117110136348821) (lf 1126002723126591642) (lf 132506789404873) (lf 117661971955796)) (node (lf 10805829787) (lf 117111747322053) (lf 132507192107217) (lf 10805829787)) (node (lf 15503581351) (lf 981902380739747986) (lf 14093884496544902398014) (lf 15503581351))) (node (node (lf 95118293049477) (lf 3691405347) (lf 141302345375905) (lf 3441009)) (node (lf 118208171548823) (lf 8389140525) (lf 62129722712165) (lf 118208171548823)) (node (lf 106113677910173) (lf 14362935495) (lf 2023635) (lf 106113677910173)) (node (lf 127555161325704) (lf 1108007568553951382) (lf 141304358904001) (lf 127555161325704))) (node (node (lf 11879456905) (lf 99517749035156) (lf 13134568226422340206660) (lf 3441023)) (node (lf 720660063086346376) (lf 140200686117051) (lf 139104396091565) (lf 720660063086346376)) (node (lf 8265006124671624773776) (lf 15705260236) (lf 17114783975) (lf 8265006124671624773776)) (node (lf 97318390292645) (lf 16846135515) (lf 3162383) (lf 97318390292645)))) (node (node (node (lf 2483101701) (lf 16040452267) (lf 139103053717709) (lf 3522881)) (node (lf 117108257235091) (lf 31339772813337) (lf 8781695141208057757862) (lf 138550545711156)) (node (lf 121506572230805) (lf 141300197744817) (lf 1144046262788374758) (lf 121506572230805)) (node (lf 12148056197) (lf 123709085524113) (lf 2072701) (lf 12148056197))) (node (node (lf 110511187370117) (lf 12953460909) (lf 140202699612375) (lf 3424613)) (node (lf 7822230220957885309074) (lf 4362559517) (lf 16175145189) (lf 1835104)) (node (lf 10671579287) (lf 117111478853765) (lf 9445818464107210014896) (lf 10671579287)) (node (lf 1035927981531652258) (lf 121510330785941) (lf 141304358887615) (lf 1035927981531652258))) (node (node (lf 918828892453707908) (lf 12148170915) (lf 9445746397716005126304) (lf 3391859)) (node (lf 118209782210711) (lf 8389042205) (lf 62129722662957) (lf 118209782210711)) (node (lf 123708011454623) (lf 114912455614661) (lf 2056371) (lf 123708011454623)) (node (lf 129204227498147) (lf 6510272597) (lf 141304224555201) (lf 129204227498147))) (node (node (lf 14027202705) (lf 93694038668630720082395158) (lf 130307766132933) (lf 1245208)) (node (lf 87971199090824) (lf 140200686117039) (lf 130307497500845) (lf 87971199090824)) (node (lf 11476983971) (lf 14832738501) (lf 16577781943) (lf 11476983971)) (node (lf 130303739076749) (lf 14698569883) (lf 3490065) (lf 130303739076749)))) (node (node (node (lf 13221568645) (lf 8781505959783715651750) (lf 8265136760400524181660) (lf 3342663)) (node (lf 86321931657349) (lf 94905178124557991190806554) (lf 1908841) (lf 1523770)) (node (lf 990879889489084564) (lf 140750441922736) (lf 1144045712696983726) (lf 990879889489084564)) (node (lf 8412526040113556504708) (lf 1080987069898653840) (lf 1153060609606910172) (lf 8412526040113556504708))) (node (node (lf 13490069641) (lf 132504104607917) (lf 1144037465621446814) (lf 3408231)) (node (lf 1237015) (lf 8389091381) (lf 109412288176133265261609002) (lf 2064508)) (node (lf 14966579351) (lf 125907840311429) (lf 1007735) (lf 14966579351)) (node (lf 11879637129) (lf 117112082825364) (lf 9445881521099733975230) (lf 11879637129))) (node (node (lf 1433759) (lf 12282388627) (lf 15504023779) (lf 3187075)) (node (lf 1253401) (lf 69823350956087) (lf 132507057873069) (lf 1253401)) (node (lf 106113677893777) (lf 8560226109437932765320) (lf 1126035161941164210) (lf 106113677893777)) (node (lf 129205167022243) (lf 6510272537) (lf 1157564758318907584) (lf 129205167022243))) (node (node (lf 12013707411) (lf 93696104730989123407757334) (lf 1062975421309026468) (lf 105563585773596)) (node (lf 102814874558611) (lf 140200551866551) (lf 9298240007368015970476) (lf 102814874558611)) (node (lf 15235113123) (lf 14832738445) (lf 8523833451) (lf 15235113123)) (node (lf 1062946280693907596) (lf 68725718556701) (lf 3178801) (lf 1062946280693907596)))) (node (node (node (lf 11074183301) (lf 62126769446957) (lf 69825498701911) (lf 3342667)) (node (lf 117108257235077) (lf 855786745484361882) (lf 62129454227529) (lf 138551351017536)) (node (lf 2080595991) (lf 140750441808032) (lf 13577312605488510992464) (lf 2080595991)) (node (lf 11745419427) (lf 14295916691) (lf 140754468831452) (lf 11745419427))) (node (node (lf 86321394720901) (lf 1466419) (lf 141302345490653) (lf 3359083)) (node (lf 87421443301523) (lf 4362510381) (lf 16846282987) (lf 87421443301523)) (node (lf 35736342732825) (lf 1026937276964839556) (lf 811059) (lf 35736342732825)) (node (lf 127555161342116) (lf 118211661586583) (lf 141304359002353) (lf 127555161342116))) (node (node (lf 82209907429036952849055752) (lf 3825639461) (lf 15504007331) (lf 3473789)) (node (lf 84122774184073) (lf 69823216672799) (lf 139104396091621) (lf 84122774184073)) (node (lf 123705863905425) (lf 181426532859980) (lf 8523800631) (lf 123705863905425)) (node (lf 1053944578930204834) (lf 5704851481) (lf 3227907) (lf 1053944578930204834))) (node (node (lf 7748434236364146507923) (lf 135802505322647) (lf 108203214782563847118798886) (lf 102266124582956)) (node (lf 120407194820755) (lf 140200551833759) (lf 69826572574767) (lf 120407194820755)) (node (lf 55528894275589) (lf 62128917192781) (lf 16980599019) (lf 55528894275589)) (node (lf 4228259887) (lf 139103053766869) (lf 3359031) (lf 4228259887))))) (node (node (node (node (lf 1335429) (lf 16040468655) (lf 139103322218701) (lf 3522875)) (node (lf 46732801187861) (lf 1107986125593821334) (lf 127008828350631) (lf 102266661453876)) (node (lf 1286173) (lf 4362592313) (lf 140203773485287) (lf 1286173)) (node (lf 12148121765) (lf 123709085556937) (lf 17114816699) (lf 12148121765))) (node (node (lf 84122371432581) (lf 106114751783085) (lf 123710025195679) (lf 3514795)) (node (lf 117110136283269) (lf 9224227823600260169882) (lf 16175145191) (lf 123159530176596)) (node (lf 10805829783) (lf 125907840344261) (lf 132507192074417) (lf 10805829783)) (node (lf 15503646887) (lf 1744981) (lf 14093884496544365527102) (lf 15503646887))) (node (node (lf 112711552966797) (lf 3691405331) (lf 1153045214564942032) (lf 3457393)) (node (lf 118209782161559) (lf 8389140509) (lf 62129722712109) (lf 118209782161559)) (node (lf 123705863954589) (lf 15436677319) (lf 2023603) (lf 123705863954589)) (node (lf 1400875) (lf 1108003719927611542) (lf 141304358772929) (lf 1400875))) (node (node (lf 14026940553) (lf 99517749035156) (lf 13134568226422340206628) (lf 3473791)) (node (lf 87971199107220) (lf 106115691372719) (lf 132507057627309) (lf 87971199107220)) (node (lf 8265006124671624741008) (lf 14027432133) (lf 17114783959) (lf 8265006124671624741008)) (node (lf 130303739125925) (lf 14832853147) (lf 3211535) (lf 130303739125925)))) (node (node (node (lf 4630585349) (lf 12819226791) (lf 121510330736797) (lf 3547567)) (node (lf 99516339626131) (lf 35737953558553) (lf 9076843046387410583718) (lf 139650057355316)) (node (lf 121506572230797) (lf 141300197744801) (lf 1080995317913796782) (lf 121506572230797)) (node (lf 15369412773) (lf 132505178546321) (lf 1711436586065690716) (lf 15369412773))) (node (node (lf 13490004101) (lf 11879686289) (lf 122610245099679) (lf 3457381)) (node (lf 7822230218758660702340) (lf 8389140539) (lf 15638241481) (lf 1867876)) (node (lf 12819095707) (lf 125907571875973) (lf 8892402629997261095088) (lf 12819095707)) (node (lf 11879637157) (lf 121510330671253) (lf 141304358756543) (lf 11879637157))) (node (node (lf 148437157003280) (lf 12148170899) (lf 1153045214564843680) (lf 3424627)) (node (lf 819742003801809042) (lf 8388976669) (lf 62129722466349) (lf 819742003801809042)) (node (lf 88521223381137) (lf 128106595131529) (lf 1859795) (lf 88521223381137)) (node (lf 129205167038635) (lf 5839167561) (lf 141303419248833) (lf 129205167038635))) (node (node (lf 7674638256168252833928) (lf 93696104730989123407855654) (lf 1062977070778040516) (lf 94568469331996)) (node (lf 1269787) (lf 140200686117023) (lf 139104127393965) (lf 1269787)) (node (lf 12013854883) (lf 15906480325) (lf 16577650871) (lf 12013854883)) (node (lf 792728653582860428) (lf 16846119067) (lf 3522841) (lf 792728653582860428)))) (node (node (node (lf 10000375941) (lf 1450033) (lf 1826911) (lf 3162443)) (node (lf 99516339658901) (lf 105015911211163) (lf 62129454243941) (lf 138550948364346)) (node (lf 990879889489084556) (lf 140750441922720) (lf 1974385) (lf 990879889489084556)) (node (lf 1368103) (lf 5839167571) (lf 140754468946156) (lf 1368103))) (node (node (lf 13490135177) (lf 12953460881) (lf 1843297) (lf 3424615)) (node (lf 30238247673875) (lf 3959791645) (lf 16040960235) (lf 2080894)) (node (lf 14966841503) (lf 125908377182341) (lf 974899) (lf 14966841503)) (node (lf 15637815463) (lf 990909030104334484) (lf 9445881521099197104318) (lf 15637815463))) (node (node (lf 11678236816) (lf 12550824099) (lf 15772459235) (lf 3219847)) (node (lf 1677910025) (lf 69823350956079) (lf 139104127639781) (lf 1677910025)) (node (lf 123705863938193) (lf 1044945627757707400) (lf 2023543) (lf 123705863938193)) (node (lf 837765199746654370) (lf 5839069209) (lf 1157563658807279808) (lf 837765199746654370))) (node (node (lf 10403111059) (lf 93696104730988573316399126) (lf 1062977070777794724) (lf 116558702215196)) (node (lf 120407060603027) (lf 140200551866543) (lf 1957999) (lf 120407060603027)) (node (lf 8338730055520019054755) (lf 15906480269) (lf 8523833435) (lf 8338730055520019054755)) (node (lf 1062944631225090188) (lf 123709890978005) (lf 3375413) (lf 1062944631225090188)))) (node (node (node (lf 13221666949) (lf 62125695672337) (lf 69825498701855) (lf 3178833)) (node (lf 117110136316053) (lf 1126004372998078634) (lf 132506789404901) (lf 116561655005256)) (node (lf 6375596059) (lf 1613893) (lf 13577312605488510992432) (lf 6375596059)) (node (lf 12282290339) (lf 14698602707) (lf 2089087) (lf 12282290339))) (node (node (lf 95117487743109) (lf 3691421747) (lf 123710025212065) (lf 3285391)) (node (lf 100615582834835) (lf 4362510365) (lf 16040943787) (lf 100615582834835)) (node (lf 53328528777241) (lf 56630687899719) (lf 13651140118577370775602) (lf 53328528777241)) (node (lf 1044931881714614408) (lf 122609976533143) (lf 141304359002337) (lf 1044931881714614408))) (node (node (lf 9731940489) (lf 11363446580124630417428) (lf 15772442787) (lf 3359103)) (node (lf 88520954929289) (lf 106115691405495) (lf 132507057823949) (lf 88520954929289)) (node (lf 123708011454617) (lf 1794253) (lf 7986798679) (lf 123708011454617)) (node (lf 1053944579064422562) (lf 6510157849) (lf 3252619) (lf 1053944579064422562))) (node (node (lf 29139004497941) (lf 135801968320663) (lf 108203214755541699262988326) (lf 105564659515436)) (node (lf 120409073901723) (lf 9371810785588751483038) (lf 132507192090855) (lf 120409073901723)) (node (lf 11611185315) (lf 62127843418129) (lf 16980599003) (lf 11611185315)) (node (lf 7449485359) (lf 121510733455517) (lf 3408183) (lf 7449485359))))) (node (node (node (node (lf 1335443) (lf 11745452199) (lf 123709890863261) (lf 3375425)) (node (lf 86321931657363) (lf 1107989974220062870) (lf 9076870068535266394310) (lf 105565196386356)) (node (lf 88521223397517) (lf 4362543153) (lf 140203773485231) (lf 88521223397517)) (node (lf 11611185285) (lf 132505178579145) (lf 16846250171) (lf 11611185285))) (node (node (lf 9731907717) (lf 12953460911) (lf 140202833862871) (lf 3375461)) (node (lf 6641530511650192507012) (lf 4362559541) (lf 15638257865) (lf 1736788)) (node (lf 12819112095) (lf 112713432342661) (lf 141303419314353) (lf 12819112095)) (node (lf 127005875298467) (lf 6241820755) (lf 14093884494345342271550) (lf 127005875298467))) (node (node (lf 918820095555379332) (lf 12282405043) (lf 1013431976714698912) (lf 3482023)) (node (lf 100615985488019) (lf 3557138461) (lf 68727060930661) (lf 100615985488019)) (node (lf 106113677910169) (lf 15436792007) (lf 2056419) (lf 106113677910169)) (node (lf 102816082665643) (lf 1108007568553853078) (lf 141304224686305) (lf 102816082665643))) (node (node (lf 11879587985) (lf 12148048020) (lf 13134550210374361710628) (lf 3539327)) (node (lf 84122707067016) (lf 106115691372703) (lf 139104127590605) (lf 84122707067016)) (node (lf 11208532131) (lf 14832771277) (lf 17114783927) (lf 11208532131)) (node (lf 130303739125901) (lf 16846151899) (lf 3260687) (lf 130303739125901)))) (node (node (node (lf 10000343173) (lf 16040452263) (lf 139103053717661) (lf 3211591)) (node (lf 117108525670547) (lf 35737953542169) (lf 9076870068535266164902) (lf 1490998)) (node (lf 121506572181645) (lf 141300197630113) (lf 1144046262788374702) (lf 121506572181645)) (node (lf 15369281669) (lf 132506252353681) (lf 141304224768237) (lf 15369281669))) (node (node (lf 10268844169) (lf 16174686381) (lf 140202699579551) (lf 3539301)) (node (lf 7822230220957683957892) (lf 3959857197) (lf 16175145161) (lf 1884262)) (node (lf 14966579355) (lf 125908377247941) (lf 9445818464106941382832) (lf 14966579355)) (node (lf 11208532105) (lf 120960574963908) (lf 9445881521099734106334) (lf 11208532105))) (node (node (lf 1302673) (lf 12550856883) (lf 1153045214430625952) (lf 3252619)) (node (lf 963857191877664914) (lf 1564735) (lf 132507057873125) (lf 963857191877664914)) (node (lf 106113677893785) (lf 1044949476249747652) (lf 1859763) (lf 106113677893785)) (node (lf 102816082649251) (lf 5839167513) (lf 1157564759124345056) (lf 102816082649251))) (node (node (lf 10134659219) (lf 93696104730989123407855638) (lf 1062977070778040484) (lf 98966515908636)) (node (lf 87421711769747) (lf 105015911309487) (lf 9298240007368016167116) (lf 87421711769747)) (node (lf 15235080355) (lf 13758931085) (lf 2056315) (lf 15235080355)) (node (lf 1062946280693907620) (lf 9224371956933029675162) (lf 3359007) (lf 1062946280693907620)))) (node (node (node (lf 11074117765) (lf 62125695688749) (lf 53332690034775) (lf 3195211)) (node (lf 117108525703317) (lf 102816351084699) (lf 57731273498697) (lf 117660629778496)) (node (lf 990878240020267148) (lf 1153027620231053472) (lf 62129856716849) (lf 990878240020267148)) (node (lf 56628540137507) (lf 14430150867) (lf 140754468946140) (lf 56628540137507))) (node (node (lf 900803498022609028) (lf 16174817457) (lf 6510338141) (lf 3457383)) (node (lf 30238650343447) (lf 8389091373) (lf 15906726115) (lf 30238650343447)) (node (lf 8191210140627843104918) (lf 954875284611965060) (lf 1007715) (lf 8191210140627843104918)) (node (lf 15637717129) (lf 120960574849172) (lf 9445881518900173848766) (lf 15637717129))) (node (node (lf 1187857) (lf 12550824083) (lf 15369789603) (lf 3375485)) (node (lf 84626873552489231146975240) (lf 69823216705591) (lf 130307900350637) (lf 84626873552489231146975240)) (node (lf 123708011454621) (lf 1044949476249747592) (lf 8523800679) (lf 123708011454621)) (node (lf 1053937981860438178) (lf 6510256201) (lf 3187075) (lf 1053937981860438178))) (node (node (lf 12013723795) (lf 100617327796375) (lf 1892455) (lf 1277980)) (node (lf 120409073885339) (lf 140200551866527) (lf 69826572574823) (lf 120409073885339)) (node (lf 1351717) (lf 8707854109071898083468) (lf 8523833403) (lf 1351717)) (node (lf 1062946280693858444) (lf 139103322218715) (lf 3473717) (lf 1062946280693858444)))) (node (node (node (lf 13221798021) (lf 62126769446929) (lf 12913153249393756520478) (lf 3211615)) (node (lf 99516339626117) (lf 1126004372998078618) (lf 128108608659657) (lf 117661166649416)) (node (lf 6375858207) (lf 55531042054213) (lf 13577312605488242360368) (lf 6375858207)) (node (lf 15503515811) (lf 14430134419) (lf 14093884496544902529118) (lf 15503515811))) (node (node (lf 95118293082253) (lf 3959857203) (lf 141302345474257) (lf 3375473)) (node (lf 118207768879251) (lf 8389140533) (lf 9224444023324234498218) (lf 118207768879251)) (node (lf 35736342700049) (lf 179226167279687) (lf 2056439) (lf 35736342700049)) (node (lf 127554490237064) (lf 1108007568553951430) (lf 141304359002305) (lf 127554490237064))) (node (node (lf 10805715085) (lf 12148162724) (lf 1053968771944571042) (lf 3383707)) (node (lf 88520954912905) (lf 106115691405487) (lf 132507057823917) (lf 88520954912905)) (node (lf 123708011454609) (lf 1925325) (lf 7986798647) (lf 123708011454609)) (node (lf 1417261) (lf 14967087323) (lf 3350935) (lf 1417261))) (node (node (lf 46731190542357) (lf 855784546461073558) (lf 131407277777123) (lf 1409068)) (node (lf 120409073868947) (lf 9371810785588483047582) (lf 140203907735783) (lf 120409073868947)) (node (lf 12148056227) (lf 62128917192777) (lf 16980598971) (lf 12148056227)) (node (lf 11879702699) (lf 139103053766813) (lf 3424567) (lf 11879702699))))))
set_option maxRecDepth 524288 in
private def p2486831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0424342a186821fca026c2a10099218e2b385850b7117660d1821280031764000472b804e06e2302c60d0c09019e033872a8eef08b43bb486188ae05d242fc0c90505192632f864890bb072414e485b8b0e0a7242cc1cb02e9215e01480e890ab00bc2db80eb06e6005402548538ada032c14148518a9616ca427c37106e607ca426c54b0501212e0c381b8909300540f64847849e21162c381cd053905be0b7816d0aa5210e01780e08c7b137c0c48474878f14142d843c18782150c1e345e78ad20d041e342a18c7a179a14dc2a10a960a6a367c23302a61b3a420c3e507c6044441fc0430eb50f8e1f183e5053d1b3e1c686ce907b0cec1ac483b85060a040608762907306841404837803602ba41ac13100a920ce1f083df077d20c601a80e8905f0dac1b3834e905b15441e146dd89ea1b72415c03501d51c8e18a831b02621c8a414c2e705ca0152413c2350e4520962b385b50b66152c25d8281034a1432411c2f905f60152410c0c501d116de017806c8b6b16dc29f85b4903f00bc075481d802606e240dc1a30a12122240cc0350385205e25e81d6902b05f40e481ec902707240ba481181e6044a407c239101b00cc0e0480b807e053408c4809806a0702403c3c5078e0e74218480584560c4a30dc373008d0d6e30d835a900709241324271847a09c2400c40f07611ffe1fd83ee8ffb100c1db4729850a0a0c10687288ff709fc0d782628ff3161c3e047f78aa209921a6c013069a00da3fac53f05011fce01a83548bbb02dc05a85dc88fb08f412e40b981721584137433d867a11f22f1c231044a0152110c2210bc601322f6c36d075d17862f085ec8fe3114423c47ef8a920ec23f6c0a304c11fae2a483ae825f04bc08147e983fe07623f3c18d04bd1f961b784728fc7127423747e181920a123efc5790d69186630c835a8fbb03141e24469863e126c23447db831211ba3ecc547095a11ba3ebc0c505051f5601780e88fa708dc29847d181ba06e20eec19d050105ae103816b03b91f3e19684708f9b07340fa47a988a612843d446d382921b4a3e5c0c505091f2622985690682127c24647c7894206ea3e2c29d0536162409581008f87169c2ca836b0ed91eee1fd87ba8f83093c16e829e8f7f01c41f281008f7b056411a83188f6f15243db47bb87320ed23dcc4530652127c23847b7875e15ec2be87b5865e0d8a3d9c18f066a11c23d8c4fd08b2121a3d7c421073a0efa3d6c0c100a91eae1cc83ae8f5306042374229845201523d3c45508d91e9604d83b28f4700ac19583548f4312bc298461586460eba102c067040a01522ebc5d70c2a0d6a3cfc347094e0d0a2d3c59b0b2e1344270876a8b4b06540d286af08a2155c23d45338b4e14cc2d245a38a6a14e42d1479d841e08140e0479b84561e123ccc78b00aa1e5e07882f1053d1e2e0e3878a8f2b08340e04793865211b23c8c4f70a351e3e2a385988deb16fc37a478d86820f2230bc61706b51e2e177829c8f13159c141478785ea0bdc02a478582fa06e23c1c1c905451e06207877f872e0ec239ec24f01e20bc439e473185be1cc23bec41b0b451dee0918779853e0a8c3acc1270eb11dde11180548eeb0bcc141477383420bbc13f47718a9a0ec23b7c08d04c11db62bd876b8afa0d8a3b4c2bb054e19ea3b3c1c102ce070a3b2c2dd05051d8e0d080548ec30aec15f86808ebf025c33b475d82a203a23adc25704aa00223acc20900a91d5e0c081be8eab114c236475389d211ba3a8c18304bd1d3e26d846e8e9b159c17d82828e970db41b585928e9306940df47478af2164a3a2c58505491d0e1a0856907891d06045839b07651cfe2a0846e8e7b0a0c39dc53f053d1ce619484708e6f067412882848e6b0ba42b385b08e6707b40f78375008d1cc617080548e4f068439382e50e5f1514143472d833a094413f472b84061ca609380548e4f0b9413f4725844e06840e04723844e0152320c6410c5319643144721838607040b381928e3f05fc12f471d8496097a38dc4e30b291c661ab835506ca0cea37fc54d08ae1bfc1d947178aca0f0a38ac34109191c4e22886ae8e23093404482608e1f08ac0c281b88e1b13a42ca470b831212b40de47098116039a383c42507dd1c16124825e8e070e241ab4701828e015237fc08b00111bf619484ad06a918ae328862a82bb057435546fb825e04022f2c04d06b6179432a86168df3100c1d846f7881e165a37ac5790b291bce20083b08de30e5c1e246ef8cba18fa376c24d01220982375c091001118d632886348c071784301465d8cbe1972374c25f04c2024435f46e78afe154a372c39b0aa51b8e22984a109111b86126824b00111b7e095807501991b7620a859e8db70e5c1e146d9881e16622ffc6630ca217fa2fcc5e10bf11b5e1cb83be8dab022c1cd83b08da7056c02a46498c9214f2368c0a304c917a630985df809a177c2f446cf807e01b2366c16b03551b2e0a5815f00a91b2611c802f03811b1e1d085528d8b189c318c65f0c6117ee32f85fa8bbb000402685d90caa17922edc0010bba176a316c6470c59182e2f0860a8ca70fec2f9c40b06c5178e2f186530be51b0e0c2825e8d830a540f9414582aa051402a46bf82fe1af60c580088d7712940d281c089f3066427c847a8d730ca41d746b782fe0022144c2890d11) (ReplayFast.packedGroup 6 0xeba4abc68905161a3a4aac005001e23c400e81c308e2080422981aa92a7116c0cf848892a304b417e431f892e114418f494f81e6045a4a6c01f0c490cf624b84510679252e1428131050125262bc85b30b5e084428684b50b29251e12980ce8fef0e6c35f87f6928b10341fe836292870ecc1d8836b06710be60d082f9050125060dd8011038124fe1168027127b061c0e141dd84a2077249dc02d065a0d4a345c03f02291a0649d868b055e1a0249dc2b3056e19e2492c075124924e614081c10ff300cc4144645849e0b74141828103420674497822b046a0154322812b0ff2075a47cc55709ee131c24a88f90a3a0b3c31f82810c62065423d46dd86821fcc36e83be926f00b4499c18f038523e62b884c711f11876133826102fe062c30e471f84961c7a04fc09f126524d62bf8249053d24ce0c5826692630db419d492f91fa0c42496c34106a924ae16b88888dd71bac1d8492988a212542324275898e15c413a48698aae21a243ec25310f909d62c6855704e921f6414887d00a909d627b86570c6211ea120c24105ae09d223dc451092a11ea43ec0c70505145e01981c2896721f428b84b2924f159c2b686b508361aa2492c12b019d248e12881a705092486009833a923f06ec03181be8fc3094c3f0491d831e1cbe0c0800884ff1cbc13f491b872e1004462491989aa139c1b1491789c224562688362922716241b14911841208340ba490f8b06159445547e586ea1f92486c3a100e20fba2e1c5c305d20c4a143c235044e20a402a80c1050d242e05e87089213158c48448c18ad62302484c50905d616c2483c0c101d12416075812501cd07f60d281c101d6039c092822883f307f40fc847a920706942b58280920312743aa48ff882213842cc48fd82a6050c02a47db88a6137c3ed412985d2159c18a83130252081247dc03306a523e624a88948783014401b40cd884e0efc1e08549073e033409885b28b530d042d446f981461be247bc0a30fee1be244ac52109ee225247ac097076d21462a183b282530494094885091e701a41a848f1801e006c0df48ef8026007c0df449986fe12643c848ed84220bf2475c3970d711fc624a855709ee1fc2434c49510d12146428828291d3115c238846f09ce0cda46dc3c5077e04cc03780cc900f0f041e288070aa204d442945e591b611b216ac5730bc9086616a82190611227e261889e91cf0e5c1d7488189ee14842998573110117962ba85e491cb11642a948e381360ecc00980e691c30fec1d848df8aea167a46ec32b0f4921f61c0887c91b7007c19b48d98afa0fec2cb40b190f219ea055c0ab000602c246bc235063523562bd859491a715f42cb47c389b616543e1854708d92346229848c919f15441d8487f8af6154a3a7c4ab0e9d0ab6156887e919b083410785b084bb0e1c1bb417b82f6097242ec25510b9232e12b80f3053d08a611c8228919306143824765849e1d92463c33f0c2218622f4c5e9067d23161d783b11187007419c48c190520a0414181a90f5922fe1238284917b15b406286f091770944129800891730ca4238854d076522de28385b090ff0afc16182c50d0a19ec33888a30322060c43f48b590fe19b2445c0c9073e1d0a2ffc24704c502e616b8241111617fc05c48b380360022458c56b08b6069c24448a384be099c126824b114522be15682b30d0d22b616b85a08f130ba43c4461d849a00221c1c61d070522ae1ce85528f1b15a43c648a988ae11ca453c4f50fe5229626d85929147027c00448a1848e098227dc4e90b310b662bb82d909f616823c7c78f08e514f629e8662913f132430c489d89ee155c2cf489b80e202b244cc325093e11b244bc5590d512256377851c912715ec26a8598911b22341e2477d8aee0b443be489180de033a447c6410a3922360658431077d222e2bb877c911315dc2904887848e097a18fc31f08cd1df62ac877c8a43155c27b85a086f30de42904885825a04d41f7488389c6166a440c419083a1792046c09f011a00222d4c3c1078a16a42a6848690ff00243b7c24d0edd21f61bd85e490f715341df48798b2e166c2bd857d10ef13b41b1487590ea19b4154867090eb0aac160867a90e7158c282848690e304ac03a80d090df00fc0f6486d8a0a116425f4863849e07240be819d02ea1504142828101820bbc02a802f045a06e23ffc02f00a91d1611583108e77072442d83628e0f095c42283628cbf16241f74659852a0c2c0f940ff8b1203fc21083ee8cab0f041e185690689194612782f30e890ed61b8836d0769193e013806c8c9b0e642c480fd07ea1c1a325c22504621912323c5450e7502ee12b839b017603e403d46458e620154078829a8c77095415146258aa20ed2247c23d04d9122e2458541091d185e2be87fe8c23193c308460d8caa185a000c6550001048630681208a7b194429e45ef8cb217ba02dc62500b518de32386448be3191c31b44b38cbe12ca2f5c65f0bd514f6326853c8bdf192c29e44b38c7612ca090c5f1024117ae2f7812080b717ac02d4799849e1e6227cc55f09f1203e257880e9037158c40d47ff87321ffa3e6c4d90f991e2e127878a8ee7093c3b9481785e6218a3a8c24b0ea11b3610386cc8f7f082c40b410b82161efa435c2e90b860c62434c4f708a211ea433c5c510cb109c22447f38ad2)) (q (ReplayFast.packedGroup 6 0x1ebe0d284a711160d043d7848d08b2116c1b189bd0011271643f89bb87b21aaa43fc58b0ab61a3c2ab86af034a1564354859d0aaa1a9c232887f0692271420083af11861f84004825108b6154c2bd857d0afe0d8c349832f1376172c1538698938b1aac2ac86a70ab615542ce85570b160f7443f48c3875e00741d8488d875e0ec43a588c287cf0ec41d7801d064622ec004836308b60f9c2a9487f8d660e94232868f0d521abc350888d080221fc1d7496b88b2161c4b549c3873a259a4e0c879080a0fdc1b189bf8af614624dec327070a0d3a4ddc91b06da166a43fc6f3003a222c1a0832300121ebc1b1825108b621fa4dcc01d06a126de196800892770f6c350488d8d5e1aa434784650d4e1a841a0893b0dae22341f383df0aa60ebc4dac3b1003a22ea4d9c6a70cee103c35949b1849e0a1249dc45b0a9a0d043a186d7111a0f7c49d49af87b21a9a4d6c2bf057a0a9c359867713221a4a3ebc56d049e1f5a4d5c14f0e8926a6228849508c5269e01b81b8934b010c08b484b90960a7a38ac2810e2a09fa4d1c14f0621268604a88a0933f0e6c004499d817a0a124cdc185100526660c281ee90f721ec2484995830e00540fb4989830a099a066c5650199223e10d87838996256c24a888e8e77252c4b080548a6b26244944273812a099a135c2730a6a09aa31dc1a70501175e31d8815039218ec2eb8255132a03c414d82a300ce244c1b881148107020c33545d7839218ec0be81f48707175c1c1463b800a1e0c022863b0e75265e0cf8812932b1ddc40a49938d5a1ac426386b2932315fc37b491189ae264231dc1c9000a1e0c12a8045007e0d8c398878708ba18ec2c3812d0f320bfc488821103d612fa4c8c4eb06c5263e191840d075d26362ca83710b2d262e35a86ab0b821ac23c1c0f70b121d6c3c1498989ee223a4c3c4090fbe165a3b5c76b0b2d26160e9863a930703dc08a4981841a06e24bfc237062125f6124826092f7161c4bcc2df03a20a7231dc5870c7525de267846e92eb071c0f649738b1203dc14f485b8972216a4b8c4d10b2920d618d83150406018c41a496f92960a040ba820905f9204e12a845b02fa204a4b6c6030c5d139627284d306c525ae0e684d309fa12fa4b4c58709720a924b3c0f70cbd257e3ef83fb0b251bce1cb86f28dbb15a436e41fd894a07f249dc54d12bd1f6e24e87da91d3001447445a98ac616a2446c56d11191cee12a873a85b308b416c4937895a24ea493c4ad126d09062ad824085f3159c17c47dd8ada1f723f1c4530fc52266229889881ff0e7c07f477b809e1dea3f0c56d0fc1240626d8900924b136443b486d8b0221b2441c5c9110521ce22c88728177022c05d49138b0e244a48fc0990316098a068c90501a122f600d83b291570734151451989b21652259c12d0215119e027802f01a203a2005c00b08cd125e28c84b2813f1dbc38f809f0011119635383970d510dde228849708c9079601e8003003e00440f181e5053e01b41bb81090201212e16f82a302d2075a416c3dd07a20f5c33586a9117a1a9a3b2c2b30eca1fe616e86928ecb0b24331c31100eb08ac33f401392ae1a24147869900ea1ab4009869305ba093c264856d03ba0a0c4b080c90012063c3b240138026132231ac3d10d41004e344895700ea1ab41478699086a14542ce80d30ada18d400981a1033a198c3b2c5110e5715b4256872510fa2594004854f0f9d1c9611a85168cc70624322c2af0cfd14461ee86a080270a4428a859d002607740c08829046a06e402e82b3055e1acc285c67f042713a40fb40138fc200240c781db105209fc065828100aa153c285801283b708d43954013831e089c17282130372004c23984b903b613a42e783128a17063c288850b044e12d40dc801308e518d60d284530986128448f87e10e4a1224004891d0a1e23bc25a84748bd30284004456f85ba093c140407587ba01d216cc1870e5501d614786990d420b6406985e90d5e155c27b8495105a189c4ad867f09921abc2ab84610ada1fe40ce85a50c6a198c2cf85330ade15dc1678693049e1f043b288470c8a214c03a845f11560402416c6310cba16942cf85330ade15dc167869304fe093c3e082810e2b15b449245e9898613261e986a88987129c2b581a50bd10b66350841b083a249c35482d909861fe433f84c90d5e129c2f4c3410e2a123411a822712cd132627b849512b61904313862b070218c432187f112d217a2261c195034a1abc2ab84f708f618cc314825b12510d6e064839f07850b6620d86a9124e107420c84150d42130426584c9098619fc463835b04561c5435787f10c6a1fe40d0819d105a198c0048557019221f43b280570d260b642ef482d834208ac0c381f7007a01544b280cb10591fe611587e10ff20024016884a8ff307743fc879a927325040dd817d00111c560d284a712721c52463c41b0832231a48fc1dd0302247c41449398a9e15040d284a7127125a626582170a391e9e19484ad0f4d1e3e19a84730f1e115432948d1894223424b3c54f12c91c9639281a1044e259c00881ba8d2f0f4434b46418996256c320879092cf014401b872492cb20a4429805492c7247c01b81be92c3093c0d082ef0501257e1d783b1003a01bc004495d8aa20efa4adc179099624a2013c235004e070a4acc77f1186) (ReplayFast.packedGroup 6 0x1aac213886706ce1132031c5f30d4e15542d485590d6a0f1c2b082f906c60334335806307ae1a841a084a7006a24b438c45f38ab21ad40d485f30d65018e34d85590d6a018c17688270d3616a418d40638aaa16a42ac86b50ac21a6c18c80cd0cd6018c061882680c70c6422980e90942209c40d842f00c6152438b45618ab21ad42d480cd0cd61a6c2aa86a90ac21a3c174828706311c06060874c850f069414342f98b060be21e3c581078d06a634d80cd0cd616a4380857912121b2c0d482ed104e0c6a0d4c1a90d1e1584354869b019a19ac38085a90af2242436587c883531a6c066866b0e0216a42bc89090d9606a23e4c555063216cc217882680c70c642d98063085e01520d4c2e9063215540d480c1104d1c0635a85598aaa1a6c066866b0ab61a3c2ac86a9018a21fc0ac8829035116a634d85a90d5e155c35a8555019a19ac2af868f139e0ba40628283117609fc42b8159028e1d8a2d4c0cd0cd61a6c2aa87010b8a1aac4e583a50f920f5c3508035094e281c34785610d520d042d482a10e32030c00f88270385281e0d2828703811f26380869b0b8a272c50386ab019a19ac3e489fc940f1aac1e586a88be717cc34d4a05805200d44a14a03805203aa4e5c6a70d361c042df89ca8c7722ec31d800890ff06a4074886d805e20a2432c1a504fd1c062aa869b019a19ac35a855b0d1e156435480c5035220a418687d483530a0c13f88bb0352215c365c1590e011a6e43f80cd0cd61b2c34785610d521a6c43686ab10ca1a624ffc2cb0ced219615f82bd0d6619dc204815110c91396272867e90db1a6c365868f0ac21aa42af86af0d3221fc15f82bd05760a9c4d686b30cee19fc34986a713fe21b42cd4a01864e0d8a34dc6cb0d1e1584354855f0d5e1a6c43f49ff8aaa13b426c836308560e741df834113f927ee32985988d371a6434d82bf057a0aec15386b30cee19fc34989fb0b3221b643686f493f7164427684d913f60d8a4fec3d70d4127ee21589c28ea706243a947c989420d0401a87c90b520d540cf80bf136d1ffe07280eb01861ffa4fcc14d00a921b60e6886c8d9721fc365869893ef024c043800893eb1a841a2882c8d97033433586cb018a15543ba89f3854e1a4a365c9dd019a19ac36589ce93e308a435d49ef87ae1a9a4f6c3cb0d4d27ae284879e8f0b0b6411687850011275e0c38008928f01ac29546cb857a19dc2bc82bb054e1b2c33f86930dea0bcc42346cb85760a9c365867f0d26024c043899700111b2e15d82a70cfe1b2c34941a7834e12323abc82310751a8e0ce87568d3f01440b1469d8d3a0f2c1eb869e8d3b1a8c1e8869c804b009407540318062251a4e2c03100a9251e0a680ea90ff21fc35a855b0d1d21fe06685550d6a19ac2ab85590d5e1aa40d280c510d70a1413f88bb109b00a442b80e700ce006c0dc46cb90161e6217cc42b0b650a4e45d885f001103364e2829310fe155435a85c5019a273c35784270abe1a3c17485b30b6a152c2c082f912ca1434365823510d503364e2829310fe1ad42e280d30aaa275c3538947084e2134066893a928f17142aa86a90ac21a3c0d282e9109a09fc1408429128d275e4e2829310fe1ad42e289d7139521360d282e9109a16ca3cfc4910f3e12224f4c3cf0d51279e35089e587aa1aa24f1c93b0d4d27861e786a693bf0f5435045e9811e17a24e2c9c50d32277615f86b2938b0a4c43f86b50b7a1a6415e89870ced19ce3398873857a0a9c33841298b7e15e409446738d220ac4339429385261d964d786aa8deb0ffc20883628b8708dc2e1429393be21cc14986f50d661554357855f0d1e0b2c3b289c50cee068447e49cf8d52157435743e7834a250445d4293852621cc4ef86ab07ce272e2f986b2928b062433f45f385960acc16486770d2619fc2c282e3132e232c11580090142061c02181ed039a071c47e894502310f9e069855507ce17ca37ac57913b619dc2df82c713b21bd4445c4d90cfd0f9e2bc85bf072e0ba41f389dd111616cc215836308162232149c87313be034c2aa86a90ac21a3c0d282e9050209fc2a58253019e04cc2d985bf1395071614981c503d921ce34c82bf13be273c357855d0d520e9434c846510e5273e35986ab13be034c2aa89e1139e17ce2f9851090e71acc2bc82bd05760a9c33b89b30cfe1a4c2cc84ed09b20d8c21589668be70e5c1a084a7077e236c439842b0be60ec24e7c6b313be15541f389ce9117128422987b31176154a1f3c3970682129c44583bf10e610ac2f983e693c3132435549df90fe1ad24c7c397131d27762c089dc819b0d0406649b588020e5c2a989b511cd2776282873493b716fc37b4331881a0cc24ecc597131a0fec1b14775849e1dd24ebc5790802165a352c32b076d140e2818054825304a439a46758d4a102433a48af88a60624238407980f20fba34dc2590af2161434982a7115e1a6a496c02d064e24b2427c04503da213c00d81188ec31d8434d82c90cf90cc60508331076d27562078653039a19b24e9c2d900111f1e48e87c693a30f6c35349cf8d4227361ee86aa93971acc4e2c2bf05661a642b7869290ff21fc35989c513930acc34949c7927219fa4e2c55b0d1e155c35781a510fe1acc2aa856f057e1a6243fc55b0d1e155c35785590d52155443f89c50f5e24ea4dec9c10cfd))) (q (q (ReplayFast.packedGroup 6 0x270e4838054937f0f3435043738d8626540fb81ef01520dcc02381c700e2013c17f893492a31c1434948b58cfe254433b425f85860b14271825f05591d962ce8303074a1d9212fc25f0036232438f88b492a3175c046420d929608a40dc40c9848e098c0c5817f0d7e0a4c064839f0fc201ec10689509363091c4be80710d3502c62cb857f016126b633f86c3848e1b0a4d2c879137e1bd24c1c2470d3525d635f8264922b0ffc4e14337914a0cdc48043e38b2e26341f148ff89b207340f7441387fe260a1f1c3e30825238622a846e8823104444bc4ed0b311d9605d87650cd5216e04d86fe900305f40cf81bc817702ec35547f7849a0224131461b8732238205dc0bb0d31058e26c81cd0f9a07bc11680468177225c0b180ba8ba31fdc1d844e392fa0ab20b1c09d04ce1bb435f40bb8d12225c05d85d1135902ee30d889702c602ec04e826704c206142a88249100221d205dc8ff0cde21fc160857f0cf2138c1fd840b06c613640e687a50ba608bc0f981ef02fa061c00480470176216c38348ff9002103c4ba85490732174c2cc88ff122925d62078097119b1bdc2cd85490afa15ec1da83628c37225c0b182bd0576186c466867e8c3719b4339857f10360fec20589d50ca613643d285d3045e07bc0f9817d030e186c0048051009e0bfc383424181ce02cc1204897912e257634c895d058a1aca4aec6b3058619fc15f891f8cee1a240c28272912f225c353474d81ee0ffc3a648978d3223b43448771112e244e15d867e912f0f5c350867702c6225c4f948ed8e3e1f2430e48e3812a1dbc45fc6bf04cd225e01a85d70d6e00240c380430f9a1bd43a680f701262804010478389ee1e0a447c22312e9201e14e8807054521ee4008913073224922d0c7430682168242dc05105fd21361fd87b490270cb423a4807825a0402363c2570d8d1ade2bf808704ae03cc46582a3039a071c35b8111022601141ff83628f7b095c07988ab06c51df602187cc8ee30af434447198e32007c1aa45e78cba17ec1a085e70b4302cc2b4826b04de065429c85a30b42105427a887a8e9b024c4d247098a8a2572373c0990ea2002200cc01906711ade09382fe8d3f0924373453d9286007c1d9416382c61ad2219c2470e1210cc34f416382c6091c29e8029005e1c2435b856b034a22fc39d80bd0e9a0022384c03500520274131817f031a267c4a146b78a7a1c242b686b68e1314f401a8345100e1ade35580350d3914f60b1824708661a7c29e86b7094e1afc3a446b78d56091c3f184330d3a1a7e04e8263123e1ada29ec53d0ada1a7a29ec163086614f434fc96f0d5514f606289b10e6e1ef2219c089017a039a0b1c6ab0d32058c4ee868882c71a64219816310261a22219c1630ad614f40d2858b020a21ac35480c107961a9c4d98097100210cc3b885510f3e23b4140453d834a15ac06287e110ca1cdc426800882c71df42a1856d068e14f442d86890d5e1aa44f6882d0d4200d40b180bd018209f434f86b109ee23740048967111e19fa34fc035112d058e01a870911c603a4004872d0d3e049c43181630cfe272c35889b789ee223a44bc4af04521e8c4fa485b8efa15b41a386ad0d5227b441686a10f2f00d437e453d8efa15b42a18801136e27e434486af0d521a9c22883950a7a00d429f85450f2e225c13d827d10b628242e9485b8b2e165442d86f4941312bc11481c0936f1df42b68347141e00d450486a38d5a12b41aa86a3136d283e3be8543100227e62b6869c9003025c40048978a7e15143cb80e9112e27e24e5c4af1395283604d800893eb1d9c004477d8d121df43c0c2bd0ced1df64fa803514121e044b78097119a00c4482805512c21da229ec6930aee08fc29e877c8e5300d425686a306ae0d541968009117602f407480690e51282e41686a08f0303144d887370f01282605e808701cd273e22a84be9227025c48949cb871a0d5a403c0c5100d233604b840f12261fbc466496f93da1aa23f1c247018a25bc3f187c8936315b4062880712de039c4d8834490ff0aac43f49b1805622ea4b7c56d018a039c07280610e51244e20787ef0b31138e16085970b32138c33c477992261de24b3c17d0eee06e217ec19d02fa218c0dc822305f91a7e093869f05f924b615582a70cdd239601488e50446061c491c1a103712396014809311c92426014800881c700bc07148e581c205060a089f88ec71d8c13f48cd89c6165a44bc2ef04fe081c14e487f8ce61a12433c2bd0cd9204e0d2856b057a0aec339866d049e26c4409873b017a274a19bc36b066d206e2cb859909c7138c2e947e38ad6248a3b4c7690d0a0aa433c43379202136c19b801f0fc51f2604487bd813200223d2c57f0b291e0604980088867103c12789910afe174c3cb85990866245c1cc89668e9b0694123845b02fe25ba34dc71f04c222cc12f45f38af623920d3c45b034d16a6008801f06a5158605187808ab302440528008878f225c35a41a9805206e2071c14d01c5033619a87a480c703342aa869b0cd616a403189cf0d5e155c2af86b50d1e0ba4062828304fe152c2d988cd085e1ef402a40638b520334335869b03521acc2ac86b500c6053c36586771212161417cc2b90d25018e0d486b30d36156435a806305c62722031c5610ab21ad42d4869b0aaa0f1c17c836300c6) (ReplayFast.packedGroup 6 0x344f9400180021a22006c0010d6e003400082ad04c2034c2ce83a506061d943448677122610242bf85d7004601340048043007208b41118055028a03c408a404d84ae03cc46582a3041207340a282ff022a17bc09a8045121a0d8a01cc187008623fc0f681f7038e13b40a2841306c5008e204857f0f32008c0aa803f045a045408c80f3052a02b400d886e8047093c4b9857f11961e642eb825f108e08b40048877132900363b8800180160474130813b020a00040d480c90d1e156c3b282d3051a0ab4069859d074a003418486070bf619741ed86a1094e179c2d084150a9a229c299400d8606085410d867f030a27044018321030a23fc40189970afe15a42cc84ed06c603fc210839d07de002434f86df001e0f24242848103790006000800b813e19da000c11d04c201fc09d810501921abc27b81a907721a3c2ad82d3051a0ab4069859d074a0c0c2bf83db0072199c33086650c16178430186290be204fc1848219042a086c33f81851006000405b85df0c260cfc3f886ad09f613a41b940018d4209bc06b826b0a76090c1228023032a06f438584930d5a11e419f860f00020034005403984c20f6c09d810509ee06a41dc80c90d1e156c3b2843505a60a3415680d30b3a148429985390a6e15cc2ba82d104de09b405b80b501aa065c0cc841f0c42187c31185db0c1a013401c837d043e04fc02d860885a315fc21a83a5060617f430085fb0c5218dc3038309042a086c33f81851382200c16883218b220dca168c59909f613043568495064106a64f482608193167418181a90aaa155c1e380c90d5d06a613082ad048e1dbc33b813b05a21b0c33f821b0b3a0c0c0d486d306121aa4303856d0cba0d6c064c1a50b4a25f4064435b848e1abc27b8533082a0d6c34d476f8ede1a6a369c3cf04c10b4616782d10d2626c449a426184c21adc130855b0d1e19ac13085570b3a0f1c3f186ae8d6f018c344426184c21a4c153874884c31dd413082ad0eca1674181866b0cee0544204874912261adc2eb85a393ee1b4a08ec2ab0d25046e32e85fb023a046c2d1826e8eeb0af43a441638f9a00540b147498cd61b9e476868884c309844f986e68e77128439d46e784c219ac373868884c319ac13082ad0eca15fc33b89a108121a243a489128dcf2684373887484c319ac130810510ea1b9c3ba41e586ba07922b5c56b140d1ebe2b689b48eaf159c3ab42a1894e0a823bac3030ee91e762bc89da8f170d9c1b4859a83cb013c0f245e78ab6179a29ac4950a69058e1af81628c7715ac31d4641831e25522aec4950c810a1e2b5828681df094c077433d8aba0cf23bac10510fd1dce2bf829e8ebb1284457475382b2210a247c063091d0d6e2b6835a86df159c3ba41a78ad6069a00cc36f00311b9e45087110dcd1d262eb879913ee202a39dc4530ea50986127866b057a0b0433f82610d110b162b586ae855b1acc15f82ac85871284229846e827f04fc10f8308855b0ab41618689058a1cea12fc5d712e60a7446581c7039a00240a283630086097a39dc67f116a2622381c8c90cfd1b4e08c86a38086002222fc56d0f950e0e25b845e8643118c28e851b0642087c1c145ef81e6044c182c3f9080e0bf63de858706c5097e203811883531d9412f81a904f7171c13d428f8e960cea0d4c1a905fa1a84146868f0eca1ac4182828f0d120a3434786c30cfe091c3f3821b0d5a132c24a8535139605dc16889508b4b091c142806f0d35145e00781b888871f844f4427384e61aca220c4af04520c1c0d081ba81df031c077807a860f12bc114851700a90a4e2b689e884bf06a4359828d0d1e0a3c344824704bd07762b681dd05250c16357856b0f5e27a217ec3db03510a260d284a50ad623c445d82851296036c4f8427b8b4e10141fb8363122e23520d4c1a90cd623b4144868e84e70b0c33f423b818603a2101c2730ced06a633587650b3a0e940d4856b034a08ec35084a7006a1ebc4358749038202f4060891d0452080c3ce850f138a01541af88f1071620f2101c035034a129c0e0856b0f3e22c42a78009050223c410189c4847715ac0d2886b018a247a0d4c9f50cd60c143b287dd0d121abc3508035060e1acc11d853f0ada1aa41a383950e061ac413d81a90aee1a4c4db867f10c61e2c4dc41a9806a1c0c35885210cc219942f881a884f700d435686a3095a02f41ab80e9088611042cb41a98c5200d438186b109ee1a242ce830308a212544ad85a50bde19fc11f81a90d2609ec17882fd0ee626e211dc0350eca1abc34486d3018a02f406086a9068e1a8c1ca87030d6208ec2bb869312c226e40ce8967136e19fa11dc49509ee114429086610cca18a42f785f112b608ec11f85a50cfe1a4c3c2873a860f00d4183875d058a19da183c0350d5e031405e83470d461c0c18386b08da721ac07481a10da51f761a483450cd61d9448f856d018a1f744358737073e00240d086d310ad06460c881830011271636980e501d603044e249f591da19aa4eac18d0e09247e1e686a884c31d443e482608e0712bc38148958cd60b14161891f0cfd0c1e24a84c70ae20c1c44a49cb8436132c44a85350aee05dc4a841a984fe02f4349886313ae06a24dcc6d3006a241c07580e900aa01bc1c589b9001106a613f80c1017a1a4c43187770352002207cc0f900a9)) (q (ReplayFast.packedGroup 6 0x1cc2121c0291265078e0ce8242830716ec3a3410b849225f438282e10216060c42540a5814a099a0ebc1e303fe075a299c31b062a0b9c41345198f760d8a286c09702310c8e206832311e9138e01a84a7037d0fa62568812825f0fa409744bd80c608fc2bb8648804f063c0134485894a0f9c4814483873e02fc1e241658b4e05942bd865289030c6c18981590e610dde19e86c506ed03fe07b8117107e03fa23fc581116d11e602d84ad0f661cba234c1670f3d024604886b488bb15dc456445589521f0a219c3dd0cd1107e038829e860b159c1824415839a192c0f943e38012093413141d383a60a721e3c35d06c213c21e1c57f0b2d07ee2cf853303f60b521adc19d12cd034606880e685fb068c4f542ad824a033a139c18d0956070a05dc15b0d9602ea0cdc5670b0a066c328426f834a240c2a7848c82e7135c470413f84a6217a048c13f04e60ab42de86ab0122132434489f30f0215e4208826f05f9024615682730b7a1aac264813f02c61a9c15680d301221a4c15583c281230e5c2b281850d8615e44cd817306b6029404886e10012154c492845d13f50f0e35385610ced0d6e36f835a82e709244018553054605cc2ac4273827e0ab40b186a70af2099628c89d882ab1ed40aa4243830206ea0b2c97113b104fe0b2813f0cfd059613985790b1604140b1830301a61a9c33f89b307860aec15486890d26028c124824312ea1dec13281648787058c35385790b7a1bda1bec0090eb61b921b9c46507610996079826482c700040b186b485a71b0c33d42d18d8619b213dc27b10ce19e213dc2c1057619ba132c11700be044a0b1c2ad02c60af413d867682c724ec156868906fa0b4c264867705561a4c160867f030a0924132816300021f7c1b986c3074a034c2b282d10f0e08b401983c309da0d8c1ce842b121e0f1c2c885af129211fc24181bc878f243432f80a9052a21221e1c185049209942ca89950b5a02a41cf806f0e2d0b461dc82d30cee0aac3498249086a0b421bec2ad04f7000413d89ba85fb175c1b182fd0012061c3be43738b761c6a1adc39d08560f0a198c38d0f410c863448677048e1dba184c17908d10c16179828085ff1374254852885df1d2c273875485a719dc35582c10b7a26f2006c00d0d550b4600087df074a034c3498935053a0f8c36f85bb0d5219dc2b282c10cfe07340e3818504ca01c405481a7003a003c2dc850d07b61a843c68341094e0fac1a9836306ce0da42cc420b897a082c286427b8b7a261a137c42b122909b62bc85850d290986488867e84bf000435a41a787d21bea0cdc7bf0b6106660788676832f161435a419189b616520bac19b02e9060e2c3825e828b161c45540ff822e044c022803f0ef102562f2846e80471c4438f8023012a22fa011c6710d7a1c12000c2ad00020e942c5859d0606008c2058653080226cc3b680ff0cfe13642ca85d3057a1a241558693039a08bc4cc40ff80020ab401183a50b160b044d9404d84da09bc0cc81970bb9008e156800101fe1674181804d032219fc14680ff0002008c02686ab07a61aa4181859d055a064433f8561027f0b0433b404d828a000407f859d060604fc34482bd0cee0aec33f804d13e504fe156800101fe069c2cc81450b3a0c0c130867705820aac33f869309b213b41b1813f0c9a00140c181c910ba0bfc02882230e65098647b86f907361afa12ec9970d5d05161568001074a162c07f859d0606098433b89b3028a09ec33f89a51036174c2c7876d0646011412e41a985521a4a0a2c00104c219dc0d4868904f619fc0a289f284f706a414642618ee20b044d641918322206a0d4c2190001069e20081918a9218543b640018d4e008c4dd86a700021ac413d82ac809b100c2eb85e90ffa1fbc195804d0011051620181a70bae0bbc2f48145035104fe09f839b0ab2064440141fd833a002208ec3af06460d8a07fc11d0d1227cc2ce83030046034c15681fd023a098407f82d10cfe15fc40d86890b160e9415e89b285a30474146c2bb0d1103fe2bf839708021bcc2cc83af11860db448d8919084203fc48a80a6823b1a8401189cd055a07f41dc802301a609ec35880010d4e1194200813f075e047444987b708ae1ed43d784210c2e0a2636f865484d71d4433f411d83fa0ee4156827b0d62000423286a70df219dc20083af12360db42cc857f023909864f180228487028c121811301e61afa12fc4b90545091612b80088487092436841a98bae04642f786a2834f06a42eb840d008a0cc40d3421f8d4e086612386e883fb279c01141a9849e211c4b98362834f0024047894e809b0c14026415589ba11b209fc8c30dd504ee22a897681af006419c836d03e103560458a0c80b70ca4256873910b622e201cc57f0b31008e02d80390cd6008c34482bb057a19fc43d86768193026c35240b5803e002204fc9bf0d4d00e601c86b280ff1abc14481fd006a1abc1628289034a01fc0fe80dd10d501fe35784a5051207f40728029018a02f41a181a70011016e13086a68073008c15f8688804b026c012402384b2008c2ce8303007219ac353868f013a156c05d805b0d6610042e8405b8cd6096401186a7013a138a01cc259004619ac21986a68047167401185570ab61a2433583c70d5e1f8c3474023912a1acc3b28001001b09ec35840018002) (ReplayFast.packedGroup 6 0x15aa300c3cd0d4d17f612982510ad703640ac88b301d503662e988290aa2094c1288601016a03642fe801b01d50366062856b02ba03641d9869c8e2f056c0a480548e27025c415469b844e1b2a20fc073083d063e0c7869a88df114c23741918b920642376c5cb0dd91bfe11b86ff0b9a0c4a37fc5cd0dfd1a7e0d2869e81f3095c07c864a846308c401e81f684e3018c138471185ba1f044d187148e1712b439c46ed8dfe1be233cc56d105220e44b240a58dda1c7c35f80a50011080610081aa8113022405e867881df02f404380e301de0152382c4010b2511b623683650a511c0617380c704fd147e211851e8ddf091c380405780ae01322e7c7910dde22220ebc57f0b9d048e1248313062a209c3bd81230b0e0a6c382871f03ad1bfe414815f0a651be618983150296209a372c1f703de017c3ac46e38296057c02a46dd8666229235cc38906ad064619981908cc312bc36e45ab806606f2296c5310b5614b22e7c5cf0b2d14fe1cc83f50d71133e27e84ce8a3f158c33044d980ba06e21bfc569072e1b920e5c1cb09b207ba041c0830d4d0cce1bf83330afe0624349867f055e1a221bfc18d06650dae2e586e286671be43ef857d0a8e1d3c37f89190eda1ac4239846f0fb20b0c3f2836b0666124c1bf859a88bb0f6c335437f868a1a842bf86930af215f429f85490b960f44354837f0d1e07741df82e708610dfe1bf84f708ba199431b851f042a07dc32246ff8fbe1bee00086988df3152c3f38688814f041405343ed87160d421f5c3eb07da154a37bc38b02be1132379c18d0fed1bae1cb89588dd306342d2449f893e114c3c946e586820efa371c4050b351b7e20084450712136c291888d0a8616ba36ec3890a611b4e22d819f0da11b0e21385ae823b0474355c4010b2d157e0ae844e809b157c026415586ba055208dc55b023514360a7850c8613132c184419b85e6066a33ac4af0d8516de0ac85b688bb156c22e42ff870e0bfa05dc051017518f6255863c8b9f100433a45bb8b9216ea21ac4350b9d058621a81608bab10d42ea4391886a0e421c9c435072510c621a8430889b11343554447888e1aaa225c44b0d55112622486aa888b1114355444f889e1aaa0adc15b0d55057e0af86aa82930524355414b82961aaa210c4210d550fe61fc86aa87ef0fdc35543f587ea1aaa21fc43f0d550e3e1c786aa87170e2c355438987121aaa21ec43d0d5510a621486aa884b1094355442388461aaa213c4270d5510ee21d86aa880f101c3554405880a1aaa1c2c3850d5517062e086aa8807100c355415182a21aaa204c4090d5517362e686aa8803100435545c78b8e1aaa2dec5bd0d5517162e286aa82af055c35545cb8b961aaa2ddc5bb0d81174627385d0823b15242bd857d02391b462b4834109191b360c482c28d8b209c18c46c3846e2022360c25f0d310246000809086970d2c1d946bd86521bfa31dc6cb03421f4439345758c7615d235dc147120d1ade2b4834111b51abe05e836e8d4b00bc3ab41f182d607c2351c2531339135e0e684d703e91a7e162856e895312a439c424b849605fc131469b895a1f3a34ac159103d19ee11b84808bcb129c2f24679848e1c9c3a986cb10521fec070456b894e00d42b54485834a08dc40788290909016e194805b0f2e06040c7834700120e5c04583b28ce3115c004466d88a6154a334c3410905198627f85ae823b194c08e465f816a2072328c4d50f4d14ae25285c9046e134427e852a875715442a183ab0ca203ac0178829107519462a185510d960564172883a8c9b116c16282510aa504960988125062d192e398829e8c7721b424246238616209c060827e8c43007407540f186220a7c078882689c7069427141cf8a6e12040a385e282eb09540e781748b6f08d42db45ed800e07242eb880686cf0dc42f64299872e15a42a9429786da0eda0f2c19f091504261b38371008603c408485e3109e07dc36081c705320a5c0f2805488ef12bc1c688fa842311dc108420b88ee082a17ec2fd0d5d11a623486ae85870b0c35744e389c61aba242c4850d5d09be13786ae85df0bbc357461f8f621aba30bc9530d5d0e0e23b83828c2b240c357460b8e761aba304c8010d5d0cde19b86ae8be717cc3574287850e1aba303c6e30d5d0f9e1f386ae8c03219435745fd8c761aba2f8c75d0d5d0a8615086ae8ad715ac35745ef8f8e1aba261c4c30d5d179e4b586ae8bcb1b7435745e191a21aba2eec7db0d5d176e3f986ae8bb3240435745d391821aba2e8c8990d5d16b62ec86ae8b4f1ea435745a58f721aba2d0c7430d5d068e0d186ae833f067c357434186821aba280c5010d5d142628486ae8a0b141435744fd89fa1aba22dc45b0d5d06960d286ae8ac7158c35745698ad21aba252c4a50d5d128625086ae894f129c357449f893e1aba251c4a30d5d167e23b86cc835711dc0d5449189221aba245c48b0d5d122624486ae891b12343574487890e1aba27fc4ff0d5d116622c86ae88a7114c357434788ee0d1a258c47709610d1623b83448aeb1aec357449d893a1aba267c4cf0a5105ee1158316810302040bd456189260c7419c8463094e1c4a289c481062a08d439842118422144a2abc035018a208439386ca8aab159c2bc82e90b7e16ca29dc2dd049e0a7229cc14f105514de18d83150462)))) (q (q (q (ReplayFast.packedGroup 6 0x25040608228813712bc06240698d5a19fc008869900021ad403480898eae08e41c7808880d30654011833d0c6618a412388bb04ee1a24014809b02f20c7c3534041808201a2087c54f031e22ea034c4ab0276004434c80010d6a159c351891d001200a4106404189561a4c008869900021ad40878757008200bc11c827904e61a2407480690a5a136c2f9410f8a9e094c45d8277123a00a4238801d01cd010625580110d32000435a85670eae0a0c0178239017a24740e1403b8d62004434c80010d6a159c01183b9049e0dbc4b086af060a01043ab80c1033a06940148239068e007c35080ef0d6a0bcc2c286b10ace262c1c7815b0b66066c036803b034d03be1dc8347105902ee1c685a88043001c33f80110d32000435a80230772086c01081770176093c357830500821afc48e8195034a06c434486ad068e12544ad84cb0c560ddc32186a106f216a205dc0070cfe00440d48698813f23744f6406b87661a9a010c007004219fc00886990352010645d80110d32000435a86af03fa0c12010c515000e004434c80010d6a00a401080410eae02ec2a8806b0d4e027c13b809a813f00a40df80cd0961010601183b9000e00841a186a1105a0102035c023004226fa020c15b000e0084350802901d6008c00283cd050d0086014867f00221a6400086b500460ee42718347004201043ab815b0c420fb2020c247049e00f63448025855e1a4a010c0110d32000435a80210eae091c12787688043008c1dc84e3068e00a44f6832b11e60092003c00700d601040048029030e07fc04f871701de03541958905004200f402a40ef93da008a020c04100460ee4008869900021ad42b386a3034a0d1c03582530eae282c0ad404180221a6400086b50ace1abc129875700d601a401183b90d4606941a3822d005e0d441ab872903e206c4020406b800e004434c80010d6a01ac12980bd0faa1d5a003c0110d32000435a82510d4a001a035c00900d6002404fc6a100460ee40088699068600a4416809e80d700a40c381ff1386008c1dc818709c60d1c014806b01de00944f64007800e09440ce87850ead027e04f815b02920004087876310461ad204fc09f01d2043e05e80c100aa0d6c4eb81fe81770694162802307721d5c411854f04fe0bf43d6409f809e0d6c116802301d602ec0c481c3095a035404f40bb817602f4027835b021e06944e9410f817602f4027835b001203be116893f007a03bc036408982b600bc03680eb0112043c22740ef8716059a071c5510a8620ea062c0350d71007e23b801f060d026e04d80e6817700bc0ad80e880471aa447680230ada0314008868700c602ec34887d706de258410540bb804615b4062873700220a44157867301c619f2011c56d018a1cdc011829105560aa405d892d01c61da205dc8e305a1008e06280230176000435a836f05a502ee2b680c50e6e02ec342876910e6038e07788e5001102ee062836f01760af4000868c817715b406287d705e2258402a802f06de1cdc07180630175038e33789f701c5008e2b680c50e6e077c16080230ed209ec4b0873d13ee038c02a420d837e06e42b38239041a149429388230a9616c20f8c00312160cea020c35f06da01040f841e38b0a0bcc127829d053e069c0f1406b924e01ac49b420b85e2015401780ba81df094c22f839f034203ba05dc0bb01d107fe111892283c7082c2b385b9102e16040b541d98472056c1c780d882d300a449e413b84a206740c0886103c607fc114822f018209fc178813b03b1059e1c784b081b3005c327408990aa113a008c0110d4205a40a7871302d2036413a86bf0d122474356808908a2004435085570d521a9c1ca83a313ee059c0be86750cfe1ac44ad862707560ba416e86b5097a1a4a1d5c169074627dc00886a10aae1aa41d5872c874705a400885390d4105a606c82750d7e1a2433b816906c30ac4349416984ea03640b480b500120d8400d83a310a225821b0c0d904ea0b7435f80110d42155c35480350d4e20dc23483cb06c111a639386cb01c10eae4f6836182ba0d820b4c24f05ba036413a81690f8a1cb213ac0110d4202f439386cb1061004600880c504e9004600883ab02ba0fce1e886a8802309d405e834901b2004401780db105222ec3548009107606042a189430c010eae1d5808906920d1441643ab81d609d4060882706c209e40e086ff01b2006c13a80bd06920224004818109610d860608827062109d639386cb01d203640d7802f105209fa06cc0d90a661a6c31d40d981b20d840d0819d0d960e8c1d586a904ea11a42e242758d6a0d840ca819d03420e8c06c86cb07561aa40448347097617342e5828713ee1acc358867707e60f3413a86a10d5a00d4394827d01d112ee1b0819d03420e8c06c86cb07561aa4234c3cb050d0eae06287d50cf10e8e36586950f5a03921b0c623037200bc414863b062106de2e686b081b303640db81b90c7609dc074428781aa1a9a0dbc0d90d76209a06cc25304a22422044c1a5050e02240dc8029005e22ec2e94089850e022401781b707ce174a044c0d901121afa06cc0d900a20a1c2ba869f034a0b142fe861508be0a1417480bd0ad6116c234850f06c212d425d83a307561a7634486930be70acc35943ab858a17cc1d5859887470e8c326456b834a17f41628285017a) (ReplayFast.packedGroup 6 0x482055c5cb0b35022628e80890a3502a6199866c811b14ec127830f11fa081c3884041872e0102044c059044101ee2e586aa80d3129c36940418682168436b81330861008e1fd857d07322232007c021000f01ec0c2867f00d2003c0d080070dc609640118041011901ee443802080bb132433540078042001c10c803b935e19aa010c00f034201a40118021000e19ac01d82e90b86017435483d30b8a02aa02ec56705d204fc34481a102520c4435988fd03c6272201dc0070042008c034800f00ba1a9c335807b015212ac05a8089017a00ec0ee86790a9e1eca05ec4ab004e077401d40898cd6017405480b50d4220a41ee8088816b12ac02e86a7065202d44148033071a0d6205ac19d124e002402e86a7065206840ee834708ee21f42a084a9035e1bf2055c6e3063102a634486a7033a068437f809b0d6614444ff88fd06220b9c414844100660e3406c86cf032501ee0038021004601a4007805d0d4e068433580a90d6602ac376807b100a0c4405e80b50d12003c0d0806911fa19dc37680210046067406086a9018a093c1b040c58ada061c33c805f0462084c2c783830aa5030600383d30cd502f62a8854307360e5c15682828157068402e80a90d4e01ec49780aa816b077426440ab8cfe1a24163867681531a2405482dd125e27fa054c9c90d11017634481a10cd6017435983d90dc60acc046c7f90621017605a866a801f01a4003866b001e0174353808d015202d405540bb8312136410940b587b21bb2055c2dd0d3902a6335829305010236007805d0d12001c35380230cd624ec45d824f0d2600b40dc81870c890176007806900460084003808d0d6602a413f80ab016a094c12888bb0176032c32f805d0622103c0b084008177094c13f82ad062102d633c86a90cd60f4c37640ab8cd602a435980ab017600cc0dc80b5050215b426440b58aa2094c12888bb016a22f205dc6b3009e09fc35080bb017a0a042a888bb03b6006c29e40bd8a8615b444880cf0006250a05dc0ab01760a042b683f28177094c45d891d03b502ae0af85cb063102a6359807b013716ec0b2407b8d120b74349823f05d21ad42bb8829059e1acc1d286b100f6199c302809b0cfe0ac433b89b302a600fc08c80a90bd203b40be81c48153103c0a9868a81370b74012408d801e1a240348007011a0b744e4408d8d122724127856f0e2a191a044c5cd09560e3c2978531096a084203dc2cf05d2222435a406b85921a22007c21f001e1afc3f086a9000e0f3c335400f848e008c00381b90e3a098c03586a70cd6023400784430151008e003866b0046022435082150042001c11b822b104e089c11a86b10cfe026c05d8195033a06cc0d681b5110e1a2406086ad021e02f4004887d018e15042a1873f0e16139c48c84d5009203ec03d80ab0dea050c08a40c180c61e0c4ad86b50c4e16fc2bc86310e6a13d423d40bd85ce1cac0878333065a0fa40c7834706a6139c48c85410a9a0e4c212828307ee04ac1f740bb800e008404486a10136209c173822b0cfe08dc3588235042a1c0413f81330256155435a89830d121e0c35684ad021e0ccc48e894b037e1cfc01684d50012218432587e8813719ac04d86b5104e089c115823701761e241b782470d021a4a05dc2e7019604cc354882507a6171204dc82705ce08ac33f8237044e0854335809b0e5a09fc0d680bd0d5a1cac05d86a8817b1ac43c188870d1102ee173810f0506150438589e081371acc11b86b1045619fc41382e7042a031c065812b068e026c0ce81ad04ee09f400488f90d5a24dc1f4836909e625a404fc2b70d25026e063867f0d62027c356891d0135027e3c189830d11026e256810f037e252c01685410e7e00242388861064a12e42794089800e01a404d8689045619fc413866b0112093c012408985ce022204dc069104e0b9c003866b048e022642989e480d715642ff4069800e0196011866a8043001c33580210047024434c4021800e008c01086a080bb22ec312801b0a2d008e16281a50986129c35480230c2a09bc2a888bb005a23c4477866b13c20d2c1ac402385ce20a4413880c8043001c02e8021004619fc10c869f0079017600389d10cd5010615a8320804701044148615117608ac0d281870372003c28a8023069a154425386a10cd60f6c03540418a2a008c250822b058a069402882d911760a1414082e900821f84004878502fa116c42c806100ba0194287849107760ef40fb883500d224942c7859100ff0fac1f7406989de10d41b884468083145401184a70077279c335402384560b140d2893907ce07043f0828110520ba417280330686123424584590a1d008635880070cd6024434c84850d420f7437f400780421ac403f800700221a64010803b0d62000435a802307720d1c020806901121a8401a84af018a068404d80bb009e0bec3ab80e3013e22ea05dc4af04520c1c02a80bb0e41026e01086b101121a8425780c50342001c01d802307720d1c02080110d32000435a85670dde091c22082190452015435f818b071a11dc05e89310a5a0a0a044c007004201a4077802280d31ac401d802307720d1c02080110d32000435a898b01361a84034808900221a6400086b50ace152c45d8029041a0764411827f0b62030428140c580221a6400086b50d921d5c41188bb04fe)) (q (ReplayFast.packedGroup 6 0x17a407f414d8db2050635381630cd5013e4ee82bd0cee0a9c15d8141009e00fc349814d033a222c1088186829b0af433b8141029a0aec01f89dd054e1a4c209857f03a1050615381410d25098e2de86b482830af433b82bb02820994131820684cb0af433b89dd0afe0aec13280f703a1099615e8677028227743b982638f0e097a12ec5cb11a5094636580d50ffd05561af8154847700d440c8827028e08ea127c295027d08c62e086b4845f109c35a42298a961fd20f3c0750239075e15b82b301a21a22012c0250a51034613581d68057002401580d083af1f240eb4119823219da084c0d3021227fa0f2c2a50d2506be1fe867682d706bc03a816b02390786210828907dd025e2e3809707ee234a097c61703ca15a41a14097825e025c36041838e2e1ffa097c5c7025e13442bd81eb0d4e08dc0c186a107b619ac0eec15d0635060e11b8660825f245c1b58362812f025c0978405030504be0ee8363012e0fdc0c140978af2171c48b842307ee1b7c04b84450d4e1a8429183cd025d07762bc85c712e104be2e38579025e1aa20a0c255048a0504114415180c6156c341413f842204fc08e4141828209440a8814f049207743444151829e1a640a881e101a60aec3a441e18a9607840e8c1e706c505460a081d10a96153c11784bf029e09240a8888b051a1a620a8c14103a2053411886b50f0e05442a2822f08fe152c2a784bf029e09241274251808604fc0f8424f8baa056c123c68904670b243594231829e1bea117c141029e141c360422d8e620a6a078c34f06ae03c4490422b8a3e1ad210fc035101207fc0d1821f001108a60498a02844b00bc0378466844701d418d411f823e0222064c3330191000e15d80028383070419682a084430ca43a08478838315a40e04003858e000c33b421f8d9601ba0f9c4030ced055e0ab867683d7172c38241df872e16820e0c0690cd2002204cc099140506ce28081290b59042616482b30cd61a4c0a781d9038227dc0d980090086044407b810906c6056c0f941b384ae03cc0a28111007e011439881b306c507060ec89f7102207aa051c0a30381007e027833108ee007c498412b825619fa00ac0150cfd05a60b4867e8083077c02040bb817619fa001c1df0005032e0ef80ca843b099433f421b912e19fa0e5c1cb0cfd0866372867e842b135c33f41cf839e19fa109c5ed0cfd08463bb867e841b1b3433f420b8be219fa103c8450cfd07fe304867e83fb097433f410b83be042a0fbc5e70cfd05ee0bd867e83eb14dc33f4109821219fa0f9c4150cfd03fe07f867e83e3223c33f41ef924a19fa0b9c1730cfd07b631e867e828b051433f40d781ae19fa0f5c5a30cfd07a6305867e83cf104433f41e391fe19fa0f0c74d0cfd07760ef876083b7177433f41d98bae19fa0ebc9890cfd07564ca867e83a7217433f41cd900a19fa0e4c7070cfd071e2f1867e838b220c33f41bf90f219fa0ddc6590cfd06d640a867e8367210433f41b18f3619fa0d7c70f0cfd06b60ef8720807f00fc33f41a983ce19fa0d3c1e90cfd0696112867e8097077c025419d839a19fa0cdc1df09e5064e0f5867e8087010c33f418b839219fa024c1df009106260fa867e830f07cc33f4045808a19fa0c2c4eb0cfd05f6276867e82cf07bc33f416183ee19fa0adc4d30cfd0526274867e827f061c33f413b82fa19fa09cc1850cfd04be2b286c280af0b3c02b873082570ccc386405380a6051c3ff4129838e19fa063c3970daa230c00440b3818e120200ac1ed091e09c416780b313561d140ac8733005200540734121837206ec01a84b0823b07b433f410f8ad219a41a084a700d21e8c004406f81d201bc07541038a9a237435e40f1864e0a3a071c4dd08d9032627d867e816b137c33f408d8bb21b74426808c81471d9c0d5409787121704222408d86660cda02cc2330cfd01063df81d5040e1222018c41911bd00964a3839080071a9c001867f012e028c34c86a1006219ac020805913220092020c0bd0f3a0234207898f0efe0e5c020876d0c9a17a2046c66b0d520f4c05e4059804a15fc36c86a1017a1e7404d86b10d6a103c046868f00b21ab419487ab1231016603184f70f06256c228855d092a087410b81e10c4e18bc315837b0c62197405a86430fe207ec16a8497082e0162051c6a7081e028a04bc6a7081e025c051c6890fda228c37080a31299025e018802184b2008407140318d4e025c20780030d321a842868323019200c402440ad802a02b202cc4f7067e184c30880f10f22147402c837b0bbe0b6c44040f1898a133446388df0c31000e00186a6811b023416e824f01e1038e12c807b92ae19aa001c0e3081e01ec00187ef0db103ee0d181b88007103c07d80031126040c30d87b48207103c449851881f7103c14b400381f617241e3840f09e20edc1a480fb0b1e103c00c83390232045c001814311fa040c467897881f7103c466407b80f6025c077c3dd0cd503b6007868e81c701ec07180970865038e03d840f07620e5c34b407b8d3204142e5815700f6075c2a4857b0afa0d8c207859b0f160ed41ba844b011e04bc08a40d98b0e09540e940cb8a8e11642ca898d09e1031e34d8512818b209c40440c18346202205ac13905b602d2020c3970d6e186c02040bd8b960472020c569008102d605b811b083a) (ReplayFast.packedGroup 6 0x247c3e480e5013202fc004400d8036003435940218d4e0f4c1b9401b80360084140408586360c4c0a98730804323b400dc06b0d66013c0008699004a1acc35686b1012e1a24093804f00021a641eb86a1010a05e40768021079617d435485fb050612bc11b85c9009e02cc01a867504761a4c0d6819500360902012c6b1004a1a9a093c6890466013c00086990d6208dc04b85c905b2059401d40678d52119435b404f824e019c13b804e824f019c093822880cf1a240ac82cb00cd0496083829a814302840044067824e02440ac82b30d2609cc09286630286054c02a81990252095c14d813f0011018609d80d480bf04e403a81cd063609cc13d806700be01840f384b902d50876253881882b305643598127012209b43ef821c82b31acc0ac803b009d0566093809104da088c0e6815904f50a1e03a82d885070f64335422584da1aca07dc53d140a014c075882701f61b2a093c1270449090e0a182ec818300d4253882b120a209c0604225848e1a24163809104da090c11a882704f6050c1124127824e013c140c66b04ef02944d7424386260c6c0a9827a81070b1c344407b8d1203b403d808308f9070e502853d038508961368314840b00440ac822481c309743ef826d046a209c13d80e0824f02440698749058e049c35982c90dcd049e0a7826d062a0a0c16c409181221a62070c2770525028e098812701c1024e3ca80a28123024c16080908127002c16a40878126021c00440918d3202441218698819f05840b3803f0086167c4d3404f809e033c144829f04f61f7c1448315040a0a3c21e859684e30b3c44d8118845f278435440cf819e1aca0eec3671189033e0278289019e07741478205862a0c4c0a5820483bb013c144829f04f5048e144827d104e0772067c0cf009e08bc15b82890d26048c035422f809e033c14481cc819f013c139869304f6057c067822f05121aa41e783d50d421a9c1c5844f057207ca067c28d009e0a24140804f051a033c117828704f5033e1448271019e1b12143c15f044a19aa140c6c502ba19aa12fc26b04be0a1c14842538716157a011c22f04ba055c14486f7089a112413d8385055a008c149422981a219aa027c1630452013a0b1c95d00c9013e34c86a702c6013c3a4424384a619aa0ccc19904860152129c0d105c508e63af882a84531f7c13186aa83430a1c25f4125832e0952067c2710512004411c814b0dc6068439382810452094c092822f019d0bf613a8716827f041c09f42fb896e12d42ed425584aa062a082c17d02090bde07b82cf022a1cc417ac1a905350bce15e859a821715fc1e1810b0f490abe11b82ae85e30aa4022811885db054c02a41a586260c540d286e2853f057c46b4283846a09ea13fc871022106660cb827f0331090e0cb8283048506660cc829e802f061c0b38017008d03be07786a085d7114c135846f03360a1c12f82e7890e0b9c1a1429d8086024c08c424382520a72100c00511e2080412140c181821b2a174c10f02650236417808c85cf08bc12e829485cb08bc12e86d685c7013c34442dd85961a2216ac689009e1a62169c93b0cd50abe0ab831a84f709f413d8054845708c4078822b06c5049611c8271052503c6132802384be0d8a00fc023003e0d04078401f803e15a4078c025024902361a7892106ad007e078808d0b9215f42cb83df07c2009401184550346007c1e4812592de025a00fc237003e049402a40f1811a17242be8595004a008c22a84a30916148c078408d80461724046857b12e102361b1838709c20b52012c5c902c9008e169852b0ca617240128023122e0d8c16a859306ca1faa012c0970666023426d849d05de13f4012402188fa0abc01042d9829e0c6a16ac4a50fa50b4e35086a707ae025a010c5c90d2619ec01042d184ba08bc36d42cf807e0452162c75f03e60ec2151c75f0efd077e263858d092a10e428d411f89ee195c32d86310cba18dc27c889d023e14820c5c18b042603dc1514133872e077c1bf86b70266186c15042bf878a04cc150414581e60512036c38b00d904160228160815f0414057404b820a012a023c105008d040608281008223044433b4115822a19da08bc1170ced044e0898676857b102433b42bb880e19da156c3f90ced050e0a18676807f00fc33b4043808619da049c0930ced0286050867682a7054c33b414f829e19da155c40f0ced021e0438676811f023c33b4045808a19da154c40d0ced03de07b8676821b043433b4107820e19da07ac0f50ced03ce0798676854f167421a42a58b3a0c02150c59d08610a5e2ce850e852b16bc35a42938b661ad2148c5b10d690a3e2da86b4851b10a435a42898b8a1ad2143c5050d690a1628386b485070bd435a427f85ee1ad213ec2ed0d6909ee17586b484f310ac35a4277885e1ad213ac5090d6909ce17186b484e30ba435a426f89fe1ad2136c5bf0d6909ae2b186b484cb160c35a425f8b021ad212ec5650d6908e62b386b4803f08e400f422188c2158205dc0750175086e185898082370b6c08d42198b121b1a0f3c13903cd084e12a821284231274267406780ce08620e8c57b03a107661fb825c83a313544e74103820608820a6c4230d690506048866a81ff102c10d404f84be013c4ee82bd0cee0afc15382bb04da0534445817d06c60ffc0a0869303b2))) (q (q (ReplayFast.packedGroup 6 0x198c32a86eb026a0d74150404d80d21324052868900d2034c02780210d6604cc28840218596004e02786fb001e1a3c06b8059011a003405880f3020a0084260804f00d20294009868900ce013c16b823f00d21ab444485cf0cce0e042fc860301020132033c00d00b20234058804f01ae03cc03480a5002602e415580d30156019c35083dd00d104160278069014a004c356849509361a8434780b905d21aa2010c06900b2035c006808d055602ac2cc876d00ea041409d80a1004102c61558693016215fc01c825503de028417b80f7061a0bd408b40f380d2003400a86b10556071202cc00f00b1034601f8160810b1cc4170813080b31acc347800d011a02943448303010a034435889c900b2032c05080f30286054c06c80550e62139409480f7053503ce02c804301da056c0ce8187007e043411640d1809e13dc3568495098e11440348571001a047c2c681df0c7e197421b889c810b003404680a50d12021435889c900b207dc0fe80a101a203b602182f1035e0d8a042c085011903a61e98068810b029434489c9001a01d40348515009e0a9c04240d98286054c0e3873100aa04a4092818681af035c335808d029e0034034804f04521acc34482870cc60a9c4e4875f029e010c39881af007e13940dd811081af19ac04682ab001a053c3af8119053a0bc43b6859903de06a40c981a70f76049c06b40d18286054c02a8731036502ae1d2808d802a01a606c80690d4d021e4e4815d0cc601d400780cb05be1cc40438183007e09fc3a94069801a01a40688689009e000434c808d02ba07d403a80e90cc61acc39882cb007e032c2db8087087e010a046c693001a01a40688689009e000434c815d01d217ca034c0ed0216162c06c800d009e000434c80ab027e03cc2e68993036e156c134866b0ae21ab41698109045e163432b865d00d2114424a811e80d3003402780d900021a6403a80cb02ae129c1a08069008610fc046410985a60034055804f00021a640798075019604fc0848689047a042c2c585cd132606dc2ad82690cd615c40ab86ad07e2010c1e783a9074e1aa40a286271352003402784a70d6e15341cf815903aa00220a2c04f0d5a1974324845100d30d042b488db0a9a0e7c034801d803a0022084c157049222d402182bb055a0d8c0a288be81e7042c34981090156002a021c1190226011402180f301ee0d8c0758008827f013c00086990156055c0068222826300fc167824f04e1042e006804f00021a6405586b30b960af40df40ab8156042c00682cb0e061a22085c693057202aa084c2b30d1102ae02780010d32003405580e90d6502ae006804f00021a640a586e302be071c35980ab07ee101408481ef002d042602780010d32172c0068209034902ae02780010d32003435980ab111605f42e5876a820301d410e4089801a013c356845109ee13e404440eb8b0e084a00cc00d075e077400c8188813301d404c40e98b96088a06cc04f0002003406c86990d66172c20081be81b31a64052800d00ea1a2416582b303e6055c349809981960264050c08f0141032e12a81b50b12161c022836281330464089804301e60022048c833057e0efa00ac015007501ee02a801f82520a6a00ac04f002a000434c800d0b160344344804f003e1454153806385960a1a00fc00d01a21a2434c81090d61006e0cf81b0802b27bc35386a101a60f2c00a84a700361aa200ac3cb0d42013c0008699001a007c00a80630d510056008800d00ea14540688689009e1ab40bb80ed024206542cf88690c72180c12d801480c700d402780010d320244006801f00f603443448063012e130435982b10d2615fc04c80530d2a039c02a8731017e04a414d859907ca040204cc1cf00ea0754057841f061a01ba04bc6ad08a2013c27b89290a6a189c31586310cba190c3f881f900621e4419f837b07020262048c6990022003403a804f029e0a1c33186a1006a03ac07481310d66021c09d81b1020a086c0b6876d03160a9203dc00d003e1ab4249849500ea05a410f86a0803f1ac435986a1001e016425785c9003e00d4049831280d3129c1a080690bca0d541cf802d805a002201ec98509660362006c03d0196003201ec00d0d660e9405280030d11003600682cd001a024435086a7009e000434c845d07ae055c1648689040605fc04b400d8d66024435086a70216003412c83db0e91003602780010d32172c00786a701221a8400686ad0d1205e4184862f0bf201ec059803c82171a9c4fe809181220b3408580a5027d05961e981330d51042e02786b300021a64353813f04b21d241ec85cb0df2042c34982b5012104fe041809180160242065c0a500d50246035804f00021a6404880cb017a1aca065c04f00021a6435980910b960bcc15e86a702ae003428a86ad0016003c3448179027e19ac03d85f70c5a256c25380cb13d205662ed82fb0da2083c14b413f8d32094c39188308123002c3448091074a000c35940678d52019c3bf41278cd6053c11c4091801626bc1a48127094e0242093c6ad0d1205e4031804f001a132c2ae84f712521e0c1c0837b0c4e085c318865d0fe200c44408099067e106c0fd82db01d9026630786130c1a177c2b9841d113902464b7801b868219ac02780010d3208ec01a8718801b1ac400682cd003602442e682ae812f) (ReplayFast.packedGroup 6 0x5e0018025035616ac0de80f900590036095802500ce00aa001c00f001a0184001801904c6042c00b8026801b01840018019001a0192001c16300c20064020801900c21acc001815d0512048c18a400380061a9c335893b0d120064030804b0596008a025c003045e19aa00cc0610df60064019c5cb02160764013c0a50b29006600c80e900a1006600c86b30d120b2408d811e80331acc34486fb00c2091c16582ad13921a241658019023d005e131826b02160fdc0a6844905fa0a52006c077002e098c135810b0006036c074800d01a61b8c03f827d04f6209c0198069012a02041b183f7029a009c00483a100f202a2019c0f3009600cc036407f84c609ac085829304be05341b1406980d2026a03dc06f015d01de2e5810b057a165a02fc5cb0241010602080e901b600c403f836d00ee0a2402f81350e4a01ec0cd407784de1294118807707120304080822a80f709ec12f407780ee036c137823101c603c203bc26b01b609bc11882e680c70ab400c406180061a9c1e583d90d520f5c335813b0d410146046861d0e3e093404e8008805700ac028400d84d609d400640418062037a00dc589073a22140a380c3085a03f409b401981ee0bdc002c15302861cc403d400380320014344801b074a000a01cc2ab0545006e0928004802b0aac064400d83460392002c01b0d66027c00d8005002a065c13580db01d20224006806300d20df200ac19704d609bc252800d81b6121c00681030112185c00a834280371acc00d869303ae003200dc00504d6036c0748089025607f408a8219001100561228298801b003c00a800d0d660194112801b11b2029200dc10b01d2034c090826b01b6035c3d280410216036c4af81a106c5005e1368120802b001408586fb0cd6006c200801703d61a84052801513c9006e002866b0a2205943354017821a0414075808106c500561cc81e0801b162c07a800c802700e4358400d825600340028015019a09ac06d80e90112258c03f819f00c2267c004801306860b4407880770aa5004e074826b01b6004c0318486802b003400280cd04d6036c074808912c604540cf8265073200541fa814d00f20022006c01b001a0b24095400d819a03ba002c6fb0d66001400d800d0596005a031c0e901b6037c03f84b500c2066a006c00d000a006c15382c900c5045603f80b70161003600d82c900190016359800501eb0b2400d408f81ee0452002c6b30256006c16580cd001a023c00280e900ea02dc07a408f819a036c0748089011e002207ac0e9025e07fc1e08296811f023c08c80e9016e02c403a80db011206bc07a81130286054c01b8055034606f2000c201000104f6338800082770704000413585d60002099c1d1000104c64ea80008207040c000412b928a0002094c6510001049e0a48000824b07a400041218256000208fc20d0001046e13080008193032400041198416000205dc0bb0001045e48e8000821f142c00040a981520002086c49f0001042e199800081c7038c000410983220002082c53f00010406108800081f7085400040f3831e000202dc05b000103ae2e8800081d3128400040e58c0e000206fc2c30001036e229800081af169c00040d385de0002066c5a50001009e013800081830bfc00040b99152000205bc173000102d60f68000812b025400040b3819a0002058c7b5000102ae4758000814f1e3c00040a59232000204ec6410001026e4748000812f224c000408d8fce0002044c7b30001020626a800080ff11c4000407d88d60002034c1810001019e0c2800080c30cbc0004059866a000202bc4730001014623a8000809f115c000404d816a000201cc4ab000100c60c6800080570c940004025895a000200dc68900330064000809d08a612843d986f30496002200cc0010dd2000422984a10f6606344b1819f0ab20f8a00bc0010206114c25087b3058a005c2a1899f0686067c2f0401780021d7c0a7805301ca1ffc41380bf034617ba00ac265029a0fd41cc807e802700041358453093a055430f822a801b076c000c00f00d20054347801b009e1bec0558069001a01d4026809b000219ac00986a109620f4423281c301aa022c09d89c70396167c329801880270004335804d014a1a240098361001a013c37d80a50136006c0a8857f01fe005c102873103a60354015861b0391005e006804f0df615fc07f80b3069202ac012807500260ee401886270072194c1fd8591033a03ac00b805104a100e61cb88dd001a013c37d857f01fe00d403a86ad018e00e41d7876709820882018c6ad092a013c27b80690df6003403a86310cba1fc44348031067e06543088121113e05dc04b40018036013c0268069014a054406980e90d52015c349800101dd015e00982b10d1100061a48689051601a4009813d0d5a003402786fb0156009424a84f700ea00041dc80570bea17dc318865d0c6e1fc4018833f0c22227c044841d05b602dc08d85ea80af0e5c2bf80130d1201f414580d30d5a003402786fb0156009424a823d08a2020423e817703c6194c01c877f075e230c26080a7063a107c231896d00ad013605286890026008616586b280370294344802100d21acc026866b00361aa431a804f0df6003406080610201006e006804f0df601d40348397021e03ec06a801b0276072c06f80db0ca6)) (q (ReplayFast.packedGroup 5 0xb52001c1410d320006007800511da0004350866b0022000c33586a90002277a001c003000e00041a282e513a1001e347800b0012000c002800702621a4c018800d004e199431b849909821c7c04682670a9e093400e8056801b002c35981090d61002e005800502620be2005c00b0009001e00086a0800b00140038689001a020c006805f0041003603b86b3059201dc04386b2800f003c0028007001300cc359400780121a2400282cb056601ac349800700c6046a004c689000a0024165815680130004350866b13ca000c002868900020b2c00982b30d2601ac03a812b0012021406782ad02350026001800500020d1400482bb055a10ec1b18709040d002609580750196010c006811b03aa058400480450391004e16589c903e60b2404c400580021a841e880110026001400086a107ae1a9c001826d021600041a286a908ca097407086f10dae02cc2418279022e002409e80a502de154c2c980b9037205c432983ad01ba04cc14287fe8027004434480050d660b2c35982c9001e000c03a812b029e198c13d802f007e06e42cf811c800f03640bd8075025603443984005800a00044fe4005801e001400880010d421a9c1e880130d52119401c8007056a1a4a003c0150116035408b8007007a194a003c10b0b32025c00388e7046a00bc03e8766802b000c00083450efe014c34a8653012201542a2897a8027000c0858127002a03fc03a812b021e029c0b380470b3e02ea008c66b00021442002c6a70d1200840024007818e239c02781750162006c02a4005800a001c28a82a7050e053c3af82d9062a209c11a80a3025a00a4089811105520122003c0050d121ac400986b3000608dc0a7897f012600bc39889c8800b1a2400380210a2a0a9c35982c9139204ac03a800501960c5c050873101da00fc07d40058256090c002810703e1001e344802100261ac43448233000608dc000804d016a04ac0b0805902ce00fc2cf80370379000600b88ed002e00440018017003e057400c8007000201da00fc01711da005c0088689005625bc0018017006a0094003810b077208ec0118117029e1b2c0a380bf044e007c07382b10126167c038807303c900ae001805b002f001c00b8032803302f400340178076001c02e81290ca602aa003c0070d65000601280351056000403d4007800e005c098809e802f04e44438018800f0b74003400d802e162420f4007800e0032013c92b00050036359806b0d12003c00689c8804700d401286a900de045c11d401f804a0312003c00700330094028401781ee023c0568112801b009403a812b001a032c05b83630b1203dc00b82df003d) (ReplayFast.packedGroup 0 0x223b400140018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486831 : (runProg 6 (evenMask 217) (s2486831,get4 s2486831 0) p2486831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h122 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486831 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1161 71),Z2367,Z3577⟩,⟨Z454,(R Z1389 u92 92),Z2623,Z4015⟩,⟨(R Z647 u69 69),Z1605,Z2839,(R Z647 u69 69)⟩,⟨(R u84 Z894 84),Z2031,(R u121 Z3142 121),(R u84 Z894 84)⟩⟩,⟨⟨Z87,(R Z1203 u20 20),Z2409,Z3753⟩,⟨Z484,(R Z1497 u94 94),(R u84 Z2677 84),(R (R Z4111 u60 60) u124 124)⟩,⟨Z728,Z1729,(R Z2885 u64 64),Z728⟩,⟨(R u84 Z948 84),(R u121 Z2109 121),(R Z3233 u64 64),(R u84 Z948 84)⟩⟩,⟨⟨Z289,(R u57 Z1248 57),Z2476,Z3827⟩,⟨Z525,(R u30 Z1514 30),Z2753,Z525⟩,⟨Z785,Z1799,(R u121 Z2936 121),Z785⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2218 u108 108),Z3298,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2541,Z3882⟩,⟨(R Z593 u92 92),Z1582,Z2793,(R Z593 u92 92)⟩,⟨Z806,(R u101 Z1901 101),(R u57 Z3015 57),Z806⟩,⟨(R u30 Z1078 30),(R u101 Z2307 101),Z3339,(R u30 Z1078 30)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1169 71),Z2371,Z3618⟩,⟨Z469,Z1395,Z2642,(R (R Z4031 u60 60) u124 124)⟩,⟨Z682,(R Z1631 u64 64),Z2850,Z682⟩,⟨(R u84 Z903 84),Z2054,(R u121 Z3150 121),(R u84 Z903 84)⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1215 84),Z2418,Z3776⟩,⟨Z488,(R u30 Z1502 30),Z2685,(R (R Z4144 u60 60) u124 124)⟩,⟨(R u71 Z740 71),Z1752,Z2906,(R u71 Z740 71)⟩,⟨Z961,(R u44 Z2128 44),Z3245,Z961⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1268 121),(R Z2484 u108 108),Z3833⟩,⟨Z535,(R u30 Z1518 30),Z2765,Z535⟩,⟨Z791,Z1818,(R u121 Z2940 121),Z791⟩,⟨Z1054,Z2222,Z3305,Z1054⟩⟩,⟨⟨(R u71 Z369 71),Z1341,(R Z2567 u58 58),Z3945⟩,⟨(R (R Z597 u92 92) u108 108),Z1586,Z2797,(R (R Z597 u92 92) u108 108)⟩,⟨(R u65 Z843 65),(R u101 Z1934 101),(R u121 Z3039 121),(R u65 Z843 65)⟩,⟨Z1118,(R u101 Z2317 101),Z3390,Z1118⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1175 71),Z2375,Z3645⟩,⟨Z476,Z1447,Z2646,Z4050⟩,⟨(R Z699 u94 94),(R (R Z1653 u92 92) u94 94),(R Z2857 u103 103),(R Z699 u94 94)⟩,⟨Z907,(R Z2059 u103 103),Z3198,Z907⟩⟩,⟨⟨Z185,Z1222,(R Z2432 u103 103),Z3784⟩,⟨Z492,(R u30 Z1506 30),(R Z2694 u124 124),(R (R Z4162 u60 60) u124 124)⟩,⟨(R u71 Z748 71),Z1756,Z2911,(R u71 Z748 71)⟩,⟨(R u84 Z1000 84),(R (R Z2166 u108 108) u122 122),Z3259,(R u84 Z1000 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1276 121),(R u57 Z2490 57),Z3861⟩,⟨(R Z545 u67 67),Z1557,Z2781,(R Z545 u67 67)⟩,⟨Z797,(R Z1866 u108 108),(R u121 Z2944 121),Z797⟩,⟨Z1064,(R u44 Z2228 44),(R Z3313 u124 124),Z1064⟩⟩,⟨⟨(R u65 Z418 65),Z1365,(R Z2591 u122 122),Z3964⟩,⟨Z628,Z1591,Z2802,Z628⟩,⟨(R u65 Z854 65),(R u101 Z1939 101),(R u57 Z3106 57),(R u65 Z854 65)⟩,⟨Z1125,Z2329,Z3467,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1191,Z2385,Z3665⟩,⟨Z480,Z1493,Z2653,(R (R Z4076 u60 60) u124 124)⟩,⟨(R Z704 u94 94),(R Z1657 u92 92),Z2875,(R Z704 u94 94)⟩,⟨Z935,(R u121 Z2096 121),(R (R Z3209 u94 94) u122 122),Z935⟩⟩,⟨⟨Z258,(R u84 Z1227 84),(R u44 Z2446 44),Z3792⟩,⟨Z503,(R u30 Z1510 30),(R u101 Z2736 101),Z503⟩,⟨Z765,(R Z1761 u97 97),(R u57 Z2925 57),Z765⟩,⟨(R (R u84 Z1017 84) u92 92),Z2170,Z3263,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 Z344 7),Z1288,(R u121 Z2525 121),Z3875⟩,⟨Z573,Z1568,Z2788,Z573⟩,⟨Z801,(R Z1870 u108 108),(R u57 Z3011 57),Z801⟩,⟨(R Z1073 u69 69),(R u44 Z2236 44),Z3319,(R Z1073 u69 69)⟩⟩,⟨⟨(R u65 Z430 65),Z1384,Z2615,Z3999⟩,⟨Z637,Z1597,Z2813,Z637⟩,⟨Z882,Z2011,(R u121 Z3132 121),Z882⟩,⟨(R u7 Z1135 7),Z2359,Z3570,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1163 71),Z2368,Z3579⟩,⟨Z456,(R Z1390 u92 92),Z2633,Z4017⟩,⟨(R Z651 u69 69),Z1606,Z2841,(R Z651 u69 69)⟩,⟨Z895,(R Z2033 u39 39),(R u121 Z3143 121),Z895⟩⟩,⟨⟨Z141,(R u84 Z1209 84),Z2411,Z3754⟩,⟨Z485,(R Z1498 u94 94),Z2679,Z4132⟩,⟨(R u71 Z733 71),Z1749,Z2888,(R u71 Z733 71)⟩,⟨(R u84 Z950 84),(R Z2112 u97 97),(R Z3234 u64 64),(R u84 Z950 84)⟩⟩,⟨⟨Z290,(R u57 Z1250 57),Z2481,Z3828⟩,⟨Z526,(R u30 Z1515 30),Z2754,Z526⟩,⟨Z787,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2937 121),Z787⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2219 u108 108),Z3299,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1338 u92 92) u122 122),(R Z2562 u58 58),Z3883⟩,⟨(R Z594 u108 108),Z1583,Z2794,(R Z594 u108 108)⟩,⟨Z808,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3036 121),Z808⟩,⟨Z1103,(R u101 Z2310 101),Z3382,Z1103⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1171 71),Z2372,Z3619⟩,⟨Z470,Z1397,Z2643,Z4032⟩,⟨Z685,Z1641,(R Z2853 u103 103),Z685⟩,⟨(R u84 Z904 84),Z2055,Z3158,(R u84 Z904 84)⟩⟩,⟨⟨Z182,(R u84 Z1219 84),Z2420,Z3778⟩,⟨Z489,(R u30 Z1503 30),(R u84 Z2686 84),(R (R Z4150 u60 60) u124 124)⟩,⟨(R u71 Z742 71),Z1753,Z2907,(R u71 Z742 71)⟩,⟨(R Z969 u67 67),Z2150,Z3246,(R Z969 u67 67)⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1270 121),Z2485,Z3835⟩,⟨Z538,(R u30 Z1519 30),Z2766,Z538⟩,⟨Z794,Z1845,(R u121 Z2941 121),Z794⟩,⟨Z1056,(R u44 Z2224 44),Z3306,Z1056⟩⟩,⟨⟨(R u71 Z370 71),Z1362,Z2579,(R (R Z3957 u60 60) u124 124)⟩,⟨(R (R Z598 u92 92) u108 108),Z1588,Z2798,(R (R Z598 u92 92) u108 108)⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),(R u121 Z3040 121),(R u65 Z849 65)⟩,⟨Z1121,(R u101 Z2320 101),Z3397,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1177,Z2377,Z3651⟩,⟨Z477,Z1473,Z2647,(R (R Z4062 u60 60) u124 124)⟩,⟨(R Z701 u94 94),(R (R Z1654 u92 92) u94 94),(R Z2858 u103 103),(R Z701 u94 94)⟩,⟨Z915,(R Z2061 u103 103),(R Z3205 u122 122),Z915⟩⟩,⟨⟨(R u84 Z186 84),Z1223,(R Z2433 u103 103),Z3786⟩,⟨Z493,(R u30 Z1507 30),Z2722,(R (R Z4165 u60 60) u124 124)⟩,⟨(R u71 Z749 71),Z1757,(R u57 Z2919 57),(R u71 Z749 71)⟩,⟨(R u84 Z1002 84),(R (R Z2167 u108 108) u122 122),Z3260,(R u84 Z1002 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1277 121),(R u121 Z2516 121),Z3866⟩,⟨Z546,Z1560,Z2783,Z546⟩,⟨Z798,Z1867,(R (R u121 Z2945 121) u122 122),Z798⟩,⟨Z1067,(R u44 Z2230 44),(R Z3315 u124 124),Z1067⟩⟩,⟨⟨(R u65 Z421 65),Z1366,(R Z2592 u122 122),Z3965⟩,⟨Z631,Z1592,Z2803,Z631⟩,⟨(R u65 Z856 65),(R u101 Z1940 101),(R u57 Z3116 57),(R u65 Z856 65)⟩,⟨(R Z1126 u94 94),Z2348,Z3545,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1197,Z2388,Z3670⟩,⟨Z481,(R Z1494 u94 94),Z2659,Z4077⟩,⟨(R u7 Z716 7),(R (R Z1658 u92 92) u94 94),(R Z2880 u64 64),(R u7 Z716 7)⟩,⟨(R u84 Z944 84),(R u121 Z2100 121),(R (R Z3210 u94 94) u122 122),(R u84 Z944 84)⟩⟩,⟨⟨Z284,Z1235,Z2464,Z3801⟩,⟨Z520,(R u30 Z1511 30),(R u101 Z2740 101),Z520⟩,⟨Z770,(R Z1763 u97 97),(R u57 Z2927 57),Z770⟩,⟨(R (R u84 Z1018 84) u92 92),Z2211,Z3292,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨Z360,(R u30 Z1299 30),(R u121 Z2529 121),Z3877⟩,⟨Z574,Z1572,Z2790,Z574⟩,⟨Z802,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3012 57),Z802⟩,⟨(R Z1074 u69 69),(R u44 Z2238 44),Z3321,(R Z1074 u69 69)⟩⟩,⟨⟨Z436,Z1386,Z2616,Z4001⟩,⟨Z638,Z1598,Z2815,Z638⟩,⟨Z884,Z2025,(R u121 Z3136 121),Z884⟩,⟨(R u7 Z1137 7),Z2361,Z3572,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1165 71),Z2369,Z3596⟩,⟨Z459,(R Z1391 u92 92),Z2636,Z4018⟩,⟨Z652,(R u30 Z1607 30),Z2843,Z652⟩,⟨(R u84 Z901 84),Z2048,(R u121 Z3144 121),(R u84 Z901 84)⟩⟩,⟨⟨Z178,Z1210,Z2412,Z3763⟩,⟨Z486,Z1499,(R u84 Z2680 84),Z4133⟩,⟨(R u71 Z736 71),Z1750,Z2892,(R u71 Z736 71)⟩,⟨(R u84 Z952 84),Z2117,(R Z3235 u64 64),(R u84 Z952 84)⟩⟩,⟨⟨Z293,(R u57 Z1251 57),(R Z2482 u108 108),Z3829⟩,⟨Z529,(R u30 Z1516 30),Z2757,Z529⟩,⟨Z788,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2938 121),Z788⟩,⟨Z1023,(R Z2220 u108 108),Z3300,Z1023⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1339 u94 94) u122 122),(R Z2563 u58 58),Z3884⟩,⟨(R (R Z595 u92 92) u108 108),Z1584,Z2795,(R (R Z595 u92 92) u108 108)⟩,⟨Z809,(R u101 Z1932 101),(R u121 Z3037 121),Z809⟩,⟨Z1109,(R u101 Z2311 101),Z3384,Z1109⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1172 71),Z2373,Z3620⟩,⟨Z472,Z1400,Z2644,Z4033⟩,⟨Z687,Z1642,(R Z2855 u103 103),Z687⟩,⟨(R u84 Z905 84),Z2056,(R (R Z3179 u58 58) u64 64),(R u84 Z905 84)⟩⟩,⟨⟨(R u84 Z183 84),(R u84 Z1220 84),Z2421,Z3780⟩,⟨Z490,(R u30 Z1504 30),(R u84 Z2689 84),(R (R Z4155 u60 60) u124 124)⟩,⟨(R u71 Z745 71),Z1754,Z2908,(R u71 Z745 71)⟩,⟨(R u84 Z997 84),Z2161,Z3247,(R u84 Z997 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1271 121),(R Z2486 u108 108),Z3837⟩,⟨(R Z540 u67 67),(R u30 Z1520 30),Z2769,(R Z540 u67 67)⟩,⟨Z795,Z1860,(R u121 Z2942 121),Z795⟩,⟨Z1058,(R u44 Z2225 44),Z3310,Z1058⟩⟩,⟨⟨Z386,Z1363,(R Z2588 u122 122),Z3961⟩,⟨Z599,Z1589,Z2799,Z599⟩,⟨(R u65 Z851 65),(R u101 Z1937 101),(R u121 Z3041 121),(R u65 Z851 65)⟩,⟨(R Z1123 u94 94),(R u101 Z2322 101),Z3439,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1182,Z2382,Z3661⟩,⟨Z478,Z1487,Z2648,Z4063⟩,⟨(R Z702 u94 94),(R (R Z1655 u92 92) u94 94),Z2859,(R Z702 u94 94)⟩,⟨Z917,(R u57 Z2067 57),(R (R Z3206 u94 94) u122 122),Z917⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1225 84),Z2435,Z3787⟩,⟨Z496,(R u30 Z1508 30),(R u101 Z2729 101),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u71 Z751 71),Z1758,(R u57 Z2922 57),(R u71 Z751 71)⟩,⟨(R u84 Z1003 84),(R Z2168 u122 122),Z3261,(R u84 Z1003 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1279 121),(R u121 Z2519 121),Z3868⟩,⟨(R u44 Z555 44),Z1562,Z2784,(R u44 Z555 44)⟩,⟨Z799,(R Z1868 u108 108),Z2999,Z799⟩,⟨(R Z1070 u69 69),(R u44 Z2232 44),(R Z3316 u124 124),(R Z1070 u69 69)⟩⟩,⟨⟨(R u65 Z424 65),Z1367,(R Z2593 u122 122),Z3971⟩,⟨Z632,Z1594,Z2806,Z632⟩,⟨Z859,(R u101 Z1941 101),(R u57 Z3117 57),Z859⟩,⟨(R Z1127 u94 94),Z2356,Z3563,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1198,Z2392,Z3689⟩,⟨Z482,(R Z1495 u94 94),Z2674,Z4105⟩,⟨(R u7 Z720 7),Z1712,(R Z2881 u64 64),(R u7 Z720 7)⟩,⟨(R u84 Z945 84),(R u121 Z2102 121),Z3211,(R u84 Z945 84)⟩⟩,⟨⟨Z285,(R u57 Z1239 57),Z2465,Z3823⟩,⟨Z522,(R u30 Z1512 30),(R u101 Z2742 101),Z522⟩,⟨Z771,Z1773,(R (R u57 Z2929 57) u58 58),Z771⟩,⟨(R u84 Z1019 84),Z2214,Z3293,(R u84 Z1019 84)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1312 u58 58),(R u121 Z2532 121),Z3880⟩,⟨Z577,Z1580,Z2791,Z577⟩,⟨Z803,(R u101 Z1891 101),(R u57 Z3013 57),Z803⟩,⟨(R Z1075 u69 69),(R u44 Z2241 44),Z3322,(R Z1075 u69 69)⟩⟩,⟨⟨Z452,Z1387,Z2618,Z4002⟩,⟨Z641,Z1603,Z2833,Z641⟩,⟨(R u84 Z891 84),Z2027,(R u121 Z3137 121),(R u84 Z891 84)⟩,⟨(R u7 Z1139 7),Z2362,Z3574,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1167 71),Z2370,Z3614⟩,⟨Z467,(R Z1392 u92 92),Z2641,Z4019⟩,⟨Z680,(R u30 Z1617 30),Z2847,Z680⟩,⟨(R u84 Z902 84),Z2049,(R u121 Z3149 121),(R u84 Z902 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1213 84),Z2414,Z3775⟩,⟨Z487,(R u30 Z1501 30),(R u84 Z2683 84),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u71 Z739 71),Z1751,Z2903,(R u71 Z739 71)⟩,⟨Z958,(R u44 Z2118 44),(R Z3236 u64 64),Z958⟩⟩,⟨⟨(R Z295 u69 69),(R u121 Z1265 121),(R Z2483 u108 108),Z3830⟩,⟨Z531,(R u30 Z1517 30),Z2764,Z531⟩,⟨Z790,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2939 121),Z790⟩,⟨Z1051,(R Z2221 u108 108),Z3304,Z1051⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2565 u58 58),Z3886⟩,⟨(R (R Z596 u92 92) u108 108),Z1585,Z2796,(R (R Z596 u92 92) u108 108)⟩,⟨(R u65 Z840 65),(R u101 Z1933 101),(R u121 Z3038 121),(R u65 Z840 65)⟩,⟨Z1112,(R u101 Z2316 101),Z3386,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1174 71),Z2374,Z3644⟩,⟨Z473,Z1406,Z2645,(R (R Z4047 u60 60) u124 124)⟩,⟨Z696,Z1652,(R Z2856 u103 103),Z696⟩,⟨(R u84 Z906 84),Z2057,Z3186,(R u84 Z906 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1221 84),Z2427,Z3783⟩,⟨Z491,(R u30 Z1505 30),(R u84 Z2692 84),(R (R Z4159 u60 60) u124 124)⟩,⟨(R u71 Z746 71),Z1755,Z2910,(R u71 Z746 71)⟩,⟨(R u84 Z999 84),(R (R Z2164 u108 108) u122 122),Z3258,(R u84 Z999 84)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1274 121),(R Z2487 u108 108),Z3854⟩,⟨(R Z541 u67 67),Z1553,Z2780,(R Z541 u67 67)⟩,⟨Z796,(R Z1865 u108 108),(R u121 Z2943 121),Z796⟩,⟨Z1060,(R u44 Z2227 44),(R Z3311 u124 124),Z1060⟩⟩,⟨⟨(R u65 Z415 65),Z1364,(R Z2589 u122 122),Z3962⟩,⟨Z626,Z1590,Z2800,Z626⟩,⟨(R u65 Z853 65),(R u101 Z1938 101),Z3105,(R u65 Z853 65)⟩,⟨(R Z1124 u94 94),Z2325,Z3460,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1186,Z2383,Z3663⟩,⟨Z479,Z1490,Z2650,Z4071⟩,⟨(R Z703 u94 94),(R Z1656 u94 94),Z2869,(R Z703 u94 94)⟩,⟨Z932,(R u121 Z2093 121),(R (R Z3207 u94 94) u122 122),Z932⟩⟩,⟨⟨(R Z189 u67 67),(R u84 Z1226 84),(R u44 Z2436 44),Z3789⟩,⟨Z499,(R u30 Z1509 30),(R u101 Z2732 101),Z499⟩,⟨Z754,(R Z1760 u97 97),(R u57 Z2923 57),Z754⟩,⟨(R u84 Z1012 84),(R (R Z2169 u108 108) u122 122),Z3262,(R u84 Z1012 84)⟩⟩,⟨⟨Z334,(R u121 Z1280 121),(R u121 Z2523 121),Z3873⟩,⟨Z567,Z1566,Z2786,Z567⟩,⟨Z800,(R Z1869 u108 108),(R u57 Z3010 57),Z800⟩,⟨(R Z1072 u69 69),(R u44 Z2234 44),Z3318,(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z427 65),Z1381,Z2594,(R (R Z3977 u60 60) u124 124)⟩,⟨Z635,Z1595,Z2811,Z635⟩,⟨Z864,Z1957,(R u57 Z3118 57),Z864⟩,⟨(R Z1128 u94 94),Z2358,Z3568,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1202,(R Z2404 u39 39),Z3752⟩,⟨Z483,(R Z1496 u94 94),Z2676,Z4106⟩,⟨(R u7 Z725 7),Z1726,(R Z2884 u64 64),(R u7 Z725 7)⟩,⟨(R u84 Z947 84),(R u121 Z2106 121),(R Z3232 u64 64),(R u84 Z947 84)⟩⟩,⟨⟨Z287,(R u57 Z1242 57),Z2475,Z3826⟩,⟨Z523,(R u30 Z1513 30),Z2748,Z523⟩,⟨Z775,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2935 121),Z775⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2217 u108 108),Z3294,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2537 u97 97),Z3881⟩,⟨Z583,Z1581,Z2792,Z583⟩,⟨Z804,(R u101 Z1892 101),(R u57 Z3014 57),Z804⟩,⟨Z1076,(R u101 Z2304 101),Z3328,Z1076⟩⟩,⟨⟨Z453,(R Z1388 u92 92),Z2621,(R (R Z4014 u60 60) u124 124)⟩,⟨Z644,Z1604,Z2837,Z644⟩,⟨(R u84 Z892 84),Z2028,(R u121 Z3138 121),(R u84 Z892 84)⟩,⟨(R u71 Z1158 71),Z2365,Z3575,(R u71 Z1158 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486831 ok2486831)
