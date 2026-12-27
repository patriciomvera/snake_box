import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478301 : Store4 := (node (node (node (node (node (lf 17314365444) (lf 62126769446957) (lf 119311441666201) (lf 17114816731)) (node (lf 1745045) (lf 103916399599773) (lf 53332690001951) (lf 3514795)) (node (lf 6375858207) (lf 9445602264933595545776) (lf 130857387704518) (lf 3227973)) (node (lf 3288637449) (lf 14832738501) (lf 69826438324271) (lf 3441021))) (node (node (lf 42334217805837) (lf 103366442385556) (lf 14832853147) (lf 1153060609606910140)) (node (lf 84626873552489231146975240) (lf 35738356244511) (lf 1008928926708973726) (lf 3277079)) (node (lf 35736342732825) (lf 125908377247941) (lf 7449976939) (lf 3391829)) (node (lf 102816082665643) (lf 12396716465226405969936) (lf 1144045712696983726) (lf 125354795368476))) (node (node (lf 1187857) (lf 1581241) (lf 53332555767837) (lf 141304358756543)) (node (lf 1270064576834289691) (lf 12819325103) (lf 8302034753247350751392) (lf 3359011)) (node (lf 123708011454623) (lf 114912455614661) (lf 59930565189677) (lf 3375457)) (node (lf 8707709976289488486564) (lf 14698586323) (lf 1007735) (lf 138552827412566))) (node (node (lf 7674638256168252833928) (lf 35738222026797) (lf 139103322218709) (lf 141304224686305)) (node (lf 85837127663781805736230924) (lf 106115691421881) (lf 7315693637) (lf 3277117)) (node (lf 3422904355) (lf 1925339) (lf 132507057823917) (lf 3211631)) (node (lf 11879702695) (lf 990910679573102740) (lf 7986798679) (lf 11879702695)))) (node (node (node (lf 1122313) (lf 132503030849709) (lf 123709622395033) (lf 2072701)) (node (lf 1237015) (lf 12953559197) (lf 12913153249393756520478) (lf 3244301)) (node (lf 12819095707) (lf 1613893) (lf 1071983720075411622) (lf 3162443)) (node (lf 466953) (lf 14832738445) (lf 132507192090855) (lf 3359103))) (node (node (lf 95118293082253) (lf 12617810068) (lf 14698569883) (lf 2089087)) (node (lf 10330428900450345582600) (lf 69823216705583) (lf 1843297) (lf 3424537)) (node (lf 53330676293661) (lf 1630279) (lf 109412288176133265261609002) (lf 3359063)) (node (lf 128655344124075) (lf 123709085556881) (lf 141303419363565) (lf 1409068))) (node (node (lf 5435957257) (lf 1531963) (lf 68725718556749) (lf 140203773386943)) (node (lf 120409073885339) (lf 140200551866527) (lf 9445746396616225063072) (lf 3522857)) (node (lf 106113677893777) (lf 119310502125705) (lf 68727060930605) (lf 3514795)) (node (lf 1433647) (lf 1794259) (lf 1007699) (lf 1884262))) (node (node (lf 1269911) (lf 68723570860077) (lf 139103322218653) (lf 1157564759124213952)) (node (lf 8117414157133615939732) (lf 141300197744825) (lf 130307497435301) (lf 3277119)) (node (lf 3020201989) (lf 6241787981) (lf 139104127590605) (lf 3457393)) (node (lf 12819226795) (lf 12618104422856248672278) (lf 8389615707) (lf 12819226795)))) (node (node (node (lf 110511187435657) (lf 132504104607889) (lf 1008925627905540248) (lf 14020088513050138345532)) (node (lf 10671562903) (lf 139101174472861) (lf 140202833862875) (lf 3244303)) (node (lf 14966841503) (lf 55531042086981) (lf 925799) (lf 3342667)) (node (lf 32438747504683) (lf 53331750395977) (lf 132507192058031) (lf 3506559))) (node (node (lf 112161729937549) (lf 104465954029718) (lf 53332555817045) (lf 14093884496544902529118)) (node (lf 7969822186296669536392) (lf 106115691405487) (lf 1585320401457250336) (lf 3244315)) (node (lf 53330676293649) (lf 127008023060679) (lf 15906726059) (lf 3539287)) (node (lf 59926672416781) (lf 132505178546321) (lf 141303419347121) (lf 1523770))) (node (node (lf 10805715085) (lf 94905178124557991190806554) (lf 105180088500219139439820828) (lf 1153061708313116862)) (node (lf 981886983952629915) (lf 1581121) (lf 7181492323) (lf 3440941)) (node (lf 123705863905425) (lf 936859236700815496) (lf 132507057873125) (lf 3359079)) (node (lf 7449485359) (lf 1531274456545771540) (lf 679987) (lf 2080894))) (node (node (lf 1220629) (lf 68723839311901) (lf 139103053652125) (lf 3187075)) (node (lf 1302559) (lf 106115557171361) (lf 1062975421309026468) (lf 3375425)) (node (lf 1368103) (lf 7315497029) (lf 8855504637150434525356) (lf 3424627)) (node (lf 16040583343) (lf 972895731106496662) (lf 8523833403) (lf 16040583343)))) (node (node (node (lf 1155085) (lf 3959840803) (lf 104576584825608357357961242) (lf 139105067180221)) (node (lf 14429708439) (lf 139100905906333) (lf 140202833862815) (lf 3457297)) (node (lf 35736342749213) (lf 11953940561512800755716) (lf 827465) (lf 3244369)) (node (lf 58827026554915) (lf 53331750363153) (lf 140203773485231) (lf 94568469331996))) (node (node (lf 148437157003280) (lf 12752044182) (lf 51133398294557) (lf 14093884494345342271550)) (node (lf 32437673631771) (lf 12953575583) (lf 123710025212065) (lf 3440925)) (node (lf 106113677910173) (lf 1646665) (lf 9224444023324234498218) (lf 3211615)) (node (lf 90673421238059478307651596) (lf 5839167571) (lf 1085498367919390896) (lf 1638472))) (node (node (lf 14026940553) (lf 1126004373065261210) (lf 139103053766869) (lf 141304359002305)) (node (lf 85835946946058649289785356) (lf 11806208975238779568160) (lf 15772459235) (lf 3309881)) (node (lf 8265006124671624773784) (lf 876635) (lf 130307900350637) (lf 3457387)) (node (lf 7449468967) (lf 990910679573217476) (lf 1859795) (lf 7449468967))) (node (node (lf 46731190509573) (lf 106115557187741) (lf 1826911) (lf 3285391)) (node (lf 2080595991) (lf 141300197695665) (lf 108203214782563297027211302) (lf 3506497)) (node (lf 15503581351) (lf 100344827939109294114897932) (lf 69826572574827) (lf 3219847)) (node (lf 4362477615) (lf 119311441764553) (lf 16980599019) (lf 4362477615))))) (node (node (node (node (lf 872488965) (lf 4362477585) (lf 123709622493385) (lf 17114816699)) (node (lf 10537345173) (lf 139100906021037) (lf 69825498701855) (lf 3547567)) (node (lf 10805829783) (lf 9445602264933595545760) (lf 130857387704486) (lf 3162439)) (node (lf 466981) (lf 15906480325) (lf 69826438291503) (lf 3473789))) (node (node (lf 9887797112474236461060) (lf 12617973924) (lf 14967070931) (lf 1153060609606779068)) (node (lf 10330320810210796666888) (lf 69823350956091) (lf 1144037465621479582) (lf 3326231)) (node (lf 53328528777241) (lf 116561924391109) (lf 7315742763) (lf 3424597)) (node (lf 129205167038635) (lf 12396716473473078722576) (lf 1974385) (lf 131951865233436))) (node (node (lf 1140957193) (lf 1515673) (lf 68725987057741) (lf 140204578824415)) (node (lf 10671595675) (lf 12819325087) (lf 9445746397716005191840) (lf 3227943)) (node (lf 88521223381137) (lf 119310502125765) (lf 68726792478765) (lf 3408225)) (node (lf 8707709976289488486540) (lf 1745107) (lf 974931) (lf 131956428636256))) (node (node (lf 1237141) (lf 35738222026781) (lf 123709890928797) (lf 141304224686273)) (node (lf 121508719730843) (lf 106115691421873) (lf 13134568224772871192612) (lf 3326269)) (node (lf 87650737709102135901454371) (lf 15705260236) (lf 139104396091597) (lf 3285391)) (node (lf 12819243183) (lf 1761367) (lf 2056315) (lf 12819243183)))) (node (node (node (lf 1677795333) (lf 132504104607919) (lf 1008925627905638600) (lf 1711436586065690716)) (node (lf 47830836387863) (lf 16980123837) (lf 12913288357932669026334) (lf 3326221)) (node (lf 14966579355) (lf 46734412161093) (lf 7584145509) (lf 3195211)) (node (lf 10920724719606016802824) (lf 15906480269) (lf 140203907735787) (lf 3383707))) (node (node (lf 112710479126669) (lf 12819308711) (lf 16846119067) (lf 69827243663423)) (node (lf 119307817394327) (lf 69823216705567) (lf 1585320401457348688) (lf 3490073)) (node (lf 35736342700049) (lf 56630687899719) (lf 16040960235) (lf 3408215)) (node (lf 1417261) (lf 132505178579089) (lf 132507192107217) (lf 105565599039546))) (node (node (lf 5436088337) (lf 94905178124558541550665770) (lf 51132995575837) (lf 1153061709118554334)) (node (lf 12550660251) (lf 17114325167) (lf 1859683) (lf 3244331)) (node (lf 123705863938193) (lf 119311039013061) (lf 68726792429645) (lf 3539297)) (node (lf 3288719403) (lf 1744981) (lf 1007667) (lf 1966192))) (node (node (lf 1728663) (lf 68723570860061) (lf 139103053717709) (lf 1157564758318907584)) (node (lf 8117414157133615939724) (lf 141300197744817) (lf 129757741859012) (lf 3309887)) (node (lf 6778363941) (lf 7315529805) (lf 139104127590573) (lf 3482023)) (node (lf 16040452267) (lf 12618104419007622332438) (lf 8389615675) (lf 16040452267)))) (node (node (node (lf 10201727113) (lf 864788446912544912) (lf 1008925627771322520) (lf 1711436585126035516)) (node (lf 14429659287) (lf 12684992669) (lf 123710025195679) (lf 3260687)) (node (lf 8191210140627843104918) (lf 55530505150469) (lf 843849) (lf 3490125)) (node (lf 32438613270563) (lf 62128917192781) (lf 140203907735727) (lf 3539327))) (node (node (lf 112161730035853) (lf 12752191654) (lf 68725987057755) (lf 14093884496544902529086)) (node (lf 7969822190145161576584) (lf 106115691405471) (lf 1585320401323032608) (lf 3277083)) (node (lf 87046200935750735069642768) (lf 14362935495) (lf 16040943843) (lf 3359067)) (node (lf 90671650296583557193433100) (lf 132506252353681) (lf 132507057660081) (lf 138550948364346))) (node (node (lf 11879456909) (lf 138001528627387) (lf 123709890978005) (lf 1148555359906676926)) (node (lf 1286173) (lf 35738356260897) (lf 6913024035) (lf 3457325)) (node (lf 123708011454617) (lf 972891882211819656) (lf 139104396091627) (lf 3178857)) (node (lf 4228243499) (lf 1531270608053633044) (lf 13651140118577370775602) (lf 4228243499))) (node (node (lf 15944596496389) (lf 68723570745373) (lf 8265136760400524181660) (lf 3195139)) (node (lf 2214846487) (lf 141300197728441) (lf 129757741613220) (lf 3408193)) (node (lf 6912532515) (lf 5167947789) (lf 9298240007368015970476) (lf 3252619)) (node (lf 1450033) (lf 999917878962077846) (lf 8255266875) (lf 1450033)))) (node (node (node (lf 24740152582149) (lf 12685090981) (lf 14967087323) (lf 141304224653501)) (node (lf 1253401) (lf 9298023808194401632412) (lf 140202699612375) (lf 3490065)) (node (lf 35736342749209) (lf 117111747322053) (lf 925769) (lf 3260753)) (node (lf 58827831894059) (lf 62128917192721) (lf 140203773452463) (lf 102265050841116))) (node (node (lf 1302673) (lf 1515577) (lf 68725718605853) (lf 115457101795695841518534718)) (node (lf 50031738724379) (lf 17114341567) (lf 123710025179345) (lf 3522845)) (node (lf 123705863954589) (lf 44535120453701) (lf 1941613) (lf 3293535)) (node (lf 90673421238059478307602444) (lf 6107603027) (lf 9445818464107209818288) (lf 1736788))) (node (node (lf 11879587985) (lf 1126003273486385306) (lf 121510733455517) (lf 141304358904033)) (node (lf 85837127537679366701088780) (lf 11806208975238779502624) (lf 15772475619) (lf 3359035)) (node (lf 8265006124671624741008) (lf 181426532859980) (lf 139104127639725) (lf 3506539)) (node (lf 7449600047) (lf 990910679573217428) (lf 16779067602) (lf 7449600047))) (node (node (lf 1253525) (lf 12685107373) (lf 53332690034775) (lf 3293443)) (node (lf 4228112411) (lf 141300197695649) (lf 131407143526599) (lf 3522881)) (node (lf 15436464295) (lf 14027432133) (lf 69826572574823) (lf 3375485)) (node (lf 4362477613) (lf 119311441764505) (lf 16980599003) (lf 4362477613))))) (node (node (node (node (lf 4630618117) (lf 7583834161) (lf 123709622493337) (lf 16846250171)) (node (lf 14295441557) (lf 139100906021021) (lf 69825364451415) (lf 3178765)) (node (lf 12819112095) (lf 9445602264933327044768) (lf 127008761233574) (lf 3211591)) (node (lf 303113) (lf 13758931085) (lf 13503521126143666995246) (lf 3506557))) (node (node (lf 9887797121270329483268) (lf 12617973908) (lf 16846151899) (lf 1139548160517701820)) (node (lf 10330428900450345598996) (lf 69823350956079) (lf 1144037465621446814) (lf 3375385)) (node (lf 35736342732817) (lf 125358017413317) (lf 7449960547) (lf 3490133)) (node (lf 102266259734699) (lf 132505178579145) (lf 7584194641) (lf 1277980))) (node (node (lf 5435957261) (lf 12953526425) (lf 53332555702301) (lf 140204578824383)) (node (lf 102815008792731) (lf 17114325179) (lf 9445746397716005126304) (lf 3408169)) (node (lf 106113677893785) (lf 110514274869385) (lf 68727060930661) (lf 3440993)) (node (lf 8707709974640019669132) (lf 14698602707) (lf 974899) (lf 1835104))) (node (node (lf 1269909) (lf 68723839311931) (lf 139103322218701) (lf 141304224555201)) (node (lf 6936696433977169445004) (lf 106115691421857) (lf 130307497681093) (lf 3211583)) (node (lf 1351717) (lf 1679437) (lf 139104396091565) (lf 3309935)) (node (lf 16040468655) (lf 12618104422856248672326) (lf 8523849851) (lf 16040468655)))) (node (node (node (lf 1677860873) (lf 132504104607917) (lf 1008925627905638552) (lf 1711436586065690684)) (node (lf 152837887868951) (lf 106115557073053) (lf 12913288357382577635358) (lf 3162383)) (node (lf 12819095703) (lf 55531042054213) (lf 6913040457) (lf 3244363)) (node (lf 1400875) (lf 8707854109071898083468) (lf 132507192090799) (lf 3408255))) (node (node (lf 112711552966797) (lf 12819308695) (lf 9224371956933029675162) (lf 69826975096895)) (node (lf 6789122479188201341064) (lf 11732696719070832476190) (lf 1585320401457348640) (lf 3522841)) (node (lf 53328528744465) (lf 179226167279687) (lf 15906726115) (lf 3424599)) (node (lf 26941055131661) (lf 132506252353737) (lf 132507192107185) (lf 117660227125306))) (node (node (lf 5436219409) (lf 94905178124558541550665754) (lf 68725718556701) (lf 1153061709118554302)) (node (lf 14698143899) (lf 17114325151) (lf 7181475939) (lf 3375405)) (node (lf 123708011454621) (lf 119311039013001) (lf 68726792429613) (lf 3391845)) (node (lf 3288719399) (lf 51132995510293) (lf 811091) (lf 138554572243056))) (node (node (lf 1728667) (lf 35738221912093) (lf 121510330736797) (lf 1157563658807279808)) (node (lf 8117414155484147122316) (lf 141300197744801) (lf 129757741858980) (lf 3326271)) (node (lf 15369347237) (lf 5436448781) (lf 130307497500845) (lf 3359091)) (node (lf 12819226791) (lf 999917878962176198) (lf 8523833451) (lf 12819226791)))) (node (node (node (lf 13422952585) (lf 1080969475564880044) (lf 1794139) (lf 141304224768237)) (node (lf 1302679) (lf 16980091053) (lf 140202833862871) (lf 3293455)) (node (lf 1318945) (lf 55531042021381) (lf 7584129097) (lf 3178833)) (node (lf 58826892337187) (lf 53331750395921) (lf 140203773485287) (lf 117657945423896))) (node (node (lf 253969) (lf 12752191638) (lf 53332555816989) (lf 14093884496544902398014)) (node (lf 7969822190145161560200) (lf 140200686117051) (lf 123710025212121) (lf 3326235)) (node (lf 87046201075363972919787536) (lf 15436677319) (lf 16846282987) (lf 3490139)) (node (lf 90673421238059478307651620) (lf 1008921229187940496) (lf 1153054011731837136) (lf 1572928))) (node (node (lf 10805715081) (lf 855787295844155546) (lf 139103322218715) (lf 141304359002353)) (node (lf 51129237069845) (lf 96716463925156082222497824) (lf 7181459491) (lf 3522861)) (node (lf 123708011454609) (lf 972891882211803272) (lf 132507057873069) (lf 3359083)) (node (lf 7449468971) (lf 12544200348022960848916) (lf 2056419) (lf 7449468971))) (node (node (lf 46731190542357) (lf 11658900734477227884572) (lf 9298167940976811278492) (lf 3227907)) (node (lf 4228128799) (lf 141300197728433) (lf 1892455) (lf 3440961)) (node (lf 6912598055) (lf 7315628109) (lf 9298226494919463764140) (lf 3449251)) (node (lf 3288719405) (lf 999917328870719638) (lf 8255135803) (lf 3288719405)))) (node (node (node (lf 24740957921293) (lf 12685090965) (lf 14832853203) (lf 139104127525053)) (node (lf 18143619768341) (lf 1564735) (lf 140202699612319) (lf 3211543)) (node (lf 53330676293663) (lf 125907840344261) (lf 1621357445350457416) (lf 3342673)) (node (lf 58827831861283) (lf 12396716473473078755400) (lf 1080995317913796782) (lf 105563585773596))) (node (node (lf 1433745) (lf 4362543129) (lf 53332555767885) (lf 141304358985919)) (node (lf 1270046982769180699) (lf 140200686117039) (lf 123709890896033) (lf 3178785)) (node (lf 106113677910169) (lf 5436416071) (lf 68727060930667) (lf 3318163)) (node (lf 103915728511141) (lf 6107619411) (lf 1153054011731607728) (lf 131955757547606))) (node (node (lf 14027071633) (lf 1126004372998013082) (lf 139103053766813) (lf 141304358904001)) (node (lf 85837127663781805736280084) (lf 11806208975238511067168) (lf 128658297356515) (lf 3440955)) (node (lf 8265006124671490523280) (lf 1794253) (lf 139104396091621) (lf 3539307)) (node (lf 91277957943850287122169894) (lf 972894631594852500) (lf 8523800679) (lf 91277957943850287122169894))) (node (node (lf 1286293) (lf 12685107357) (lf 69825498701915) (lf 3326211)) (node (lf 4228112407) (lf 141300197630113) (lf 131407143526567) (lf 3547567)) (node (lf 3288653833) (lf 14832771277) (lf 69826572574767) (lf 3391869)) (node (lf 3288702993) (lf 123709622509769) (lf 16980598971) (lf 3288702993))))) (node (node (node (node (lf 4630683653) (lf 62126769446929) (lf 119311307448473) (lf 16846119099)) (node (lf 14295474325) (lf 12953559213) (lf 69825364418591) (lf 3195149)) (node (lf 14966595743) (lf 9445602263833815416992) (lf 130857387475110) (lf 3227975)) (node (lf 401417) (lf 15906611405) (lf 13503584177088541540398) (lf 3539325))) (node (node (lf 9887797121271134789636) (lf 12349374612) (lf 14967070875) (lf 1153060608667254972)) (node (lf 10330428900450345598984) (lf 69823350956063) (lf 1144036915530088606) (lf 3408153)) (node (lf 53328528777233) (lf 125358554316997) (lf 7449960491) (lf 3539285)) (node (lf 128654538801323) (lf 132506252353741) (lf 13577312605488510795824) (lf 109962706092076))) (node (node (lf 3288473609) (lf 12953526425) (lf 68725987057693) (lf 140204578693311)) (node (lf 12550643867) (lf 140200551866543) (lf 9445746397715736690848) (lf 3424553)) (node (lf 123705863938201) (lf 119311039013063) (lf 68727060930637) (lf 3490145)) (node (lf 8707709976289488437388) (lf 1761491) (lf 1007715) (lf 1867876))) (node (node (lf 1728661) (lf 33539064438813) (lf 123709890863261) (lf 141303419248833)) (node (lf 8117288054694580748428) (lf 141300197744829) (lf 130307497681061) (lf 3244351)) (node (lf 3020202019) (lf 5436448837) (lf 132507057627309) (lf 3342703)) (node (lf 11745452199) (lf 12617996332616565440534) (lf 8389615723) (lf 11745452199)))) (node (node (node (lf 4899151881) (lf 132503030833297) (lf 977398781112287384) (lf 1711436586065559612)) (node (lf 1253527) (lf 139101174472877) (lf 123710025195735) (lf 3211535)) (node (lf 14966579351) (lf 46734143692805) (lf 843877) (lf 3260747)) (node (lf 25841543503907) (lf 1712209) (lf 140203907735783) (lf 3441023))) (node (node (lf 112160656195725) (lf 12819161239) (lf 1810525) (lf 69826438225983)) (node (lf 7969822190145161576596) (lf 12953575611) (lf 12986944728738600452128) (lf 3195163)) (node (lf 53330676293657) (lf 179227241021511) (lf 16846266603) (lf 3490135)) (node (lf 33538393350181) (lf 123709085524113) (lf 141303419363505) (lf 131953878499386))) (node (node (lf 82209907429036952849055752) (lf 94905178124558541550600218) (lf 68725718491165) (lf 1153061709118423230)) (node (lf 14698373275) (lf 9371810785588751483038) (lf 6778806307) (lf 3391789)) (node (lf 106113677861009) (lf 972891882211819716) (lf 68726792233005) (lf 3424613)) (node (lf 4228259887) (lf 1531274456545771588) (lf 811059) (lf 2064508))) (node (node (lf 115459056910484) (lf 68723839311917) (lf 139103053717661) (lf 3162371)) (node (lf 8117414157133615890572) (lf 106115557171377) (lf 125909249589412) (lf 3350935)) (node (lf 15302230181) (lf 6241755205) (lf 139104127393965) (lf 3391859)) (node (lf 16040452263) (lf 999917878962176150) (lf 8523833435) (lf 16040452263)))) (node (node (node (lf 13423018121) (lf 1080969475564863632) (lf 6376104027) (lf 141304224768189)) (node (lf 1761431) (lf 16980091037) (lf 123710025162911) (lf 3326223)) (node (lf 18144022470681) (lf 11953868503918762827780) (lf 925797) (lf 3211601)) (node (lf 58827831877675) (lf 62128917192777) (lf 131407411994799) (lf 1245208))) (node (node (lf 385041) (lf 12349390998) (lf 68725718605909) (lf 14093884496544365527102)) (node (lf 1269787) (lf 12953575599) (lf 123710025212113) (lf 3391773)) (node (lf 88521357631641) (lf 15436792007) (lf 16040943787) (lf 3277149)) (node (lf 90673421184014633310388236) (lf 1728595) (lf 1153054011731837104) (lf 117661166649416))) (node (node (lf 11879456905) (lf 1126004373065261226) (lf 123709890977949) (lf 141304359002337)) (node (lf 51129237020685) (lf 11806208975238779568176) (lf 15504023779) (lf 3359023)) (node (lf 7084274890716363292816) (lf 876621) (lf 139104127639781) (lf 3391851)) (node (lf 4228243495) (lf 1531274456545656852) (lf 2056403) (lf 4228243495))) (node (node (lf 46730922074117) (lf 12953559227) (lf 9298154428528259072156) (lf 3252619)) (node (lf 6375612447) (lf 106115288670369) (lf 61029808365639) (lf 3473729)) (node (lf 1324114368627269666) (lf 7315496973) (lf 1957999) (lf 3187075)) (node (lf 35737416622125) (lf 123709622509781) (lf 17114833147) (lf 35737416622125)))) (node (node (node (lf 24740957888517) (lf 12684927125) (lf 16846135515) (lf 1153060609606910172)) (node (lf 18143619768329) (lf 35738356244527) (lf 140202699579551) (lf 3227927)) (node (lf 18143888220177) (lf 125908377215173) (lf 1925227) (lf 3375445)) (node (lf 10994736874783114616866) (lf 12396644407632368042000) (lf 1144046262788374702) (lf 117658213859356))) (node (node (lf 11678236816) (lf 171528109367320) (lf 68725987057749) (lf 141304358887615)) (node (lf 1270064574955225115) (lf 140200686117023) (lf 9445746397716005191888) (lf 3277089)) (node (lf 123705863954585) (lf 44535120437257) (lf 68726792478821) (lf 3342687)) (node (lf 130304812884133) (lf 14430150867) (lf 1153054011597390000) (lf 1753174))) (node (node (lf 14027202705) (lf 1548349) (lf 123709890928845) (lf 141304358772929)) (node (lf 85837127663781805736280076) (lf 11806208974138999439392) (lf 1876069) (lf 3195197)) (node (lf 2886000675) (lf 1925325) (lf 132507057823949) (lf 3162479)) (node (lf 11879702699) (lf 990909030104334484) (lf 8523800663) (lf 11879702699))) (node (node (lf 14295474325) (lf 16980091067) (lf 69825498701911) (lf 3350935)) (node (lf 6375596055) (lf 7121298999747529801888) (lf 131407143297191) (lf 3178821)) (node (lf 401447) (lf 15906513101) (lf 69826438324327) (lf 3416479)) (node (lf 35737416605713) (lf 123709622509721) (lf 17114816747) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b23e9c31f07b1 0x12ca3eac43508f6 0xfa222c393088a 0x18323ebc14b0276) (w 0xd8423b47d98bd6 0x1f7614586208fb7 0xd6c33a87730e19 0x1c411447df8002)) (q (w 0x115423283628fc3 0x1f963bf87208fc7 0x1a0c37d47e78de6 0x19d633b86748df7) (w 0x1a2634486778002 0x1a3a3f4c0e1004a 0x401c86730ef2 0x37400f80b90fd7))) (q (q (w 0x1dd437a47ed81c2 0x1d463c587508fdf 0x13123f8c08f046d 0x1dfc3be47f38766) (w 0x183c3fbc6f30feb 0x1dfc37947f985b2 0x1ff63fb82d88ff7 0x70a3fcc12f0ff1)) (q (w 0x1a0439247ff8352 0x1f9e3f383d08d03 0x13b2400c1f30b7d 0x182401c56102da) (w 0x111c25648058052 0xe433f8696900f 0x202604382288d2f 0xfa3b6c76d0ba5)))) (q (q (q (w 0x1134307480b82a2 0x203e1e183da901b 0xfb2408c77f0d4d 0x1e2c3784813877e) (w 0x205e1e085da902b 0x1cb240cc56906c5 0x206e3c7872d8eea 0x176a40ec12105bd)) (q (w 0x11fc256481f8786 0x208e2fe85da9043 0x1e22412c23d05b9 0x4a425648278f16) (w 0x23c11a48298882 0x1e22416c29d1057 0x5b41114789902a 0x20be0408224902b))) (q (q (w 0x1df4418c77f0e85 0x1d1a419c4ad0efb 0x20d637c87478e92 0x1fdc16f4837895a) (w 0x20ee2fb86209073 0xf6a41ec46f0c45 0x1de4385483f88c6 0xe41ad868f1083)) (q (w 0x211641387409087 0x89a423c0670bb5 0x7b40bd484980f6 0xb6a425c237046a) (w 0x155c40c484d8f12 0x214620087be909f 0x1ba3a7c7750e9d 0x101c3dd48538786))))) (q (q (q (q (w 0x1fee3fd86b690ab 0x1c8242bc2870445 0x892418c4b31062 0x204429485980f6) (w 0x1b3e3bf86ce90b7 0x1a74357c7790d5d 0x217e22083d690bb 0x1882430c3b907a5)) (q (w 0x1dfc3a648638aca 0x1e0c3b586d28e9b 0x1aee34186ba8da7 0x1e12432c105007d) (w 0xacc01f48678e92 0x6ec369860c8567 0x13fe27f86528da7 0x183a434c5c90c1d))) (q (q (w 0xf0c1ee486b8bd6 0x17942a6860c90db 0x21c619883f090df 0x187a439c58f0c99) (w 0xe0430f48758bee 0xb3411a48778706 0x1324083815690f3 0x1dfc35b4157897e)) (q (w 0x5b42b584ec8d6f 0x21f626b84ea90f7 0xfa43fc2af0469 0x1dea440c2bd057e) (w 0x221631a8883904e 0x17e4443c5fb06c5 0x222e16282349113 0x18d2446c2850c45)))) (q (q (q (w 0xac4159488f88fe 0xd6c33f87108563 0xefc1ed42b38d46 0x175c1f7467f88de) (w 0x224e24a864e9123 0xb2401f48958cae 0xb0412b42c9858e 0x226613d8258912f)) (q (w 0x214a44dc70b06b5 0xcc41fa489d818e 0x20ee32c883a913f 0x13aa450c5d50c49) (w 0x68444b48a3863e 0x3141618258912f 0x22962e5860e818b 0x1c8a453c2430449))) (q (q (w 0x22a63c087238eea 0x18d2455c7f705b5 0x92a2e2c5c50b96 0x170431b48ad8be2) (w 0xee41f446378c72 0x42c21384a28c73 0x56401d815c915f 0x5762ec850482b3)) (q (w 0x188c2a98563110d 0x179430648878c4e 0x22ce3bc86729163 0x19c6338870906b5) (w 0x22d602d81e5007d 0xfa45bc56306c5 0x154c45b48b98762 0x844105803e9177)))))) (q (q (q (q (q (w 0x22fe1458622917b 0x21ca460c31b07b1 0x175432648738bee 0x154426c84ea9187) (w 0x231e048803e918b 0x232624783c507d9 0x232e2c484db0a01 0x23362c585530b69)) (q (w 0x17ec275831d06c5 0x135c18f84ee919f 0x20ee145883a91a3 0xf7a469c3c107bd) (w 0xc841ec48d58102 0x236602d803e91af 0x1d8c37448db820e 0x237601c82ad0d26))) (q (q (w 0x1ca246fc2af04b1 0x116446947298f16 0x1c243bb868491a7 0xe4c1cd835b0046) (w 0x4bc41c860c8e13 0x18841c0888891c3 0x1fdc16b48e3910e 0x135c198850491cb)) (q (w 0x202e09f880a91cf 0x187a3f7c7ef0d51 0x23a62ea84d90fc6 0x6a2475c7490d55) (w 0x19e438748ed83ce 0x1c3e39b867986b6 0x13aa39bc26105ad 0x3c05448ef863a)))) (q (q (q (w 0x23ce18483d691e3 0x8d247ac12311e1 0xc341eb48f78126 0x29247dc44111f3) (w 0x204439048fd825e 0x204609082d88e43 0x2042386c70d06b5 0x25c11b48ff84c6)) (q (w 0x240e21783d69203 0x12ca482c3970965 0x1d447a4907906a 0x242604780ac91eb) (w 0x13c2485c5f70fa1 0x5b4114490d870a 0x24461238858921f 0x88a363c7750d8d))) (q (q (w 0x1f411249138482 0x79c0f48238922b 0x3b43ff81c300d2 0x1940774917805a) (w 0x21c112491981d6 0x247604282249237 0x1ab2347c68f0071 0x2041ed46838d06)) (q (w 0x1aa63ba86a88d5b 0x1aaa48fc5450c19 0x48c25946ab90ce 0x248e45483d09243) (w 0x17441e849258c22 0x24a62e483d0924f 0x1f7a495c43f07a1 0x12ca268c4d109a6))))) (q (q (q (q (w 0x9943ec492d8e8a 0xfbc1a483f48fb3 0x8d40f688648693 0x1fbc16f4865846e) (w 0x5c411c492f814e 0x24ce13d82289263 0x183a388c71106b5 0x24de2f58935888e)) (q (w 0xf7c1f083bf0821 0x24ee2c785009273 0x2380c7730e01 0x18d2337c7770cde) (w 0x1e04305493d8bca 0x250606380e8927f 0x16824a1c537034d 0x24ea4a2c4d709b2))) (q (q (w 0x163c325494789ae 0x252e26b85009293 0xf3a1f5c3b907d5 0x184a4a6c60f0b92) (w 0x1f6a392c72510ce 0xb3401f47db86be 0xadc01f48678596 0xdf41a7494f8572)) (q (w 0x2241f449518702 0x107420d83ec92a7 0x255e2bb863292ab 0xe1c4acc52b06c5) (w 0xf424adc5bd0b7e 0x2244327495d8772 0x16ea448c49507fa 0x11da4afc58b0aaa)))) (q (q (q (w 0x163c2de496181a6 0x20161d8880492c7 0x259620f842104b1 0x183a349c7630d25) (w 0x165432649678bca 0x1a343bb86bc92d3 0x12ac19d83e48d7b 0x1af635e80388677)) (q (w 0x25ae24384851085 0x16ea4b6c56109e5 0x19324b7c37d070e 0x68c12b49718b16) (w 0x25d614089738c0a 0x183a4bbc09307e5 0xe240e149799246 0x106c327497b870e))) (q (q (w 0x26411a497d883e 0x10241d684c092ff 0x1c2c3bc87609303 0x1ac2385c35b0b0a) (w 0x19d605f80010cea 0x1ba3b0c0111009 0x181412b48058792 0x83c104803e9307)) (q (w 0x1db63c5876c8413 0x26161d683fd097d 0x13fc11c4987892a 0x262604b823489ff) (w 0x236dc78b0db5 0x210439c46738ce6 0x194a1adc48906b6 0x22cc34e48418c06))))))) (q (q (q (q (q (q (w 0x1a4c01c48b38002 0x262e19885008d27 0x250a4c6c9290c1d 0xb14420494383d6) (w 0x233632a88cc9083 0x167a3f6c2670fd9 0x263e31f852b0b52 0x233ec67d0001)) (q (w 0x1a4401c40018cf6 0x1a3634680388cf7 0x13a01cc6950071 0x1a6402746918d36) (w 0x58e3608162809f 0xde20eec6d703b9 0x1cd420c43798e26 0x106639984188d2b))) (q (q (w 0x14a234cc7570a51 0x1d74294469b8eb2 0x1b5e3aa85288d83 0x174a294c75b0a51) (w 0x1dc42e947138ede 0x58e3c581628ba7 0x10620eec78b03b9 0x1e2c36b44198f16)) (q (w 0x1cce3b587688daf 0x1a6a027c76b009d 0x1d24397469b8ed6 0x1a463a486908e5f) (w 0x1a521bcc74906f1 0x1dfc34c46958e92 0x1c4e3bf87128d33 0x1b522e9c7750ba5)))) (q (q (q (w 0x1bf436446d58dfa 0x1bf63bb87028d93 0x1a32381c7770ebd 0x1de4343468d8eee) (w 0x1b7e3bc86de8d0f 0x226a339c7790ce5 0x1dcc38347358ef2 0x1a7e3b9869e8e0f)) (q (w 0x1c6a361c7730d85 0x1cf439d471b8ec6 0x639e80008e77 0x1a2a01cc73d0071) (w 0x1bbc351468b8dde 0x1ad637786b48d47 0x1bb2371c6ef0dc5 0x1bbc33e46ed8dde))) (q (q (w 0x1bbe0f8898e8cfb 0x95a39ec4cf0ed9 0x9623a4c2c50c06 0xf7a3aac607019e) (w 0x1823abc3870706 0x176a3acc0110762 0x181c216475b89b2 0xd8c30282588ebb)) (q (w 0x2594236875f818e 0x1da64b983628ec7 0x13223b5c6970e7d 0xf6a3b7c3b30cb6) (w 0x165428047718bae 0x741cc86908ee7 0x1dd63f780a88d23 0x13bc27683830645))))) (q (q (q (q (w 0xe5c354892c8707 0xc3e18783d68eef 0x17e42fd856f06c5 0x23d23bcc6230c4e) (w 0x1dde09184410eee 0xfb239bc1fb0e6d 0xcc4280877f8bb2 0x226e1c988428f17)) (q (w 0x7f60fe801d0375 0x134e0c984d302c5 0x146c28083310f71 0x3409680a8925b) (w 0x11f42418842931f 0xa3c2b286269323 0x19ec383832e9327 0x17742bd8632932b))) (q (q (w 0x223e2ef888e932f 0x5ea4ccc3c70bb5 0x1e244cb499b89ea 0x17c4151899d85ae) (w 0x18c440d83e4933f 0x14140f7859e9037 0xf1c438459f8a02 0x265e2f889969343)) (q (w 0x13b24d1c25f0449 0x17c444749a589ae 0x1d422083d0934f 0x26425183ec9353) (w 0x26b639486a49357 0x223a4d7c52b0b39 0x23e24d8c5f10546 0x110447a86a70fca)))) (q (q (q (w 0x19c438a48f980ea 0xa9c33d49b38742 0xb448c49b5854a 0x26de2fc85fb06c6) (w 0x26e619485770a01 0x1a121f8c9ab07e1 0x6d401181970ce2 0xa5c31149ab8376)) (q (w 0x26f615188fe9377 0x7140e381df0351 0x17ec2788363070a 0x15ac31285d50bf2) (w 0x1f120d4c29502da 0x77e3e881c58cae 0x1cdc16f82a3025e 0x1a5a4dfc261047a))) (q (q (w 0x8405287110116 0x1e94090807503fa 0xf1421487bf01d6 0x270620a8019047a) (w 0x135c4e1c5110f91 0x6440cb89c10bb6 0x155c0dd81b506c6 0x98429d86150ad2)) (q (w 0x1bd435486f30d9e 0x233a4e0c205137e 0x270431285d50bf2 0xf4a467c51b0f72) (w 0x13ac2ed8309076e 0x1d428887c909ae 0x185c30d82970f4a 0x26fc37987e5119e)))))) (q (q (q (q (q (w 0x6340dc4617840a 0x13b430a8846919f 0x5944e1822909ae 0x27063dd87970c2e) (w 0x1f4432b885f0f89 0xc2403a87c9133e 0x13b427987a509ae 0x8f44e0861b052e)) (q (w 0x26fc37987e504c2 0x1e5c30b8165040a 0x155c31246178f76 0x185c3d4485f8bf2) (w 0x10b20d4c7b10352 0x12b41db80b708f2 0x1d422089a901ba 0x267e2ef87be8c2f))) (q (q (w 0x6a44e0c5170f8d 0xa544db86248353 0xc241c7838c936f 0x3841eb84b30032) (w 0x1be435b87e50e8e 0x1d422088ff0de6 0xd8c4db87a504c6 0x159431285f90bf6)) (q (w 0x26de09787b1052a 0x6ec3d280191231 0x1f1c1b1816b0c2e 0x186c2ae85530ac6) (w 0x185e33087c50a76 0xe8404686a30e39 0x38425980b90042 0x23d447e898f01ba)))) (q (q (q (w 0x4bc11e80750882 0x185c312461b84c2 0x13ac1c289188c2f 0x1f40b782288d47) (w 0x17ec30a83630d46 0xa5c30b85d50bf2 0x1d1c4d8861b0f4a 0x1adc36787e50d52)) (q (w 0x1bcc37a86f9104e 0x7ec13089bf0de2 0x4bc15189b70f52 0x198432a87c50fa2) (w 0x1eec11e81a90f96 0x27020d4c7b10f2e 0x88c33187cb02da 0x176a30bc28b0482))) (q (q (w 0x1894033816f09ce 0x1ee230dc223044a 0x5bc28d84eb063a 0x17e42fd861506c6) (w 0x1f2c30b861b0baa 0xa2c12086630446 0x14020d4c1a90f6a 0x15dc26184c5068e)) (q (w 0x26c42ef86330f8a 0x18230bc2a30be2 0x6141c781bb0032 0x219c2bb82150b4e) (w 0x1f44327864b0596 0x1efc05480090c2e 0x135c2ed83c50846 0x1bc441387a90b46))))) (q (q (q (q (w 0x1bdc39986f30d9e 0x1bd435488f10f72 0x1ed411e820505be 0x15a42ab83631386) (w 0x48403a861f0a76 0x27043da862304be 0xa2c14a82970f4a 0x15a44e041858c46)) (q (w 0x17e42fd83630c4e 0x1e5c3d881a9030a 0x23bc4e046178f76 0x1bd435488f10f72) (w 0xa8c090807511fe 0x18643da87a5047a 0xd8c30b828b052e 0x17542fc85fb1216))) (q (q (w 0x1ec43cb87bb030a 0x65c3ef41858352 0x8400f86178326 0x186e20a81bb036a) (w 0x158c3e3836302d6 0x187c29d855d0aa6 0x1f12351c88704be 0x11e42e187f31352)) (q (w 0x164410986370c66 0x16d42df87c90aee 0xe9447787c70a1e 0x242c30c83630546) (w 0x17542f185f90bf6 0x1aa447887b90d46 0x1bd441386cf0fca 0x1d416f86f10de6)))) (q (q (q (w 0x1e9411e81fb0242 0xa5414b87b50f52 0x1f2c443825f0516 0x1e5c3dd81a9030a) (w 0x10c41e841858f62 0xae445e41a98776 0x6160c287ce8c33 0x18ca351c8a109e1)) (q (w 0x22862f882a90afa 0x23d634986a10119 0x26de07a80f70c69 0x1062459c8b30119) (w 0x26fe1dd843108fa 0x105e1dd841707a1 0x271608d80ff0149 0xb5a4e3c56b0c49))) (q (q (w 0xb624e4c1f9053e 0x10624e5c11b0542 0xeec05d8439082e 0x273610c86728833) (w 0xdbe1e8836f07a5 0x1bfc10c873d0631 0x1cf638886710cfa 0x273e1b4836707ad)) (q (w 0x8924e8c3a10965 0x59411449d38482 0x275e04680a693ab 0x1cda4ecc4310959) (w 0x4a416c49db8546 0xa2c4e949dd84c6 0x3409580a893bf 0x24c614e893093c3)))))))) (q (q (q (q (q (q (q (w 0x13124f1c24105fd 0x47c05449e5875a 0xe9c262411f801a 0x27a62ae861e93cf) (w 0xb624f5c90b0c45 0x1f411449ed825e 0x6e40b4802293df 0x1a411c49f1836a)) (q (w 0x67e293819e93e7 0x19ea4fac2190ed9 0x90418249f78256 0xc1c30c830293f3) (w 0x176a4fdc2410c33 0x90411a49fd878a 0x5b414989ee93ff 0x11242a3860a93df))) (q (q (w 0x280e07c824c9403 0x281614482870f31 0xb7a228c70f08a1 0x18ca387c2030256) (w 0xeec1e74a078b02 0x1e5604b87949413 0xb5a42bc16d10ad 0xb7a505c1f9054a)) (q (w 0x283e0fd8a0d825e 0x19da3f0c16d0fc1 0x192a508c70d099e 0x2032509c58b0bfe) (w 0x1c4a50ac5eb04d6 0x6ca389c219099e 0x12b250bc67702ce 0x3ba079c0f301fe)))) (q (q (q (w 0x5b44d24a198052 0x16d250ec5611437 0x28861d68a1f8b1e 0xf3a511c1fb11c1) (w 0xf5a512c7810e46 0xc24513c7810e46 0x28a603a844d142a 0x2382515c3c90bb5)) (q (w 0x28b62f58265040a 0x4bc10288390c1d 0x1fe2517c5eb04ca 0x8f451647f9887e) (w 0x8f421f8a2e945b 0x2e408b80dc945f 0x2076102881c822f 0x28c621f8a270c15))) (q (q (w 0x1e624d0c0971341 0x183a519c16d122a 0x28d61dd8437144a 0x8f403a812111e1) (w 0x2fc35a8710946f 0x28e6125824d0a46 0xc1a4b6c16d12d9 0x285251dc20d050e)) (q (w 0x28f603a844d144e 0x18c251fc1650315 0x1ca441383e51372 0x151451649b98bbe) (w 0x177c23f8630945b 0x1e6e144879a9483 0x184a029c0531231 0x17641ee4a439072))))) (q (q (q (q (w 0x196c1628970948b 0x22c3f549718c0a 0x291e12182368fd7 0x8cc11a8179118d) (w 0x2926122894f118f 0x292e00580730151 0x26a2526c1ef0b39 0x1a1c3474a4f8b86)) (q (w 0x37407080fb004a 0x2946063825881f7 0xe32529c1e7034d 0x7bc3264a55874a) (w 0x1fdc3064a5783da 0x11344918a1494b3 0x97c111492380ea 0x297620383dc94b7))) (q (q (w 0xc9252fc90b13d1 0x13ca192c3db0702 0x17542754a618702 0x238e2ae862111c6) (w 0x292531c3bf0bb5 0x2921f4c3e9135a 0x1c8609083d10e42 0x20924d6c5f90c41)) (q (w 0x1f941e84825825e 0x16d40f285a094cb 0x17342714a678b7e 0x226e1cd889a94d3) (w 0xf6a535c5ef0c61 0x136c2ed4a6d88b2 0x29c62f7884294df 0xf92539c3bf07b1)))) (q (q (q (w 0x17b45384a758772 0x1a34342802294e3 0x29e619184ea94ef 0x163c32d88c30a11) (w 0x29ee13782d69187 0x201a532ca650e85 0x1fbc05348078246 0x14fc4214a7d85b2)) (q (w 0x2a06413893c94ff 0x210a419c8330c1d 0x1832541c57d0af2 0x8d2542c53d0bce) (w 0x2044e94a878206 0x210a545c2871513 0xb7a546c48108f6 0x1c32547c2030262))) (q (q (w 0x183c30683750866 0x2a4e2f4860e9523 0x210a404c2931011 0x1dc3394a95886e) (w 0x18d442284ac952f 0x2a6e21f84ac9533 0x1bec3984a9d825e 0x20fe1e1883e953f)) (q (w 0x24aa550c78913d9 0x1fd43f2843f10d2 0x179c2a1860c90d3 0x2a8e2c9864c9257) (w 0x193243cc09110f1 0x2a962c7864b0222 0x2a9e24a865b0c95 0x22e64b18aa51171)))))) (q (q (q (q (q (w 0x3a407283890061 0x4e609c803e81cb 0x2aa62c484db1315 0x2a9a09cc1490271) (w 0x158c31241498b1e 0x19544394aa788e2 0x10ee21d8a9290e7 0x12b2508c4cd1421)) (q (w 0x183221ac43508fa 0x182a549c5e70a7e 0x99c1264aab9252 0x24361c5890c955b) (w 0x24d24fec60113f9 0x111c41949358bca 0x2ac6226895c955f 0x2ace24886010c9d))) (q (q (w 0x66e386819b0cf5 0x2ad6097823d11e1 0xa2c3d882a30f69 0x25411a4ab784fe) (w 0x2aee35580a29573 0x2ae64a78ab9007d 0x254a532ca650959 0xaf4551495388f2)) (q (w 0x2af615783009547 0x274a0f4c1e9034d 0x9bc4374abf8512 0x2b0e21786229583) (w 0x2b162fe827f04b1 0x21823d0c07d0f41 0x13bc0388ac78612 0x2b26226897889df)))) (q (q (q (w 0x1c941e84acb80ea 0x892392c075089a 0x11045324acd84fa 0x160c3194a658252) (w 0xd42567c5dd054a 0x22c2568c38f0012 0x18c11a4ad38a92 0xf0c03183de95ab)) (q (w 0x12cc3be861295af 0x2b6609184470efb 0x2532192c32507b9 0x1df24a6c7e50fea) (w 0x24923bec4470252 0x2b6e1dc844d00ea 0x8ca56ec5e50c61 0x3b211bc237021a))) (q (q (w 0x12ca56fc281018e 0xfd2570c3990262 0xb3a571c3c7012e 0x1d447d41098212) (w 0x20c609184411062 0xf6a377c6ef0a01 0x25fc01f48fb80c6 0xb9c11a4ae5929e)) (q (w 0x2ba6157823295cf 0xd843aa81e904b5 0xefc3df41e9819e 0x8f440e47558f76) (w 0x2bae37a82dc903b 0x1882576c7ef0149 0xc7c1ee4aef8ab6 0x2bce0d1825a95e3))))) (q (q (q (q (w 0x1c8257ac41b094d 0xa2c4714721889a 0x17ac0c9825095ef 0xbe1c2802e84a3) (w 0x264a3b9c4db0ee5 0x157443e49938cc6 0x2bee2af88ee95f3 0x26fa477c4d711dd)) (q (w 0x197455149bf8bde 0x7a630381e89547 0x2782269c21909a5 0x8f438749e1847a) (w 0x28d62f48a348e1f 0x94249bc26b126d 0x49c34842518432 0x1a46138877c824f))) (q (q (w 0x206a3bec5d911f5 0x17d420c481b8bbe 0x85401e82168833 0x1c542bd83a0842b) (w 0x1c1c19783670d1a 0x12b4255804b0cf6 0x223c0ed863901fa 0xf3c3c287470676)) (q (w 0x11fc1f287810e46 0x290439483b90bbe 0x1794307877b104e 0x1d4390404b887e) (w 0x242c22c861e842f 0x17d652284ea8677 0x1d72390c5d909d5 0x162429c475d8192)))) (q (q (q (w 0x4ca47dc1a30aaa 0x91411a41338d7a 0x29160418acc8d7b 0x2b3622683b912f1) (w 0x2a064f68a810de1 0x188257ec3c30d59 0x14c44c14aff8aa6 0x181c06482589307)) (q (w 0x1f943fa8aaa9603 0x4b400680a69557 0x18d40ed86309607 0x15340b586d2960b) (w 0x20260b688088da7 0xfd2390c72107bd 0xdfc2db4b07866a 0xb40e1437f8b7a))) (q (q (w 0x2c261db83d08387 0xc24f5c46913d5 0xc607480ed00a2 0x1f443e2865b0f95) (w 0x2c362e0860c9617 0x2c3e31083870c45 0x20f2588c5e5111d 0x15143e7483d8bfa)) (q (w 0x21ba589c7c70f96 0x2c561378a7b0fee 0x22c258bc2410601 0x80c16d4b198fee) (w 0x2c760bd82389637 0x2afa58fc28b1221 0x8b40374b21810e 0x1422591c0c714a2))))))) (q (q (q (q (q (q (w 0x5b4499477f8efe 0x2c9613f82249267 0x229a593c0650451 0x1ec4534b298106) (w 0x2cb612182269657 0x182a544c28b1511 0x21344cb48a99152 0x9140a282fe932f)) (q (w 0x2cbe1498b2885ff 0x184a195c32b07c9 0xa5c5944b319156 0xc2e18583ce9653) (w 0x204c1f8841b0ef9 0x176419883f910e2 0x2c8e1e38b229667 0x1f2c2fe85650c49))) (q (q (w 0x23259ac7cf0f52 0xda42584b378d3e 0x11bc3e74369895a 0x1f1a237c7bb0f4a) (w 0x1f243df87b911ce 0x109621285da9673 0xcc4599881307e2 0x1efc3aa87bb0f72)) (q (w 0x217404643f18f92 0x17e4577485d817e 0x119422a83631667 0xf143ae4b3b8ef2) (w 0x2cfe1fc87d2967b 0x23ee26d860511f5 0x204c4a8841b06c5 0xd8a5a0caa90662)))) (q (q (q (w 0x20f25a1c45908d6 0x2cec3d4483d850a 0x181430383629677 0x2d1626b83210bb6) (w 0x2cfa5a3c8af07dd 0x11e44194b3f877e 0x2d2e2c785029693 0x5ea5a6c2011419)) (q (w 0xcd41f64b4f94ae 0x2d4e2c9803e96a3 0x219c327864d093e 0x2d5630185da893f) (w 0xd8a5abc18705bd 0x257c1b14b5988aa 0x195c32d87cc92bf 0x2c3c22c836296b7))) (q (q (w 0x11b41b14b5d8c46 0x162c1b14b5f88b6 0x8441d8895a96c3 0x2d9657d836296c7) (w 0xd8a5b3c56910e9 0x110c3054b698642 0x2d9e2328b6696d7 0x29ca5b6c30910f9)) (q (w 0x56a5b7c3f716d2 0x3a4076810300a2 0x2dce162823896e3 0xf7a5bac6550c45) (w 0x1d6a5bbc3db0686 0x17843e44b798bfe 0x155c2784b7b8f7e 0x1174238836289e3))))) (q (q (q (q (w 0x217607c885c96fb 0x62a5bfcab306c5 0x2db2498c2d71262 0x12843294b6d8a76) (w 0x2e0e008803e9703 0x2a32463c867118d 0x117c1b14a8d8a3e 0x17e02f85b6970b)) (q (w 0x50c3b04b878b6a 0xa0c3104761841e 0x15b42ac83629713 0x157c2a883628ab3) (w 0x159c2aa83628adb 0x4f401f45558f52 0x180c5284b8b829e 0x180424d8652971b))) (q (q (w 0x2e4610885be971f 0x26aa4b4c5ff12d1 0x31c0374b93886e 0x267e4cf87d0972b) (w 0x29ba33fc0870cfd 0x2d1c0374a6f8bf2 0x20ca5a3c3c7012e 0x170421f87f90c5a)) (q (w 0x280c51c4b97825e 0x1bc4578ae29407 0x219251cc3c7012e 0x22ec3124b998286) (w 0x2e762eb83c51737 0x27743c4c7891361 0x2ac5cc49dd8546 0x2c1438586308157)))) (q (q (q (w 0x2e7e01d80149733 0x2e8622382711065 0x2e8e23f81290bca 0x21445d2c51b0f71) (w 0x29145cf82ce974f 0x8d40568179173f 0x20c2058093148e 0x2ae1e582430156)) (q (w 0x2ea6041825f114d 0x23c42981090469 0x1f1c26b850502f2 0x26c43c687f51582) (w 0xccc14987b10f52 0xfec48d8a450f7e 0x1f4412180ab0f76 0x1f3c04187b50f8a))) (q (q (w 0x12c42a40ab9652 0x1f3c5d480ab10a2 0x2ae3e887c51652 0xec08280150159) (w 0x183c0fd88aa8213 0x9ec3e787a90bca 0x97c08482cf04fe 0x5e414e807b044a)) (q (w 0x102c0498a47046a 0x1f4412183cb0882 0x214e3e287b50252 0x1ec40fd884d1361) (w 0x2adc14a827f0f52 0x1794557484d84be 0x97c23f884d0f9e 0xfec04282250f7e)))))) (q (q (q (q (q (w 0x1f4412188530f76 0x1ed405587a50252 0x2c943e748538f8a 0x8d414e807b1622) (w 0x18e44d880890f62 0x12b43a08729104e 0x215423f88ab8882 0x1e94094885310a2)) (q (w 0x1f143da87d10156 0xc8c57c40ab8486 0x47608e84ac90a7 0x188c31285650cd5) (w 0x2eae1c088529583 0x1cd25d6c47f14e9 0x10c625683690862 0x19ea4e3c283138d))) (q (q (w 0x26d25d7c119024a 0x9fc59549b58406 0x2e860948ba09763 0x95c5d9c1e702f5) (w 0x11740744bb58472 0x13b62ae84ec976f 0x1894311855d0cd5 0xb4e16984ac9773)) (q (w 0xb5c16c82030265 0x2e262fe8b888267 0x90c425c08f1095 0x15fc4c840ab8156) (w 0x1f3a5ddc633159e 0x2ea65948ba90096 0x27622e9c5d30db9 0x15443246dd88fa)))) (q (q (q (w 0x24c4ecc0b1015e 0x90c27a884a977b 0x213409487a49097 0x23c057484d9652) (w 0x7ec16d8115177f 0x21b618f886c9783 0x2ebc16c89b505bd 0x2ef43df49b59416)) (q (w 0x2ea612180831752 0x2ebe121807b1779 0x2ea43d281291155 0x1efc23f82430f76) (w 0x16d43e548ab975e 0x15dc29d8549071e 0x1d1c56e8613095e 0x1bcc37c88270fea))) (q (q (w 0x20b416d44af8de2 0x4a422381fb095e 0x291413d87a50f52 0x21343e7825f08fe) (w 0x1efc1218085044a 0x24d43d244af975e 0x1fd45e087a90526 0x269c3c9878d0df6)) (q (w 0x1f3c25787b10546 0x89412f884d0cd2 0x2ebc3df88ab010a 0x1f143da80ab0486) (w 0x12be26c85388157 0x2df2426c2951655 0xa1431186211306 0x1ec04780b09157))))) (q (q (q (q (w 0xfbc0388b088163 0x1f424d3c093177a 0x243c3d440ab8156 0xf1c5ca4add83f6) (w 0x29442eb806e9613 0x5c42834b95818e 0x2ede0648bb69753 0x1ee253dc1fb14f5)) (q (w 0x2f0e3e48bc18a26 0xf7a5e2c6fb14f5 0x175c5e3c5fb16d2 0xed25e4cbb910be) (w 0x259a5e5c4eb06f6 0x21ea5e6c2710ffa 0x124259487b89ae 0x2f4645d866a979f))) (q (q (w 0x36a5e9c47f1051 0xfa5eac4b3008a 0x2bcc1b14bd78342 0x29c43194af3818e) (w 0x11645b44bd99506 0x4a42238bcc88b3 0x1d9c1ca869697b7 0xe5644d85850e16)) (q (w 0x1c2e094827105b1 0xb625eec55306c5 0x2eda5efc12904da 0x20d416d4bb7850a) (w 0x1342594be1920a 0x472098c13105ba 0x29a41e7411d8906 0x1e04534c74f0e46)))) (q (q (q (w 0x2f9608384a297c7 0x13c2536c3c114d9 0xb4c31a44f189b2 0x1712169c5ef08fa) (w 0xa145284be78906 0x1d2c2594be98bfa 0x11c42b7862497d7 0x2fbe2418a8297db)) (q (w 0xe4e21e83930965 0x68e2ad81a30381 0x2eae4f48bab15f1 0x16e25f8c00b0151) (w 0xda418c43ab8756 0x2fce046847f10c2 0x18d25fac44d1799 0x22325f7c63317de))) (q (q (w 0x15a4312488d8bfa 0x2fe62bb85b897ef 0x16d25fdc0ab0f2d 0x7ec07d4bfd871e) (w 0x282c387800506e6 0x3841eb82df05b2 0x1aa435b87e50dea 0x2ffe03a823d0d4e)) (q (w 0x18ca59ec45d1679 0x1c456e4c0197f2 0x1e4c34180a91807 0x2f0a602c23d025e) (w 0x30146004c07943a 0x8f416e81f30aba 0x1a0c4eb4c05825e 0x1ea42b285b893af))))))))) (q (q (q (q (q (q (q (q (w 0x15dc1c781fb03e6 0x1e4a604c5f10c66 0x11fc0078c0913ae 0x80c0fc867b0d3e) (w 0x275e097823d05ba 0x1e343f28c0307ad 0x15742dc85770c66 0x143c3e34c0383e6)) (q (w 0x1e3c53487c69813 0x300c60483950c66 0xe841ab836706d6 0x1c5413a85f113ae) (w 0x1a4c346838f0dc2 0x182408e84ad0966 0x27b436e85a301a6 0xb7410181f903f6))) (q (q (w 0x2f2a1cac12f047a 0x17f4602818500ba 0x15745dc85d50bc6 0x2ac19c800f0c12) (w 0x2f2e5a387be93af 0x275c601c5190f8d 0x275e5fd8395085e 0x10c42b2851f0ffd)) (q (w 0x56c01e80510f52 0x9d40788249030a 0x1c5c38a86df0d1a 0x168c30484b10742) (w 0x1edc50e8b508dbf 0x17ec5b284130f4e 0x2ee442f85d50bae 0xd8c03e89168f4f)))) (q (q (q (w 0x1594560851f0bf6 0x9d412487a91322 0x1b7c24186930dc2 0xe54217843d13ae) (w 0x7cc0fd81f90406 0x182405589ed05ba 0x2fec097823d01a6 0x1efc1e383ee872b)) (q (w 0x300a36fc47908fe 0x18d421785e31772 0x29c04486df095a 0x2ac19c800f0826) (w 0x2df236fc12f047a 0x1ea43d3880309b2 0x1a342f68a068f4f 0xe8438b87150e6a))) (q (q (w 0x17f45918b248f6f 0x6ec03882610f62 0x245e1b6836b139e 0x5c459c81731165) (w 0x3458180770316 0x1e9c48b87b7131e 0x1b742d180ab09be 0x1b7c37987e50d9e)) (q (w 0x1bc441386a90d8e 0x1efc23c84b3023a 0x1bd409784ad08fe 0x245e5fd823d072a) (w 0x275e1b3836b14d1 0x1f24198815d113d 0x62c044850f02e2 0x275c3db800d1606))))) (q (q (q (q (w 0x1b742d189170f8e 0x1aa436386df0f72 0x12cc08e86f1104e 0x12b423f87bf08f2) (w 0x8f41ca86f5025e 0x275c3e3415d97f6 0x7ec10187a70f6e 0x12cc23c847f02ba)) (q (w 0x168c055811d095a 0x1aa436f812f0dba 0xe5437888270dea 0x17ec5b2415d97f6) (w 0x217e5dc885f0baa 0xe842f684310e2d 0x1f22218c4b10c6a 0x2eec2bb89179316))) (q (q (w 0x1efc2ea85e30c66 0x7544c8498b88fe 0x9841278633032e 0x10b43d880b70be2) (w 0x2b0445d87a9167a 0x1efc5ce898b0c4a 0x168c218847908fe 0x255c281442d8f72)) (q (w 0x14ec31285d50bc6 0x143c0b884e30f92 0x1dc1e6818b1422 0x10b4101898f001a) (w 0x10bc21e885f0f8e 0x1b1c36f87b902ba 0x1b6c413874d0d52 0xe5437886f30dea)))) (q (q (q (w 0x2fec097823d0dba 0x1c456e8c0282bb 0x1bec16e8683156a 0x4bc11e815d0e96) (w 0x1b8c388439597f6 0x17c42f685ef04ea 0x189428f8b7c879b 0xf3454c898b1322)) (q (w 0x1ea42b280d30c12 0x1ec422e8af2885b 0x18d42f185f10c4a 0x143c2c2443186ca) (w 0x1f1c13a85f10c66 0xe43d386e10eca 0x11e4241847f0d26 0x2ac21683570862))) (q (q (w 0x4bc2d180d30c12 0x1ee43d4856517f6 0xf344c58634885b 0x10b4217843d1582) (w 0x80c3d483950f72 0x27b416e81fb03f2 0x1d043a588270df6 0x4bc304823d02ba)) (q (w 0x2e6a0aec0d317f6 0x185a1cac5fd167a 0x6e0dd81b50036 0xf363bc8b3316f9) (w 0x19f4011818f036d 0x1c4429d80770d16 0x17242f6862107a2 0xe6c5ec8bef0bc6)))))) (q (q (q (q (q (w 0x209c100811d0966 0x1bcc3f286cf0de2 0x1be43a383930dba 0x98400d41b7825e) (w 0x178c3d8853b17de 0x10bc4dd888d0c4e 0x1d1c36e8393036e 0x1bcc37c88270d9e)) (q (w 0x34c09782dd0de2 0x8ec48a401b8402 0x1f2c1e687a90036 0x6e5fd815d0cd6) (w 0x30020aec33f0f6d 0x15940f981f914e2 0x4c408e82dd0f52 0x4bc22084b3071e))) (q (q (w 0x7342e384f8836f 0x1a4c567832d03a2 0x1ac435987c90e0e 0x36c04480c1113e) (w 0x1d4434186bb014a 0x1ee438f8727083a 0xe441b689cf08e6 0x11e43df81b706ca)) (q (w 0x2f4c08e84b30262 0x110403a86dd1052 0x1e944de812f05ba 0x1a0c0c380a8836f) (w 0x17f456081b70e96 0x4bc16e89bd0f62 0x6c3d28bfb00ea 0x273c0ae41b78f52)))) (q (q (q (w 0x1b7408e84b30092 0x1aa43a383d70152 0x1bcc37a86f90fca 0x2fec03a812f036e) (w 0x168c00d87a50882 0x1c540fc868c82bb 0x4c44e7833f0742 0x2a41eb811d0966)) (q (w 0x1a0c3f2874705ba 0x1e4c3c687910df6 0x1d409785a302ba 0x6c3d2844117f6) (w 0x57610282dc8263 0x12454141b7825e 0x47425983930c66 0x1d1c49480a90dba))) (q (q (w 0x1bd437c87e50d52 0x1d409781b70de6 0x6c3d2844117f6 0x572024c1310f96) (w 0x1f2c02487930df6 0x1265fd812f0262 0x4c619f8bef0f6d 0x4742598373003a)) (q (w 0xf5c49480a90dba 0x1f94354874701c2 0x1bd437c88270d6e 0x9b45ef86f10de6) (w 0x1d4097804902bb 0x6c3d2844117f6 0x1f1a00dcbfb047a 0x12619c88f9180e))))) (q (q (q (q (w 0x1aec525802501b5 0x1a141d08beb0d06 0x36e34b868d0e3a 0x1aa435b874517a9) (w 0x12406d811f0d4e 0x2c3c03a866b0b46 0x2df423987a506ca 0x2b1456080b70842)) (q (w 0x1ec43d489730bfa 0xa9415382a3053a 0x1265fd812f0036 0x1e9206dc187014d) (w 0x12422087b117d2 0x12600d82a3053a 0x1d40c3ca510f49 0x1fec06e41b78bfa))) (q (q (w 0x6dc0c3826d05be 0x17f456280b7025e 0xa8c14e87b103f6 0x1260248bfb0036) (w 0x2f420dbc00314ed 0x2b1445586250192 0x11043d887a50bfa 0xa8c14e8049085e)) (q (w 0x6e5fd823d0036 0xf5c49489cf0261 0x209c3f286a90152 0x1b7437886f30dea) (w 0x1f9449440498966 0x120c08e8a990e86 0xe6c48382dc8193 0x2f3c0544131840e)))) (q (q (q (w 0x1bd437c86a90e8e 0x80c3548aea839b 0x1220e8c12f131e 0x1be43a3812f0192) (w 0x81e1cb88308093 0x110403a812f02b9 0xa543d48ab702bb 0x2fec11e82970f4a)) (q (w 0xb7200dc7c50036 0x11c45fb432d95da 0xdb604f818a867f 0xe244b781eb0ffd) (w 0x28045f7439192f6 0x4c441387f508fa 0x10fc37886f31532 0x8143e788250bca))) (q (q (w 0x17943e74131825e 0x1e1c34180da872f 0x152c4c840db8c16 0x1f1c06d842d8a42) (w 0x4bc038808d15ba 0x10fc24181f90406 0x1d0c3db84b281b7 0x28c455585190622)) (q (w 0x10fc31a848308fa 0x1f456e87c7085a 0x223c4f6825f01b6 0x120c34986a10c66) (w 0x20940fc82030c6a 0x1a4c3708275025e 0x27b41cb86350906 0x92441281f90406))))))) (q (q (q (q (q (q (w 0xdac53f87c681b7 0x182c08e84b315ba 0xe5c3e7843f00fa 0x1e443fa87470dba) (w 0x97c09780db0f1a 0x20940fc820313da 0x1f3c13287b081b7 0x1e9409889ed01b6)) (q (w 0x15dc29d8bfc81b7 0x10fc319860b0966 0x1d1c3e787cb0bca 0x1bcc37c88270fea) (w 0x4c409780db0de2 0x11045e687ce81b7 0x1fe206dc12f01b6 0x36c3e785e504de))) (q (q (w 0x2ac00d86690f2e 0x152c4eb893e81b7 0xc345f1860a823b 0x47442183a10a7e) (w 0x10fc2f286dd0966 0x210a08ec6970e3a 0x2f42a5853f137e 0x1d043a187f50c16)) (q (w 0x179434786af023a 0x2545eb40bd887e 0x1040638b9504aa 0xa9c14e8517017a) (w 0x243c3e3812f054a 0x1ec43d2827d00fa 0x2f63e787a90546 0x1c0434f811d17e5)))) (q (q (q (w 0x20745258a3711fa 0x1d0c39189b5151e 0x21a43c086f30d4e 0x1d43e78271126a) (w 0x4bc15282a7017a 0x9bc41c8966817b 0x4bc0fd87cf087e 0x6c06d8797017a)) (q (w 0x220c305401b8156 0x36e35b86a6817b 0x6e00d823d17f5 0x4761e3809707dd) (w 0x2512098c07717e1 0x200c2dc81c10342 0x18ca0e0c16d0ac2 0x16fc2bb853b017a))) (q (q (w 0xaca05ec5e50b7a 0x1e8404683710a7e 0x6a44ae88fd07ae 0x268c11180711466) (w 0x182c12f826f04e2 0x1a0c3f287f512ce 0x10fc2f2874b0e86 0x9d613d881484ab)) (q (w 0x18a416883cb0035 0x23f402688f48037 0x21a437986a7141a 0x12cc038825f08fe) (w 0x9541138223153a 0x4bc21f82a5054e 0x13452d87f8809b 0xb443148bfa809b))))) (q (q (q (q (w 0x13212ac23d0447 0x124412404d8bca 0x1e92159c1d10302 0x134111439780fa) (w 0x13600d816504aa 0x28340c088f5014d 0x1e1c37d86830e1e 0x4bc21f804b12ce)) (q (w 0x95615382a50476 0x9c4216c3970451 0x6c0b2825504be 0x10b212ac223009a) (w 0x1fe412f8bdb02ca 0x88c12a823b0bca 0x1e5a026c01b009a 0x2c9c5624255847a))) (q (q (w 0xa743e7816504fe 0xa8c3d8801b009a 0x1f2450e87c6885b 0x1ea43e58bbb061a) (w 0x12cc25689cf0f6e 0x1d14169892907ae 0x6bc10288270fca 0x209435286a70d52)) (q (w 0x32402480a913da 0x1260e8812f0566 0x1c40248441072d 0x2ac12a81650452) (w 0x10b411182d10c52 0x5743d2401b8036 0x6c14a82970f52 0xb4405582550f9e)))) (q (q (q (w 0x88c216804d0c52 0x175c1e48af28037 0x2dc456f806f005a 0x4ac3474049818e) (w 0x32600d87c4809b 0x5763cb823b1059 0x6be1dc830b12d5 0xcaa0e8c4370c1d)) (q (w 0x2cbc3d242238772 0x9c440642558f52 0xb4e1378ad28567 0xffc4bb430b84aa) (w 0x10b60928b1a8657 0x51c218c083177d 0x10f63dc87a50812 0x9c4226842d035d))) (q (q (w 0x2e7c0bd823088e3 0x23c0568015007a 0x8c63d281470106 0x153c010830906f1) (w 0x1efc19b896b069e 0x1a5c38e83a3134e 0x12a40fd82db136e 0x1ee41d684090bca)) (q (w 0x24f423c80c90f96 0xde6138842d089a 0x10c21d1c16d1091 0xde416d87a5022a) (w 0x1c8c3198acf0afe 0x1e043c288270df6 0x179427a877b0f0e 0x7ec13780c90812)))))) (q (q (q (q (q (w 0xde63dc83a30f52 0x16ec0f081e30465 0x202c1b188bb0b1a 0x12fc263846508aa) (w 0x115445d43a38cc2 0x1ec413f88870c42 0x10c633085e30be2 0x2c4057801110c9)) (q (w 0x1ee4204807b011e 0x1e5c06485130476 0x13e61388acc8163 0x10b42bc857d035d) (w 0x1bec391893d0c66 0x1dec3c38781104e 0x6be2f2844d0566 0x10b62268a250565))) (q (q (w 0x1c404184f90f49 0x14fe1ff8bae89f3 0xc2427586ef0179 0x11340d7842d0f96) (w 0x291402c80570f4a 0x202c167803f015a 0x291c11a810902f2 0xee427c89a3011e)) (q (w 0x18a416887bf0666 0x135c2f283390192 0x32460187c90a7e 0x4240bc82ce815b) (w 0x2c940478a47046a 0x2b43e487cf00f6 0x2b619c862905a2 0x2445c140bd8476)))) (q (q (q (w 0x102440580af016a 0x6bc0bc87f0835f 0x10b63e487b900f6 0x2c405e823b0192) (w 0x26b2058c15d0f2e 0x119422a83631176 0x17ec25340bd910e 0x187a0aec61f098a)) (q (w 0x22ec1b184f988ca 0xa8c13189968a7f 0x15f643b83268af3 0x2672058c23d0161) (w 0x1fdc159458d840a 0x185e138881d0bdf 0x292334c12117e9 0x3dc09946a18d56))) (q (q (w 0xd8a07bca0b05b2 0x119c099caf30c0a 0x1aae06380e908ae 0x209c37d80f71279) (w 0x28da07bc77b0f0e 0x1abe090844d17fe 0xaca358c11b13ed 0x1a8609080750d42)) (q (w 0x1b2c12781d5033d 0x22c20cfc6770cea 0x1c9c3c3886116da 0x1b762a98b588d97) (w 0x1b7e51b87ef1379 0x1372026c11b0099 0x1d419646e18a5a 0x15945c446e38242))))) (q (q (q (q (w 0x1d4614e8a508ddf 0x1e4e5da80691131 0x1e86224854b0c15 0x24ca3d3c5110f95) (w 0x1ede3d487b1072e 0x1fde3878a9512cd 0xa743fdc2431055 0x1fd4159830a9007)) (q (w 0x179405882d70de6 0x203613887b68617 0xc2c40ac26f04ca 0x8144e087971006) (w 0x20ae0168ade8617 0x24b41dd89b90f7d 0x169c2bb862f1506 0x1d7a1cfc51b073e))) (q (q (w 0x1a5c38e839f06ca 0x1e0c37d87330e1e 0x1524580877b0f0e 0x1edc13e826f05a6) (w 0xa8c15282a70f62 0x185c3d28205053a 0xe7e3e484d70bca 0x29ec16b82650f6d)) (q (w 0x1d7e4f787a88c5f 0x18bc37987f505a6 0x32425487a5073e 0x179430b82050162) (w 0x1f2c18587a71382 0x2394169430b8f9e 0x210a169c26f0402 0x2921cfc9c5082e)))) (q (q (q (w 0x2caa317c12100ea 0x1e9e1858797156e 0x1ea2416c099007d 0x2ec43cb4831909a) (w 0x2ca43d248398616 0x217e32b8b66909b 0x2dd2432c65b1441 0xa0409948838bee)) (q (w 0x88e2f082228267 0x2fb20d1c2830345 0x177c5d642838532 0xf3614c83cc8bc3) (w 0x1aaa05ec6610179 0x43408446ab8502 0x43602181b68213 0xe520dbc12d0399))) (q (q (w 0x198c57b41cd850a 0xe561fc8b40850b 0x90c056c0ad0859 0x1e9c2c687970192) (w 0x20e43d885f104c6 0xc2a216c0b10b46 0x10b43cb85a3109a 0xc441dc83d4885b)) (q (w 0x1a5c39f88430912 0xeec34a43d5882e 0x10e42258bd8882f 0x16360f4884e8897) (w 0x233a34ac27f10fa 0x2dc312825b0a76 0x17f407080d9085e 0x10bc05b80de81b3)))))))) (q (q (q (q (q (q (q (w 0x14ec0c6862504b6 0x8a40b281fd0366 0x49400e80d900e2 0x266206cc27f0bfa) (w 0x2e9c5d7412589ae 0x4a45f047a7933e 0x18a43d348398882 0x10b63cb842d0bbe)) (q (w 0xe5c3d3c0971611 0x1e94314899f111b 0x10b42e087cf0c2e 0x2c4a447c5a30616) (w 0x1fd4586853b1436 0xb4c16b87a90de6 0x223c3d882a304ca 0x1f3c2168205047a))) (q (q (w 0x168c18585dd0f92 0x2ecc4f98ac485a7 0xb4c13f85fd04ae 0xc2e15187b1053a) (w 0x223e2ed84d71381 0xa74455cac500da 0xc2e18582d30bfa 0x233e3dc83fd1341)) (q (w 0x270426b83c71045 0xa8c18587b09047 0x1ea41cb8a188617 0x22ac4e148e58f4a) (w 0x1a52455c2d30bfa 0x1f944e0887b158e 0x48403a82dd0de6 0x10b4169823d040a)))) (q (q (q (w 0x1b453785708d2b 0x1f407780e90056 0x17f413f86250b46 0x1f45db48fd8356) (w 0x189447288fd109e 0x1a543d284690fae 0x22ac16182c1007e 0x270c18580c90f7e)) (q (w 0x208c169827f0bfa 0x38234ac9c305a6 0x112c54183d706e6 0x18d4319811f090a) (w 0x1adc3f286a91142 0x1bcc37a808b104e 0x98c03a832d0de2 0x8f4102812111fe))) (q (q (w 0x140a196c42d0be2 0x18cc2bb89c109ae 0xb740bc86f1104e 0x11a40c281150fae) (w 0xf2c3df832d0f4a 0x81416986090136 0x17c4064842d047a 0x15dc3c5432d8f62)) (q (w 0xff431a863308f2 0x1b7c37887b9104e 0x324216823d11fe 0x1a5419687b10be2) (w 0x1dfa225c30b1386 0x15dc5d2833107fa 0x209c31a863308f2 0x1f5c16e81790de2))))) (q (q (q (q (w 0x1e942348185022a 0x1ec42f8832d0896 0x26c1e589c30d2a 0x8f410282d30c12) (w 0xcb618580c9085a 0x8f43d286df119d 0x17743e488230f62 0x18a421682d3133e)) (q (w 0x146c59c444b865a 0x6143eb81790a2e 0xf2c411844b08d2 0x10b416986090136) (w 0x1f24314899f0bbe 0x28e2169c32d0bba 0x177e3d2844b80fa 0x1bcc19887e51352))) (q (q (w 0x1f1428d88250f72 0x267c3e4830b05a6 0x18a419685c30bba 0xcd2169c205085a) (w 0x3e447a430b87fa 0x10b64018796865b 0x1e1a34ac7fb0f2d 0x22123bfc2b3178a)) (q (w 0x1e9419582b308f2 0x2ef40088083066a 0x32404983ff0166 0x6ba195c5e50486) (w 0x11c41ea87b900e2 0x18d456787c70afe 0x1bec39182750c66 0x1e1c3c087a9104e)))) (q (q (q (w 0xacc3bf81190ef6 0x12a40588bf5089a 0x1f2402085e50486 0x324405832b0f7e) (w 0x1fec16082c3007e 0x29143d241198f2e 0x1e5c21682430232 0x2b627a80ac8233)) (q (w 0x90c064842d0232 0x9fc05e41198f2e 0x1f2c06481190f9e 0xde4604411985a6) (w 0x18d4567857f08e2 0x209c37d87230c66 0xacc3bd87870f02 0x1f243cb824305a6))) (q (q (w 0x11e44c08230835f 0x51c121862905a2 0x10f2118c7970f4a 0x18d43c8872f0446) (w 0x3dc307842f0462 0x1f2c06484a90162 0x9943cb824305a6 0x17c43e781af0f92)) (q (w 0x3de08c842d0f62 0x541a483b71591 0x1e9419580b3092e 0x1c4041880b059e) (w 0xffc5238bbd03da 0x3dc3df809311ee 0x324216862905a2 0x9942f887970486)))))) (q (q (q (q (q (w 0x5608c87b10f9e 0x2b612180ad0191 0x1ee41d684090745 0x209c31a84790a26) (w 0x32405887370de2 0x1e5c12182d30f96 0x5441887c90be2 0x10b408c87b1015a)) (q (w 0xee42e940158f2e 0x149c2928489115a 0x18cc31a858506b2 0x5d42c181dc815b) (w 0x94c09240f78322 0x300c0848225059e 0x8d43dc807b02f2 0x2ebc2008243148e))) (q (q (w 0x1e5c4cf87c90126 0x18a416880150bba 0x101404789d8802b 0x1e5c00a87bb010a) (w 0x267c1fd8bae8233 0xb4408c80ab0f76 0x563cb80150c52 0x4ca055c1fb1629)) (q (w 0x466024846d08b6 0x5600a82430f2d 0x18143038b6907b1 0x15943d441338bae) (w 0x7cc0fd85bf02eb 0x7765a28334835f 0x271a111c66113d1 0x114c5c242318bfa)))) (q (q (q (w 0x9bc2a68a2284a7 0x2c6440e4275847a 0x21c41f432b8a8a 0xd6613e891a8693) (w 0xefc464875b16dd 0xe8e30385da86f3 0xde21eac55f09d5 0x119c41541338266)) (q (w 0xde61408b0106c6 0xf6616087d70d55 0x4843d283970d55 0x1ee21fdc7a9022a) (w 0x25cc1bc442d9806 0x9c43d487a5072e 0xde221ec25f04de 0xde63d487a5072e))) (q (q (w 0x1e941ecc39707b1 0x11c63d48271087a 0x1e941bc89750f51 0x15fe44687a486f3) (w 0xd8a03fc07f15bd 0xa0614089751602 0x1ab22e9c5190f71 0x1dc0cf460787ee)) (q (w 0x18cc430886f090e 0x1f943fa8713127a 0x1bc437986db104e 0x1fa0cfc3b90bca) (w 0x15fa03fc46d005a 0x2f9c04646ab97b6 0x1fc140472f9406 0x23c40388b9480ff))))) (q (q (q (q (w 0x24bc37a80890d52 0x9f4007823d05be 0x181423383628503 0x9f40638a5101d2) (w 0x10dc1dd897881d3 0x45403e80e88e6f 0x7ec074cb010502 0x1abc3d287b704fa)) (q (w 0xa74124842d087a 0x1ee400a87bb0f9e 0x9bc50e87a88503 0x6c2ee8b970f92) (w 0xb4c3e582810f8a 0x8f421687cf0f76 0x57c0d94281802a 0x1c4433e81670316))) (q (q (w 0x24ac21d854f01ae 0x2a452588b112ce 0x1fd435486c702bf 0xb7c37986f50d9e) (w 0x3c11e87cf0242 0x1abe0fd87b9002a 0x2b5c528860516d1 0x21c13e8b01172a)) (q (w 0x204499477f88c6 0x29cc0ee81328f17 0x1d6a099c3f7077e 0x4cc12981dd8c0a) (w 0x1abc3d24133877e 0x1ea43e7843d0efe 0x1abe216829d0f16 0x29043e485771295)))) (q (q (q (w 0x1ee43df83330a26 0x2d1449c47918bca 0x23d45708bc3085e 0x1c43c883e3077e) (w 0x209c3548747156a 0x24bc37886f50df2 0x9bc3e2812f141a 0x1e2c3d481fb0d5e)) (q (w 0x3c11e87cf0136 0xa9415387b9002a 0x52140c281085a 0x1302074c27d01d2) (w 0xb0401f87d70766 0x11e421780e90586 0x209c3fa893d12ce 0x7ec53d86f10de6))) (q (q (w 0x1f2c12487b704de 0x8f433487a505a6 0x267c20780c9002a 0x1ee4216809b0c52) (w 0x543e782810f76 0x2240388b0881d3 0x3c11e892f11e2 0x76451f89a48587)) (q (w 0x122456786370f92 0x1ce4161811b009a 0x14ec1ba84370e6a 0x1b1c45889671256) (w 0x1bd441387f50d52 0x29ec3fc86f10de6 0x17943db826f03f6 0x19a43d28249001e))))))) (q (q (q (q (q (q (w 0x3a41f18015047a 0x10b43e787b90f76 0x2ea45e140e98502 0x1c420c5c1670316) (w 0x6e20ecc54f0a86 0x113c06b87110a4e 0x2a433e81d90c26 0x7ec11e81211496)) (q (w 0x8b6116889c81af 0x21c13e877f1236 0x15dc0c580d70f4a 0x24f431987c5090a) (w 0x1fd435486c71622 0x1bcc37a88270d9e 0x17940fd8a7b0de2 0x3c11e842d0f9e))) (q (q (w 0x1efc1998629133e 0xb62161c7b9002a 0x24cc09080710eea 0x10b416187a90f6e) (w 0x54124800f047a 0x9bc40642c38f72 0x1ee4007815e889f 0x1bcc3fa86cf03f6)) (q (w 0x29ec37a86c70d52 0x54090823d0f9e 0x1c43d387a482bf 0x1bd43548ab502be) (w 0x4cc3e2823d14f6 0x1f3c124844f0586 0x130600a87b9085a 0x24cc35480711569)))) (q (q (q (w 0x13044f687a90dea 0x113c16181330f8a 0x8f421687cf0f72 0xa040748249002a) (w 0x4ce098867c81d3 0x134567894b0f91 0x7640c587350266 0x24ac242857706ea)) (q (w 0x24f431988b112ce 0x209c3fa86a90d8e 0x276c37886f30dea 0x1ee4007842d03f6) (w 0x1ec4151823d04ca 0x543e785e501d2 0x1efc4cf83330ebe 0x1b7c3d2842d0c52))) (q (q (w 0x5411e87b90f76 0x942140c0e90f62 0x8f453e813310ba 0x92a099c265001e) (w 0x13424481910b8a 0x1cd439c81330236 0x24ac1ba84370e22 0x1fd435488b112ce)) (q (w 0x1bcc37a86db104e 0x1fe436f89db0de2 0x1794151823d04ca 0x1e9414083e30ebe) (w 0x10b43dc87bb0dbe 0x3a43d88015047a 0xdd422842818f9e 0x35c45889671256))))) (q (q (q (q (w 0x18cc24285770316 0x1aa436389b1127a 0x1bd441386cf0fea 0x7ec4ed86f10de6) (w 0x994151823d0bca 0x9340b0867c81af 0x148406a8711049e 0x1794458896706ea)) (q (w 0x18cc52580a9090a 0x209c3fa86a9127a 0x1bc437986f50db6 0x8f42f2812111fe) (w 0x5413282a3001e 0x58640487a481ab 0xccc06b87a901aa 0x10b431487bf133e))) (q (q (w 0x1ec43dc8015001e 0xa041e587cf01d2 0x35e23c811c81ab 0x1ec413282a302bd) (w 0x1cba0afc7cf01d2 0x2a442198a7d0d3e 0xf6c1fb87c5025e 0x22c44b38375085e)) (q (w 0xa8c00785e51256 0x1b6c1df83e304ca 0x1bcc3fa86f1104e 0x8f44ed87a5010e) (w 0x1ec43dc815f002a 0xa0406a87cf01d2 0x1f14217860682bf 0xefc3e78bdb12ce)))) (q (q (q (w 0x8f447f86f30fea 0x1f3c13282a3002a 0x3540af87a902c2 0x10b407487b10502) (w 0x3a655089b081ab 0x18920afc23d0029 0x1eec23082310b1a 0x9fc05e87cb05a6)) (q (w 0x58606a85fd085a 0xb7a0c5c27f01a9 0x25cc3d4826d03f6 0x12b43a586fb053a) (w 0x8c600a812f08fe 0x7cc3d4816d0345 0x1bec11882dd17be 0x2d0c23784ad0e96))) (q (q (w 0x1eec0c58bb9085e 0x1f1400d812f08fe 0xb442fe815f02c2 0x18a44cf80d50c12) (w 0x58621680150f7e 0x88c2eb85f9178d 0x1c4230851b0f96 0x3c51b80a90f76)) (q (w 0x1aa406a842d0f72 0x4840af82d90dea 0x5843d882a3002a 0x35414b87a504be) (w 0x68e5d287ca8317 0x62e06a818b017a 0xa5c118c0871791 0x27743dd87a508de)))))) (q (q (q (w 0xb440c587c50036 0x267c3df80d50c12 0x5843d8842d0c52 0xa8c074401b82be) (w 0x1ee436f801481d3 0xa5c3d2827f0f62 0x181a0b0c15f01aa 0x62e3dd875508c2)) (q (w 0x35400d83e302c2 0x1f2c169818a82c3 0x6c1f18161017a 0x2734125416181aa) (w 0x23d404681910d3a 0x120c2e28aac8317 0x24ba126c5f10172 0x7ec52581270316))) (q (q (w 0x1be42f8812f001e 0x209c12686f50d52 0x49e5ef86f10db6 0x1ec43d487a5047a) (w 0x9fc55b8295052e 0x35400d83e304be 0x543dc81610f8a 0x17f45f281848503)) (q (w 0xd741c08125023a 0x14643e38af910a6 0x3243e585dd0f92 0x18a43dd841305a6) (w 0x1ee430480150136 0xb0e0b080d50036 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27179368452),(10,8523358232),(13,117661166985281),(23,108312365498509),(24,66498447197157976588894356),(28,222654191878160),(36,4543804502870635901827303691452564),(37,4686035998007800537148),(38,1765446791144415257),(39,128451320029296518781566984),(41,8117414166479666126993),(47,9445818464107209826449),(63,959371186785329309),(85,38388006913682204338356269),(86,19185066738726219515021015080199619458378941300305114117292062),(88,572022029566877753),(94,139104395993276),(98,1126003273486295197),(100,1008876143438897217),(106,138551887913025),(107,14497275999),(108,49851810672715961867109540743935664145),(109,2335001),(114,56825859922511189674983568),(116,314466089639638480372413956121),(121,1585320401322631191),(123,1022576859644805406342852763693),(125,3166831054731319291781066349023288816226664452),(132,7379557918178389729428),(134,2804112281281264459785),(139,703177749821822150881258446868),(140,4543787171710085906503455103713428),(142,14899937495),(143,10330428898801078140945),(146,137454457495767),(147,1416229363955741625151199776496223030654246937),(152,10330559518034148663301),(153,2507397693129497159256261755610032406624211512397834453017),(156,106114550341789),(164,9408965510005369086167),(171,5192853998051396058752934149816464),(172,1008911880453062808),(174,42540448223625630260994933500086059166),(175,8523358265),(176,123708480938049),(177,124825206662251983023669283),(186,139104396091436),(194,8117522257818525302908),(195,1126004373065261084),(197,427414925324075178692039546304134048251908),(205,119686976898087566174306320),(207,240212319161812075423204959751833901306339014757023769),(209,1966280),(212,1531277205727518740),(215,9445872508950125486129),(219,97019876106786244644732945),(224,628946386187150598904642666669),(225,71334187369106840803950749),(226,141304359002208),(230,76473450421188901289287837),(232,14020088513048997437500),(236,1837537374759501869),(238,129207985914043),(239,141304223744096),(244,120409141239980),(254,90673421238057828436123665),(259,34155881083312061513179161),(260,132503030833310),(266,131954281685164),(267,309510702520570672447161049110),(273,9335178533710396661980),(278,7859173265745850376340),(280,5152358506206670995293271810867357),(283,12349391007),(294,7748657933326583041130878101348381),(296,94905288805022433112514586),(297,128657961754837),(298,10268016668),(314,37783433323428039880974361),(320,109963847393345),(321,1139548158436941981),(322,139104396026049),(344,106115691405456),(345,14020088513048594620445),(353,116561655357505),(356,140200551866512),(361,69826572361793),(383,7121298999746992775321),(389,1035951623917723847),(391,12544200348022356475909),(402,8412688192243150422164),(405,314474553079768606944964878361),(406,387334858533429264),(413,9445872506202085826686),(415,9335178527111715979421),(420,123709555384477),(428,117110539223197),(429,32040076422541273759055902),(436,1585320401457225760),(438,732877429989478315204108558359),(439,1531270608053706772),(444,1013414382312718364),(447,1153054011731583152),(449,1031448573710500004),(456,42540184510210216843025164645447368877),(457,12987016787981436035104),(458,8892371096552391483593),(459,1220636),(463,3791507817615355368675411977992544712990556176),(465,124259512500411),(469,8892402629995448893585),(486,140754468315293),(490,1085493419445952708),(492,8301895123514074308636),(500,2393557092255444856382902600122388),(501,12618104419007823659030),(504,76775054659707574850060360),(509,8301877042036697473049),(523,129661795582611912733138970),(524,124834135071054884078067732),(530,124259781009618),(534,1867976),(536,1139543211976417403),(538,12987079838376621506589),(541,1711436583984922653),(542,8301890619911224959037),(546,12987016787980898795549),(549,1144037465084444829),(556,9335106469518751998149),(567,121504357056540),(568,8301877075023455821868),(591,9445881521099398373520),(599,9224444023324234522794),(616,463925193485156356),(617,124825391170226766032961571),(630,1139543212245663908),(631,102767144293932924563808341),(632,1139539913710534820),(636,9445872513899808170189),(639,77078245412923037732814998),(660,129359564199774646644260906),(671,77380587633869977913401562),(682,132507057733676),(684,130307497607341),(694,132507057823962),(700,314470925933212748697324224541),(702,9445872513899271192773),(703,14429937692),(719,9372026982013385588934),(745,1638501),(751,1144037465084444700),(752,12618144956902162473030),(759,11843372712350867529757),(762,8707894645867127799956),(779,37783433377464638339522585),(780,9445818439364976771232),(781,6085265131475919128367183379595293),(791,84627943612281336904228886),(795,1720444884026638398),(796,12618104422856248696854),(820,314474552046588807581108772889),(823,26105626628),(824,213862125879372),(825,26374062084),(826,3320567072149603573764),(827,26642497540),(828,220459195646028),(829,217706389553168),(830,27447803908),(831,1139529467410686109),(832,3514709),(833,3547417),(835,3219725),(836,18052562948),(837,3350797),(838,213858098855952),(839,215507366297616),(840,4612172460518827106333),(841,220455168622608),(842,1556504),(843,224853215133712),(844,126035018195834416413818922),(845,128452869835063674763231274),(847,3252503),(848,309521885195082572209284390934),(849,76473265985273360310304932),(852,3449113),(853,532370738860816500126864883768),(854,120960776315090),(856,1783461189653897241),(858,3350811),(859,3416349),(861,3547421),(862,106115624018070),(864,130568490019389275818967082),(865,3252519),(868,3547433),(869,8762572946291360677762246310854676),(871,3416365),(873,37783433323407697775009804),(874,3547437),(875,124826092376219787239112746),(877,3383611),(878,9335137999114458603724),(880,130307564798179),(881,210469454010731877566282670102),(886,3350847),(887,1153060609002528941),(893,3547457),(894,3187015),(896,3252549),(897,3187055),(899,3252551),(900,279806488991789448598548226052),(901,96718677692073663508447261),(902,217710416576588),(903,1441187618913198097),(904,224307486343244),(905,126035018231859363464044579),(909,3285329),(912,8707894648066151055508),(913,3449173),(914,37782916742528135302717465),(916,3383639),(918,3449175),(921,3481969),(922,216061149134924),(923,4612235507615410913300),(925,3318111),(926,562166743273912865331638794849408153772036),(931,3514721),(932,140200350539946),(934,3416421),(935,3449189),(936,1126003273486278719),(938,14160674900),(939,1067470223769706644),(940,72845197015620544632070284),(941,137454725931218),(942,8191345281055680061597),(943,15369216044),(944,8892235962171398496401),(945,8154420251766474367133),(948,8043699254927570722989),(949,192967377928208),(950,15237560108916392214578),(951,77077913344507014825640081),(952,1130524467246309524),(953,140203505017030),(955,34155733455309678097702937),(956,1153060607593250989),(958,1022438076189417623),(964,11843381705806361141307),(965,125908377100461),(969,9224407969235293659309),(970,83573017853976),(973,869298644414054428),(976,14020088513049668526157),(1001,8449599696438547857609),(1002,12986944727088997072925),(1003,123706736386205),(1004,1711436585125814331),(1005,1135036313546424476),(1006,1153060609606910145),(1007,477431043625074692),(1008,125906699264021),(1009,139103926231261),(1010,3416405),(1011,1445706063625732116),(1012,386576056485749317008611684165726412865540),(1013,26295833830209098598187012),(1014,47189459978138878384724701075998933008),(1015,2629913),(1016,12349391001),(1017,77380144799411771899379857),(1018,3416445),(1019,4237577170254507194879996338816927154452021273),(1020,2535603287145631800695834573996057),(1022,14056711752231344865312),(1023,584378427639960483573290868876),(1024,1153054011597389873),(1026,120406859235476),(1027,12987070831177568067609),(1031,120960776315028),(1032,96716463925156082222342169),(1033,999917878962200774),(1034,125902470520893),(1035,137454121869525),(1036,1139541013557977306),(1037,38387896273766103323918406),(1038,11806425149670160572441),(1039,16779067605),(1040,12987079838376689066016),(1043,3383679),(1044,12986944728738130567197),(1046,118209178165392),(1047,14295728312),(1048,16979796012),(1049,37783433305411993916112928),(1050,2892097),(1051,1445708813008863264),(1052,2292152471272627305893066048929821),(1053,140204713017537),(1054,1153060607123480733),(1056,140203706269883),(1057,3911115109377417396240),(1058,3137889),(1059,16779067541),(1060,12349374617),(1061,1253479),(1062,16979795996),(1063,139104127590618),(1064,119310501748822),(1066,119310501748820),(1067,125907034898605),(1068,12617973913),(1069,14295449750),(1071,1148557008570163405),(1072,1531271707766587412),(1073,9445872513900143411373),(1074,9408924974859943682249),(1075,17114325136),(1076,15385147560759206051860),(1077,1711436584052031547),(1078,1031443076219478164),(1079,14020097521898190503981),(1080,8523368657784919367830),(1081,1148557009375518910),(1082,1153061709319864540),(1083,1153060609606656197),(1084,140200081875097),(1085,139103724937389),(1086,129757876101316),(1087,106115422945430),(1088,140200686117008),(1089,1148557009375428796),(1091,1153060609002799292),(1092,16980598988),(1093,140200283406486),(1095,137454457340017),(1096,77380661308241986201305238),(1097,9445881521098324631742),(1098,9408979025751650787518),(1099,1126003273486426285),(1100,1126004372998037658),(1101,34156065550755547924774942),(1103,8523395679382683590806),(1105,1062975421309165769),(1106,1711436584052031539),(1107,12617719956),(1108,1535796200598241372),(1110,94905362591999278646181930),(1111,139653010940059),(1112,1711437685778645052),(1113,387328261664989188),(1114,131403519107230),(1115,1139543212782600410),(1116,633902378359572664730294550702),(1117,139104396091610),(1118,132504104607902),(1119,1153060609606779073),(1120,8117540287063797637321),(1121,77077913371531360161218726),(1122,132506923606212),(1123,1148544910921769104),(1125,132506923622598),(1126,1148557009375551696),(1128,1040457422299799716),(1129,1139531116543770772),(1130,120960574963908),(1131,8449599696438547857613),(1132,97318457319582),(1133,122607426191521),(1134,4648863265240255807504),(1135,1126006022332702874),(1136,2535603290470620526492734053548057),(1137,1153060609002873020),(1139,1040457422434017446),(1140,9445872506202757030113),(1141,3514649),(1142,128655344099495),(1143,1062976521022054601),(1144,10330505474838620217364),(1145,1531332181376016404),(1146,387334858734755856),(1148,30528955996465790573584409),(1149,1085496718316232877),(1151,96716463925155532466528281),(1152,14429913254),(1153,1531345375045648404),(1154,12987016787981905764384),(1156,828750302635262088),(1157,16980598910),(1158,1031448573240443021),(1159,125906699264148),(1160,12953551001),(1161,12953551012),(1163,1071980970558169190),(1164,990895282853224588),(1166,117110606332057),(1167,14020088513050473963580),(1168,12986944727638283100185),(1169,4612068869479650795545),(1170,309521886043754412736338427924),(1171,1531274456545517588),(1172,1531291499445788692),(1173,1711436585058664493),(1175,160950341060645181805954252808),(1176,6491103979008908063310804175585288),(1178,14020097521897922068509),(1179,1711436584387567645),(1181,1148550411634622662),(1182,14093884498194169839678),(1184,8117414171977224265876),(1185,16040427691),(1187,1148550411634647238),(1188,9445881521099398504670),(1190,15385147558010427047996),(1191,12953575568),(1192,995414278663643334),(1193,12618577332155284381778),(1194,995415928669397190),(1196,131407546106060),(1197,9445818454760153022640),(1198,1531274456680013844),(1199,633902378027427675967910707373),(1200,9298154428528259072029),(1201,9445881516150924902576),(1202,995415926924345531),(1203,1711437685778513980),(1204,1153061708111863998),(1206,132506520682669),(1207,9445818464106203160752),(1208,1148550411903049915),(1209,1058450378654703789),(1214,1153061707172241598),(1215,118210252177567),(1217,1067482317055295675),(1218,77380144799411771899830473),(1219,77380661380305079072645321),(1220,14429962424),(1222,114860497212360430753120276),(1225,1139543211641413805),(1226,3763460089245669244944),(1228,16779067607),(1229,11678310503),(1231,17047404663),(1232,127008090284233),(1236,12544222866021097381913),(1237,3345258796717459880927393157022775789674954756),(1239,1080995318115123374),(1241,33853834064321745101848592),(1244,1022608296254307197447427514450),(1245,1153060609606779037),(1246,96718751334931471333040153),(1248,1867889),(1249,1884273),(1252,11806208974139200831535),(1253,96716463916148333211803673),(1255,1531270607986597908),(1256,7140240110045289796707033200984080),(1257,12953550996),(1258,12617678885),(1260,972878684850667668),(1262,38386973832963681618952221),(1263,16980123796),(1264,1261043631469527057),(1265,869299194305052832),(1266,77380144799411771899715744),(1267,77380144799411771899748512),(1268,9445872513900143747292),(1269,9445872500152691040382),(1270,96717644530288698296041497),(1272,49851485795126144171606686325478227984),(1274,124826092412243085021896739),(1276,1153027620231053472),(1277,1153054008711544992),(1278,140202900938967),(1279,12953567382),(1282,106115556016156),(1284,1531274456948449348),(1285,11806488200064943980591),(1286,96717644530287598515912729),(1287,96717644530287598515888153),(1288,454917994230415364),(1289,1153061708514549982),(1290,1711436583582261277),(1291,983015062842888521827097870340),(1294,132506655170733),(1295,9445881516151260635344),(1298,1715922041267961924),(1299,1715922041267847188),(1300,7268580161728188489753),(1301,16779067611),(1302,37783101282034713109159961),(1303,37783101264013717529911321),(1304,37783433354953238614933524),(1306,562999986905186364),(1309,9445818439364708245664),(1310,4612068861783069401113),(1312,14093884496544365551703),(1313,309517654212968340239942025248),(1314,102816686514329),(1316,127006546272400),(1318,1080995317913796775),(1319,12544321951810170626073),(1320,1126004373065261213),(1321,128654404575399),(1322,72846488485888830138253452),(1323,1153061709118038183),(1324,1445724208050831420),(1326,7859258841836089974932),(1327,9445872508951536042110),(1328,1062975420973555876),(1329,137454121836757),(1330,29319919496391667547873300),(1331,77380624486822979907141840),(1332,127243427466073787505082404),(1333,14093884494345342271579),(1334,1139531116745236628),(1338,12618104422856248696902),(1339,22971287808256118655918084),(1340,8707894651364618895560),(1341,11806479192865823457325),(1344,21104030026469165131906984044103401497),(1346,1711436585461702716),(1347,104465953988767),(1348,16980287681),(1349,14295769261),(1350,71027970998599562123657232),(1353,1711436585059000380),(1355,1769961385082691605),(1357,12987070831177568526368),(1359,2810177),(1361,1148555360107765935),(1362,9445881521099398504607),(1363,9335178533708785746077),(1364,1085496718316462281),(1365,15385147566806989971476),(1367,37783433305411991768399901),(1368,12544348967910376710164),(1369,1153061707440677054),(1371,139100905529407),(1372,106115221536912),(1373,14056563113100126093320),(1374,9445602263834016809136),(1375,12953297044),(1376,628950013739444769074527568045),(1377,1153060609606516829),(1378,139100973129882),(1381,37783433251362199170162713),(1382,37783433260371047692345364),(1384,905332389906620425),(1386,12752191637),(1388,37782916796570231319535641),(1389,309521886043731894736724926489),(1393,14899929286),(1394,968380035106193552),(1395,1157531219791380630),(1396,106115422945446),(1399,9445872513899740758189),(1400,8449581680390569533588),(1402,1144036915731415198),(1404,1139543212379906244),(1405,1085493419445952713),(1406,14765719765),(1407,9445872513900143796412),(1408,986392784616775837),(1409,10330613561229207322641),(1410,14093884496544902397999),(1411,8486502191235264479382),(1413,141295700803680),(1414,1711436585864364092),(1415,1153060609606656188),(1416,14093884498192760496190),(1417,138554573095021),(1419,1153027620231151792),(1422,126456589303958),(1423,16980123801),(1424,14295769245),(1430,11007107220),(1432,309517654212968341339722088480),(1434,8117414171974807978028),(1435,218258829721623),(1437,1153060607928795180),(1438,9335052420825262547101),(1439,1031445275377049801),(1441,139103926198485),(1443,1144037465151692948),(1444,67402226679026490905428000),(1445,1148550411634622630),(1446,792315780876008606474164346905),(1447,1153061709118488743),(1449,1148550412170936464),(1450,140202900865211),(1451,11806208974138999308297),(1452,1139539363686490316),(1453,1157565307067269232),(1454,9445872513899673854140),(1455,128657693253789),(1456,1148550412171428044),(1457,77380144781395173091844241),(1458,8892384611750058344649),(1460,1053968221517553861),(1461,14020088513050138386509),(1465,140200283259030),(1467,8117526774615044055188),(1468,140203505000658),(1469,15436791927),(1470,139103926198429),(1471,9445881512302231519422),(1472,631424986680928959785380331678),(1473,905319193217540233),(1475,1153054011731837073),(1476,1153060608666984621),(1477,106114550341785),(1478,1148522371202113693),(1479,1148548761561784510),(1480,9445818463005819019409),(1481,224498070679935175800871762259560647587450066907037700),(1483,2576175540642705673637249776287769),(1484,63473212966842433723160157218182742092),(1488,4612235510914549817373),(1489,4686035998007800373277),(1490,1638513),(1493,633901773896662857417586540744),(1495,14497276057),(1498,9224407969235293659286),(1500,628950013739467289273566757052),(1503,972878685320454292),(1504,1638503),(1509,1144037465151144022),(1517,38388006895667805828874269),(1518,1139543212782469324),(1532,1085497266528452719),(1540,1867879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f45dc81dd1685 0x11bc11841dd877e 0x8c61e586090f4a 0x1aa43d487e111e1) (w 0x23fc13186f5024e 0x7743d882a30462 0x18a416882c3085a 0x6c1f187b901aa)) (q (w 0x5843e28015025e 0x1e6200dc28102be 0x1ec206ac27d04f6 0x1764356412781d2) (w 0x77618d836282c3 0xfac044809f1261 0x1b2438782df132a 0x1dec3c387290df6))) (q (q (w 0x7ec287886f02d6 0x1ec421e8acb06f2 0xa7415182a7054a 0x542f2801b0672) (w 0x267c05887bf0772 0xf641bc409f8c52 0x2182140c7a50f52 0x27410c8677062a)) (q (w 0x209c39183eb015a 0x2763bd87810e52 0x2743d08a930fed 0x19ec4ca873f0ece) (w 0x282c16c89cb0d2e 0x6c19c80150e1e 0x2c43df82d30bca 0x67a04ec629133e)))) (q (q (q (w 0x24f4458848509c2 0x1bc437988270fea 0x19a43df850f013a 0x18a44cf80b1002a) (w 0x2ac14087b104ca 0x2c425480150cd2 0x1f3c04f8629133e 0x27e28787c8813b)) (q (w 0x6c1fe87c71342 0x2763dd87c7013a 0x18b43d88ba10afd 0x267c3e285e50546) (w 0x1aaa056c0c90c52 0x18a44cf8015047a 0x67e11e8b968163 0x2b405887b104ca))) (q (q (w 0x5404e87c50192 0x2d9204ec7bb0f9e 0x2c0452885d50c0a 0x9ec0e040ad84fa) (w 0xb7c0f981fb0f52 0x48415987870df6 0x205411e80ad0f4a 0x7061dc87248163)) (q (w 0x1ec4058c3ad0161 0x54314829d0546 0xb4c3e585e50036 0x10bc03e8940854b) (w 0x29ec37987f512ce 0xa0413e82c10fae 0x1f2c2f286290162 0x1e9440a801b05a6))))) (q (q (q (q (w 0xa9400a815f0cd2 0xe7c07b87c88163 0x1bec0fd86cb13c2 0x24ac37a86a90fca) (w 0x1bcc3fa89670892 0x24f400a87bf102a 0x1bc44138629133e 0x94433e40f794f6)) (q (w 0x121c07b8077017e 0x18a43df899f127a 0x209c36d80150cd2 0x22c40ec86b50de2) (w 0x1bcc3fa8967086e 0x24f207bc81514f6 0x4743e484790bba 0x209c07b83fd1342))) (q (q (w 0xa9400d8a7b0de2 0x1d7c05887b102be 0x540af86690f4a 0x1f3c04e87bb054a) (w 0x1f140cf80c88163 0x1eec04e88150162 0x3ba04ec7cf002a 0x1e94043846304fa)) (q (w 0xb7c00c81150242 0x1ec413781fb0da6 0x2742f280150546 0x21bc3c386fb02be) (w 0x57c05587cf04de 0x94c57e40ab8f9e 0xa8c3d8827b12e6 0x2c600d8403053a)))) (q (q (q (w 0x1fd44b3842f15f9 0xfec16c80f78de6 0x6c201801508e2 0x1ea4058815f0f9e) (w 0x26f2055c09d0156 0x6c201801501ee 0x27405587b104ca 0x1e92055c7cf02be)) (q (w 0x100c05580b18692 0x2ae3e3809d0036 0x1f4a07bc27b105d 0x184c217819f8786) (w 0x20443642518a92 0x6c04e840304a7 0x9d400a40ab8156 0x2ac3e287cf0bca))) (q (q (w 0x10bc02487b08503 0x26c168883301d2 0x11fc00a812f0bca 0x1f143e78ba30f4a) (w 0x4643d840498156 0xa4c0af804904ca 0x26c16882810f52 0x2e8c3d28087002a)) (q (w 0x1f3c00d83f90f7e 0x12604e80ab0f8a 0x2bf408cc3950f91 0x1efc19587cb0a1e) (w 0x1ec403f87a51746 0x1f1400d829d0546 0x2743e780150156 0xa9614087a90092)))))) (q (q (q (q (q (w 0x21c4138b111795 0x2f6c4f687a50de2 0x5431482a502be 0x1f3c05587c5013a) (w 0xe5c11640498092 0x1ec43d2807f01ee 0x1ea4024826504e2 0x1f1c04e87cf0502)) (q (w 0x1efc5d187ce8093 0x1f1404e801b07f2 0x1d8c1ef407f8156 0x1e94043827d0786) (w 0xa7415187b100fe 0x27400d8049063e 0x1fc11e8a8080ff 0xfe43df899f08fe))) (q (q (w 0x2ac3e2801b0c52 0x1243e78815002a 0x2042fa407f813a 0x1e9422386130a76) (w 0x1fd412887cb015a 0x1ea40fd8a0d0de6 0xa7415187b10f16 0x1f3c40a80ab0f8a)) (q (w 0x12403f823d063e 0x2b600a801b013a 0x2c443aa808107b9 0x2b44f686f1104e) (w 0xf2c00a807f047a 0x1f3c40a80ab0f8a 0x27400d8049063e 0x1fe03a8a648093)))) (q (q (q (w 0x1fc3d28b7d0399 0x27631687c91552 0x103445785c30bba 0x2f456287c50192) (w 0xa741518ab70f62 0x6c00a809b0c52 0x1243dd82d30f96 0x160400687ea8157)) (q (w 0x10e418a873d0e26 0x257443087b106de 0x267c319827f0772 0xff421880bd0f7e) (w 0x209c03a83390c52 0x293c06440ad8fca 0x2a405280ad0f8a 0x1bcc37a87e50d52))) (q (q (w 0x48403a82d90de2 0x1f2c024801b002a 0x112a056c15f05a6 0x17740e6c7c90662) (w 0xa5c05e80c9081a 0x18a405580ad0f4a 0x12400d80150136 0x1f1c3dd82d30f96)) (q (w 0x1fc23c8ae28157 0x177c12f80bd0f8a 0x170c2ee87c90662 0x97c05e80c9081a) (w 0x5404d86290156 0xb4c3e580490036 0x160434c40ab8f76 0x1cf450881910a82))))) (q (q (q (q (w 0x18bc4f081310fd6 0x1aa41e9836f0832 0x1bcc37a87e50e26 0xce40fd82d50de2) (w 0x1d409083b90036 0x1ec43d487a5002a 0x97c13f8295052e 0x57c0248431017a)) (q (w 0x267a056c2d30f96 0x3242e185dd013a 0x2b1405e88af0f8a 0x6c00a8629156e) (w 0x1eec16987cb0092 0x27615187b1053a 0x2ec010851f06b5 0x45c06e80e106c6))) (q (q (w 0x10bc232845512ba 0x12a403a8479097e 0x1f22116c7e50d6e 0x17744cf82519342) (w 0xb52151c6290503 0x48411686f303f6 0x8b612f83ad0cc2 0x16ec30f85f90b41)) (q (w 0x123c01e805b1176 0x198425f84c902ae 0x74010884282af 0x38408b84190b06) (w 0x209c35b87e50c76 0x7ec16a86f10de6 0x119422a83630a3e 0x26843e48157085e)))) (q (q (q (w 0x18a416880ad0f7e 0x48406987c70136 0xa8c12f843100ea 0xa543d4822d075a) (w 0x27405e827f0f62 0xb4c3e5815f0156 0x5400d80490f76 0x7415180c8803b)) (q (w 0x7605587bb0036 0xa5c05e82810191 0x6c314801d0f4a 0x1eec16987cb0092) (w 0x240c0ae401d8156 0x16c3f282cf1312 0xb5410986f30076 0xb4455b827f0436))) (q (q (w 0x1d4090815f0c52 0x7940f9825f002a 0xeb42df81bd0b6a 0x13ac18484ed017a) (w 0x1f2c2ae866111d2 0x7400d87bb05a6 0xcc4571405b8092 0x1fc3e48479013b)) (q (w 0x3242e185dd133e 0x54314805b0f8a 0x88a02dc01b0f76 0x23a42348afb1112) (w 0x267a03fc55d0cc2 0x1fc06485dd039a 0x124314805b0f4a 0x1eec16987cb003a))))))) (q (q (q (q (q (q (w 0x9fc312401d8036 0x2304444405b8bfa 0x100c230807f8bae 0x11840b0881e8157) (w 0x12400e80ab0806 0xf0435640ab8036 0xb6c3c487b0815b 0x2f60248ab704fe)) (q (w 0x1d1c2fe8ac30959 0x207407486f90f62 0x48413680bd02be 0x11fc0248205002a) (w 0x7400d83f90f7e 0x1ec42ad8b888193 0x57c3bc89dd1686 0x1efc06487a9052a))) (q (q (w 0x12400e801b07f2 0x1ec42bc83f08193 0x6c19c827f017a 0x54090801d0796) (w 0x19ac0648049040a 0x1f143e5862905a2 0x32628b87ca817b 0x17b40da85270c61)) (q (w 0x1c5c02d87350a76 0xda425683a1085e 0x1d1c06c84b1086a 0x1be441386b70d9e) (w 0x5ac16f86f10de6 0x57c4ee87b103f6 0xfe43df899f08fe 0x7400d83390c52)))) (q (q (q (w 0x168c00a81210092 0x35c31a40d984da 0x209c3df83f10bba 0x1ec437885f101d2) (w 0x18a455b827f05b2 0xf2c00d8339002a 0x35e3e28049003a 0x1892056c0ad1175)) (q (w 0x2d1a056c0ad00fe 0x20840abc7bf0102 0x1be43a380ad085e 0x57c06b81fb05be) (w 0x6c314826d01b2 0x540908049003a 0x27a056c0c90f8a 0x2cd45a180d791f6))) (q (q (w 0xfe43df89dd0f62 0x168c00e86090036 0x1243d4829502be 0x1fe03f8ac081b3) (w 0x55a06bc0d70f51 0x35c3d8826301d2 0x57c06c807f1686 0x32405687a9052a)) (q (w 0x7400d862905a2 0x2ac3e280150092 0x100c058807f8f8e 0x122055c01b003a) (w 0xfe425240ad852e 0x22ec1e08a6d0eba 0x20f4062805b0cd6 0x19fa058c0870bfa))))) (q (q (q (q (w 0x98407487bf07f2 0xb440af80b10f62 0x11bc00d80150c52 0x124304801d0796) (w 0x1e9405580ad0f8a 0xb452a40ad80fe 0x19ac30a88890636 0x1ea414c83cd1582)) (q (w 0x1e9423780ab015a 0x6c31482d100fe 0x12400e83cb0c12 0x1184201819e80ff) (w 0x13645a187208157 0x157427988a3043e 0x97c14b87a5017a 0x7403f80ab063e))) (q (q (w 0x49a056c01b0092 0x2cfc5dc87bf0bfa 0x1fc05587c50c52 0x5400d8049003a) (w 0x1d543ad40b185a2 0x11ac5a188211112 0x1be43a380b1085e 0x57c13681fb05be)) (q (w 0xf2c31480ad0462 0x1fc05587c5025e 0x5400d8049003a 0x2d0c351401585a2) (w 0x15ac14a816d09e2 0x1fc18f80150f52 0x5600e80490036 0x88a00dc4371411)))) (q (q (q (w 0x22b200ec5fb08aa 0x742024c2190326 0xcf41ce407f8bd2 0x29d40278679150a) (w 0x10fc22480270916 0x19e2055c71b00fe 0x184c4a685e706e2 0x2b63fa807f0c1e)) (q (w 0x1ea4058c90f0f8d 0x13c2d2839d0a32 0x11240558027161a 0x1cec04680ad087e) (w 0x1bac34f86870e36 0xab437386e50dd2 0x1dc06a8249125e 0x1ca437b8203001a))) (q (q (w 0x1c3c37987f50de2 0x92446e801500e2 0xde43e24027802a 0x22940b187de809f) (w 0x5f41b880ab80fe 0x95c053818d0302 0x178c2e385e7129a 0x1d2c34187411066)) (q (w 0x1d0c3fa843f0c26 0x1d2c37d82df1536 0x3f4080804f1536 0x35414e8077004e) (w 0x27843f7870e804f 0x1cdc1b78842817b 0x92405e88dc81af 0x105a06cc015004e)))))) (q (q (q (q (q (w 0x184a074c5e9086e 0x2a4c42184490a96 0x1d0c54d412780fe 0x404027815790d2) (w 0x9e14e802701b2 0x171c2f389d50155 0x4c4307861306d6 0x354027843f0966)) (q (w 0x1aa43a383970fea 0x1bc437986f50df2 0x75c0e781d305be 0x9e11e829d004e) (w 0x1a9c05480470d25 0x1d415686e9015a 0x172410b404f889a 0xddc07d40ab8d42))) (q (q (w 0x2a407080470006 0x24a439386830d76 0x113403a82b30c26 0xc1b980fa815b) (w 0x2a407083d7008e 0x1e0434186bb0e46 0x113403a80ad0f0e 0x1fd449482b2815b)) (q (w 0x35616f86f30fca 0x2b62268075015a 0x178c06cc8990f51 0x1fd406e82b3016e) (w 0x9a07dc44d0d6e 0x1d407d415d815a 0x5740e782de82bf 0xa74013815f0de6)))) (q (q (q (w 0x153c3094027847a 0x57e0fd802682bb 0x1a2c0988023142d 0x5f644987be82c3) (w 0x58438641819616 0xd415641618e22 0x1c440b086ed006e 0x92414e8257031a)) (q (w 0x11242a78a42806b 0x58630187d0806f 0x543d2827d006a 0x1fc37a86a90d9e) (w 0xb7c37987f51256 0x9e013815f006e 0x13a01ac27d0f49 0x540e780ab01fa))) (q (q (w 0x1d406a80270492 0x294a013c027089a 0x8f401340378a6e 0x8e3448022804f) (w 0x13e2248373079d 0x6d40b481670046 0x1e0436a87230372 0x61a011c3b90f0e)) (q (w 0x5401a829d02c2 0x572013c0270242 0x97c3a840358892 0x9c13887a5004e) (w 0x2462013c01502c2 0xfc1b184670056 0x2ae2c9858b0fae 0x145c3e481250f8d))))) (q (q (q (q (w 0x2a5c06b40d58a22 0x35e2f581970326 0x35c0dc804f13e1 0x1b54095804d0d0e) (w 0x18343c087230f0e 0x602027c5eb04ca 0x12a406ac3e301aa 0x157c18e838c81af)) (q (w 0x1324207850f0f8e 0xfc1d384670056 0x12643e487d706c6 0x2acc2c785930b16) (w 0x2c2c3e5864f0c9a 0x8f416f412b8952 0x183402787870df6 0xee409585490402))) (q (q (w 0x26c3d480d70f7e 0x17ac13280150796 0x5406a40d781a6 0x126405540d58952) (w 0x1f2c327864d1566 0x2c2055c4a91616 0x210a095c517072e 0x243c03880bd0e6e)) (q (w 0x182458985470a7a 0x5b427740bd8b46 0x1f243e380b109ae 0x1e0439185110a2e) (w 0x1efc05580bd0c1a 0x5406b829301aa 0x3563d885eb04ca 0xfa06bc23d141d)))) (q (q (q (w 0x5ec0148239012a 0x35c3d482930ffe 0x16bc2c785930b16 0x194c37d866d0b52) (w 0x183c23c87870c9e 0x1f14097843f1066 0x99430482d101aa 0x602014c7b10bd6)) (q (w 0x1daa06ac4a9103a 0x55c259848d008a 0x257405d80d50f8a 0x1c8c3a380e101ba) (w 0x1e043c286fb0d76 0x1d450a844d0f0e 0x5401487a50242 0xa7c14e87b104ca))) (q (q (w 0xa601387b10542 0x1f5c233802b01cd 0x1a403182170f4a 0x1f4206ac03f0112) (w 0xa60148157802a 0x193c326849916a5 0x2244583415d8cb6 0x1fca0afc4950bae)) (q (w 0x920b4c7d708ce 0x28407081fb0016 0x1bec34186bb05be 0x1d450a844d0f0e) (w 0x1a140b487a50242 0x22441680410d1a 0x19442c7859302be 0x1f2c5858365047a)))))))) (q (q (q (q (q (q (q (w 0x9942ff860106c6 0x2e24a84a9002a 0x175c1f783fd1749 0xa4c05e40a1892a) (w 0x185c3d285490f52 0x2c04b80a0817b 0xa8414f8029053a 0x70a005c0270f62)) (q (w 0x1ea42b380a18526 0x30220c0c1f303f6 0x454264840f15f6 0x26c3c386fb05be) (w 0xe9c11e85d50796 0x7640208696830f 0x8240f087a9007e 0xe9c24c86430b76))) (q (q (w 0x14ec30085ff06c6 0x13142c987d6831b 0x61c3e4419f8ca2 0x14ec02787a8830f) (w 0x61c4b18a1f0412 0x9943c386fb05be 0x1e9423383a7047a 0xd8c3df83b91246)) (q (w 0x18320c3c6010bfe 0x6040c3807f031a 0xd8c13285e311da 0x248c3d286010bfe) (w 0x12643df83b90f62 0x16ec2b387a88303 0x230a0c3c1f303f6 0x18e41f38b7b0652)))) (q (q (q (w 0x5b4486418d8772 0x7643e380e70f52 0x18340938697022a 0x1fd438782df00fe) (w 0x634398872b0df6 0x2240348063030e 0x11e432181810472 0x248c3d28467033e)) (q (w 0x2c2c1dc823d074e 0x17541b187bf0f96 0x9942ff86010bc6 0x49e25480150f62) (w 0x23bc02785590f51 0x1bec3e387b905be 0x1e1c28b851b0f92 0x185c05e860d0a22))) (q (q (w 0x1efc1dc823d040a 0x17fc30085e306c6 0xa84005812704ca 0x9c01487b1053e) (w 0x1464058400b853a 0x1e941d08293072e 0x1a343d480ad0e2a 0x1d1c38780d70966)) (q (w 0x183c3c387850df6 0xd94097843f047a 0x18042f183630f8a 0xa7c13280290bfe) (w 0x2c01387b10542 0xa451787c48053 0x2e01387b10016 0x13243eb81e106fd))))) (q (q (q (q (w 0x9e23383a7081e 0xa62b382090141 0x13e07481311355 0x1e1c3c286830daa) (w 0x6d436a86c08143 0x10dc42184cd032e 0x1d942c380a10c22 0x1040738039016e)) (q (w 0x1f43eb803f0716 0x143c3e4817910ca 0xa43d4854d02d6 0x23b40138afb0f8e) (w 0x1f2c3d883cb0136 0x9e23380d306ca 0x1f1c389850316f5 0x19ec3dc867715f6))) (q (q (w 0x4c4053800d001e 0x634398872b0d06 0x190c01382390112 0x119c0cf84790932) (w 0xe9c3d885e30baa 0x1f2c30085ff06c6 0x67a006c7bf0772 0x1254013c3a708ce)) (q (w 0x14ec2da40298cb6 0x2c3e840398c1a 0xd94421400b802a 0xa41b140a186c6) (w 0x18043e587bf0f4a 0x180c3d940298bfe 0x1b7444140a78bee 0x1eb413f8b0f0c42)))) (q (q (q (w 0x2d6c44987c10f7a 0x25945ee40ad814e 0x9fc4418b0f0c42 0x2c3e740bd8caa) (w 0x29c14e80bd01d3 0x2a205ec7b10016 0x1adc35486f316ae 0x110406e41278d72)) (q (w 0x67e13f8b8c8303 0x1e8c03a81270301 0x2dc3e1812f033e 0x2f43e687af158a) (w 0x2b614e800b015a 0x188c12b853116b1 0x195c13f8b0f0c42 0x195c3e740bd8f82))) (q (q (w 0x29c14e80bd1126 0xa740cf40a78016 0x1e9403a8180824f 0x283437986b7024e) (w 0xa7456280b7040a 0x67e07487c5024f 0x29c0cf812f0f89 0x2cf2053c7b1015a)) (q (w 0x5cc26940ad8936 0x1adc3f6816782ce 0x22431786a50d4e 0x1e943d48075163a) (w 0x21d414b8295085e 0xf424d88bb0c42 0x127c32787c90082 0x1f2c097865510e6)))))) (q (q (q (q (q (w 0x5448588950f8a 0x67e4dd87a482e7 0x11e42568829085e 0x13644cc41b98c9e) (w 0x270414b833f06c6 0xf1444f8a4c8387 0x70c1b0849b171e 0x1ee404b85a30472)) (q (w 0x70e00a890b0a36 0x18bc06e811f0659 0x70c3d280750882 0x1bcc37a86b70d52) (w 0x8143e28a0d025e 0x54485889502e6 0x19344be8b60823f 0x5ce32a8aa71106))) (q (q (w 0x29c14e829f023d 0xa5c0b940a781d2 0x70e32b89ea823f 0x27aa053c0a70f7d) (w 0x1d41f441cd852e 0x21cc5a741cf8242 0x74611c87cb0caa 0x2dec3d28479039d)) (q (w 0x1954439811f0c9e 0x5448583b907c6 0xa740e880890f96 0x60208fc0151216) (w 0x4bc03a862f01b6 0x18842958b7c81b7 0x27020e7c2971376 0x25a40bd41d190be)))) (q (q (q (w 0x295c55981d106c6 0x6e20e8c0151216 0x1e940908a0d106a 0x54485864d039e) (w 0x7460e8823883af 0xfa4035888f16f5 0x75c3e281d10112 0x73c3d2812100ea)) (q (w 0xee4327864d08f2 0xf8c00a890b040a 0x6120e7c11f053a 0x12b408380c5085e) (w 0x49a0ebc4790942 0xcfc4e04127825e 0x5ea0f2c36303b3 0x194c0f781e50b2a))) (q (q (w 0x1be43a387c503ae 0x1441cb80ec82f7 0x34c213849d02b6 0x13540ce86c080a3) (w 0xe6c44d87eb0be6 0x14432985770b4e 0x117431281850a76 0xb4414b817b082a)) (q (w 0xf8c3e2812f040a 0x1bdc39986fb0136 0x1463d880890472 0xa7c02889a90f49) (w 0x3f409881270f62 0x1bcc3f283b90016 0x81450686f50d52 0x73c32b87c5025e))))) (q (q (q (q (w 0xa7408f80151216 0x2a3425640518796 0x2c2076c42f16fa 0x14ec0dd87a90a2e) (w 0xa8408680ed0c4a 0x59458187b1053e 0x1c414b8229024e 0x18bc052892f0f4a)) (q (w 0x1aa43a3839300a2 0x1bcc37a86f90d9e 0x195c3e2812f141a 0x242c08f8205039e) (w 0xa0c1b14051802a 0x2c0429b81eb034e 0x1882052c29704ae 0x25f407ecb0f12b2))) (q (q (w 0x8e2086c64d0c46 0x144074411f969e 0x98c3d64051814e 0x22540e680bd0f3e) (w 0x2e32053c90b0cae 0x2f614e805104be 0x1ec2052c0a51701 0x34c09540bd817a)) (q (w 0xa740b987cb0f52 0x2f413080151216 0x2f602880e904be 0x145c3e4887b0f8d) (w 0x2742ce41278a22 0x27641484790ca6 0x2245da887b1381 0x2743a586830c5e)))) (q (q (q (w 0x1ddc4b988970f72 0x98c13687b10f52 0x1f143df87a50f96 0x43432a800b014e) (w 0xa7400a890b04be 0x2e02880e9017a 0x221c310845d1175 0xe6c259409d8caa)) (q (w 0x292053c42f01da 0x2cea052c0c51602 0x1e943e2826d0cae 0x11e453240c584be) (w 0x2d545da84fd0ca6 0x2b14034806d16e6 0x1e9413180750f62 0xee400a890b04be))) (q (q (w 0x14405e829d018a 0x2e11e80e90016 0x14643b856910f9 0x37407080430659) (w 0x48434186bb0c5e 0x1d434180a900ea 0x5400587d08087 0x48403a80dc8017)) (q (w 0x2f63f2895c80d3 0x3a63e788690f89 0x162c1b1846713cd 0x103c26140ed8c96) (w 0x17fc076410d93ca 0x1fcc0b4845706c6 0xb1452840ed8fae 0x178c2f587b10257))))))) (q (q (q (q (q (q (w 0x56e00587c50ff2 0xe20b4c6030255 0x61c16b86f30fea 0xd8c01383a70c86) (w 0x17ac2d180ab0bfe 0x2c201ccab30f62 0x247c2a487a900fa 0xb5c37987f50c1a)) (q (w 0x1e9400587cb040a 0x61c4af87a88157 0x2c616b8a7b03e6 0x14ec21780530b75) (w 0x1bcc3fa860d0c1e 0xecc24886490162 0xb2c43387d701da 0x196c3d885eb0072))) (q (q (w 0x5a43d885eb0156 0x1e94005801502b6 0x27c0bc85028073 0x6340bc8b7a80a7) (w 0x724006808b0c72 0xd8c013847907c6 0x363e58ab30bfe 0x1f3a04fc5331331)) (q (w 0x1ff430640398072 0x2c632d80ec8157 0x1fcc24f88670051 0x26143dc8133022a) (w 0x152421787cb1616 0xd4306860f0e22 0x1fd4354807f1256 0x1bc437986f50db6)))) (q (q (q (w 0x543df849514f6 0x2c2f587f90f8a 0x14c57d87c68053 0xf8c1e5809b081e) (w 0x17fc1b185d50b26 0x196c559803d02ba 0xb5454f800c80a7 0xe9c02984c9022a)) (q (w 0x5742ff836308ce 0x168c0fd8015007a 0x1fe43e2865b1566 0x3600587b10bd6) (w 0x162c08f80d506c5 0x196c559864d0b1e 0x1b3c354804e807b 0xb5437986f50df2))) (q (q (w 0xf9a027c1fb0016 0x14e39586c506da 0x65c0c884370141 0x1b3c3fa81b50c22) (w 0xca4027811b00a6 0x5ac28787c91276 0x39c3e380b70a9a 0x103c10e817115f6)) (q (w 0xac3b782350472 0xd8c1b2846701aa 0x10401e85d50bfe 0x126400687d7007e) (w 0x7ec1e5809b08f2 0x1ea401483b907c6 0x1f1432d8ab30526 0x9f43d885eb0ff2))))) (q (q (q (q (w 0x2d82006c00b0f4a 0x2acc0068651004e 0x17ac3fc87c50cb6 0x2c3d2827d0f62) (w 0x9e2af85b4801b 0x1aa40988b930c21 0x1bcc37a86cf0fea 0x7ec2f5800b05aa)) (q (w 0x29dc18a801a8057 0x65c0c881bb0142 0x1e0401186d50e46 0x6e0b5854d0f0e) (w 0x1b3436b850f0b0d 0x1d9c266819713e2 0x13434b88430d0e 0x46c2a681fb0bd6))) (q (q (w 0x138c18a8674807b 0x92c12785cf0432 0x1b3436886db0e9e 0x10dc01e8191036a) (w 0xac08d801b0c22 0x9c3e3854d02d6 0x7ec00a835f06ca 0xecc020865b0b46)) (q (w 0x2c2f587f90f8a 0x13640d285388037 0x1124015403d8aa2 0xb5437987f50c22) (w 0xae0fd85eb0016 0x2654361817700a5 0x64c0c8850f0d62 0xee40fd87f50046)))) (q (q (q (w 0x15340b5802b0236 0x1b6c05f824e8047 0x1acc0c881b50d9a 0x10dc22486791086) (w 0x174c19c80230c22 0x15340b5802b0236 0xd8c28f803d0f8e 0x124432386490036)) (q (w 0x219c02080b108f2 0x1fe43e2800d0596 0xa40fd800b0bd6 0x9f43d882930f52) (w 0x296453d400d8f4a 0x17ac00687cb0a92 0x9f414987b10f52 0xe43e7800b0f4a))) (q (q (w 0x219c2ff815c801b 0x196c4c3401b86c6 0x193c4a9811e8047 0xae24e864e8053) (w 0xa616286030051 0x3432b81cd0f49 0x20dc5a64039802a 0x1f143e587a9025e)) (q (w 0x154c2ad864b08f2 0x10bc22e836301fa 0x242c4dd8621161e 0x28aa01ec297002a) (w 0x14443e4804d89ae 0x19543e58625109e 0x1c4479404f852e 0x6ca029c22909e2)))))) (q (q (q (q (q (w 0x11ec38487df031e 0x5941e387bf014e 0x147c26c85db00a6 0x10bc5be84b3095a) (w 0xe4c14b8131009e 0x1d7c32a87cb0f8a 0x1f9435487471382 0x1bcc37a86f90d9e)) (q (w 0x1f2c097820505b2 0x2c01e86550f8a 0x3401c80151216 0xb62006c23d0f4a) (w 0xc2c1f740398bde 0x13e2b184f8807b 0x14e2af850d0f8d 0x1254011833515c5))) (q (q (w 0x7ec3d440a78292 0xeec59b819a8163 0x18bc3f280bf87a2 0x1adc354824b022e) (w 0x1bc437986f50db6 0x17ac22680750016 0x35440082d481ab 0x48400580a7070e)) (q (w 0xecc02083e3001a 0x224c16287b1093e 0x1fa2073c3650f9e 0x2a407081f70006) (w 0x1a0c35d804305aa 0x8641e887270df6 0x2c1b280e70ba2 0x1f3c22680750242)))) (q (q (q (w 0x127c02083e3001a 0x39e44982c50f62 0x1fd407083770c21 0x48437980d50d6e) (w 0x3562f5844d00ea 0x1b6c02181cb0495 0x14ec308877b0f0e 0x2c06a82d51002)) (q (w 0x1041f1844d0242 0x10e3e787b10bd6 0x85c044803d07e9 0xd8c1e280430ba2) (w 0x284c3e7800d01ce 0x224c1628149092a 0x28201ec49f0766 0x45c30881cb0a46))) (q (q (w 0x1adc3fa82d50496 0x1a9c02080d50db6 0xfc2e883bb0d4a 0x2642c982170c5e) (w 0x2c0af86510112 0xf8c22680750242 0x18042f184951426 0x1ee2021c6030f62)) (q (w 0x20044b780530046 0x18041b183a703e6 0x19143e484951426 0x249a011c00d0086) (w 0xb5437980d50fca 0x219c020802300a7 0x1d4090800b0086 0xf8c00687cf089a))))) (q (q (q (q (w 0x14a011c6030f62 0x194443381870082 0x48400580230b1e 0x343e7844d00ea) (w 0xe9c30187b107c6 0x1254509860106c6 0xee40144023807a 0x1efc4ae871f0e52)) (q (w 0x343e7844d00ea 0xa63e5802316f6 0x6c43b682190fd1 0x17ac05d892509a2) (w 0x1c7c1b280290f62 0xb5402380690772 0x2a4001800b0df6 0x1c9c35d80e10d06))) (q (q (w 0x113403a87bf12ba 0x2dec00681210f9e 0xa63e487cb0046 0xf64b882c516fd) (w 0xddc3f484d113e9 0x17ac05d89250362 0x1f24014803d0f62 0x1a41dc871f16f6)) (q (w 0x2c37d82d5008e 0x38434180a90006 0x1efc4ae87270d76 0x113403a87cb0046) (w 0xa600681210f9e 0x17ac2dd853b1249 0xb1443387b10766 0xee4014858f0c9a)))) (q (q (q (w 0x1c9c37d82d503e6 0x1f2c01187bf12ba 0x4843e7844d00ea 0x1a32014c00b001a) (w 0x864342824b0396 0x6c41bb87e9004a 0x178c30189250f62 0x38402380030052)) (q (w 0x1a0c35d82d50152 0x1c9c04586db0df6 0xee44ae82170e3e 0x1f3c22680230f7e) (w 0x3403a81210016 0x115405340238f96 0xa624a8a130a7e 0x12fc207857d06a1))) (q (q (w 0x192c43385ab00aa 0x12445598875021a 0xf2c04d8455003a 0x1bca00ec029066e) (w 0x7cc01ec2d5017a 0x162c1d9842f0b76 0x22ec29f801b0c3e 0x13c03a81210016)) (q (w 0x5448580290f7e 0x252400e401b801a 0x8c485801b0922 0x27f200dc0150f96) (w 0x15c200ecae309f6 0xb140be4023809a 0x17ac3f287b112ba 0xb6401c86f30bc6))))))))) (q (q (q (q (q (q (q (q (w 0x48400587cf089a 0x27c2ce402980ea 0x125444a864b0596 0x6c014890b0b46) (w 0x74201cc015001a 0x193c23c83e90112 0xa448580750242 0x2dec00a800d0036)) (q (w 0x10e01c87bf0772 0x1244427850b0f8d 0x11c4d7864a808f 0xa448585a310ea) (w 0x1f2400a800d0036 0xf2021c0430596 0x1efc021842f040a 0x1d4090800b0072))) (q (q (w 0x1ee201cc00d0036 0x1f1c25f83fd0a2a 0x10e24a885f0752 0x219c021801d06c5) (w 0x12543258595112a 0x125432585950fc6 0x1f1c28b801a803b 0x21d4248884f0087)) (q (w 0x10a023c00d0052 0x10e006802910be 0x10c1b182950045 0x21d4023864b0b2a) (w 0x242c01c85a30c46 0x3400d8029002a 0x8143f382d48047 0x1efc1dc8023085e)))) (q (q (q (w 0x1d4090800b003a 0x3400d80291216 0x1c2a00dc039002a 0x2c3e780e90de6) (w 0x27f200ec7c500ea 0x297c2a988bb09ba 0xa54058402390ea 0x126c45d80298c42)) (q (w 0x6c00e890b0f96 0x210a01cc015001a 0x7dc0d881ad0a52 0xa5426880438f52) (w 0x24a41eb80bb000a 0x1f940c080e1022e 0x2a435388eb0d6e 0xdf41c480610012))) (q (q (w 0x110403a812106ca 0x16fa023c1f30082 0xfbc1fa8413068e 0xdcc14a8042809b) (w 0x1f94070892907ae 0x23ac05c84cb0d6e 0x18bc06d89fd0d4e 0x10541e2804d0112)) (q (w 0xf2c310804706c6 0x26c0ac80750242 0x1f243e2844105a2 0x34c011849f0082) (w 0x192c2bb8a1303e6 0x242c32782c50f62 0x54006801b003a 0x8c2d581ae8047))))) (q (q (q (q (w 0x242c3e580390c96 0x54006801b003a 0x1ec41628ac48047 0x1a7434380250316) (w 0x3e41b98005011a 0x24a41eb862f016e 0x1f94354818101c2 0x1bcc37a86db0d6e)) (q (w 0x10401182d50de2 0x48400583e3093e 0x242c3e2844100ea 0x54006801b003a) (w 0x242c01440238f96 0x54006801b003a 0xa42b280b08053 0x6c3e5800d003a))) (q (q (w 0x2c01187bf007a 0x1f1422080750242 0x1f1a011c00d0036 0x22e43dc8bab11f2) (w 0x25740c540298796 0x45c494862f0262 0x1b6c35b87e50d52 0x1ea437886f30dea)) (q (w 0xa40f9820905aa 0xb1443387b10082 0x8c4398aa50596 0x1d4090800b0f96) (w 0x7448587c50882 0x8e00a800d0036 0x219c03081270429 0x640dc8009071e)))) (q (q (q (w 0x1d1c07080a90966 0x1bd437c86b70d52 0x8c2d182d90de6 0x1f14220801d1216) (w 0x1d4090800b002a 0x34c04d801b02b2 0x6e11e82d1001a 0x8e32a865b01d1)) (q (w 0x1ec42a482c501f5 0x1f3c2268a150c26 0x8c3e587f50cae 0x2c09082d90de6) (w 0x270c3e5402980ea 0xf627f83508073 0x8644ae80bf0495 0x18410a81ab0fd2))) (q (q (w 0xf416288670f62 0x1ee41c783090072 0xf5c49480190006 0x11e407089050966) (w 0x242c04480ff0012 0x20a42228441036e 0x1f1400e862f0152 0x1d1c3e5802902b2)) (q (w 0x1adc3f280230d52 0x1bcc37a86f90db6 0xb4404d82d90de2 0x484069800b002a) (w 0x6c006823d00ea 0x3603a8ab08007 0x55a00dc5451485 0x4ac3d240038006)))))) (q (q (q (q (q (w 0x1ec4301827104be 0x763e7800304ca 0x1d22011c65510c5 0x2102014c05b0a62) (w 0x12b423c87490a6e 0x7641b18029085e 0x81416e86f90e8e 0x242c04e87cb0016)) (q (w 0x97c0e187c5025e 0x7405680150006 0x98409387a88053 0x1f2c01480398f62) (w 0xc12f890b013a 0x292014c015003a 0x1f2c0148039058a 0xc12f81c3013a))) (q (q (w 0xa600a801d1216 0xe3c162803d0f25 0x12cc184800908f2 0x1d1c1eb80a91052) (w 0x1bd437c87e50d52 0xb743dc80890de6 0x1104102851b0dc6 0x1ea401180c50f96)) (q (w 0x98c03a826d0f62 0x2c01487a50242 0x74485800304be 0xeac01f4003802a) (w 0x55c11e80028013 0x2e57f8b5c8007 0x2d7200ecb6907a9 0x157c2df402395de)))) (q (q (q (w 0xe612082328053 0x138a01ec8670c9d 0x35c2e386f30e9a 0x10e0b5854d04ea) (w 0x11e1ae83610ae9 0x1360c881f50369 0x1aec36a81fd0fda 0x15342f586110f0e)) (q (w 0x13e091844704ce 0xaa412581d50c65 0x156145891280a7 0x16e144808701dd) (w 0x2632034c3b10b79 0x1c62045c7e50fea 0x9cc309408d8e02 0x107c2ed40998a92))) (q (q (w 0x27e13e879c813b 0xc3a050c7451041 0x1a041eb407780ee 0x1134305878500ea) (w 0x2c2fc8b42814b 0x23c35e400b910e 0x262056c2bb014f 0xe141934099888e)) (q (w 0xd403f870c8163 0xaac126407f9256 0x2f6047888a8173 0x13a05fc07b1211) (w 0xabc4c4404f82d6 0x1c8c05040c58482 0x9dc56a89d28143 0x110449040d5855e))))) (q (q (q (q (w 0x39e32a887481b7 0xc0c18382110561 0x3b621f886a81d3 0x24f2077c1f10b41) (w 0x197432740f988f2 0x3f62a885b481f7 0xcda07fc4f50b41 0x135c3e4410d89ea)) (q (w 0x46e26d87c8822f 0x1f2208fc4f509b9 0x14043e441278b1e 0x4c628287c88257) (w 0x1f22099c5030f91 0x14243e441498a0e 0x56e27a859c82b3 0x1f220aec5970f91))) (q (q (w 0x16543e4415f8b12 0x5c62cd87c882d3 0x1f220b9c5910f91 0x5e43e441778662) (w 0x5ee43887c882f3 0x1f220bec8e70f91 0x258c3e4418191a2 0x62e3b987c8830f)) (q (w 0x1f220c6c8ef0f91 0x26e43e4418f9492 0x6764a387c88337 0x1f220d3caa50f91) (w 0x2aa43e441ad95f2 0x6c643e87c8835f 0x1f220d9c59f0f91 0x13d453341b79172)))) (q (q (q (w 0x70e50e87c88373 0x1f220e4c89f0f91 0x287c3e441cb9276 0x73e46387c8839b) (w 0x1f220e8c87b0f91 0x13d437041d59756 0x49609287c883af 0x1f220ecc8cb0f91)) (q (w 0x2d2c3e4405180a2 0x3be27a80ee83cb 0x1d5a0f5c3f907d9 0x40c46c41f18102) (w 0x1862081c30303c2 0x253c18241f5848a 0xc0415b8b8a8403 0x2e1c433421783ea))) (q (q (w 0xccc098421b8c9a 0x2204015803e843b 0x88e1fc817a8057 0x176a116c1270c95) (w 0xa140b74231822e 0x22f2125c28b1226 0x3209ec217027a 0x6da10bc44d1152)) (q (w 0x6de55181a7117a 0x266a126c241044d 0x93e4c48901056e 0x18042ed42618482) (w 0x99e08b88a284c7 0x274a015c6010055 0x14ac0d8427d850e 0x632140c12b0366))))))) (q (q (q (q (q (q (w 0x155c45142838ad2 0xa7e1c38a608533 0x1f12151c4030f89 0x5343e242a58cca) (w 0xa9e32f87c4829b 0x1f12154c6610f89 0x10143e242ab88c2 0xb0633387c4855b)) (q (w 0x1f12161c4b50f89 0x51c3e2414b8296 0xb3e23187c4828f 0x1f12169c65b0f89) (w 0x119c3e242d788ca 0xb7622f87c485b3 0x1f1216fc3a70f89 0x12443e2430b892a))) (q (q (w 0xcae24987c4861f 0x1f12196c4990f89 0x12dc3e24331892e 0xcde25c87c4866b) (w 0x1f1219ec3ad0f89 0xecc3e2433f875e 0xd6e25e87c48693 0x1f121b4c4bb0f89)) (q (w 0xff43e2436d8812 0xdc61ff87c486df 0x1f121b9c3f70f89 0x114c3e2415382a6) (w 0xdde22a87c486eb 0x1f121bcc4570f89 0x5043e2437d891e 0x4fe09f87c48283)))) (q (q (q (w 0x1f1209dc13b0f89 0x5443e2415582aa 0xe1626487c482a3 0x1f121c4c4bf0f89) (w 0x13143e2438d8986 0xe5626387c48727 0x128a1cdc4a90941 0x12a41da439d8952)) (q (w 0xe9e2548410873f 0x11d21d4c4a908e5 0x12a420543ab8952 0x9e1d28026875b) (w 0x35a082c105150d 0x91409e40d784de 0x761ae801c827b 0x14a021c26f0085))) (q (q (w 0x54c1c240538be2 0x5cc2de43af86da 0xed601f88bd0767 0xe241c2810702aa) (w 0xeee1bb8362820f 0x55445e894f0601 0x189a1e2c9fb0282 0xb5c1dd43cd85ae)) (q (w 0xe3402e838887a7 0xf56151825280bb 0x256a1ecc37506c5 0xe140878375117a) (w 0x2141238153015e 0x7741a743dd867a 0xa8c1be8177035e 0x8ec11341af867a))))) (q (q (q (q (w 0xfe412841dd82ca 0x2e0c19f835287c7 0xf9e2008331007e 0xd3e0bb836f069d) (w 0xfa619f81550729 0xfae214842b0bb5 0x7d21f6c4230849 0x17e440c413d827a)) (q (w 0x11ac46a41f58bf6 0x175c2fc8b691112 0x2b5411243ef8bf6 0x61417d82ed07e3) (w 0xd8c48883810c4e 0x17f42ea860909d6 0x7d41f785fb0bf2 0xa941e641f58516))) (q (q (w 0xf3616f83848703 0x1ed21f7c0151215 0x1c321fac3ef03ea 0xd8a1fbc3170e02) (w 0xa6618f829911a6 0x176a07ec15f01f9 0x6bc0f543fb8996 0x1f4a0d7c3bf02ee)) (q (w 0x9420f5c3c106ea 0x5041da425186de 0xc9a1dac2c102aa 0xed41a7838512a2) (w 0xc9e19e836f02ee 0xd3e144814d13f5 0x5dc1f9817907cd 0x24e1b6809302fa)))) (q (q (q (w 0x5f62df863f0b71 0xf9e0a683790725 0x27a21f9c2771221 0x55401f43fd87ea) (w 0x9c440843ff8282 0xe261b783888807 0x1f7a202c17712a9 0xb5c30f40bb8176)) (q (w 0x50419883948813 0x1036145813c8817 0x69e11681a70735 0x98a208c30f0459) (w 0xbbc11b44138792 0xbbe0f78038846f 0x27ec55e81051179 0x266a082c24104ee))) (q (q (w 0xdec2da44158416 0xaac30f437b89d6 0x10661608a3a882f 0xc12211c07b177d) (w 0x210a212c2c102a6 0x2902214c1970322 0x17341f285c709ee 0x10ae413872908fe)) (q (w 0x1612218c66311c5 0x1e6c3d544358a42 0x10dc13b809e886f 0xcbc383870c813f) (w 0x18ac3b6842b0a4a 0x1c142f687348857 0x209c215832f1482 0x10de19e85b48857)))))) (q (q (q (q (q (w 0xcf421cc3b50725 0xcf41c2443d8582 0x103a224c2a3088b 0xe361c9838d067a) (w 0x7de0ff81f70cf5 0x4fe0a8813f007d 0xe6a045c44d0115 0xb043e541ff8836)) (q (w 0x112e42887b8881f 0x3b2227c1510165 0x21e40ab4451944a 0x90c4ec44538486) (w 0x115222bc08f08ab 0x113a22fc08f00f6 0x8bc0f6803f1706 0x48c55d8934889f))) (q (q (w 0x118e2a68ada88c3 0xc12232c1d70bb5 0x432233c2c107fe 0xe6a1aac35507f2) (w 0x11fc0cd44698c02 0x7bc119419b8772 0x204c087839c88df 0x113a0bdc17702f6)) (q (w 0x13941ef444f86da 0x71420b808103ae 0x61a0e2c5db0556 0xfe40bd418785a6) (w 0x204126417b877e 0x105e0a088bc8557 0xc02081c1030601 0x105e1608303082e)))) (q (q (q (w 0x1c32238c3f50461 0x194a239c5e70bd2 0xa8c0f54475824e 0xefc1b983da83d7) (w 0x109c085839a890b 0x12262238920890f 0x122e1b681530169 0xe7a0d4c1a90fbd)) (q (w 0x11f4535405f80be 0x11f614787a8873f 0x250c0d281e70265 0x16f40f1864c834b) (w 0x4a452141e38b26 0x8343d4448d888e 0x1944234864c891f 0x124621f860a88d3))) (q (q (w 0x752140c1170501 0xb24329449387ea 0x10ac1f242c98c06 0xe7c31b85cb0b92) (w 0x11fc41387291482 0x10ae09f8394873f 0x3d624080f50961 0x15ca24ac2730e49)) (q (w 0xa2448c449782da 0xcac45e414d829a 0xb041da85bf0726 0x88c08c877c8933) (w 0x1842111c5d907f2 0xd8a24fc5e50a9a 0x17e457f44a182be 0x48c23f8aae8947))))) (q (q (q (q (w 0xcf41d744a58bca 0x179423f881a875f 0x27c11244a98772 0x12d610885b8813f) (w 0x6b41fe84590925 0xebc20d8394835b 0xff619e836d076a 0x4d20dbc65d036d)) (q (w 0x39a09ac6930d7e 0xcf4215445988d6 0x11ae2b087a88857 0xf8214ac2950f51) (w 0x45c40f43e1810e 0x5b60b687a88927 0xed21bdc55f06f5 0x17401e43b5867a))) (q (q (w 0x8341c8899280bb 0x8362b7828f0cc6 0x1c72147c1770365 0xcf42df43918d2e) (w 0x106620c87a8896f 0x2ce05980630169 0x2c420d0c1a10f51 0x289c30844b9853a)) (q (w 0x21fc13b81028977 0x23d225ec2af15d2 0x3c24484610732 0xa1e14387a88733) (w 0x1ea2149c2930f51 0x6f43d4428d851a 0x9ee13d87a8837b 0xa6a0dfc1bf0f51)))) (q (q (q (w 0x71c3d4429b8356 0xb601687a8838f 0x5ba109c1ab0425 0x6ac2ba416f8356) (w 0x13060d58572897f 0x1ea2019c1ab0065 0x25cc3d4420f841e 0x82610487a88987)) (q (w 0x1ea2262c7790f51 0x215c3d444c78ed2 0x132e4b687a88993 0x8520f4c1ab03d1) (w 0x1d843d442158356 0xde0d5803689a3 0x1ea207bc0f70f51 0x6ac01840238046))) (q (q (w 0x3960d580e48063 0x1ea2023c1ab008d 0x70c3d441d183a2 0x92e0d5824a8387) (w 0x1ea2269ca8b0f51 0x1bbc3d4427d84fa 0x6960d581a489ab 0x21220d5c20d0f51)) (q (w 0x81400d420d82de 0x135e143882e8037 0x1b62050c0a112b9 0x11641b140018002) (w 0x4f219dc6290676 0x5bc126445984ee 0x136e2fd88be849b 0xe4226ec27308c5)))))))) (q (q (q (q (q (q (w 0x38402283a100a6 0x139613984a48723 0x3a6158815501d1 0x2b2c1cc85d100a5) (w 0x209c36d85e500ea 0x3b43c287470ef6 0xa616f802880a7 0x17ec3da81ab06c5)) (q (w 0xa5431083ef0bf2 0x5bc02a40ed82ea 0x2fe12180be80ab 0x45c1fa884713a5) (w 0xbe01781c682ab 0x4720bac0410591 0xfe4356411d86e6 0xd9c23d83f68357))) (q (q (w 0x29720e3c4b3095a 0x21618f80850786 0x3a616080e9082d 0x3b2158cabf0f49) (w 0xed422240ed89aa 0x9dc41742c98546 0xb3e16787a485bf 0x1ec21b9c35b0b79)) (q (w 0x2bd41ca439987e6 0x51c3d243ef870a 0x92e12580ec828f 0x61a1f9c4110fa1) (w 0x222c3e84187867a 0x111645e842487ef 0xfe61df83f915e1 0x1e92126c0810499)))) (q (q (q (w 0x543da4087810e 0x154c19a80e689ab 0xaa42c5864b119a 0xf040e243358bee) (w 0x158c1b185f70f76 0x17dc154822d066a 0x71419d87ba838b 0xe4a0e2c3350552)) (q (w 0xc3cb815107a6 0x219c1548335038a 0x17dc154864f0f6a 0x7141a4803c838b) (w 0x39a01ec5f70552 0xc3c45b803d0586 0x17201ec335007a 0xaa41b1830f06ee))) (q (q (w 0xf601e83350bee 0xb5c073405d8ac6 0x20ec01ec05d007a 0x158c19a83ba80bb) (w 0x17dc01e88bf00ba 0xe041b1403d8552 0x1f7202ec8b70516 0xaa402e85530bf2)) (q (w 0xf426a87d080bb 0x83202ec05d007b 0xddc45f40e78486 0xf402e85fb0552) (w 0x1761be8388807b 0x2c2a0e2c6010821 0x8b62d182c109aa 0x235a154c1790265))))) (q (q (q (q (w 0x9dc07442d785ba 0x176c20f83de81d3 0x295219ac3c30102 0x1e92016c46d005a) (w 0x198c206433b88ba 0x92e331824a8703 0x2d8a1c4c41f1455 0xd4c1c28013080a)) (q (w 0xb040bb836f0126 0x2912049c33d076a 0xec425a43bb848e 0x1bc047879487a7) (w 0x1af2202c3c907d6 0x1036488808f05ce 0x123c17f84d1129d 0x25c037428d851a))) (q (q (w 0x104659087a485ff 0x3f222ec1170669 0xcd2236c15f00be 0x15b408b82ab09d2) (w 0x6d401084288557 0xaac3da43358376 0xaae2168bc102ae 0x216a214c2690f61)) (q (w 0xe9a25ac3eb012e 0x274356440d881a 0xf0c08b84b5081a 0x274c1738988813b) (w 0x2da40ec83330482 0x1ed404e80810362 0x10b45e082ab02ae 0x23c04b83a6813b)))) (q (q (q (w 0xfac20f885b07b6 0x2041e181170bb6 0x2da21d3c42d1782 0xc8404e83a708da) (w 0x10b45e082ab0362 0xccc198811c813b 0x57c2db812b117a 0xb040d8811716d2)) (q (w 0x33404a885a823b 0xd240958173007e 0xdd424284990666 0x1ed4040809d023a) (w 0x2f04155811702ae 0x146c3e54095885a 0x25604a81a2813b 0x1dec4c188270971))) (q (q (w 0xeac305836304f2 0x1794304842f070e 0x88c53140cd8a76 0x198c145800a823b) (w 0x213a0b9c1570f6a 0x45c13383f5102e 0x5cc3e585170f8e 0x124c3e34173812a)) (q (w 0xd8a111c7cb0a2e 0xd7424b427983e2 0x88c2eb852f04f2 0x145c3e3818104ce) (w 0x88e0b980950f96 0xc7c133845d0ad9 0x12940d587be84f3 0x1e5c59087a504d6)))))) (q (q (q (q (w 0x1e9413584a48357 0x6ac08c845b0f7e 0x3da08cc3c10f2e 0x3de0ab87b50482) (w 0x88c07b81190f61 0x5cc3e787d1012a 0x11c07bc1570f6a 0x2540b9822304f2)) (q (w 0x9a425284108233 0x96c03685da8357 0x96e08d852f0a62 0x4e417d82f70765) (w 0xe941c5835900b6 0x33413b825b097e 0x13943d281ab0f62 0x5ec3df87cf0aaa))) (q (q (w 0x88c3cb82790232 0x1f4404a81570f6a 0x1394208405b82e6 0x5cc3e781570f6a) (w 0x210a066c7bf0fa2 0x4b421984430a3e 0x12c425580f506c6 0x15dc2dc838f074a)) (q (w 0x1e3c31a8b051482 0x1794394872d0e82 0x201c20840f588fe 0x16e42bb839f0e82) (w 0x7641b18365074a 0x11fc19c83e50652 0xb207ac48f01ea 0x10bc1f0402d8636)))) (q (q (q (w 0xd1c1a0838f0956 0xd8c0af81d90b72 0x11fc40387a5005a 0x2e642a58b6a805b) (w 0x1f1c2d180f5077a 0xd8c28f847f04f2 0x29042bb85b9074a 0x209c3fa848f0bca)) (q (w 0x123c01687410e86 0x5ec4cf87bf019a 0x55c3da80950fa2 0x1e5c11181730f9e) (w 0x33407b402d80b6 0x2541f1802d0f2e 0x16e123820c805b 0x21402d824709ad))) (q (q (w 0x2540ab87b5005a 0x145c12987c6805b 0x43c4ff405b8f96 0xfbc1ca80cd8572) (w 0x88c0d782c1076a 0xb415181570f6a 0xb0416440f5812a 0x3d419e805a81ef)) (w 0xb604a802d0546 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,21005352964),(1,5704785945),(4,72846562344922717336486046),(5,1153060609002741948),(6,12544348967910376710169),(10,1040449),(13,309519165702405851792168910880),(14,8892384611750058303693),(17,9445872513898264363052),(19,9445818464106740031689),(20,9445818459157326856288),(21,9445881504053746581648),(22,17047396454),(23,584367245076084005658873167916),(24,66498447197149730050310189),(25,112160656171053),(26,14020088492707092594733),(27,131403116503085),(28,12953567398),(30,16980516960),(33,37782658542146602651721753),(35,1135037413527871533),(36,94905362591999278646140963),(37,4686035998007800537148),(38,90673421238065525755846692),(39,2535551293663022493945068123267092),(40,9445872513899338244198),(41,1416267480898235583229692259226265191700471833),(42,139103523315757),(46,77379370009135229238321248),(47,633898146676459625666590605409),(52,9445818464104860745873),(59,12544200348022356516869),(63,14611532742961547149357),(66,125908377215129),(67,14295408668),(69,15385147554160458309652),(70,2761029),(73,72846230208951600506781792),(74,17047396552),(76,14020088508101597437981),(78,1966153),(79,828743699592069148),(80,38386973855493776128344084),(82,37783433354946640403996697),(83,12953567385),(85,309521886043632802900539277344),(86,17114341529),(88,125358554259597),(89,972878685320454280),(92,945881095376780154737839562781),(93,32039338390617948640468996),(94,140200283406489),(95,10738671752),(98,14429987003),(100,1966181),(102,14966857887),(106,12953542840),(107,11806479210458210738201),(108,1126004372997881900),(109,12986944723789992402969),(114,56825417187140972093505581),(115,15302074413),(116,1085473625619234912),(118,140754468872236),(119,1144045712696664167),(121,1585320401322631191),(123,72845898158551074480111712),(124,14094316844858378993726),(125,9408965510004764844222),(126,9445818462457472614502),(127,1144045712696524903),(129,77378373754336014710923415),(130,140753663172795),(131,633898146012286766470004523104),(132,7379557918178389729428),(134,14362927207),(139,15369789542),(141,15772442726),(142,9224457522576767918182),(143,128658163130471),(146,137454323163238),(147,140203907735654),(149,130857051930726),(152,124258102853734),(153,130857051668582),(154,29016581061176261829918736),(157,88521357631584),(158,1153054008711544985),(159,95668317397088),(160,106113677910112),(163,88520954478620),(164,130855172620390),(165,88521223315552),(166,990898031430828128),(168,88520954880096),(169,106113677860960),(170,1139536612759666790),(171,2080833),(172,1071980969417031782),(173,1080995317913337959),(174,131407411535974),(175,132507192090726),(176,16845856894),(177,124825206662251983023669283),(179,1860043274912636963),(180,140203773485158),(182,15369281580),(183,15302172717),(184,140203772993638),(186,1148548761762881553),(187,118210990497894),(188,11745419366),(190,9408924974858399899824),(192,1031441426146426982),(194,8117522257818525302908),(195,9408924955614798200928),(197,140203504746598),(198,1062975419899781222),(199,106113140916326),(205,1022606781444554823573416108117),(206,1148550411500175462),(207,1153060609606778908),(208,102816082649132),(209,1966280),(210,1017915781843566637),(211,633902378359572657584340779105),(212,841831266827329572656237412356),(214,77380587593333732640620646),(215,8892299034559366611040),(216,129757741613158),(217,9372026982013049815142),(219,9408965510003355557990),(220,77380624486822979906961511),(222,103915728445484),(223,130304812818476),(224,37782916751536983824900121),(225,132506519912492),(226,9445881516150118727776),(227,58488181990142461610159169643630297092),(228,8191322758109136601190),(229,1148550411298848870),(230,9445881516151260446822),(231,1148519070318067814),(232,139103589679148),(234,633901773896662856316933963878),(235,130307430572135),(236,132506923352166),(238,9932578853),(239,141304223744096),(241,9445881521099398316207),(242,1148550411298586726),(244,120409141239853),(245,1031444725486919776),(248,130306423800013),(250,139105067114689),(251,1783461189855322142),(254,90673421238057828436123665),(255,1004424227301081185),(256,9445602261634255159440),(259,34155881083312061513179161),(260,132503030710316),(263,132503030603820),(265,864788446912315437),(266,131954281685037),(267,37783433354947741056475161),(269,9445881521099398562028),(270,1017931176953036902),(278,17248952416),(280,137454323122278),(283,869298643810959519),(293,16980517057),(294,125358621335597),(295,118210453504103),(296,118210989703264),(298,10268016668),(304,14429986919),(305,140202900938962),(307,1062975420436652134),(314,37783433323428039880974361),(317,12685107244),(318,12953223212),(320,9372026979262391681126),(321,1139536613565079654),(322,139104396026049),(323,12953559084),(326,8892235973166514774060),(327,76775645036650905227305062),(329,12684861484),(330,16980090924),(332,76473007717341681740750996),(333,9298023808194401501229),(335,125908914118820),(337,119311307448416),(338,141304224292960),(339,141304358510688),(340,130857051742310),(342,119311307055200),(344,12953223196),(345,14020088513048594620445),(352,141303418986592),(353,122610379333728),(359,121510329843740),(361,141304358903904),(363,8449581680390569566304),(364,121509793472608),(366,121510330736736),(367,117110941900984),(375,131404593086639),(383,118211594109076),(389,140202699579488),(391,140202699612256),(402,8412688192243150422164),(403,5192893614550467954682190646526048),(405,122610244640864),(406,140202699120736),(410,408356786708634687487125243530309047394320),(411,122610378874976),(413,139103053766684),(414,132505178546272),(415,114912455172192),(420,132505178087520),(423,1153054008711290976),(426,64382974645346606389461095),(429,121510061940832),(436,122610110832736),(438,119310501748832),(439,119311441666144),(440,119311441272928),(441,77380144857958014346600544),(442,121510733455456),(443,139103053766752),(444,121510732996704),(445,9445818464106740203725),(446,122610245099616),(447,1153054011731583152),(448,139104395731097),(449,1031448573710500004),(450,9445723876418527690848),(452,15168413915),(454,5192893612737263701714228334493792),(456,157161455044744446253817402447591308781392148951985477633100193812),(457,9445732885816805687392),(458,9445732883617782431840),(459,1220636),(460,12953264186),(461,1004422578033639521),(462,1144036915529629793),(465,124259512500411),(468,8154442781860312612961),(470,977398781112287329),(471,77380144776882227078439008),(474,8892235973166782791776),(477,106115422724249),(482,9445818439364976771168),(486,77380144776890474221011040),(489,8892402629995180597393),(490,125908377215072),(492,1053963823135424608),(494,5192893613039347578155651225034848),(499,77379443796107674778837088),(500,77379443782593027605930080),(501,15168397467),(502,15168430299),(503,633902074873617554223677030496),(504,12752224440),(505,77380476912861037133086816),(506,16980599013),(507,102816686456958),(508,1031442526463664276),(509,16778936419),(510,633898145975325716079153299552),(511,106114550341728),(513,96718677547956825762275353),(514,1017933922241789976),(516,9445872513899808006240),(517,77379222417164391754752096),(519,141300197097568),(521,17114611931),(522,1085473624948007015),(523,8892199942722308997216),(524,8892199939421894344748),(529,118759605141657),(530,72844901930778955745534048),(532,102262970490925),(533,633898146086073738915277381728),(534,1867976),(536,1139543212245393596),(538,13503521126143868321838),(539,9445818464107209760864),(540,633898146086091757163352211552),(541,1711436583984922653),(542,72845971977052566709911648),(546,72844901930778954537574496),(548,77380144776888824685133920),(549,119307279974472),(551,60755569920625424339247200),(552,309514329667054484097692303419),(553,10671562817),(554,118757524684948),(555,14496768148),(556,1153054008711536793),(559,1769625),(560,2576175533992248354471762892849160),(561,2535603288354631497357650615836697),(562,1126030214273056871),(563,72844901930778955745706080),(564,77380661366788230862848097),(565,132507057823788),(567,131404391710895),(568,139103590563942),(569,217711691915340),(570,9408965510004764819558),(574,139101174472748),(579,122609909063777),(580,12987070831176628543513),(581,60755643707594021924831328),(582,309517654397435780977037541405),(583,132504104607788),(584,14020088513050138386517),(586,37782916742528134296084505),(588,596758433676464350735444525152),(591,114852638899389978756218925),(592,1085498916467212390),(593,1153060609002922172),(596,38388006954232194848694342),(599,9224444023324234522794),(603,9445818463005349118048),(605,309521886043754412735398903828),(606,140750441898168),(607,9298226494919463764013),(608,9298240007368015970349),(609,1058450378654703660),(610,1153060607593250860),(611,8043699254927570722860),(612,125907034898476),(613,132506520682540),(617,14295769132),(618,1572991),(621,1153060607593504961),(622,309521885785477477703784570905),(626,38388006895679899315707929),(682,132507057733676),(694,132507057823962),(745,1638501),(752,12618144956902162473030),(781,6085265131475919128367183379595293),(823,26105626628),(824,213862125879372),(825,26374062084),(827,26642497540),(833,3547417),(837,3350797),(838,213858098855952),(839,215507366297616),(840,4612172460518827106333),(842,1556504),(843,224853215133712),(845,128452869835063674763231274),(858,3350811),(861,3547421),(862,106115624018070),(871,3416365),(874,3547437),(877,3383611),(893,3547457),(894,3187015),(896,3252549),(897,3187055),(903,1441187618913198097),(904,224307486343244),(913,3449173),(916,3383639),(918,3449175),(922,216061149134924),(931,3514721),(935,3449189),(939,1067470223769706644),(940,72845197015620544632070284),(952,1130524467246309524),(1002,12986944727088997072925),(1004,1711436585125814331),(1005,1135036313546424476),(1006,1153060609606910145),(1014,47189459978138878384724701075998933008),(1016,12349391001),(1018,3416445),(1026,120406859235476),(1027,12987070831177568067609),(1031,120960776315028),(1039,16779067605),(1040,12987079838376689066016),(1043,3383679),(1044,12986944728738130567197),(1048,16979796012),(1049,37783433305411993916112928),(1052,2292152471272627305893066048929821),(1058,3137889),(1061,1253479),(1062,16979795996),(1063,139104127590618),(1064,119310501748822),(1066,119310501748820),(1068,12617973913),(1075,17114325136),(1079,14020097521898190503981),(1087,106115422945430),(1091,1153060609002799292),(1105,1062975421309165769),(1107,12617719956),(1113,387328261664989188),(1114,131403519107230),(1117,139104396091610),(1118,132504104607902),(1122,132506923606212),(1133,122607426191521),(1134,4648863265240255807504),(1135,1126006022332702874),(1136,2535603290470620526492734053548057),(1152,14429913254),(1157,16980598910),(1160,12953551001),(1163,1071980970558169190),(1166,117110606332057),(1169,4612068869479650795545),(1170,309521886043754412736338427924),(1173,1711436585058664493),(1178,14020097521897922068509),(1179,1711436584387567645),(1190,15385147558010427047996),(1191,12953575568),(1197,9445818454760153022640),(1200,9298154428528259072029),(1215,118210252177567),(1220,14429962424),(1228,16779067607),(1229,11678310503),(1236,12544222866021097381913),(1241,33853834064321745101848592),(1248,1867889),(1252,11806208974139200831535),(1253,96716463916148333211803673),(1255,1531270607986597908),(1256,7140240110045289796707033200984080),(1257,12953550996),(1263,16980123796),(1265,869299194305052832),(1276,1153027620231053472),(1277,1153054008711544992),(1282,106115556016156),(1300,7268580161728188489753),(1301,16779067611),(1302,37783101282034713109159961),(1304,37783433354953238614933524),(1306,562999986905186364),(1310,4612068861783069401113),(1312,14093884496544365551703),(1313,309517654212968340239942025248),(1332,127243427466073787505082404),(1338,12618104422856248696902),(1340,8707894651364618895560),(1348,16980287681),(1357,12987070831177568526368),(1361,1148555360107765935),(1365,15385147566806989971476),(1372,106115221536912),(1375,12953297044),(1381,37783433251362199170162713),(1382,37783433260371047692345364),(1384,905332389906620425),(1386,12752191637),(1388,37782916796570231319535641),(1389,309521886043731894736724926489),(1393,14899929286),(1394,968380035106193552),(1395,1157531219791380630),(1405,1085493419445952713),(1413,141295700803680),(1416,14093884498192760496190),(1419,1153027620231151792),(1423,16980123801),(1430,11007107220),(1432,309517654212968341339722088480),(1441,139103926198485),(1444,67402226679026490905428000),(1455,128657693253789),(1457,77380144781395173091844241),(1458,8892384611750058344649),(1467,8117526774615044055188),(1468,140203505000658),(1470,139103926198429),(1473,905319193217540233),(1475,1153054011731837073),(1480,9445818463005819019409),(1495,14497276057),(1504,1638503),(1532,1085497266528452719),(1540,1867879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf7c2728b5f0f49 0xfe43df83d50786 0x132c3cb87cf0102 0xc7c4628085050a) (w 0x3d61aa835080b7 0x14443e3805b0f95 0x2543da802d0a1e 0x2e42016c1570fa2)) (q (w 0xb041e2405b8762 0x343cb40958482 0x1e041ca872306da 0x14ec2b686110656) (w 0xbba08cc44d067a 0x12dc2de855101de 0xb040a083ff117a 0xdf41ca40ef867a))) (q (q (w 0xdb41f7412d86de 0x1efc00681190f2e 0x18443c08723025a 0x1f442f2853b0ada) (w 0x8e208cc44d067a 0x1f6c1c9810f0222 0x6e445e820b1336 0x1f3c0698119096e)) (q (w 0x3bc19e82c1050a 0x30c07241198f76 0x16c03e88bd091e 0x30e14482c1096e) (w 0xf9c21383970061 0x157c235856d06f2 0xb043d282890186 0x123c25b4031867a)))) (q (q (q (w 0xc408c827308d6 0xa143e782c101de 0x5b4143802e8063 0x27e2017c48f0996) (w 0x16dc2bb8633053a 0x266c11b89fa8187 0x209c06188bd0416 0xbc13989350ef6)) (q (w 0x1f3c2f285dd01a6 0xe5c55f402f850a 0x1f4401780c38f4a 0xa7458b402f80b6) (w 0x12cc3a088270c66 0x26243df40e5871e 0xb9408cc04b01df 0x15dc072825f05e2))) (q (q (w 0x10fc2f285bf0b6e 0xbdc55c40e5822a 0x16c01780e50416 0xb401887bb0bba) (w 0x55c3da82850f9e 0xbe3e885110f96 0x48c1398b490225 0x1e5c1cb806300ca)) (q (w 0xbe42478911044a 0x22f417e82f505d6 0xe3c5fc40e5887e 0x1d0c3c680db0c66) (w 0x1c41cb82730116 0xa7417484c9044a 0x45614287cf0bca 0x4544f182fb07e1))))) (q (q (q (q (w 0x3942ee89110f2e 0x1eec14287cf0bca 0xb9c179811881cb 0x1eec01780e504be) (w 0xa143e7802d0062 0x14443e581570f6a 0x9843df402f8fa2 0x1ec2072c7d10096)) (q (w 0x39412f826903d2 0xc4017846b0ada 0x1eec3e582850f9e 0x55c28887b5005a) (w 0x12ac2d28490805f 0x11fc0cd87410ef6 0xa3a018c43f0bca 0x176c1f6853516ca))) (q (q (w 0x5dc48b83c715c6 0x12a421e40e5822e 0xcbc0fa841f0f9e 0xf241f686fd0bb6) (w 0x76428e83630ea6 0xce426f85a315f6 0x45608b812b0aee 0x4661c98abf08ed)) (q (w 0x4641208ae713a5 0x1f443e7803107fe 0xb43dd81570f6a 0x176c03580670f96) (w 0x253c089803e8233 0x176c0358119067e 0x1eec3e7803107fe 0x1ed43e887cb005a)))) (q (q (q (w 0x90455c406b82ae 0x1ae03584a70076 0x176c036806713be 0x6cc18e83610a6a) (w 0x4c40bc81150502 0x1ed408b87d10256 0x1efc01687bb02ae 0x1aa08ac02f01ca)) (q (w 0x1ed43df85db00da 0xbc08b80e502ae 0x5e40ae813280d7 0x19c4ef806a80db) (w 0x1b40ab87b50bb6 0x1ae017811706c6 0xac208cc2450915 0x1eec08c8797147a))) (q (q (w 0x1e5c51e83968233 0x91405941318f76 0xd141ff81190262 0x6c401883090686) (w 0x181429787cf0f62 0xd8c036806b03ea 0x55c3da81170fa2 0x3943df802d0f76)) (q (w 0x1ae3e58115005e 0x1e5c0a9836d0845 0x9040a687a5042e 0x1f3c29d85e50062) (w 0xa0c0c6838b070e 0x1ed408b87d100d6 0x1efc01687bb02ae 0x1ae3e5802f01ca)))))) (q (q (q (q (q (w 0x23c3cb89230561 0xe5a08cc3b900de 0x2ca098c3b91246 0x54c1b682450022) (w 0x4640988797031e 0x1ec40fa87cf0062 0xf241f583a30bb6 0x45c3e887cb00d6)) (q (w 0xb43dd81570f6a 0xc601780e50f7e 0xd8c1f6841f0871 0x2bec160833d01fa) (w 0x10d4305406b822e 0x12a421f8b1103b6 0x1fd42f181f50f9e 0x1784396878f0e56))) (q (q (w 0x3f417c8ab88167 0x1b41a085b907a6 0x15b41b181b102be 0x1aa036c11715f6) (w 0x1b41e485db0166 0x168c28e87530e06 0x1f4408a83290062 0x1ed408b833909be)) (q (w 0x1efc01687bb02ae 0x14a017c02f01ca 0x1ec42e1874301e6 0x2b2c0458acd08c2) (w 0x1104139879710fe 0x1c41cb807b00c6 0x17940e189d3012a 0x1ec00787968063)))) (q (q (q (w 0x1f3c12089d30062 0x2f043dc87d10862 0xbc0d181570f6a 0x2012018c02d0f76) (w 0xb9c2df856d07d6 0x2fc04780590d7a 0xe0c0a78211043e 0x1efa029c117031e)) (q (w 0x2b6c1f583c905fe 0x6c202cc53b0ada 0x1eec08b80591452 0x16410f838280b3) (w 0x1e943d880530f2e 0x97c08b828904ee 0x55c3da87d10bca 0xbc5e0802d0346))) (q (q (w 0x198c0ea40318062 0xb401887cf07ea 0x68c0ab87b51782 0xd242df402f805e) (w 0x14e4a782e30063 0x198c1488b7d110d 0x16414884a280b3 0x118c3d240598cc6)) (q (w 0x27ec1a7841904be 0x1f3c3df82c10482 0xb041da803d064e 0x1eec0ab87b5085a) (w 0x145c3e5850f005a 0x1ec42f8802f0f8e 0x1643e7406b8fa2 0x166220843f0f4a))))) (q (q (q (q (w 0xe42036c24b0f9d 0x209c35d8ad90906 0x138418888330db6 0x1dec3c385d10b86) (w 0x28f4091826b00ea 0x30c2f889371246 0x1ec4035805900da 0x1ed421683390fa2)) (q (w 0x1f2c01687bb02ae 0x1ae01787c70a2e 0x924069807d013d 0x3ba03ec7b50482) (w 0x1e9409180750142 0x254157805900fa 0x1ed413b87bb0482 0x2a4568848880fb))) (q (q (w 0x2aac18486a70e86 0x27e0918075014a 0x1aa052c2c1064d 0x1f1c28b87cb00fa) (w 0x1f440ab802d005e 0x55c1dd87b480d7 0x1f2a03ec06b0f2e 0xbc3e38517027a)) (q (w 0x1ac3cb81570f6a 0x1efc2258bae8153 0x1f4413480b38096 0x198c3e7828d0672) (w 0x1ed421680a9045a 0x1f2c01687bb02ae 0x1e5c01787c70a2e 0xa2403e87b100d6)))) (q (q (q (w 0xd4203ec1570f6a 0x4410887590162 0xb40c783b1029e 0x1ac3cb850f085a) (w 0xbc3e385170f96 0x1fb2054c1570f6a 0x1c40c88193026a 0x1b5405781b503fa)) (q (w 0x3c408781f30d76 0x127c1f7895b0f0e 0xff41ca816b0a9a 0xcf420c836d075e) (w 0x5dc3df804b076a 0x11643d8826b0152 0x10b43e8806d089a 0x1f2c287802d0f76))) (q (q (w 0x1e9401787c70a2e 0x1ac3cb824700fa 0x2ca036c1570f6a 0x10b419c87d104d6) (w 0x1ac3cb802d0f76 0x1f3c116807d0f4a 0x55c3da806d0cc6 0xbc3e385170f96)) (q (w 0x1ed403587970732 0xe643da402d82ae 0xb2017c27104d6 0x2f414d406b815a) (w 0x216403d822702da 0x1f1c0698609005a 0x90c3e5806b0a2e 0x1ec42a845680d7))))))) (q (q (q (q (q (q (w 0xdac0ba89b280db 0xacc30984790bce 0x1ec43c088290966 0x253422887230e86) (w 0x4a422683b9079e 0xca40f3814880fb 0x1ca43d88a7504ba 0xfc3a085c10bd6)) (q (w 0x190424e88291066 0x18042268479090e 0x219c23a40a98252 0x18a458580a9015b) (w 0xb430081270b46 0x178c41940a98f7e 0x792058c129034e 0x84c0f181e10baa))) (q (q (w 0x61c19e832d0412 0x2c623c82d10162 0x2c6058818f0f69 0x19741cd84530f69) (w 0x168c31480b11616 0x90c0e740b1889a 0x1a4429d821a8167 0x6dc1b187b50152)) (q (w 0x17541c783b1074a 0x49c0e5818b06a2 0x4a459840bd805a 0x84423487b5053a) (w 0x7cc29d80b30076 0x39609385bd039a 0x4040e9833511b9 0xb6c0da88290faa)))) (q (q (q (w 0x60c37d86d50e8e 0x184c52187870f0a 0x4a4226802d0c52 0x15340d887c681df) (w 0x7cc2d8820f01de 0x104016865d0f6a 0x1a6c0ed82da81df 0xc64267819903f2)) (q (w 0x1c5438086770d1a 0x26cc1d085e70e32 0x1f541b380790902 0x1d1c1e783d11052) (w 0x1e0c3c286fb0e46 0x184c34887870f02 0x10407785b90a76 0xee422681270b46))) (q (q (w 0xb432e87b50252 0xd1c1a180e50166 0xb4035802f0672 0x1004428806d089a) (w 0x2b2059c45f06da 0x1b401780a90162 0x6dc3da845f0802 0x1ac05981cb0baa)) (q (w 0x28d403e40a9805a 0x4405480e480fb 0x1f418480bd069a 0x72c2ea81b70f6a) (w 0x2144200836d0166 0x49c036844d08be 0xb4017806b0b46 0x1e418c402f8672))))) (q (q (q (q (w 0x37a035c3cf07a2 0x12041d080450182 0x1aec3a288290966 0x1c5c03587270e46) (w 0x1c0438887350d6a 0x264495807f006a 0x9cc21f83b90876 0x7740da40358252)) (q (w 0x7dc2a18195091a 0x1bfc38086710cde 0x1e424083670632 0x20a425987d500e2) (w 0x1c8c3a383cf07a2 0x1e1c3c087850daa 0x10fc1dc8129006a 0x2cb201ac2730492))) (q (q (w 0x2d2035c7c702da 0x461b6801102a2 0x73c03584df085a 0x229c14384d50fa2) (w 0x1f2a035c84b0486 0x12cc102838f02fa 0x1e1437d874705b6 0x4a449b84470f0e)) (q (w 0x1f4411a829d00d6 0x13543da87b1011e 0xa1c13d81bd037e 0x9544538b2d04be) (w 0x1ec41887cf0486 0x1f2c585803080d7 0x143c017842c8063 0x2c2c0e28554805f)))) (q (q (q (w 0x16d2036c7d10f96 0x5fc0da405f80be 0x133c0c9821902c6 0xc2c3e8407182d6) (w 0x742ec82d680f3 0xa8c18f88c506c6 0xb4c3e8407d83d6 0x2a616287d080ff)) (q (w 0x2f02056c2970f49 0x2c60e184cb063e 0x130200ec35f0039 0x2043ab829916f2) (w 0x45c133816d0786 0x1f2c0d185110302 0xb8407d40b3805a 0x26cc0208012816b))) (q (q (w 0x153c1c7847b06a2 0x184c25984ad0a86 0x1bcc37c87f50e8e 0x10609780d704de) (w 0x4c1b183a501e9 0x45c273805b0056 0x1754551831f09b2 0x106c05a402b8cba)) (q (w 0xa7c114822706c6 0x1f3c02087b50056 0x4341ef842f1686 0xfe403e831f0f7e) (w 0x136404085131782 0xb42ea85d9022e 0x2cc05885a30f2e 0x228c209856c8057)))))) (q (q (q (q (q (w 0xd8c2ff89988083 0xccc1df8263003a 0x1045e0801d833a 0xae01680b30056) (w 0xb45e081170039 0x76059802b010a 0xae03a812301c1 0x8d2016c2a509b5)) (q (w 0x10612080390206 0x12ba02dc30f0fa1 0x175c192407d8aae 0xb61bb802c810b) (w 0x12f203ec5f900f9 0x8ac22740b18482 0x2d61b6842a8167 0x29205ec28b02a9))) (q (q (w 0x110401540a5835e 0x30616084388057 0x1232029c2e700a5 0x101c1ee40df84e2) (w 0x3962ff87d081c3 0x1f42077c6010fa1 0x19543e840f18cb2 0x3d631e87d081e7)) (q (w 0x1f4207dc65d0fa1 0x18fc3e841018c8a 0x43e09387d08207 0x1f4208ac58b0fa1) (w 0xaec3e841198b26 0x4a615a87d0824f 0x1f42098c1710fa1 0xb343e841358936)))) (q (q (q (w 0x53616587d08273 0x1f420a8c2bd0fa1 0xb1c3e84155857e 0x5762cc87d082af) (w 0x1f420b1c49d0fa1 0xa9c3e8416982d2 0x5c619687d082db 0x1f420b9c6510fa1)) (q (w 0x193c3e841758c9a 0x5f632587d082f7 0x129a0bfc6530fa1 0x18a407f41818c52) (w 0x60e314839c81ff 0x1e92063c0c70f49 0x20c3d240e381c6 0x61e14487a48107))) (q (q (w 0x1e920a2c1450f49 0x4dc3d241438286 0x62e1bc87a4826f 0x1e920c6c2d90f49) (w 0x4ec3d2414b8296 0x64614987a48277 0x342075c0eb0f49 0x34c01940d181a6)) (q (w 0x64e06983a88067 0x16fa069c0d30535 0x1e4199419586d2 0x46c0b4817d02b2) (w 0x56605481748237 0x1574028815f00bd 0x14601e83f5035a 0xd8a02fc4290f9d))))) (q (q (q (q (w 0x2b6a0afc0ef01ca 0x1f3c3df87970bca 0x416160810482d3 0x1f3c3d8826b02d1) (w 0x2d404181088333 0x14bc40f41098222 0x61c04a419b8a5a 0x1e5c11e87b5033b)) (q (w 0xf41b1819b12c2 0x49c0bd41a3870e 0xd2407f85bc834f 0x6ae4a782b705c6) (w 0x22f40f783730609 0x6ac01c897f1336 0x66402385db022e 0x3a404a81a7050e))) (q (q (w 0x8b43dd823d0f6a 0x10741ba818b0f2e 0x68c1b0841b083e 0x3a611d853b007a) (w 0xab4071842112c1 0x63a071c3950226 0x106c2b687c70a1e 0x8442d9809101c6)) (q (w 0xf41c38425088a 0x246116813d02a6 0x106c1618baf0301 0x38e04881270572) (w 0x11ac0248001047d 0x14641e787c7000e 0x1dec3c086db0e46 0x1efc1dc8611124a)))) (q (q (q (w 0x1ee415683710f76 0x1ec407180b5072a 0xabc15b85e50692 0x24414e8127129e) (w 0x14ec217813d04be 0xf43e7809b0476 0x60a982d1045a 0xc1c10581091179)) (q (w 0x1e0a98187082e 0x34a000c00101d1 0x14ac48e81750152 0xe1c1b189610a5e) (w 0xfca048c06b09aa 0x46a071c41f1096 0x2bc008822f0a1e 0x5f40a682c3007e))) (q (q (w 0x1f1c0a3808302ea 0x15b4048852f0a56 0x135422980e306c6 0xf411680010f6a) (w 0x6074823b070e 0x119c19b811902e5 0x461608127060a 0xd8a041c07f02f9)) (q (w 0x24603f815f07e6 0x2be0aa8151007d 0x3a63cb80030f69 0x252084c18b06c5) (w 0xdd43dd4113850e 0xd8c035811b81d2 0x4f629583870226 0x1eec26a80e301d1)))))))) (q (q (q (q (q (q (q (w 0x6ac23740e386ea 0x38c008809501fe 0x107c25f85ad0462 0x14ac1b185a9083a) (w 0x4601e813d070e 0xd8a071c38707b1 0x90c29583870236 0x4600882410022)) (q (w 0xe541a980e10025 0xb0419e82a316c6 0x66c071401386ea 0xd6c1a4820081c3) (w 0x2582071c2c10b66 0xf408481170712 0x46e0708551070e 0x11e02389610339))) (q (q (w 0x38c2de848f0236 0x3840088387007a 0x2f04070c2410582 0x102c086801281c7) (w 0x16f410588bd07fe 0x384151833d0582 0x11c08940138022 0x252023c387007a)) (q (w 0xcf400885bd05c6 0x4140cc40958582 0x106c09680b502e6 0x82c1ff810912c2) (w 0xcf400987bb0b7a 0xb041c3853b007a 0x11c07180110aa2 0x20a009c013012a)))) (q (q (q (w 0x4620f841b0022 0x1354023c01301c5 0x10b2008c0110107 0x1eea04ac0110ada) (w 0x1e5c0748121059e 0x5c414e82d50166 0x7ec0be81750266 0x1e1c37d80950a1e)) (q (w 0x10bc3d885eb0c22 0x14bc11680010a76 0xe1c1b1852d0a56 0x9bc041856d0f8e) (w 0x442aa80470f6a 0x20c0ac803d0f9e 0x441b1852f0a56 0x5f2000c387045a))) (q (q (w 0x5340ba401180f2 0x20e00187ba808f 0x95a04ac4cd09c5 0x34403740b38342) (w 0x3ec0ba406f880a 0x4419940b5821e 0x43c0ba40118256 0x38603c817a81a3)) (q (w 0x38e057815f0169 0x2ce0b081570165 0x1fc405f81791705 0xdc11941058486) (w 0x4260b78220806f 0x102086c16f0451 0x55445e4041824e 0x61c0a28303060e))))) (q (q (q (q (w 0x216208dc0fb048e 0x102090c247030e 0x198c07640f181e2 0x4b602d81a681db) (w 0x130a094c12902e9 0x408341338152 0x38a083c33d086e 0x1a607d806906fe)) (q (w 0x41b18115086d 0xcf41c2818b031a 0x324116814706da 0x56209ec7c7085a) (w 0x3243e3414582c2 0xfc08c8046828f 0xa8c09d814b0ee2 0xb3c043842d0892))) (q (q (w 0x51c11680e90f76 0x5740234119827a 0x8242aa81948277 0x97202dc17100b6) (w 0x5840a280a9006e 0xbe01787c6806f 0x1e5c073c0e700d5 0x1ed43dd8003027b)) (q (w 0x54601e87ca8297 0x5d40b9805b0109 0xc401f405b8296 0x16c09c814d0412) (w 0x1b408784370102 0x143c0a58b0b0f96 0x20408640318f8e 0x1824087814501a6)))) (q (q (q (w 0x145c58587cb0062 0x143c0a581190f8e 0x27040a840318f8e 0x1e5a018c0310f9e) (w 0x61c020405b80d6 0x1e5a035c03102da 0xa1c020406d805e 0x436018816d010b)) (q (w 0x1e41b783e915c9 0x137428787bf02f2 0x2c401c87b10bd6 0x14643dc8241024e) (w 0x1f3c3dd806d021a 0x1ac018816d0f8e 0x434126803080d7 0xb741e6406b80d6))) (q (q (w 0xc040a088b480db 0xc3425d40b18606 0xc2086c075089a 0x2c40ba41198482) (w 0xc4093890b02da 0xc4145811900d6 0x2e0c030403180d6 0x31c06c406b807e)) (q (w 0x2742058c1610152 0x272438786970e3a 0x1e1437d87471396 0x8f4097860f0f0e) (w 0x71a063c5eb04ca 0x47427187bf0626 0xd941ab815f07f6 0x1f2c0978003018e)))))) (q (q (q (q (q (w 0x1d1c3c0874f145a 0x25206cc7d90f0a 0x10cc1ef87110612 0x1a5c06c842f0886) (w 0x80c3c082a10e9e 0x23843ec80ab03f2 0x17ac132823d025e 0x5fc0b18208812b)) (q (w 0x57c2dc83630456 0xc6c1a581d90292 0x10bc40783df16ee 0x25429d854b018e) (w 0x10b42878519021e 0x2c43d88a2d0f96 0xf0c112822902ca 0x21c3e380310322))) (q (q (w 0xc5a043c0030f76 0x6ec28c8701000a 0x1bcc22186cf08e6 0x9bc06b80431486) (w 0x9d40fd816b0a9a 0x4bc00187c7010e 0x4f43da8031047a 0x131c1048008800b)) (q (w 0x33c065810f0aaa 0x4cc2ed8259023e 0x9ec05983c30152 0x111c063400982c2) (w 0x5fc23c88068087 0x43c021836502be 0x100c14e85190a1e 0x1e1c3c286fb0e8e)))) (q (q (q (w 0x1f2c00487b1126e 0x4bc3e382710036 0x1eec018823d088e 0x153406f40098006) (w 0x8f4002800903f6 0x4f401887c70f6a 0x3cc3e540058f9e 0x2e1c10985b68013)) (q (w 0x1f2a00dc10f008e 0x67c310833b1176 0x10e056890b0012 0x5f2023c401175d) (w 0x242c5a181ff022a 0x8e14a8022810f 0x1b3c29d861b1175 0xa7416a86f30036))) (q (q (w 0x5ac0fd823d01a2 0x2c13f87b104da 0x10c00480230f96 0x1ed409780030f76) (w 0x4e40ba401b9216 0x242c5a18087022a 0x22ec1e084648047 0x242c01880230c3e)) (q (w 0x4445c3803e8047 0x45409d817502fa 0x1f2c0058b430c3a 0x187a005c90b0012) (w 0xefc2ed800b03ae 0x243e5801b0046 0x1ed400187bb1382 0x1448580310f8e))))) (q (q (q (q (w 0x4dc01f4005827a 0x1d40d440098286 0x6e0b081288017 0x1f2a011c1271311) (w 0x21e00280438496 0x1f2c002802f0235 0x1f3a043c0870f9e 0x3aa021c0050086)) (q (w 0x236c2da8187070e 0x5cc1d2800b0216 0xc541888019032e 0x6d40aa80e300e2) (w 0x1b543918a690376 0x7cc45e82110416 0x1a43bd87870f02 0x5ac02c85d30c22))) (q (q (w 0x17ac304805f0a9a 0x3ec087801b0f62 0x175c0f885b48017 0x55407180b5074a) (w 0x10b403488bd0422 0x3024087800501f6 0x14018800b0f76 0x10c04387971812)) (q (w 0x422005c7cb0f8e 0x2a00cc241072e 0x90456a400b9382 0x14005827d024e) (w 0x5409087b4800b 0xe043da400b800a 0x1f3a00dc005002a 0x1f2c005801b005e)))) (q (q (q (w 0x1ed402a87ce8017 0x6200dc005002a 0x1400a87b5030e 0x62404484608033) (w 0x11e40bb81c9013e 0x125454d85d3076e 0x1efc091854d00ea 0x21bc3c2874709ca)) (q (w 0x142f282730a1e 0x1a3a018c4470f8e 0x13c0398673009a 0x209c36d80710172) (w 0x15340b581fd0ef6 0x9cc43787870daa 0x1ec2021c7c7000a 0x1eec120804305be))) (q (q (w 0x1ed400d80190062 0x2c3cb8005002a 0xc626a80048017 0xb04003802f0035) (w 0xc43cb800b048e 0x5a428780a4800f 0x1534304801904e6 0x26c002801b0f8e)) (q (w 0xbe0058031000e 0x41c03683750941 0xa8c60483b501ee 0xc4160802f0f76) (w 0x9cc086400b8016 0x17943e3854d0032 0x1ee400380050036 0x9343dd40078016))))))) (q (q (q (q (q (q (w 0x27043e58031000e 0x2b8c14e80f8800f 0x1c269400b9312 0x61200cc00509aa) (w 0x32200dc2af05da 0x1ed400387c70226 0x274a017c005002a 0x28c2018c007140a)) (q (w 0x17943e3854b0622 0xc2021c02f000a 0x3143d84031872e 0x48c05087bf04d6) (w 0x140188075087e 0x1360738797005e 0x1c7434583150049 0xac1eb80450742))) (q (q (w 0x1d0c35d872301b6 0x183c04587870f02 0x51c2d1804d0a32 0x1e5c01880750086) (w 0x142f287c7000e 0x3a4073802f087e 0xe5c4ef402581ce 0x543da80250f9e)) (q (w 0x6c2624031800a 0xae40e481830836 0x24044c481ed1336 0x277c120806700c6) (w 0x1f3c23e82070f72 0xf2c00a87b5004a 0x2843df809b000e 0x1d422080050f8e)))) (q (q (q (w 0x4f401780310246 0x6c07687ca8037 0x1400a87b5000e 0x1eea002c0250f9e) (w 0x137c002c0050032 0x5b4077812c800f 0x662358004802b 0x1200dc4eb0009)) (q (w 0x1c18c40258ad2 0xc657d8004805f 0x12021c3830009 0x29e4002404d824a) (w 0x9e0138004809f 0x1202ac1170009 0xf5400240598506 0x18e07e800480bf))) (q (q (w 0x12033c37b0009 0x11c4002406d87ea 0x1ce427800480e3 0x12043c4c90009) (w 0x15b4002408983a2 0x26e1fc8004812b 0x12014c0290009 0x1c01a409f817a)) (q (w 0x7600e8004800f 0x1201ac07d0009 0x144002407d8126 0x154480821c800b) (w 0x16079800480a3 0x1a4013821101c5 0x252034c10f01f6 0x57c027817d026a))))) (q (q (q (q (w 0x3ec09580670666 0x13e00e8055021e 0x42049c41d0325 0x4602a810f00fe) (w 0x43c03f806702bd 0x16fa008c01100aa 0xb0419e848f0032 0x9c03180908033)) (q (w 0x43c03f8011067a 0x1b401284088023 0x1b45158072804b 0x15409882a8804f) (w 0xe84046802e80cf 0x53c01d8104805f 0xfdc069403b831e 0x1fe121808f10b2))) (q (q (w 0x8d41b181030069 0x1540d2808f1456 0x90c02c808900da 0x9c30f403584fe) (w 0xc8c013801a8113 0x9e1f680c08037 0x1e5c4d485c30015 0x209c391804702ee)) (q (w 0x12c3bd87810f7e 0x9cc00e87bb126a 0x2e12080870186 0x26242a481c10f7d) (w 0x1a405387cb0f2e 0x30c139800b024e 0x743dd8241010e 0x1a600481048017)))) (q (q (q (w 0x1efc034800701a5 0x90c023885908a6 0x19c001879700b6 0xce400584d50f6a) (w 0x1e3e7801d0f76 0x3c03b88b30145 0x1ba005c0750246 0x124005879700f6)) (q (w 0xabc15c87b10172 0x26241e38097053a 0x1b6c41386830e46 0x1dec3c387810f7e) (w 0x10fc02a89350096 0x30c139801d0f76 0x272005c241010e 0x2e3dc800b009e))) (q (q (w 0x40407a837f0f95 0x15c026851b02be 0x8d422a80bf075a 0xfc03f808f0012) (w 0x114c0338043043e 0x1e5c02d824310b2 0x2c26a87b50006 0x1f3c02a80070f72)) (q (w 0x352003c01d0f76 0x14ec24c40098482 0xd8c0cc8a2b083e 0xcf4018806300fa) (w 0x1eec02a87cb081e 0x240618007003a 0x2b6c12887be8017 0x1eec3cb800b0a92)))))) (q (q (q (q (q (w 0x30c1398007003a 0x1f3c2f28241010e 0x2b6c3df400b8076 0x1f2c3cb89890a92) (w 0x17ac0938011014e 0x9cc00487b10016 0x1eec12080c3010e 0x2600387cf003a)) (q (w 0x1e5c229813f0209 0x13543da80670006 0x1c00e87bb0012 0x18401480328013) (w 0xffc55c83490422 0x8b400b805102f2 0x21c0618009000e 0x243dc809d0482))) (q (q (w 0x401380948017 0x63c02a834900a6 0x274053824110b2 0x243dc80070016) (w 0x1354008809c8003 0x400487b9000e 0xd404980888003 0x1c4036805500b2)) (q (w 0x90c42c884d09aa 0x27c3da80030f2e 0x1e000801d0f76 0x27c3da80030d29) (w 0x2600e87bb0002 0x1ee400288390f95 0x9b40fd84d5000e 0xc02d8797109a)))) (q (q (q (w 0x1eec000809f0f6a 0x16004829d003a 0x4fc01f833f00d5 0x85401280330036) (w 0x534002803d03be 0x16c42684530012 0x13543da80030f2e 0x1543dd8001013e)) (q (w 0x20404d4001803a 0x7c022802e8007 0x122401583d7139e 0x1e043a186bb0e46) (w 0x144449a808b0f0e 0x403a8273088e 0x90404387bb0046 0x30c19c80030f2e))) (q (q (w 0x150c56d40038f9e 0x1ec42f581670176 0x8405b80fb006e 0xac06e87cb003e) (w 0x21c13984e50132 0x1c8c35d87810482 0x1d4006871f0e4e 0x1e5c3dd87bf0246)) (q (w 0xc0618447003a 0x442587cf0002 0x290442288208007 0x1e001805e800b) (w 0x16fc009805d0129 0xcf41b7840b117a 0x2584066838c8013 0xffc07f835f06c2))))) (q (q (q (q (w 0x12dc2da820b117a 0x9cc00481690a76 0x1f2c2078019067a 0x1c3dd80030186) (w 0x144400040098002 0x105425b40098012 0x5401c80950002 0x240b687cb024e)) (q (w 0xbbc0ad400b8006 0x2bc070817301ca 0x5b41b7807907d2 0x2c2d180090006) (w 0x9dc020400d8002 0x1524042400f82da 0x17ac00687bf15b6 0x2c00787b104d6))) (q (q (w 0x240b687bb0f2e 0x212c00180c3000e 0x2a24001c7cf0002 0x261278000800f) (w 0x17c400480050f7d 0x110403288df0f62 0x9044ef80c30246 0x1f2c145806d0af6)) (q (w 0x1c3dd80030496 0xa2c3cb80f10002 0x1cc3ee40058006 0x1b400282a5005a) (w 0x2c7c00140058006 0x144c0004003800a 0x2001c0030f72 0xc3da40019096)))) (q (w 0x7404187968007 0x10006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h60 h64 h73 h84 h90 h91 h122 h123 h124
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z1197,Z2258,(R u121 Z3143 121)⟩,⟨(R u90 (R u73 Z476 73) 90),Z1534,Z2389,Z3337⟩,⟨(R u7 Z725 7),Z1654,(R (R Z2641 u116 116) u123 123),Z3635⟩,⟨(R u20 Z982 20),(R u101 Z1936 101),Z2821,Z3876⟩⟩,⟨⟨Z267,(R u90 (R Z1335 u89 89) 90),(R u101 Z2311 101),(R Z3206 u122 122)⟩,⟨Z567,Z1556,(R Z2430 u103 103),Z3427⟩,⟨Z770,Z1755,(R u37 Z2703 37),Z3708⟩,⟨Z1051,(R Z2034 u39 39),(R Z2858 u103 103),Z3974⟩⟩,⟨⟨Z334,(R u91 (R u90 Z1421 90) 91),Z2342,Z3247⟩,⟨(R (R Z625 u5 5) u9 9),(R u91 Z1590 91),Z2483,Z3477⟩,⟨Z794,Z1845,Z2760,Z3758⟩,⟨Z1124,(R u121 Z2096 121),(R u57 Z2919 57),Z4145⟩⟩,⟨⟨Z386,Z1502,Z2367,Z3304⟩,⟨Z678,Z1633,(R u52 Z2553 52),Z3602⟩,⟨(R u1 Z828 1),(R u101 Z1901 101),Z2792,Z3820⟩,⟨(R u71 Z1161 71),(R Z2169 u122 122),(R u57 Z3013 57),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨Z141,Z1212,Z2267,Z3158⟩,⟨Z493,(R u90 Z1538 90),(R Z2404 u39 39),Z3375⟩,⟨(R u71 Z745 71),Z1712,(R Z2646 u123 123),Z3661⟩,⟨(R u52 (R u20 Z990 20) 52),(R u101 Z1940 101),Z2833,Z3880⟩⟩,⟨⟨Z287,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2320 101),Z3211⟩,⟨(R Z572 u44 44),Z1568,Z2435,Z3434⟩,⟨Z774,Z1765,Z2722,Z3716⟩,⟨(R (R Z1075 u69 69) u81 81),Z2052,Z2887,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z341 7),Z1447,Z2346,Z3257⟩,⟨Z635,Z1595,Z2487,Z3515⟩,⟨Z798,Z1853,Z2768,Z3763⟩,⟨Z1129,(R u121 (R u73 Z2109 73) 121),(R u57 Z2924 57),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1509,Z2371,(R Z3313 u124 124)⟩,⟨Z701,Z1639,Z2586,Z3610⟩,⟨(R u20 Z876 20),(R u37 Z1907 37),Z2796,Z3829⟩,⟨(R u71 Z1169 71),(R Z2193 u44 44),(R u57 Z3111 57),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z185,Z1228,(R Z2274 u124 124),(R Z3183 u58 58)⟩,⟨(R u91 Z525 91),Z1542,Z2411,Z3385⟩,⟨(R u71 Z751 71),Z1729,(R u52 (R u20 Z2654 20) 52),Z3670⟩,⟨Z1025,Z2022,Z2839,Z3885⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u91 (R Z1388 u89 89) 91),Z2330,(R Z3232 u64 64)⟩,⟨Z596,Z1581,(R (R Z2460 u44 44) u64 64),Z3445⟩,⟨Z778,Z1799,(R u101 Z2736 101),Z3724⟩,⟨Z1092,Z2056,Z2900,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z362 71),Z1473,Z2351,(R Z3262 u123 123)⟩,⟨(R Z649 u69 69),Z1606,(R u57 Z2499 57),Z3530⟩,⟨Z802,(R Z1867 u116 116),Z2780,Z3784⟩,⟨(R u7 Z1139 7),(R (R Z2140 u44 44) u58 58),(R u57 Z2928 57),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨Z440,Z1516,Z2375,Z3318⟩,⟨Z705,Z1644,(R Z2592 u122 122),Z3614⟩,⟨Z917,(R u37 Z1911 37),Z2802,Z3837⟩,⟨(R u71 Z1175 71),(R Z2220 u123 123),(R u57 Z3118 57),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨Z247,(R u57 Z1253 57),Z2299,Z3193⟩,⟨(R u91 Z538 91),Z1546,Z2418,Z3395⟩,⟨Z761,(R Z1735 u33 33),(R u52 (R u20 Z2663 20) 52),Z3691⟩,⟨Z1036,Z2029,Z2847,Z3961⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2336,(R Z3236 u64 64)⟩,⟨Z602,(R u91 Z1585 91),Z2465,Z3454⟩,⟨Z787,Z1818,Z2748,Z3752⟩,⟨Z1100,(R u57 Z2067 57),(R Z2908 u116 116),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1496 u89 89),Z2361,Z3294⟩,⟨Z673,(R Z1629 u64 64),(R u121 Z2519 121),Z3586⟩,⟨Z807,(R u37 Z1885 37),Z2786,Z3806⟩,⟨(R u7 Z1148 7),(R Z2164 u122 122),(R u121 Z2942 121),(R u7 Z1148 7)⟩⟩,⟨⟨Z458,Z1529,Z2382,Z3324⟩,⟨(R u7 Z716 7),Z1650,Z2620,Z3618⟩,⟨(R u91 Z961 91),Z1931,Z2808,Z3868⟩,⟨(R u20 Z1187 20),Z2251,(R u121 Z3136 121),(R u20 Z1187 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u20 Z1199 20),Z2260,(R u121 Z3144 121)⟩,⟨(R u90 Z478 90),Z1535,Z2392,Z3339⟩,⟨(R u71 Z736 71),Z1655,(R (R Z2642 u116 116) u123 123),Z3642⟩,⟨(R u52 (R u20 Z985 20) 52),(R u101 Z1937 101),Z2824,Z3877⟩⟩,⟨⟨(R Z269 u5 5),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R u101 Z2313 101),(R Z3207 u122 122)⟩,⟨(R Z568 u44 44),Z1557,(R Z2432 u103 103),Z3430⟩,⟨Z771,(R (R Z1760 u66 66) u97 97),(R u37 Z2710 37),Z3710⟩,⟨Z1058,(R Z2036 u39 39),Z2859,Z3976⟩⟩,⟨⟨(R u7 Z335 7),(R u91 (R u90 Z1423 90) 91),Z2343,Z3251⟩,⟨(R u73 Z626 73),(R u91 Z1591 91),Z2484,Z3501⟩,⟨Z795,Z1846,Z2762,Z3759⟩,⟨Z1126,(R u121 (R u73 Z2100 73) 121),(R u57 Z2921 57),Z4149⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1503,Z2368,Z3305⟩,⟨Z688,Z1634,(R Z2566 u58 58),Z3604⟩,⟨Z833,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2793,Z3823⟩,⟨(R u71 Z1163 71),Z2170,Z3105,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z1217,(R Z2270 u124 124),(R (R Z3179 u58 58) u64 64)⟩,⟨Z500,(R u90 Z1539 90),(R Z2406 u39 39),Z3380⟩,⟨(R u71 Z746 71),Z1723,(R u52 Z2648 52),Z3663⟩,⟨(R u20 Z991 20),(R u101 Z1941 101),Z2834,Z3881⟩⟩,⟨⟨Z288,(R u91 Z1372 91),(R u101 Z2322 101),Z3226⟩,⟨Z579,Z1569,(R (R Z2456 u44 44) u64 64),Z3437⟩,⟨Z775,Z1773,(R u101 Z2729 101),Z3718⟩,⟨Z1076,Z2053,Z2888,Z4050⟩⟩,⟨⟨(R u7 Z343 7),Z1469,Z2347,(R Z3258 u123 123)⟩,⟨(R u73 Z637 73),(R u91 Z1597 91),Z2488,Z3521⟩,⟨Z799,Z1855,Z2770,Z3764⟩,⟨(R u7 Z1132 7),Z2117,(R u57 Z2925 57),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z1510,Z2372,(R Z3315 u124 124)⟩,⟨Z702,Z1641,(R (R Z2588 u116 116) u122 122),Z3611⟩,⟨(R u20 Z877 20),(R u37 Z1908 37),Z2797,Z3830⟩,⟨(R u71 Z1171 71),(R Z2194 u44 44),(R u57 Z3112 57),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R Z1229 u84 84),(R Z2275 u124 124),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u91 Z529 91),(R u90 Z1543 90),Z2412,Z3386⟩,⟨Z754,Z1731,(R u52 (R u20 Z2657 20) 52),Z3677⟩,⟨Z1028,Z2025,Z2841,Z3886⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2332,(R Z3233 u64 64)⟩,⟨Z597,Z1582,(R (R Z2461 u44 44) u64 64),Z3446⟩,⟨Z780,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2738 101),Z3733⟩,⟨Z1097,Z2057,Z2901,Z4063⟩⟩,⟨⟨(R u71 Z363 71),Z1477,Z2356,(R Z3263 u123 123)⟩,⟨Z652,Z1609,(R u57 Z2503 57),Z3531⟩,⟨Z803,(R Z1869 u116 116),Z2781,Z3793⟩,⟨(R u7 Z1143 7),(R (R Z2141 u44 44) u58 58),(R (R u57 Z2929 57) u58 58),(R u7 Z1143 7)⟩⟩,⟨⟨Z451,Z1520,Z2377,Z3319⟩,⟨(R u7 Z710 7),Z1645,(R (R Z2593 u116 116) u122 122),Z3615⟩,⟨(R u20 Z921 20),(R u37 Z1912 37),Z2803,Z3854⟩,⟨Z1182,(R Z2221 u123 123),(R u57 Z3123 57),Z1182⟩⟩⟩,⟨⟨⟨Z259,(R u90 Z1325 90),(R u101 Z2304 101),Z3199⟩,⟨Z546,Z1550,Z2420,Z3397⟩,⟨Z764,Z1749,(R u52 (R u20 Z2666 20) 52),Z3692⟩,⟨Z1038,Z2031,Z2850,Z3964⟩⟩,⟨⟨(R u71 Z320 71),Z1394,Z2339,Z3237⟩,⟨Z609,(R u91 Z1586 91),Z2466,Z3458⟩,⟨Z788,Z1819,Z2753,Z3755⟩,⟨Z1102,(R u57 Z2070 57),Z2909,(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1498 u89 89),Z2362,Z3298⟩,⟨Z674,(R Z1630 u64 64),(R u121 Z2525 121),Z3589⟩,⟨Z809,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2788,Z3808⟩,⟨(R u7 Z1149 7),(R Z2166 u122 122),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R u7 Z1149 7)⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R u90 Z1531 90),Z2383,Z3325⟩,⟨(R u7 Z719 7),Z1651,Z2632,Z3619⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u101 Z1932 101),Z2811,Z3873⟩,⟨(R u20 Z1193 20),Z2253,(R u121 Z3137 121),(R u20 Z1193 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u20 Z1200 20),Z2262,(R u121 Z3149 121)⟩,⟨(R u90 Z482 90),Z1536,Z2394,Z3372⟩,⟨(R u71 Z739 71),Z1657,(R (R Z2644 u116 116) u123 123),Z3644⟩,⟨(R u52 (R u20 Z986 20) 52),(R u101 Z1938 101),(R Z2829 u39 39),Z3878⟩⟩,⟨⟨(R Z270 u5 5),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨(R Z569 u44 44),Z1562,(R Z2433 u103 103),Z3432⟩,⟨Z772,(R (R Z1761 u66 66) u97 97),(R u37 Z2712 37),Z3713⟩,⟨(R (R Z1070 u69 69) u81 81),Z2049,(R u52 Z2871 52),(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z338 7),(R u91 Z1426 91),Z2344,Z3252⟩,⟨Z628,(R u91 Z1592 91),Z2485,Z3509⟩,⟨Z796,Z1848,Z2764,Z3760⟩,⟨Z1127,(R u121 Z2102 121),(R u57 Z2922 57),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1504,Z2369,Z3306⟩,⟨Z699,Z1635,Z2573,Z3608⟩,⟨Z864,Z1905,Z2794,Z3824⟩,⟨(R u71 Z1165 71),(R Z2191 u44 44),(R u57 Z3106 57),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z1223,(R Z2272 u124 124),(R (R Z3180 u58 58) u64 64)⟩,⟨(R (R (R Z519 u3 3) u9 9) u27 27),Z1540,(R Z2408 u39 39),Z3382⟩,⟨(R u71 Z748 71),Z1726,(R u52 Z2650 52),Z3665⟩,⟨Z1023,Z1957,Z2836,Z3882⟩⟩,⟨⟨Z293,(R u91 Z1373 91),Z2325,Z3230⟩,⟨Z593,(R Z1579 u27 27),(R (R Z2458 u44 44) u64 64),Z3439⟩,⟨Z776,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2732 101),Z3719⟩,⟨Z1079,Z2054,Z2889,Z4057⟩⟩,⟨⟨(R u7 Z344 7),Z1470,Z2348,(R Z3259 u123 123)⟩,⟨(R u73 Z638 73),(R u91 Z1598 91),(R u57 Z2493 57),Z3527⟩,⟨Z800,Z1862,Z2771,Z3776⟩,⟨(R u7 Z1135 7),Z2135,(R u57 Z2926 57),Z4163⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z1514,Z2373,(R Z3316 u124 124)⟩,⟨Z703,Z1642,(R (R Z2589 u116 116) u122 122),Z3612⟩,⟨(R u90 Z908 90),(R u37 Z1909 37),Z2798,Z3833⟩,⟨(R u71 Z1172 71),(R Z2217 u123 123),(R u57 Z3116 57),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R Z1230 u84 84),Z2276,Z3186⟩,⟨(R u91 (R u73 Z531 73) 91),(R u90 Z1544 90),Z2414,Z3388⟩,⟨Z758,Z1732,(R u52 Z2659 52),Z3689⟩,⟨Z1030,Z2026,Z2843,Z3952⟩⟩,⟨⟨(R u7 Z304 7),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2333,(R Z3234 u64 64)⟩,⟨Z598,Z1583,Z2462,Z3449⟩,⟨Z783,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2740 101),Z3739⟩,⟨Z1098,(R Z2059 u103 103),(R Z2906 u116 116),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1494 u89 89),Z2358,Z3292⟩,⟨Z659,Z1627,(R u57 Z2506 57),Z3534⟩,⟨Z804,(R Z1870 u116 116),Z2783,Z3801⟩,⟨(R u7 Z1145 7),(R Z2142 u58 58),(R u121 Z2939 121),(R u7 Z1145 7)⟩⟩,⟨⟨Z453,(R Z1525 u26 26),Z2379,Z3321⟩,⟨(R u7 Z713 7),Z1647,Z2594,Z3616⟩,⟨(R u20 Z924 20),(R u37 Z1913 37),Z2804,Z3861⟩,⟨(R u20 Z1183 20),(R Z2222 u123 123),(R u57 Z3124 57),(R u20 Z1183 20)⟩⟩⟩,⟨⟨⟨Z261,(R u90 Z1326 90),(R u101 Z2307 101),Z3204⟩,⟨Z547,Z1553,Z2424,Z3424⟩,⟨Z768,Z1750,(R (R u52 Z2668 52) u60 60),Z3696⟩,⟨Z1041,(R Z2032 u39 39),(R Z2855 u103 103),Z3965⟩⟩,⟨⟨(R u71 Z321 71),(R u20 Z1411 20),Z2340,Z3241⟩,⟨(R (R Z620 u5 5) u9 9),Z1588,Z2476,Z3469⟩,⟨Z790,(R u52 Z1824 52),Z2755,Z3756⟩,⟨Z1113,(R u57 Z2076 57),(R Z2910 u116 116),Z4143⟩⟩,⟨⟨(R u71 Z369 71),(R Z1499 u89 89),Z2365,Z3299⟩,⟨Z675,(R Z1631 u64 64),(R (R Z2537 u81 81) u97 97),Z3593⟩,⟨Z810,(R u101 Z1891 101),Z2790,Z3809⟩,⟨Z1151,(R Z2167 u122 122),(R u57 Z3010 57),Z1151⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),(R u90 Z1532 90),Z2385,Z3327⟩,⟨(R u7 Z722 7),Z1652,Z2633,Z3620⟩,⟨(R u20 Z976 20),(R u101 Z1933 101),Z2815,Z3874⟩,⟨(R u20 Z1194 20),Z2254,(R u121 Z3138 121),(R u20 Z1194 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z1202,Z2264,(R u121 Z3150 121)⟩,⟨(R u90 Z485 90),(R u90 Z1537 90),Z2401,Z3373⟩,⟨(R u71 Z740 71),Z1658,(R (R Z2645 u116 116) u123 123),Z3645⟩,⟨(R u52 (R u20 Z989 20) 52),(R u101 Z1939 101),(R Z2831 u39 39),Z3879⟩⟩,⟨⟨(R Z272 u5 5),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨(R Z571 u44 44),Z1563,(R Z2434 u103 103),Z3433⟩,⟨Z773,(R (R Z1763 u66 66) u97 97),(R u37 Z2716 37),Z3715⟩,⟨(R (R Z1072 u69 69) u81 81),Z2051,(R Z2883 u64 64),Z4005⟩⟩,⟨⟨(R u7 Z340 7),(R u90 Z1432 90),Z2345,Z3253⟩,⟨(R u73 Z631 73),Z1594,Z2486,Z3510⟩,⟨Z797,Z1849,Z2767,Z3762⟩,⟨Z1128,(R u121 (R u73 Z2106 73) 121),(R u57 Z2923 57),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1508,Z2370,Z3310⟩,⟨Z700,Z1636,Z2574,Z3609⟩,⟨(R u20 Z865 20),(R u37 Z1906 37),Z2795,Z3825⟩,⟨(R u71 Z1167 71),(R Z2192 u44 44),(R u57 Z3110 57),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z1224,(R Z2273 u124 124),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u91 (R u73 Z522 73) 91),Z1541,Z2409,Z3384⟩,⟨(R u71 Z749 71),Z1727,(R u52 (R u20 Z2651 20) 52),Z3666⟩,⟨Z1024,Z2011,Z2837,Z3883⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u91 Z1384 91),Z2329,Z3231⟩,⟨Z595,(R u91 Z1580 91),(R Z2459 u64 64),Z3443⟩,⟨Z777,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2734 101),Z3722⟩,⟨Z1087,Z2055,Z2894,Z4061⟩⟩,⟨⟨Z360,Z1471,Z2349,(R Z3260 u123 123)⟩,⟨(R u73 Z644 73),Z1603,(R u57 Z2497 57),Z3528⟩,⟨Z801,(R Z1865 u116 116),Z2773,Z3778⟩,⟨(R u7 Z1137 7),(R (R Z2138 u44 44) u58 58),(R u57 Z2927 57),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z1515,Z2374,Z3317⟩,⟨Z704,Z1643,(R (R Z2591 u116 116) u122 122),Z3613⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u37 Z1910 37),Z2799,Z3835⟩,⟨(R u71 Z1174 71),(R Z2219 u123 123),(R u57 Z3117 57),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R Z1234 u84 84),(R u37 Z2278 37),Z3188⟩,⟨(R u91 (R u73 Z535 73) 91),(R u90 Z1545 90),Z2415,Z3390⟩,⟨Z759,(R Z1734 u33 33),(R u52 (R u20 Z2660 20) 52),Z3690⟩,⟨Z1032,Z2028,Z2845,(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z305 7),(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2335,(R Z3235 u64 64)⟩,⟨Z599,(R u91 Z1584 91),Z2463,Z3452⟩,⟨Z785,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2742 101),Z3746⟩,⟨Z1099,Z2064,(R Z2907 u116 116),Z4106⟩⟩,⟨⟨(R u71 Z366 71),(R Z1495 u89 89),Z2359,Z3293⟩,⟨Z670,(R Z1628 u64 64),(R u121 Z2516 121),Z3536⟩,⟨Z805,(R u37 Z1876 37),Z2784,Z3803⟩,⟨(R u7 Z1146 7),(R (R Z2143 u44 44) u58 58),(R u121 Z2940 121),(R u7 Z1146 7)⟩⟩,⟨⟨Z455,(R u90 Z1527 90),Z2380,Z3322⟩,⟨(R u7 Z714 7),Z1649,Z2606,Z3617⟩,⟨(R (R Z943 u3 3) u27 27),(R u37 Z1915 37),Z2806,Z3866⟩,⟨Z1184,Z2250,(R u121 Z3132 121),Z1184⟩⟩⟩,⟨⟨⟨Z264,(R u90 Z1331 90),(R u101 Z2310 101),(R Z3205 u122 122)⟩,⟨Z551,Z1555,Z2427,Z3425⟩,⟨Z769,Z1752,Z2700,Z3707⟩,⟨(R Z1046 u5 5),(R Z2033 u39 39),(R Z2856 u103 103),Z3972⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1417 u26 26) u27 27) u60 60),Z2341,Z3246⟩,⟨(R (R Z621 u5 5) u9 9),Z1589,Z2482,Z3472⟩,⟨Z791,Z1831,Z2758,Z3757⟩,⟨Z1120,(R u121 Z2093 121),(R Z2911 u116 116),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z370 71),Z1500,Z2366,Z3300⟩,⟨Z676,(R Z1632 u64 64),Z2541,Z3599⟩,⟨(R u1 Z823 1),(R u101 Z1892 101),Z2791,Z3818⟩,⟨(R u71 Z1158 71),(R Z2168 u122 122),(R u57 Z3011 57),(R u71 Z1158 71)⟩⟩,⟨⟨(R u73 Z473 73),(R u90 Z1533 90),Z2388,Z3328⟩,⟨(R u7 Z723 7),Z1653,Z2639,Z3632⟩,⟨(R u52 (R u20 Z977 20) 52),(R u101 Z1934 101),Z2817,Z3875⟩,⟨Z1196,Z2256,(R u121 Z3142 121),Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
